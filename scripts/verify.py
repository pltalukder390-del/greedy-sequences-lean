"""Rebuild the Lean library, inspect dependencies, optionally replay exports.

Run from any directory with Python 3.10+. No third-party Python packages needed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / ".work" / "tools" / "lean-4.37.1-windows" / "bin"
TMP = ROOT / "tmp" / "verification"
ALLOW = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "Greedy.Form.bounded_gaps", "Greedy.Form.automatic", "Greedy.Form.survives_iff",
    "Greedy.Dyadic.conjecture_6_11", "Greedy.AP.progression",
    "Greedy.AP.conjecture_1_21", "Greedy.AP.conjecture_2_20_a",
    "Greedy.AP.counterexample_2_20_b", "Greedy.AP.noncoprime_family",
    "Greedy.AP.Shape.evalTerm_eq", "Greedy.AP.Shape.evalBias_eq", "Greedy.AP.Shape.evalDelta_eq",
    "Greedy.AP.conjecture_1_24",
    "Greedy.Form.unit_periodic",
    "Greedy.Form.unit_pairs",
    "Greedy.Unit.backward_periodic",
    "Greedy.Pascal.exact_grid",
    "Greedy.Pascal.backward_power",
    "Greedy.Pascal.backward_successor",
    "Greedy.Orbit.backward_exact",
    "Greedy.Orbit.periodSpan_correct",
    "Greedy.Orbit.periodSpan_bound",
    "Greedy.Orbit.gap_frequencies",
    "Greedy.Jump.jumps",
    "Greedy.Jump.counterexample_1_20",
    "Greedy.Jump.densities",
    "Greedy.Jump.nonautomatic",
    "Greedy.Jump.no_density",
    "Greedy.Form.survives_iff_outside",
    "Greedy.Form.negative_cofinite",
    "Greedy.Form.relative_periodic_zero",
    "Greedy.density_iff_periodic_zero",
    "Greedy.density_iff_rational_zero",
    "Greedy.Form.checkZero_sound",
    "Greedy.Form.checkZero_iff",
    "Greedy.Form.verifyCycle_sound",
    "Greedy.Form.verifyDeath_sound",
    "Greedy.Nonpositive.cycle",
    "Greedy.Spectral.both_signs",
    "Greedy.Spectral.logarithmic",
    "Greedy.Spectral.nonregular",
    "Greedy.Spectral.counterexample_1_19",
    "Greedy.Hidden.bounded",
    "Greedy.Hidden.spectrum",
    "Greedy.Hidden.counterexample_1_19_second",
    "Greedy.Hidden.sharp",
    "Greedy.Strip.Final.period",
    "Greedy.Strip.single_core",
    "Greedy.Strip.aperiodic_core",
    "Greedy.Strip.word_frequencies",
    "Greedy.Strip.reversal",
    "Greedy.Trap.conjecture_1_22",
    "Greedy.Trap.Reads.scan_iff",
    "Greedy.Form.periodic_iff",
    "Greedy.Form.enters_trap_iff",
    "Greedy.Trap.Witness.check_iff",
    "Greedy.Trap.Census.periods",
    "Greedy.Positive.classification",
    "Greedy.Positive.nonnegative_periodicity",
    "Greedy.Index.question_A_2_9",
    "Greedy.Index.minimal",
    "Greedy.Index.nonregular",
    "Greedy.Index.gaps_nonautomatic",
    "Greedy.Index.exact_growth",
    "Greedy.Index.term_eq",
}
PRIMITIVES = (
    "Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble "
    "Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat "
    "List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam "
    "Quot Quot.mk Quot.lift Quot.ind"
).split()


def run(*args, capture=False, stdout=None, **kwargs) -> str:
    show = [Path(args[0]).name, *[str(x) for x in args[1:6]]]
    print("+", " ".join(show), "..." if len(args) > 6 else "", flush=True)
    result = subprocess.run(args, check=True, cwd=ROOT,
                            stdout=subprocess.PIPE if capture else stdout, **kwargs)
    return result.stdout.decode("utf-8").replace("\r\n", "\n") if capture else ""


def audit(lake) -> list[str]:
    files = [ROOT / "Conjectures.lean", *sorted((ROOT / "Conjectures").rglob("*.lean"))]
    unexpected = re.compile(
        r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|"
        r"trustCompiler|run_tac|run_elab)\b"
    )
    for f in files:
        for i, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            if unexpected.search(line):
                raise RuntimeError(f"Inspect {f}:{i}: {line}")
    print(f"Scanned {len(files)} library source files.")
    target_file = ROOT / "checks" / "Audit.lean"
    targets = re.findall(r"^#print axioms (\S+)", target_file.read_text(encoding="utf-8"), re.M)
    if len(set(targets)) != len(targets):
        raise RuntimeError("Repeated audit entry")
    if not REQUIRED.issubset(targets):
        raise RuntimeError("Missing main theorem in audit")
    result = run(lake, "env", "lean", "-DwarningAsError=true", "checks/Audit.lean", capture=True)
    (TMP / "audit.txt").write_text(result, encoding="utf-8", newline="\n")
    for theorem in targets:
        m = re.search(r"'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]", result)
        if not m:
            raise RuntimeError(f"No dependency report for {theorem}. See {TMP / 'audit.txt'}.")
        used = {v.strip() for v in m[1].split(",") if v.strip()}
        if not used.issubset(ALLOW):
            raise RuntimeError(f"Unexpected assumptions for {theorem}: {used - ALLOW}")
    print(f"{len(targets)} axiom checks passed. Permitted: {', '.join(sorted(ALLOW))}.")
    return targets


def replay(lake, targets, extended: bool):
    """Replay the transitive dependencies of audited declarations, one checker at a time."""
    sysroot = Path(run(lake, "env", "lean", "--print-prefix", capture=True).strip())
    suffix = ".exe" if os.name == "nt" else ""
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    export = TMP / "theorems.ndjson"
    with export.open("wb") as out:
        run(lake, "env", "leanexport", "Conjectures", "--", *PRIMITIVES, *targets, stdout=out)
    if export.stat().st_size == 0:
        raise RuntimeError("Empty theorem export")
    print(f"Exported {len(targets)} targets with dependencies ({export.stat().st_size:,} bytes).")
    path = export.relative_to(ROOT)
    with tempfile.TemporaryDirectory(dir=TMP) as td:
        config = Path(td) / "nanoda.json"
        config.write_text(json.dumps({
            "use_stdin": False, "export_file_path": str(path),
            "permitted_axioms": sorted(ALLOW), "unpermitted_axiom_hard_error": True,
            "num_threads": 2, "nat_extension": True, "string_extension": True,
        }), encoding="utf-8")
        jobs = [("leanchecker", "--from-export", path)]
        if extended:
            jobs.extend([
                ("leanchecker-paranoid", "--from-export", path),
                ("lean4lean", "--import", path),
                ("nanoda_bin", config.relative_to(ROOT)),
                ("con-leche", path),
                ("con-ron", path),
            ])
        for tool, *args in jobs:
            executable = sysroot / "bin" / (tool + suffix)
            run(executable, *args)
            print(f"Accepted by {tool}.", flush=True)
    return [job[0] for job in jobs]


def cross_language(lake) -> int:
    """Compare Lean's evaluated windows with Python and the minimized tables."""
    sys.path.insert(0, str(ROOT / "checks"))
    from progression import evaluate, filename, term, window_values
    from check_progressions import BIG, SAMPLES
    points = [(s, d, n) for s, d in SAMPLES for n in (1, d+1, *BIG)]
    points.extend([(2, 1, 1), (2, 3, 10**15), (3, 3, 7), (3, 6, 10**9),
                   (4, 11, 10**30), (5, 2, 1234567)])
    flat = [str(x) for t in points for x in t]
    result = run(lake, "env", "lean", "-DwarningAsError=true", "--run", "checks/Eval.lean",
                 *flat, capture=True)
    (TMP / "queries.csv").write_text(result, encoding="utf-8", newline="\n")
    lines = result.splitlines()
    if lines[0] != "s,d,n,a,Delta,Lambda" or len(lines) != 1 + len(points):
        raise RuntimeError("Invalid Lean query output")
    tables = {shape: json.loads(filename(*shape).read_text(encoding="utf-8"))
              for shape in SAMPLES}
    for (s, d, n), line in zip(points, lines[1:]):
        a, delta, bias = window_values(s, d, n)
        if tuple(map(int, line.split(","))) != (s, d, n, a, delta, bias):
            raise RuntimeError(f"Lean and Python disagree at {(s,d,n)}")
        if (s, d) in tables:
            m = tables[s, d]
            if a != term(m, n) or delta != evaluate(m, n):
                raise RuntimeError(f"Minimized table mismatch at {(s,d,n)}")
    print(f"Lean and Python agree on {len(points)} queries.")
    return len(points)


def orbit_queries(lake) -> int:
    """Cross-check the Lean walk against the independently enumerated table."""
    sys.path.insert(0, str(ROOT / "checks"))
    from check_backward import orbit_rows
    rows = orbit_rows()
    sample = [*range(2, 19), 21, 32, 33]
    result = run(lake, "env", "lean", "-DwarningAsError=true", "--run", "checks/Orbit.lean",
                 *map(str, sample), capture=True)
    (TMP / "orbits-lean.csv").write_text(result, encoding="utf-8", newline="\n")
    expected = ["p,gap_period,span", *(f"{p},{rows[p][1]},{rows[p][2]}" for p in sample)]
    if result.splitlines() != expected:
        raise RuntimeError("Lean and C orbit outputs disagree")
    print(f"Lean agrees with the period table on {len(sample)} coefficients.")
    return len(sample)


def zero_queries(lake) -> dict[str, int]:
    """Submit the independently generated finite prefixes to the Lean checkers."""
    import csv
    result = run(lake, "env", "lean", "-DwarningAsError=true", "--run", "checks/Zero.lean",
                 capture=True)
    (TMP / "zero-lean.csv").write_text(result, encoding="utf-8", newline="\n")
    with (ROOT / "checks/zero.csv").open(encoding="utf-8") as source:
        rows = list(csv.DictReader(source))
    got = list(csv.DictReader(result.splitlines()))
    expected = {k: sum(int(row[k]) for row in rows) for k in ("cycles", "deaths")}
    if len(got) != 1 or got[0] != {k: str(v) for k, v in expected.items()}:
        raise AssertionError("Inconsistent zero-sum census")
    if sum(expected.values()) != sum(int(row["vectors"]) for row in rows):
        raise AssertionError("Incomplete census")
    print(f"Lean checked {expected['cycles']} cycles and {expected['deaths']} deaths.")
    return expected


def trap_queries(lake) -> int:
    """Replay all CSV certificates and compare every row to the kernel inputs."""
    import csv
    result = run(lake, "env", "lean", "-DwarningAsError=true", "--run", "checks/Trap.lean",
                 capture=True)
    (TMP / "trap-lean.csv").write_text(result, encoding="utf-8", newline="\n")
    with (ROOT / "checks/trap-cases.csv").open(encoding="utf-8") as source:
        rows = list(csv.DictReader(source))
    def numbers(s):
        return "[" + s.replace(" ", ",") + "]"
    expected = ",\n   ".join("(" + numbers(row["c"]) + ", ⟨" + numbers(row["terms"]) + "," +
                  ",".join(row[k] for k in ("j", "h", "q", "M")) + "⟩)" for row in rows)
    data = (ROOT / "Conjectures/Traps/Census.lean").read_text(encoding="utf-8")
    if "  [" + expected + "]\n" not in data:
        raise AssertionError("CSV differs from the kernel-checked list")
    if result.splitlines() != ["periodic", str(len(rows))]:
        raise AssertionError("Unexpected certificate count")
    print(f"Lean checked {len(rows)} periodicity witnesses (also checked in the kernel).")
    return len(rows)


def index_queries(lake) -> int:
    """Compare the proved select algorithm with independent rank inversion."""
    expected = (ROOT / "checks/index.csv").read_text(encoding="utf-8").splitlines()
    indices = [line.split(",")[0] for line in expected[1:]]
    result = run(lake, "env", "lean", "-DwarningAsError=true", "--run", "checks/Select.lean",
                 *indices, capture=True)
    (TMP / "index-lean.csv").write_text(result, encoding="utf-8", newline="\n")
    if result.splitlines() != expected:
        raise AssertionError("Disagreement on the (1,-2,2,1) enumeration")
    print(f"Lean and Python agree on {len(indices)} enumeration queries.")
    return len(indices)


def record(version, targets, kernels, num_queries, num_orbits, zeros, traps, indices,
           recheck, full_orbits):
    """Identify the sources and the successful checks from this invocation."""
    files = [ROOT / f for f in ("Conjectures.lean", "lakefile.toml", "lake-manifest.json",
                                "lean-toolchain", "scripts/verify.py")]
    files.extend((ROOT / "Conjectures").rglob("*.lean"))
    for pat in ("*.lean", "*.py", "*.c", "machines/*.json", "*.csv"):
        files.extend((ROOT / "checks").glob(pat))
    hashes = {f.relative_to(ROOT).as_posix(): hashlib.sha256(f.read_bytes().replace(
              b"\r\n", b"\n")).hexdigest() for f in sorted(files)}
    lean_files = [ROOT / "Conjectures.lean", *sorted((ROOT / "Conjectures").rglob("*.lean"))]
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    meta = {
        "lean": version.strip(),
        "mathlib": next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"),
        "library_files": len(lean_files),
        "source_lines": sum(len(f.read_text(encoding="utf-8").splitlines()) for f in lean_files),
        "warnings_as_errors": True,
        "explicitly_rechecked": recheck,
        "checked_declarations": len(targets),
        "permitted_axioms": sorted(ALLOW),
        "export_accepted_by": kernels,
        "python_recomputation": bool(num_queries),
        "lean_python_queries": num_queries,
        "lean_orbit_queries": num_orbits,
        "lean_enumeration_queries": indices,
        "zero_prefixes": zeros,
        "trap_certificates": traps,
        "forward_and_inverse_c_2_to_40": full_orbits,
        "sha256_lf": hashes,
    }
    (TMP / "report.json").write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n",
                                     encoding="utf-8", newline="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--numbers", action="store_true", help="recompute prefix checks and DFA tables")
    parser.add_argument("--replay", action="store_true", help="replay exported proofs in an empty kernel")
    parser.add_argument("--kernels", action="store_true", help="also run all five bundled extra checkers")
    parser.add_argument("--recheck", action="store_true", help="re-elaborate every library file explicitly")
    parser.add_argument("--cache", action="store_true", help="fetch Mathlib's needed precompiled modules first")
    parser.add_argument("--orbits", action="store_true", help="recompute the full forward and inverse orbit table in C")
    args = parser.parse_args()
    TMP.mkdir(parents=True, exist_ok=True)
    if os.name == "nt" and (TOOLS / "lake.exe").exists():
        os.environ["PATH"] = str(TOOLS) + os.pathsep + os.environ["PATH"]
        os.environ.setdefault("MATHLIB_CACHE_DIR", str(ROOT / ".work" / "mcache"))
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    os.environ.setdefault("MATHLIB_NO_CACHE_ON_UPDATE", "1")
    lake = shutil.which("lake")
    if not lake:
        raise SystemExit("Lake not found. Install the version pinned in lean-toolchain.")
    version = run(lake, "env", "lean", "--version", capture=True)
    print(version.strip())
    if "version 4.37.1," not in version:
        raise RuntimeError("Unexpected Lean version")
    if args.cache:
        modules = set()
        for f in (ROOT / "Conjectures").rglob("*.lean"):
            modules.update(re.findall(r"^public import (Mathlib\S+)", f.read_text(encoding="utf-8"), re.M))
        run(lake, "exe", "cache", "get", *sorted(modules))
    run(lake, "--wfail", "build")
    if args.recheck:
        files = [*sorted((ROOT / "Conjectures").rglob("*.lean")), ROOT / "Conjectures.lean"]
        for f in files:
            run(lake, "env", "lean", "-DwarningAsError=true", f.relative_to(ROOT))
    run(lake, "env", "lean", "-DwarningAsError=true", "checks/Examples.lean")
    targets = audit(lake)
    kernels = replay(lake, targets, args.kernels) if args.replay or args.kernels else []
    num_queries = num_orbits = traps = indices = 0
    zeros = {}
    if args.numbers:
        for name in ("check_sequences.py", "check_progressions.py", "check_jump.py",
                     "check_nonpositive.py", "check_spectral.py", "check_traps.py", "check_index.py"):
            run(sys.executable, "-u", "checks/" + name)
        num_queries = cross_language(lake)
        num_orbits = orbit_queries(lake)
        zeros = zero_queries(lake)
        traps = trap_queries(lake)
        indices = index_queries(lake)
    if args.numbers or args.orbits:
        run(sys.executable, "-u", "checks/check_backward.py", *(["--full"] if args.orbits else []))
    record(version, targets, kernels, num_queries, num_orbits, zeros, traps, indices, args.recheck, args.orbits)
    print("Verification passed.")


if __name__ == "__main__":
    main()
