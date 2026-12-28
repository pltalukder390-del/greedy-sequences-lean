"""Get exact declaration locations and types from Lean and build index.html.

By default the project must be built with lake first. --offline only needs
the checked-in verification/declarations.json and current source files.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
TMP = ROOT / "tmp" / "index"
DECLS = ROOT / "verification" / "declarations.json"
TOOLS = ROOT / ".work" / "tools" / "lean-4.37.1-windows" / "bin"
MODULES = {
    "Greedy": 1, "Dyadic": 2, "Progressions": 3, "Jump": 4, "Unit": 5,
    "Pascal": 6, "Orbit": 6, "Nonpositive": 7, "Spectral": 8, "Hidden": 8,
    "Windows": 9, "Traps": 10, "Positive": 11, "Index": 12,
}
HEADER = """import Conjectures
import Lean.DeclarationRange
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for decl in ([{names}] : List Name) do
    let some i := env.getModuleIdxFor? decl | throwError "missing declaration"
    let some r ← findDeclarationRanges? decl | throwError "missing declaration range"
    logInfo m!"{decl}|{env.header.moduleNames[i.toNat]!}|{r.selectionRange.pos.line}|{r.range.endPos.line}"
"""


def targets() -> list[str]:
    src = (ROOT / "checks" / "Audit.lean").read_text(encoding="utf-8")
    return re.findall(r"^#print axioms (\S+)", src, re.M)


def get_declarations(names: list[str]) -> list[dict]:
    if os.name == "nt" and (TOOLS / "lake.exe").is_file():
        os.environ["PATH"] = str(TOOLS) + os.pathsep + os.environ["PATH"]
    lake = shutil.which("lake")
    if not lake:
        raise SystemExit("Lake is required for regeneration. Run with --offline to reuse the index.")
    TMP.mkdir(parents=True, exist_ok=True)
    file = TMP / "Atlas.lean"
    header = HEADER.replace("{names}", ",\n    ".join("``" + name for name in names))
    file.write_text(header + "".join(f"#check {name}\n" for name in names), encoding="utf-8")
    result = subprocess.run([lake, "env", "lean", "--json", "-DwarningAsError=true",
                             file.relative_to(ROOT)], cwd=ROOT, stdout=subprocess.PIPE)
    (TMP / "messages.jsonl").write_bytes(result.stdout)
    if result.returncode:
        raise RuntimeError(f"Lean failed. See {TMP / 'messages.jsonl'}")
    locations, types = {}, {}
    for line in result.stdout.decode("utf-8").splitlines():
        msg = json.loads(line)
        text = msg["data"]
        if msg["severity"] != "information" or not text.startswith("Greedy."):
            raise RuntimeError(f"Unexpected diagnostic: {text}")
        if "|Conjectures." in text:
            name, module, start, end = text.split("|")
            locations[name] = (module.replace(".", "/") + ".lean", int(start), int(end))
        else:
            types[text.split()[0]] = text
    if set(names) != set(locations) or set(names) != set(types):
        raise RuntimeError("Could not resolve every declaration")
    return [dict(name=name, file=locations[name][0], first=locations[name][1],
                 last=locations[name][2], signature=types[name]) for name in names]


def assemble(data: list[dict]) -> str:
    rows = []
    for d in data:
        path = Path(d["file"])
        if path.parts[0] != "Conjectures" or ".." in path.parts or path.suffix != ".lean":
            raise ValueError(path)
        lines = (ROOT / path).read_text(encoding="utf-8").splitlines()
        start, end = d["first"] - 1, d["last"]
        if not (0 <= start < end <= len(lines)) or d["name"].split(".")[-1] not in lines[start]:
            raise RuntimeError(f"Stale location for {d['name']}")
        rows.append(dict(**d, paper=MODULES[path.parts[1]], code="\n".join(lines[start:end])))
    template = (ROOT / "scripts/index.html.in").read_text(encoding="utf-8")
    encoded = json.dumps(rows, ensure_ascii=False, separators=(",", ":"))
    if template.count("@@DECLARATIONS@@") != 1:
        raise ValueError("Missing index placeholder")
    data89 = json.loads((ROOT / "checks/machines/index89.json").read_text(encoding="utf-8"))
    states = data89["states"]
    if (len(states) != 89 or template.count("@@STATES89@@") != 1 or
        not all(len(row) == 3 and all(type(x) is int and 0 <= x < 89 for x in row)
                and row[0] in (0, 1) for row in states)):
        raise ValueError("Invalid binary table")
    template = template.replace("@@STATES89@@", json.dumps(states, separators=(",", ":")))
    return template.replace("@@DECLARATIONS@@", encoded.replace("<", r"\u003c"))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--offline", action="store_true", help="reuse precomputed types and locations")
    cli.add_argument("--check", action="store_true", help="fail on differences, without replacing files")
    cli.add_argument("--declarations-only", action="store_true", help="skip building HTML")
    args = cli.parse_args()
    names = targets()
    data = (json.loads(DECLS.read_text(encoding="utf-8")) if args.offline
            else get_declarations(names))
    if names != [row["name"] for row in data]:
        raise RuntimeError("Audit list has changed")
    files = {DECLS: json.dumps(data, indent=2, ensure_ascii=False) + "\n"}
    if not args.declarations_only:
        files[ROOT / "index.html"] = assemble(data)
    for file, body in files.items():
        if args.check:
            if file.read_text(encoding="utf-8") != body:
                raise RuntimeError(f"Stale output: {file}")
        else:
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(body, encoding="utf-8", newline="\n")
        print(f"{file.name}   {len(names)} declarations")


if __name__ == "__main__":
    main()
