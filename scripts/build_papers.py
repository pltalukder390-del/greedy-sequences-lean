"""Compile the English papers with XeLaTeX. Run from any directory.

--compare checks the rendered text page by page against output/pdf, leaving the
distributed PDFs untouched. --render writes PNGs for visual review. Both
optional features require the relevant command-line tools from Poppler.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "paper"
TMP = ROOT / "tmp" / "pdfs"
DEST = ROOT / "output" / "pdf"
NAMES = ("signed", "dyadic", "progressions", "jumps", "unit", "backward",
         "nonpositive", "spectral", "windows", "traps", "positive", "enumeration")
PROBLEM = re.compile(r"^.*(?:[Oo]verfull|[Uu]nderfull|Missing character|Warning:|"
                     r"undefined references|not loadable|Rerun to get).*$", re.MULTILINE)


def pdf_text(file: Path) -> list[str]:
    data = subprocess.check_output(["pdftotext", "-layout", "-enc", "UTF-8", file, "-"])
    return [s.strip() for s in data.decode("utf-8").replace("\r", "").rstrip().split("\f")]


def build(name: str, compare: bool, render: bool) -> int:
    out = TMP / name
    out.mkdir(parents=True, exist_ok=True)
    log = out / "compile.txt"
    args = ["xelatex", "-no-shell-escape", "-interaction=nonstopmode", "-halt-on-error",
            "-file-line-error", f"-output-directory=../tmp/pdfs/{name}", name + ".tex"]
    for _ in range(2):
        with log.open("wb") as fd:
            code = subprocess.call(args, cwd=SRC, stdout=fd, stderr=subprocess.STDOUT)
        if code:
            raise RuntimeError(f"XeLaTeX failed on {name}. See {log}")
    text = log.read_text(encoding="utf-8", errors="replace")
    warns = PROBLEM.findall(text)
    if warns:
        raise RuntimeError(f"Inspect {log}\n" + "\n".join(warns))
    match = re.search(r"Output written on .+?\s*\((\d+) pages?\)", text.replace("\n", " "))
    if not match:
        raise RuntimeError(f"Missing page count in {log}")
    pages = int(match[1])
    current = out / (name + ".pdf")
    if render:
        subprocess.run(["pdftoppm", "-r", "96", "-png", current, out / "page"], check=True)
    if compare:
        old, new = pdf_text(DEST / current.name), pdf_text(current)
        if pages != len(old) or pages != len(new) or not all(new):
            raise RuntimeError(f"Page count changed or blank page in {current}")
        for i, (left, right) in enumerate(zip(old, new), 1):
            if left != right:
                raise RuntimeError(f"Rendered text changed in {current} on page {i}")
    print(f"{name}.pdf   {pages} pages" + ("   matched" if compare else ""), flush=True)
    return pages


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("papers", nargs="*", help="paper stems (default: all)")
    cli.add_argument("--compare", action="store_true", help="check against the delivered PDFs")
    cli.add_argument("--render", action="store_true", help="render each page to PNG")
    args = cli.parse_args()
    names = list(dict.fromkeys(args.papers or NAMES))
    if any(name not in NAMES for name in names):
        cli.error("expected names from " + ", ".join(NAMES))
    for program, needed in [("xelatex", True), ("pdftoppm", args.render),
                            ("pdftotext", args.compare)]:
        if needed and not shutil.which(program):
            cli.error(f"Missing tool: {program}")
    total = sum(build(name, args.compare, args.render) for name in names)
    if not args.compare:
        DEST.mkdir(parents=True, exist_ok=True)
        for name in names:
            shutil.copyfile(TMP / name / (name + ".pdf"), DEST / (name + ".pdf"))
    print(f"Finished {len(names)} papers, {total} pages.")


if __name__ == "__main__":
    main()
