"""Rebuild the combined reading edition, or check it with --check.

Requires PyMuPDF (tested on 1.25.2) and the XeLaTeX tools used by
build_papers.py. All 12 stand-alone PDFs must already be present.
"""
from __future__ import annotations

import argparse
from itertools import takewhile
from math import log
import re
import shutil
import sys

import fitz
from build_papers import build, DEST, NAMES, ROOT, TMP

sys.path.insert(0, str(ROOT / "checks"))
from greedy import generate

WORK = TMP / "collection"
TARGET = DEST / "collection.pdf"
FRONT = WORK / "collection.pdf"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def graph():
    """Sample A(x)/x at the log-grid used by the cover, plus all marked jumps."""
    eps = 0.017
    terms = list(takewhile(lambda x: x <= 76473, generate((6, -6, 6, -8, -10, 16, -3))))
    special = {x for i, x in enumerate(terms)
               if (i and x-terms[i-1] >= 15) or (i+1 < len(terms) and terms[i+1]-x >= 15)}
    require(len(special) == 12, "Missing jump")
    points, tops = [], []
    k, prev = 0, -1.0
    for x in range(64, 76474):
        while k < len(terms) and terms[k] <= x:
            k += 1
        u = 2.76 * log(x/64, 4)
        if u-prev >= eps or x in special:
            y = 20 * (k/x - 0.46)
            require(0 <= u <= 14.13 and 0 < y <= 5.08, (u, y))
            points.append(f"({u:.5f},{y:.5f})")
            if x in special:
                tops.append(points[-1])
            prev = u
    body = "\\draw[accent,line width=.95pt,line join=round] plot coordinates {\n"
    body += "\n".join(points) + "\n};\n"
    body += "".join(f"\\fill[rust] {pt} circle[radius=1.55pt];\n" for pt in tops)
    WORK.mkdir(parents=True, exist_ok=True)
    (WORK/"curve.tex").write_text(body, encoding="utf-8", newline="\n")


def link_data(doc, offset):
    """Resolve local named targets before merging to prevent name collisions."""
    for page in doc:
        for old in page.get_links():
            link = {"from": old["from"]}
            if old["kind"] == fitz.LINK_URI:
                require(old["uri"].startswith("https://"), old)
                link.update(kind=fitz.LINK_URI, uri=old["uri"])
            else:
                require(0 <= old.get("page", -1) < len(doc), old)
                link.update(kind=fitz.LINK_GOTO, page=old["page"]+offset,
                            to=old.get("to", fitz.Point(0, 0)))
            yield offset + page.number, link


def toc_rows(page, starts):
    words = page.get_text("words")
    tokens = [w for w in words if w[0] < 95 and re.fullmatch(r"\d\d", w[4])]
    tokens.sort(key=lambda w: w[1])
    require([w[4] for w in tokens] == [f"{i:02}" for i in range(1,len(NAMES)+1)], tokens)
    for i, offset in enumerate(starts):
        top, number = tokens[i][1], str(offset+1)
        require(any(w[0]>485 and abs(w[1]-top)<10 and w[4]==number for w in words),
                f"Wrong printed start for paper {i+1}: expected {number}")
        yield 1, dict(kind=fitz.LINK_GOTO, page=offset, to=fitz.Point(0,0),
                      **{"from":fitz.Rect(63, top-3, 533, top+29)})


def link_key(page, link):
    r = link["from"]
    return page, tuple(round(v,1) for v in r), link["kind"], link.get("uri") or link["page"]


def assemble(check_only):
    graph()
    require(build("collection", False, False) == 2, "The front matter should have 2 pages.")
    compiled = WORK / "combined.pdf"
    toc = [[1, "Greedy sequences", 1], [1, "Contents and reading guide", 2]]
    links, sources, starts = [], [], []
    with fitz.open() as combined:
        for i, path in enumerate([FRONT, *(DEST/(name+".pdf") for name in NAMES)]):
            with fitz.open(path) as source:
                start = len(combined)
                sources.append((start,path))
                if i:
                    starts.append(start)
                    toc.append([1, f"{i:02}  {source.metadata['title']}", start+1])
                    for depth, title, n in source.get_toc():
                        require(1 <= n <= len(source), title)
                        toc.append([depth+1, title, n+start])
                links.extend(link_data(source,start))
                combined.insert_pdf(source, links=False, annots=False)
        require(len(combined)==88, "Unexpected collection length")
        links.extend(toc_rows(combined[1], starts))
        for i in range(2,len(combined)):
            links.append((i, {"kind":fitz.LINK_GOTO,"page":1,
                              "from":fitz.Rect(64,14,202,45),"to":fitz.Point(0,0)}))
            for name, target in zip(NAMES, starts):
                for rect in combined[i].search_for(name+".pdf"):
                    links.append((i, {"kind":fitz.LINK_GOTO,"page":target,
                                      "from":rect,"to":fitz.Point(0,0)}))
        for i, link in links:
            combined[i].insert_link(link)
        combined.set_toc(toc,collapse=1)
        combined.set_metadata({"title":"Greedy sequences | Proofs and counterexamples for linear avoidance",
                               "subject":"Gaps, automaticity, density and periodicity of greedy sequences",
                               "keywords":"Greedy sequences, automata, Lean 4, periodicity"})
        combined.set_pagemode("UseOutlines")
        combined.save(compiled, garbage=4, deflate=True)
    output = TARGET if check_only else compiled
    with fitz.open(output) as result:
        require(len(result)==88, "Unexpected page count")
        require(result.get_toc()==toc, "Check bookmarks")
        need = sorted(link_key(i,l) for i,l in links)
        got = sorted(link_key(p.number,l) for p in result for l in p.get_links())
        require(need == got, f"Link mismatch: {set(need)-set(got)}")
        for start, path in sources:
            with fitz.open(path) as source:
                for p in source:
                    a, b = p.get_pixmap(), result[start+p.number].get_pixmap()
                    require(a.samples == b.samples, f"Render mismatch: {path.name}, page {p.number+1}")
        for n in [0, 1]:
            result[n].get_pixmap(dpi=110).save(WORK/f"front-{n+1}.png")
        print(f"All {len(result)} page renders matched. {len(toc)} bookmarks, {len(links)} links.")
    if not check_only:
        shutil.copyfile(compiled, TARGET)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check",action="store_true",help="verify the released edition unchanged")
    assemble(cli.parse_args().check)
