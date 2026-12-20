#!/usr/bin/env python3
"""Recover the 24 printed trees from the TeX source. Use --pdf to check
the actual PDF text as well, with Poppler pdftotext installed. No LaTeX run needed.
"""
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
stem = here / "Planar_Bipartite_Arc_Kayles"
expected = [list(map(int, row.split())) for row in
            (here / "trees.txt").read_text().splitlines()]
if not __debug__:
    raise SystemExit("Assertions must be enabled.")


def compare(name, lists, marks):
    assert len(lists) == 12 and len(marks) == 24
    assert {lab for h, q, lab, *rest in marks} == set(lists)
    rows = []
    for h, q, lab, x, *ys in marks:
        assert len(ys) == (4 if q < 4 else 0)
        parents = lists[lab]
        rows.append([h, q, len(parents)+1, x] + ys + parents)
    assert len(expected) == 24 and sorted(rows) == sorted(expected)
    print(name, "reproduces all 24 marked trees.")


def tex():
    text = stem.with_suffix(".tex").read_text()
    lists = {code: list(map(int, row.split()))
             for code, row in re.findall(r"\\plist\{([A-L])\}\{([0-9 ]+)\}", text)}
    marks = []
    for h in [4,8]:
        tab = text.split(f'$h={h}$, index $q$ &')[1].splitlines()[:3]
        qs = list(map(int, re.findall(r"\d+", tab[0])))
        labs = re.findall(r"\b[A-L]\b", tab[1])
        xs = list(map(int, re.findall(r"\d+", tab[2])))
        assert len(qs) == len(labs) == len(xs) == 8
        marks.extend([h,q,k,x] for q,k,x in zip(qs,labs,xs))
    for row in text.splitlines():
        if not re.match(r'^[48] & [0-3] & [A-L] & ', row):
            continue
        h,q,k,*marks0 = row.strip('\\').split(' & ')
        marks.append([int(h),int(q),k,*map(int,marks0)])
    compare('TeX appendix', lists, marks)


def pdf():
    import subprocess
    sys.path.insert(0, str(here))
    from check_replies import read_row, PRIVATE
    from build import EXIT_ONLY
    blob = subprocess.check_output(
        ["pdftotext", "-enc", "UTF-8", "-layout", str(stem.with_suffix(".pdf")), "-"])
    pages = blob.decode().replace("−", "-").rstrip().split("\f")
    assert len(pages) == 12
    text = pages[10]
    lines = [line.split() for line in text.splitlines() if line.strip()]
    lists = {}
    marks = []
    for i, row in enumerate(lines):
        if len(row) > 10 and re.fullmatch("[A-L]",row[0]) and row[1].isdigit():
            assert row[0] not in lists
            lists[row[0]] = list(map(int,row[1:]))
        if row[:2] == ["h","="] and row[3:5] == ["index","q"]:
            h = int(row[2].rstrip(","))
            assert lines[i+1][0] == "List" and lines[i+2][0] == "x"
            qs, labs, xs = row[5:], lines[i+1][1:], lines[i+2][1:]
            assert len(qs) == len(labs) == len(xs) == 8
            marks.extend([h,int(q),k,int(x)] for q,k,x in zip(qs,labs,xs))
        if len(row) == 8 and row[0] in ("4","8") and row[2] in list("EFGHIJKL"):
            h,q,k,*rest = row
            marks.append([int(h),int(q),k,*map(int,rest)])
    compare("Rendered PDF appendix", lists, marks)
    # Independently evaluate all printed offsets from the marked trees.
    flat = ["".join(p.split()) for p in pages]
    assert PRIVATE == EXIT_ONLY
    for h in (4,8):
        offsets = {}
        for row in expected:
            if row[0] == h and row[1] < 4:
                offsets[row[1]] = read_row(*row).exits
        cells = [",".join(str(offsets[q].get(j,"-")) for j in range(4)) for q in range(4)]
        assert str(h)+"".join(cells) in flat[3]
        assert "J"+str(h)+"=("+",".join(map(str,PRIVATE[h]))+")" in flat[4]
    print("Rendered PDF offsets and private lists match the trees and constructor.")


if __name__ == '__main__':
    tex()
    if '--pdf' in sys.argv:
        pdf()
