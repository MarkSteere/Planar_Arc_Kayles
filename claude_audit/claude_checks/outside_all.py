#!/usr/bin/env python3
"""outside_all.py - every move outside the damaged copy, for EVERY remnant (Claude, 20 December 2026).

    python3 outside_all.py          (needs g++, pakcore.cpp, outside_check.cpp, sim.py, trees_from_page9.txt)

universal.py tests the moves outside the damaged copy of an entrance-only site on two
representatives of every class (tree, S(D), k(D)).  This program removes the class argument.
It runs through all 180,221 remnants with a finite label, and through the 24 missing-copy
states, with a second implementation written in C++ from the graph (outside_check.cpp).
For every state:
    the spoke of every intact copy empties the site with a total different from c,
    every edge of every intact copy has a reply that does not touch the remnant and empties
        the site with total exactly c,
    every value below c outside the block of c is the total of a spoke of an intact copy,
    an external edge into the site changes the total by a value in the block of h.
Moves inside the remnant are the business of pak_remnant_check (run_all.py, step 3).
"""
import os, sys, ctypes, subprocess, collections, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
T0 = time.time()
LIB = os.path.join(HERE, "liboutside.so")
r = subprocess.run(["g++", "-O2", "-std=c++17", "-shared", "-fPIC", os.path.join(HERE, "outside_check.cpp"), "-o", LIB],
                   capture_output=True, text=True, cwd=HERE)
assert r.returncode == 0, r.stderr
from sim import *
core = Core(LIB, os.path.join(HERE, "trees_from_page9.txt"))        # loads the trees and computes every label
INT = ctypes.c_int; LL = ctypes.c_longlong
core.lib.pak_outside_check.argtypes = [INT, ctypes.POINTER(INT), ctypes.POINTER(INT), ctypes.POINTER(INT), INT, INT, ctypes.POINTER(LL)]
core.lib.pak_outside_check.restype = LL
names = ["states", "spokes of intact copies (the site empties, other value)", "edges of intact copies",
         "... answered by the reply the draft states (an intact private entrance-only copy)",
         "... answered only by another reply", "smaller targets outside the block of c", "failures"]
tot = collections.Counter(); first = None
print("  h  q damaged copy      states    spokes        edges  stated reply  other reply   targets  failures")
for h in (4, 8):
    types = list(Uh(h)) + list(L)
    ids = (INT * len(types))(*[core.trees[(h, q)]["id"] for q in types])
    qs = (INT * len(types))(*types)
    cnt = (INT * len(types))(*[4 if q >= 4 else 2 for q in types])
    for d, q0 in enumerate(types):
        for mode, label in ((1, "remnant"), (0, "missing")):
            c = (LL * 9)()
            core.lib.pak_outside_check(len(types), ids, qs, cnt, d, mode, c)
            for i in range(7): tot[names[i]] += c[i]
            if c[6] and first is None: first = (h, q0, label, c[7], c[8])
            print(" %2d %2d %-8s %-7s %8d %9d %12d %13d %12d %9d %9d" % (h, q0, "shared" if q0 < 4 else "private", label, c[0], c[1], c[2], c[3], c[4], c[5], c[6]))
nfin = sum(1 for key in core.trees for v in core.visited[key].values() if v[1] != FULLLAB)
print("remnants with a finite label in the label lists:", nfin, "| states tested:", tot[names[0]], "(= remnants + 24 missing-copy states:", tot[names[0]] == nfin + 24, ")")
for n in names: print("    %-82s %d" % (n, tot[n]))
if first: print("first failure (label, index, state, code, low bits of the mask):", first)
print("[%.0f s]" % (time.time() - T0))
