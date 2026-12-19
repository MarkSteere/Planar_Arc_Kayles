#!/usr/bin/env python3
"""mutation_tests.py - does my induction test notice a broken construction?  (Claude, Dec 19 2026)

Run after run_all.py (it needs libpakcore.so and trees_from_page9.txt in this folder).
Each case damages the construction in one place and reruns site tests of universal.py.
Case 0 is the unchanged construction and must give 0 failures.  Cases 1-5 must fail.
Case 6 is informational (fewer reserve copies, parity kept).
"""
import os, sys, shutil, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import sim
from sim import *
from universal import *

LIB = os.path.join(HERE, "libpakcore.so")
BASE = [l.split() for l in open(os.path.join(HERE, "trees_from_page9.txt"))]
ORIG_EXPECTED = sim.expected

def core_with(tag, change=None):
    rows = [list(r) for r in BASE]
    if change: change(rows)
    tf = os.path.join(HERE, "mut_%s.txt" % tag); lib2 = os.path.join(HERE, "libpakcore_mut_%s.so" % tag)
    open(tf, "w").write("\n".join(" ".join(r) for r in rows) + "\n")
    shutil.copy(LIB, lib2)                       # a separate copy = separate tree tables inside the library
    return Core(lib2, tf)

def row(rows, h, q):
    for r in rows:
        if r[0] == str(h) and r[1] == str(q): return r
    raise KeyError

def site_tests(core, h, counts=(4, 2, 2), dropX=()):
    """full site (with and without another exit-only site), exit-only site, entrance-only sites"""
    stats = collections.Counter(); fails = []
    cE, cX, cS = counts
    def mk(A, B):
        cp = {}
        for q in Uh(h):
            if B and q not in dropX: cp[('X', q, core.trees[(h, q)]["full"])] = cX
            if A: cp[('E', q, core.trees[(h, q)]["full"])] = cE
        for q in L: cp[('S', q, core.trees[(h, q)]["full"])] = cS
        return Site(h, False, A, B, frozenset(cp.items()))
    sim.expected = lambda core_, s: (dict(mk(s.A, s.B).copies) if (s.A or s.B) else {})
    try:
        for otherB in (0, 1): test_single(core, mk(True, True), otherB, stats, fails, "full")
        test_single(core, mk(False, True), 0, stats, fails, "exit-only")
        a = mk(True, False)
        test_single(core, a, 0, stats, fails, "entrance-only clean")
        for kind, qs in (('E', Uh(h)), ('S', L)):   # entrance-only site with one damaged copy
            for q in qs:
                t = core.trees[(h, q)]
                for (u, v) in t["edges"][:5]:
                    m = t["full"] & ~(1 << u) & ~(1 << v)
                    keep, rel = core.norm(h, False, kind, q, m, True, False)
                    cp = dict(a.copies); cp[(kind, q, t["full"])] -= 1
                    if cp[(kind, q, t["full"])] == 0: del cp[(kind, q, t["full"])]
                    if keep: cp[(kind, q, keep)] = 1
                    s = Site(h, False, True, False, frozenset(cp.items()))
                    if local_regular(core, s): test_single(core, s, 0, stats, fails, ("entrance-only with remnant", kind, q))
    except AssertionError as e:
        fails.append(("assertion", repr(e)))
    finally:
        sim.expected = ORIG_EXPECTED
    return stats, fails

def m_x(rows):      row(rows, 4, 8)[3] = "12"                      # entrance mark of tree (4,8): 13 -> 12
def m_y(rows):      row(rows, 4, 0)[8] = "5"                       # exit mark y3 of shared tree (4,0): 6 -> 5
def m_edge(rows):   row(rows, 8, 6)[-1] = "25"                     # last parent of tree (8,6): 26 -> 25

cases = [   # name, tree change, label, copy counts (E,X,S), exit-only indices dropped, must fail?
    ("0 unchanged construction, label 4", None, 4, (4, 2, 2), (), False),
    ("0 unchanged construction, label 8", None, 8, (4, 2, 2), (), False),
    ("1 entrance mark x of tree (4,8) moved from 13 to 12", m_x, 4, (4, 2, 2), (), True),
    ("2 exit mark y3 of shared tree (4,0) moved from 6 to 5", m_y, 4, (4, 2, 2), (), True),
    ("3 one edge of tree (8,6) changed", m_edge, 8, (4, 2, 2), (), True),
    ("4 no exit-only tree of index 9 at label 4", None, 4, (4, 2, 2), (9,), True),
    ("5 only 1 shared copy per index, label 4", None, 4, (4, 2, 1), (), True),
    ("6 only 2 entrance-only copies per index, label 4 (informational)", None, 4, (2, 2, 2), (), None),
]
def tally(fails, core, h):
    """failures by state and reason; for entrance-only sites with a remnant also by the copy that the failing move is in"""
    c = collections.Counter(); w = collections.Counter()
    for f in fails:
        where = f[0] if isinstance(f[0], str) else f[0][0]
        reason = f[2] if len(f) > 2 else str(f[1])
        if reason.startswith("values below"): reason = "a smaller target is not reached"
        if reason.startswith("regular option, change"): reason = "a regular option whose change ell can cancel"
        c[(where, reason)] += 1
        if not isinstance(f[0], str) and isinstance(f[1], tuple):
            kind, q, mask = f[1][1:4]
            if mask != core.trees[(h, q)]["full"]: w["the damaged copy itself"] += 1
            elif (kind, q) == tuple(f[0][1:3]): w["an intact copy of the same kind and index as the damaged copy"] += 1
            else: w["an intact copy of another kind or index"] += 1
    return c, w

allgood = True
for i, (name, change, h, counts, dropX, must_fail) in enumerate(cases):
    core = core_with(str(i), change)
    stats, fails = site_tests(core, h, counts, dropX)
    if must_fail is None: verdict = "informational"
    else:
        good = (len(fails) > 0) == must_fail; allgood &= good
        verdict = "as expected" if good else "UNEXPECTED"
    print("%-66s options %6d  failures %5d  %s" % (name, stats["options"], len(fails), verdict))
    if fails and must_fail is not False:
        print("      first failure:", str(fails[0])[:240])
        c, w = tally(fails, core, h)
        for (where, reason), v in sorted(c.items()): print("      %5d  %s: %s" % (v, where, reason))
        for where, v in sorted(w.items()): print("      %5d  of the failing moves at entrance-only sites with a remnant are in %s" % (v, where))
print("mutation tests behave as expected:", allgood)
