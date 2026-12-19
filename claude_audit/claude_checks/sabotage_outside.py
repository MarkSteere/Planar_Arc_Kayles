"""Does outside_check notice a broken reserve?  (Claude, 20 December 2026; run after outside_all.py)"""
import os, sys, ctypes, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from sim import *
core = Core(os.path.join(HERE, "liboutside.so"), os.path.join(HERE, "trees_from_page9.txt"))
INT = ctypes.c_int; LL = ctypes.c_longlong
f = core.lib.pak_outside_check
f.argtypes = [INT, ctypes.POINTER(INT), ctypes.POINTER(INT), ctypes.POINTER(INT), INT, INT, ctypes.POINTER(LL)]; f.restype = LL
def run(name, counts_of):
    tot = collections.Counter()
    for h in (4, 8):
        types = list(Uh(h)) + list(L)
        ids = (INT * 12)(*[core.trees[(h, q)]["id"] for q in types]); qs = (INT * 12)(*types)
        cnt = (INT * 12)(*[counts_of(q) for q in types])
        for d in range(12):
            if cnt[d] < 1: continue
            for mode in (1, 0):
                c = (LL * 9)(); f(12, ids, qs, cnt, d, mode, c)
                tot["states"] += c[0]; tot["failing states"] += c[6]; tot["code %d" % c[7]] += 1 if c[6] else 0
    print("%-62s states %7d  failing states %7d  %s" % (name, tot["states"], tot["failing states"], {k: v for k, v in tot.items() if k.startswith("code") and v}))
run("real counts: 4 private, 2 shared", lambda q: 4 if q >= 4 else 2)
run("2 private copies per index (parity kept)", lambda q: 2)
run("3 private copies per index (parity broken)", lambda q: 3 if q >= 4 else 2)
run("6 private copies per index (parity kept, larger reserve)", lambda q: 6 if q >= 4 else 2)
run("1 shared copy per index (parity broken)", lambda q: 4 if q >= 4 else 1)
