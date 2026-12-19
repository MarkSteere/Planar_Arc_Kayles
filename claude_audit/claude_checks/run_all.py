#!/usr/bin/env python3
"""run_all.py - reproduces Claude's checks of the draft "Planar Arc Kayles" (19 December 2026).

    python3 run_all.py [path/to/arms.txt]

Needs g++ (C++17) and Python 3.8+.  Files next to this script: pakcore.cpp, sim.py, universal.py.
About 6 minutes on two cores.  structure.py (needs networkx and Astra's build.py) is run separately.

Steps
 1  the 24 trees are rebuilt from the tables typed off page 9 (compared with arms.txt if given)
 2  tree lemma, items 1-4, with my own Grundy and label code (pakcore.cpp)
 3  every move inside every remnant with a finite label (exhaustive, in C++), and a count of
    the positions that are regular right after an edge of the remnant with offset >= 4
 4  every move at a full site, an exit-only site, a start site, an entrance-only site
    (clean, with a missing copy, with a remnant: two representatives per class), and every
    kind of external edge; the test does not use the restricted value g (see universal.py)
 5  cross-checks of my own tools against a plain brute force on the raw graph (root values and
    every position of 300 random games on seven small real pieces)
 6  three exact facts that need no induction: a start site alone (the whole graph of the
    one-vertex source) and an exit-only site alone have value 0, a clean entrance-only site
    alone has value h
"""
import os, sys, subprocess, ctypes, time, collections, random

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
T0 = time.time()
def stamp(): return "[%5.0f s]" % (time.time() - T0)

# ------------------------------------------------------------------ 1. trees from page 9
LIST = {
 "I":   "0 1 0 3 4 3 6 7 8 9 10 11 8 13 14 15 16",
 "II":  "0 0 2 3 4 5 5 5 8 8 5 11 12 13 11 15 16 16 18 11 20 21 22 23 23 23 26 26",
 "III": "0 1 2 2 4 0 6 7 8 8 10 10 8 13 14 15 13 17 18 18 20 13 22 23 24 25 25 27",
}
PRIVATE = {
 4: dict(q=[8, 9, 10, 11, 12, 13, 14, 15], lst=["I"] * 8, x=[13, 5, 15, 16, 3, 17, 1, 4]),
 8: dict(q=[4, 5, 6, 7, 12, 13, 14, 15], lst=["II", "III", "II", "II", "II", "II", "II", "III"],
         x=[26, 28, 21, 20, 2, 12, 4, 7]),
}
SHARED = [
 (4, 0, [1, 2, 5, 6, 7], [4, 4, 4], 1, 26, [32, 18, 17, 6]),
 (4, 1, [2, 4, 7, 8], [1, 5, 5], 1, 2, [22, 19, 21, 33]),
 (4, 2, [2, 5, 12], [1, 5, 10], 1, 36, [22, 24, 7, 25]),
 (4, 3, [2, 4, 5, 5, 11], [4, 6], 1, 11, [1, 38, 37, 14]),
 (8, 0, [3, 5, 10, 10], [2, 7], 1, 18, [19, 27, 22, 23]),
 (8, 1, [1, 8, 8], [2, 7], 1, 9, [26, 27, 1, 16]),
 (8, 2, [6, 6, 8, 8], [3, 6, 6, 8], 4, 20, [9, 10, 7, 27]),
 (8, 3, [1, 5, 10], [1, 5, 5, 10], 7, 16, [42, 2, 5, 4]),
]
def shared_parents(left, right, b):
    par = [None]
    def add_path(start, length):
        prev = start
        for _ in range(length):
            par.append(prev); prev = len(par) - 1
        return prev
    for Lg in left: add_path(0, Lg)
    c2 = add_path(0, b)
    for Lg in right: add_path(c2, Lg)
    return par[1:]

trees = {}
for h, t in PRIVATE.items():
    for q, name, x in zip(t["q"], t["lst"], t["x"]):
        par = list(map(int, LIST[name].split()))
        trees[(h, q)] = dict(n=len(par) + 1, x=x, ys=[], parents=par)
for h, q, left, right, b, x, ys in SHARED:
    par = shared_parents(left, right, b)
    trees[(h, q)] = dict(n=len(par) + 1, x=x, ys=ys, parents=par)
TREEFILE = os.path.join(HERE, "trees_from_page9.txt")
with open(TREEFILE, "w") as f:
    for (h, q), t in sorted(trees.items()):
        f.write(" ".join(map(str, [h, q, t["n"], t["x"], len(t["ys"])] + t["ys"] + t["parents"])) + "\n")
print("STEP 1  24 trees rebuilt from page 9:", sum(t["n"] - 1 for t in trees.values()), "edges,",
      sum(len(t["ys"]) for t in trees.values()), "exit marks")
if len(sys.argv) > 1:
    rows = {}
    for line in open(sys.argv[1]):
        a = list(map(int, line.split())); h, q, n, x = a[:4]; w = 4 if q < 4 else 0
        rows[(h, q)] = dict(n=n, x=x, ys=a[4:4 + w], parents=a[4 + w:])
    print("        identical to arms.txt:", rows == trees)
for h in (4, 8):
    priv = sum(trees[(h, q)]["n"] for q in range(4, 16) if (q & ~3) != h); sh = sum(trees[(h, q)]["n"] for q in range(4))
    print("        label", h, ": start site", 1 + 2 * priv + 2 * sh, "vertices, other site", 2 + 6 * priv + 2 * sh)

# ------------------------------------------------------------------ 2. tree lemma
LIB = os.path.join(HERE, "libpakcore.so")
r = subprocess.run(["g++", "-O2", "-std=c++17", "-shared", "-fPIC", os.path.join(HERE, "pakcore.cpp"), "-o", LIB],
                   capture_output=True, text=True)
assert r.returncode == 0, r.stderr
from sim import *
from universal import *
core = Core(LIB, TREEFILE)
lib = core.lib
for nm in ("pak_maxS", "pak_maxOff", "pak_maxRootOff"):
    getattr(lib, nm).argtypes = [ctypes.c_int]; getattr(lib, nm).restype = ctypes.c_int
for nm in ("pak_sgstates", "pak_kstates"):
    getattr(lib, nm).argtypes = [ctypes.c_int]; getattr(lib, nm).restype = ctypes.c_longlong
print("STEP 2  tree lemma", stamp())
print("        h  q   n S(T) edges marks labelled_D finite  full  maxS(D) maxEdgeOffset maxRootOffset")
allok = True; nfin = nfull = 0
for key, t in sorted(core.trees.items()):
    h, q = key; z = 12 ^ h; F = t["full"]; ok = True
    U = set(Uh(h)); bit = lambda v: 1 << v
    ok &= core.sg(key, F) == z
    ok &= (z ^ core.sg(key, F & ~bit(t["x"]))) == q
    for (a, b) in t["edges"]:
        R = F & ~bit(a) & ~bit(b)
        ok &= (z ^ core.sg(key, R)) in U and core.K(key, R) != FULLLAB
    for j, y in enumerate(t["ys"]):
        ok &= (z ^ core.sg(key, F & ~bit(y))) in U and core.K(key, F & ~bit(y)) != FULLLAB
        ok &= (z ^ core.sg(key, F & ~bit(y) & ~bit(t["x"]))) == j
    i = t["id"]; mS, mO, mR = lib.pak_maxS(i), lib.pak_maxOff(i), lib.pak_maxRootOff(i)
    ok &= mS < 16 and mO < 16
    fin = sum(1 for v in core.visited[key].values() if v[1] != FULLLAB); ful = len(core.visited[key]) - fin
    nfin += fin; nfull += ful; allok &= bool(ok)
    print("       %2d %2d %3d %3d %5d %5d %9d %7d %5d %7d %9d %12d   %s" % (h, q, t["n"], core.sg(key, F), len(t["edges"]), len(t["ys"]),
          len(core.visited[key]), fin, ful, mS, mO, mR, "OK" if ok else "FAIL"))
print("        all 24 trees pass:", allok, "| labelled remnants", nfin + nfull, "= finite", nfin, "+ full", nfull)

# ------------------------------------------------------------------ 3. moves inside remnants
names = ["finite remnants", "edges", "edges with offset >= 4 (reply: an entrance spoke of another copy)",
         "edges with offset < 4 and finite child (regular, different value)",
         "edges with offset < 4 and full child (reply inside the child)", "spokes to x",
         "smaller block members that must be reachable", "failures"]
tot = collections.Counter()
for key, t in sorted(core.trees.items()):
    cnt = (ctypes.c_longlong * 10)()
    core.lib.pak_remnant_check(t["id"], cnt)
    for i in range(8): tot[names[i]] += cnt[i]
print("STEP 3  every move inside every finite remnant", stamp())
for nme in names: print("        %-70s %d" % (nme, tot[nme]))

# 3b. The draft answers an edge of the remnant with offset >= 4 by an entrance spoke (page 7).  The position
# right after such an edge can itself be regular.  The Proposition then also gives it a value, and that
# value must differ from the old one.  Counted here: how often this happens, and whether the value differs.
c3 = collections.Counter()
for key, t in sorted(core.trees.items()):
    h, q = key; x = t["x"]; vis = core.visited[key]; tid = t["id"]
    for D, (SD, k, Sx) in vis.items():
        if k == FULLLAB: continue
        for (a, b) in t["edges"]:
            if (D >> a) & 1 and (D >> b) & 1:
                R = D & ~(1 << a) & ~(1 << b); SR = core.sg(key, R)
                if (SD ^ SR) < 4: continue
                c3["edges with offset >= 4"] += 1
                if not (R >> x) & 1:
                    c3["x removed, the copy becomes a missing copy (regular)"] += 1; KR = h ^ SR
                else:
                    Dp = core.lib.pak_comp(tid, R, x); rec = vis.get(Dp)
                    if rec is None or rec[1] == FULLLAB:
                        c3["x-component not an examined remnant with a finite label (not regular)"] += 1; continue
                    c3["x-component is an examined remnant with a finite label (regular)"] += 1
                    KR = rec[1] ^ core.sg(key, R & ~Dp)
                if KR == k: c3["regular with the OLD value (failure)"] += 1
                elif (KR & ~3) == (k & ~3): c3["regular, new value in the same block as the old one"] += 1
                else: c3["regular, new value in another block than the old one"] += 1
print("STEP 3b positions right after an edge of the remnant with offset >= 4", stamp())
for nme, v in sorted(c3.items()): print("        %-78s %d" % (nme, v))
assert c3["edges with offset >= 4"] == tot[names[2]]

# ------------------------------------------------------------------ 4. sites and external edges
stats = collections.Counter(); fails = []
for h in (4, 8):
    full_site = init_site(core, h, False); start_site = init_site(core, h, True)
    b_site, rel = kill_posts(core, full_site, killA=True); assert rel == 0
    for otherB in (0, 1): test_single(core, full_site, otherB, stats, fails, ("full site", h, otherB))
    test_single(core, b_site, 0, stats, fails, ("exit-only site", h))
    test_single(core, start_site, 0, stats, fails, ("start site", h))
    a_clean, rel = kill_posts(core, full_site, killB=True); assert rel == 0 and contrib(core, a_clean) == h
    test_single(core, a_clean, 0, stats, fails, ("clean entrance-only site", h))
print("STEP 4a full, exit-only, start and clean entrance-only sites, both labels", stamp())
for k, v in sorted(stats.items()): print("        %-45s %d" % (k, v))
print("        failures:", len(fails)); [print("          ", f) for f in fails[:10]]

reps = {}; ncls = collections.Counter()
for h in (4, 8):
    lst = []
    for q in list(Uh(h)) + list(L):
        kind = 'E' if q >= 4 else 'S'; cls = {}
        for mask, (S, k, Sx) in core.visited[(h, q)].items():
            if k != FULLLAB: cls.setdefault((S, k), []).append(mask)
        for masks in cls.values():
            masks.sort(); lst.append((kind, q, masks[0]))
            if len(masks) > 1: lst.append((kind, q, masks[-1]))
        ncls[h] += len(cls); lst.append((kind, q, 0))
    reps[h] = lst
stats2 = collections.Counter(); fails2 = []
for hu in (4, 8):
    hv = 12 ^ hu
    full_u = init_site(core, hu, False); start_u = init_site(core, hu, True); b_u, _ = kill_posts(core, full_u, killA=True)
    targets = [init_site(core, hv, False), a_site(core, hv)] + [a_site(core, hv, e) for e in reps[hv]]
    for sv in targets:
        for su, obs in ((full_u, (0, 1)), (b_u, (0,)), (start_u, (0,))):
            for otherB in obs: test_external(core, su, sv, otherB, stats2, fails2, (stype(su), hu, stype(sv), hv, otherB))
print("STEP 4b external edges", stamp())
for k, v in sorted(stats2.items()): print("        %-45s %d" % (k, v))
print("        failures:", len(fails2)); [print("          ", f) for f in fails2[:10]]

stats3 = collections.Counter(); fails3 = []; nstates = 0
rng = random.Random(1219)
for h in (4, 8):
    extra = []
    for q in list(Uh(h)) + list(L):                       # a random sample on top of the class representatives
        fin = [m for m, v in core.visited[(h, q)].items() if v[1] != FULLLAB]
        for m in rng.sample(fin, min(6, len(fin))): extra.append(('E' if q >= 4 else 'S', q, m))
    for e in reps[h] + extra:
        s = a_site(core, h, e); assert local_regular(core, s)
        # a move outside the damaged copy must be answered without touching the damaged copy
        test_single(core, s, 0, stats3, fails3, ("entrance-only site", h, e), remnant=(e if e[2] else None)); nstates += 1
print("STEP 4c entrance-only sites with a missing copy or a remnant:", nstates, "states (classes per label:", dict(ncls), ")", stamp())
for k, v in sorted(stats3.items()): print("        %-45s %d" % (k, v))
print("        failures:", len(fails3)); [print("          ", f) for f in fails3[:10]]

# ------------------------------------------------------------------ 5. cross-checks of the tools
class AK:                                                  # plain bitmask solver for any graph
    def __init__(self, n, edges):
        self.adj = [0] * n; self.edges = []
        for u, v in edges:
            self.adj[u] |= 1 << v; self.adj[v] |= 1 << u; self.edges.append((u, v))
        self.memo = {}
    def sg(self, mask):
        r = 0
        while mask:
            low = mask & -mask; comp = low; fr = low
            while fr:
                v = fr.bit_length() - 1; fr &= ~(1 << v)
                new = self.adj[v] & mask & ~comp; comp |= new; fr |= new
            mask &= ~comp
            if comp & (comp - 1): r ^= self.sgc(comp)
        return r
    def sgc(self, comp):
        if comp in self.memo: return self.memo[comp]
        seen = set()
        for u, v in self.edges:
            if (comp >> u) & 1 and (comp >> v) & 1: seen.add(self.sg(comp & ~(1 << u) & ~(1 << v)))
        g = 0
        while g in seen: g += 1
        self.memo[comp] = g; return g
sys.setrecursionlimit(100000)
rng = random.Random(7); nchk = bad = 0
for key, t in sorted(core.trees.items()):
    g = AK(t["n"], t["edges"]); full = t["full"]; vals = []
    if t["n"] <= 29:
        vals.append(full)
        vals += [full & ~(1 << a) & ~(1 << b) for (a, b) in t["edges"]]
    for _ in range(60):
        m = full
        for v in rng.sample(range(t["n"]), rng.randint(max(1, t["n"] // 4), max(2, t["n"] // 2))): m &= ~(1 << v)
        vals.append(m)
    for m in vals:
        nchk += 1; bad += g.sg(m) != core.sg(key, m)
print("STEP 5a Grundy values of sub-forests, core against plain brute force:", nchk, "compared,", bad, "disagree", stamp())

def raw_graph(h, copies, withA, withB):
    names = {}; E = []
    def V(n):
        if n not in names: names[n] = len(names)
        return names[n]
    if withA: V("A")
    if withB: V("B")
    for i, (kind, q) in enumerate(copies):
        t = core.trees[(h, q)]
        for (a, b) in t["edges"]: E.append((V((i, a)), V((i, b))))
        if kind in ("E", "S") and withA: E.append((V("A"), V((i, t["x"]))))
        if kind == "X" and withB: E.append((V("B"), V((i, t["x"]))))
        if kind == "S" and withB:
            for y in t["ys"]: E.append((V("B"), V((i, y))))
    return len(names), E, names
memoW = {}
def W(s):
    r = memoW.get(s)
    if r is not None: return r
    seen = set()
    for desc, s1, rel in site_moves(core, s): seen.add(rel ^ W(s1))
    g = 0
    while g in seen: g += 1
    memoW[s] = g; return g
def random_games(h, copies, withA, withB, g, names, s0, ngames, rng):
    """Play random games with the simulator's moves.  The same moves are made on the raw graph.  At every
    position:  simulator value xor released values  must equal  the brute-force value of the raw position."""
    ncmp = ndiff = 0
    for _ in range(ngames):
        s = s0; rel = 0; A = withA; B = withB
        R = [core.trees[(h, q)]["full"] for kind, q in copies]            # remaining vertices of every raw copy
        while True:
            rawmask = (1 << names["A"] if A else 0) | (1 << names["B"] if B else 0)
            for i in range(len(copies)):
                m = R[i]
                while m:
                    low = m & -m; rawmask |= 1 << names[(i, low.bit_length() - 1)]; m ^= low
            ncmp += 1; ndiff += g.sg(rawmask) != (W(s) ^ rel)
            mv = site_moves(core, s)
            if not mv: break
            desc, s1, rel1 = rng.choice(mv)
            kind, q, mask = desc[1:4]; t = core.trees[(h, q)]
            i = [i for i, (k2, q2) in enumerate(copies) if (k2, q2) == (kind, q) and core.norm(h, False, kind, q, R[i], A, B)[0] == mask][0]
            if desc[0] == "edge": R[i] &= ~(1 << desc[4]) & ~(1 << desc[5])
            elif desc[4] == "Ax": A = False; R[i] &= ~(1 << t["x"])
            elif desc[4] == "Bx": B = False; R[i] &= ~(1 << t["x"])
            else: B = False; R[i] &= ~(1 << t["ys"][int(desc[4][2:])])
            s = s1; rel ^= rel1
            assert (s.A, s.B) == (A, B)
    return ncmp, ndiff
bad5b = 0; rng = random.Random(5)
for name, h, copies, withA, withB in [
        ("A and B with one shared copy (8,1)", 8, [("S", 1)], True, True),
        ("B alone with one shared copy (8,1)", 8, [("S", 1)], False, True),
        ("A and B with one shared copy (4,1)", 4, [("S", 1)], True, True),
        ("A with entrance-only copies (4,8) and (4,13)", 4, [("E", 8), ("E", 13)], True, False),
        ("A with two equal entrance-only copies (4,9)", 4, [("E", 9), ("E", 9)], True, False),
        ("B with two equal exit-only copies (4,12)", 4, [("X", 12), ("X", 12)], False, True),
        ("A and B with entrance-only (4,9) and exit-only (4,12)", 4, [("E", 9), ("X", 12)], True, True)]:
    n, E, names = raw_graph(h, copies, withA, withB)
    g = AK(n, E); raw = g.sg((1 << n) - 1)
    cp = collections.Counter((kind, q, core.trees[(h, q)]["full"]) for kind, q in copies)
    s0 = Site(h, False, withA, withB, frozenset(cp.items()))
    memoW.clear(); simv = W(s0)
    ncmp, ndiff = random_games(h, copies, withA, withB, g, names, s0, 300, rng)
    bad5b += (raw != simv) + ndiff
    print("STEP 5b %-55s vertices %2d  raw graph %2d  simulator %2d  %s | 300 random games: %5d positions compared, %d differ %s" % (
          name, n, raw, simv, "OK" if raw == simv else "MISMATCH", ncmp, ndiff, stamp()))
# ------------------------------------------------------------------ 6. three exact facts, no induction
# A site standing alone.  Predicted by the Proposition:
#     start site (= the whole graph of the one-vertex source)   value 0
#     exit-only site                                            value 0
#     clean entrance-only site of label h                       value h
# A first move either empties the site, and then only detached forests remain whose values are
# computed outright, or it has a reply that empties the site with total exactly the predicted
# value (so the option cannot have that value).  For value h the moves that empty the site must
# also give every value below h.  Nothing else is used.
single_bad = 0
def exact_alone(s0, target):
    direct = set(); answered = unanswered = first = 0
    for desc, s1, rel1 in site_moves(core, s0):
        first += 1
        if stype(s1) == "0" and not s1.copies:
            direct.add(rel1); continue
        if any(stype(s2) == "0" and not s2.copies and (rel1 ^ rel2) == target for d2, s2, rel2 in site_moves(core, s1)):
            answered += 1
        else:
            unanswered += 1
    ok = (target not in direct) and set(range(target)) <= direct and unanswered == 0
    return first, sorted(direct), answered, unanswered, ok
for h in (4, 8):
    full_site = init_site(core, h, False); s0 = init_site(core, h, True)
    nedges = sum(cnt * (len(core.trees[(h, q)]["edges"]) + (1 if kind == 'X' else 4)) for (kind, q, mask), cnt in s0.copies)
    print("STEP 6  label %d: the graph of the one-vertex source has %d vertices and %d edges %s" % (
          h, 1 + sum(cnt * core.trees[(h, q)]["n"] for (kind, q, mask), cnt in s0.copies), nedges, stamp()))
    for name, s, target in (("start site alone (one-vertex source)", s0, 0),
                            ("exit-only site alone", kill_posts(core, full_site, killA=True)[0], 0),
                            ("clean entrance-only site alone", kill_posts(core, full_site, killB=True)[0], h)):
        first, direct, answered, unanswered, ok = exact_alone(s, target)
        single_bad += 0 if ok else 1
        print("        %-38s predicted %d | first moves up to symmetry %3d | values when the first move empties the site %s | "
              "first moves with a reply to exactly %d: %3d | unanswered %d | %s" % (name, target, first, direct, target, answered, unanswered, "EXACT" if ok else "FAIL"))
total_fail = (len(fails) + len(fails2) + len(fails3) + tot["failures"] + bad + single_bad + (0 if allok else 1)
              + c3["regular with the OLD value (failure)"] + bad5b)
print("TOTAL FAILURES:", total_fail)
