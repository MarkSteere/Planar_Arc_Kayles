#!/usr/bin/env python3
"""global_walk.py - the Proposition tested on whole positions of small instances (Claude, 20 December 2026).

Run after run_all.py (needs libpakcore.so and trees_from_page9.txt in this folder).

    python3 global_walk.py [walks per instance, default 3] [start label 4 or 8, default both] [all]

With the word "all" as third argument every edge of every intact copy is examined as well
(no sampling).  That run is about seven times slower.

universal.py tests the induction step site by site and treats ell = g xor g' as an unknown.
This script does not use that reduction.  It keeps a whole position:  every site of a small
Geography source, the external edges, and the true restricted value g, computed from the
source by recursion.  At every regular position that it visits it checks the mex property
of the claimed value  F = g xor (XOR of the entrance-only contributions)  directly:

    every option is regular with a claimed value different from F, or it has a reply after
    which the position is regular with claimed value exactly F (released pieces included),
    and every value below F is the claimed value of a regular option.

Options examined at each visited position:  every external edge, every spoke, every edge of
a damaged copy, and a random sample of 40 edges of intact copies per site.  (All edges of
intact copies at every kind of site are covered by universal.py.  Edges of intact copies
never supply a smaller target.)

Replies are searched at the sites that the first move touched (spokes first).  If none is
found there, the whole position is searched, external edges included, and that is counted.

The walk:  0 to 3 restricted moves first (the token advances), then random moves.  If the
option is regular the walk goes on from it.  If not, the walk goes on from one of the
restoring replies.  External edges and spokes are favoured now and then, because most edges
are tree edges.  Each walk visits at most 14 regular positions.  Released pieces are counted
by their Grundy values.
"""
import os, sys, random, collections, functools, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sim import *

core = Core(os.path.join(HERE, "libpakcore.so"), os.path.join(HERE, "trees_from_page9.txt"))
T0 = time.time()

@functools.lru_cache(maxsize=256)
def moves_of(s):                                   # only for sites of the regular positions of the walk
    return tuple(site_moves(core, s))
def mex(vals):
    g = 0
    while g in vals: g += 1
    return g

class Instance:
    def __init__(self, name, n, arcs, start, hstart):
        self.name, self.n, self.arcs, self.start = name, n, arcs, start
        self.out = [[v for (u, v) in arcs if u == i] for i in range(n)]
        col = {start: 0}; todo = [start]                       # bipartition
        while todo:
            u = todo.pop()
            for (a, b) in arcs:
                for x, y in ((a, b), (b, a)):
                    if x == u and y not in col: col[y] = 1 - col[u]; todo.append(y)
        assert len(col) == n and all(col[a] != col[b] for a, b in arcs)
        self.h = [hstart if col[i] == 0 else 12 ^ hstart for i in range(n)]
        self.gmemo = {}
    def initial(self):
        return tuple(init_site(core, self.h[i], i == self.start) for i in range(self.n))
    def g(self, types):                                        # the true restricted value
        r = self.gmemo.get(types)
        if r is not None: return r
        b = [i for i, t in enumerate(types) if t == "B"]
        if len(b) != 1: r = 0
        else:
            u = b[0]; opts = set()
            for v in self.out[u]:
                if types[v] == "AB":
                    t2 = list(types); t2[u] = "0"; t2[v] = "B"; opts.add(self.g(tuple(t2)))
            r = mex(opts)
        self.gmemo[types] = r; return r
    def regular(self, P):
        return all(local_regular(core, s) for s in P) and sum(1 for s in P if stype(s) == "B") <= 1
    def F(self, P):
        v = self.g(tuple(stype(s) for s in P))
        for s in P: v ^= contrib(core, s)
        return v
    def moves(self, P, rng=None, sample=None):
        """(touched sites, new position, released value) for every edge of the core.
        With sample=K only K random edges of intact copies are taken at each site."""
        for i in range(self.n):
            mv = moves_of(P[i])
            if sample is not None:
                h = P[i].h
                intact = [m for m in mv if m[0][0] == "edge" and m[0][3] == core.trees[(h, m[0][2])]["full"]]
                must = [m for m in mv if not (m[0][0] == "edge" and m[0][3] == core.trees[(h, m[0][2])]["full"])]
                stats["edges of intact copies not sampled"] += max(0, len(intact) - sample)
                mv = must + rng.sample(intact, min(sample, len(intact)))
            for desc, s1, rel in mv:
                yield (i,), P[:i] + (s1,) + P[i + 1:], rel
        for (u, v) in self.arcs:
            if P[u].B and P[v].A:
                su, ru = kill_posts(core, P[u], killB=True); sv, rv = kill_posts(core, P[v], killA=True)
                Q = list(P); Q[u] = su; Q[v] = sv
                yield (u, v), tuple(Q), ru ^ rv
    def replies_at(self, P1, i, target, rng, limit):
        """replies at site i after which the position is regular with  F xor (value released by the reply) == target"""
        if not all(local_regular(core, P1[j]) for j in range(self.n) if j != i): return []
        nb = sum(1 for j in range(self.n) if j != i and stype(P1[j]) == "B")
        base = 0
        for j in range(self.n):
            if j != i: base ^= contrib(core, P1[j])
        types = [stype(s) for s in P1]
        mv = site_moves(core, P1[i])
        spokes = [m for m in mv if m[0][0] == "spoke"]; edges = [m for m in mv if m[0][0] != "spoke"]
        rng.shuffle(spokes)
        good = []
        for desc, s2, r2 in spokes + edges:
            t2 = stype(s2)
            if nb + (t2 == "B") > 1 or not local_regular(core, s2): continue
            types[i] = t2
            if (self.g(tuple(types)) ^ base ^ contrib(core, s2) ^ r2) == target:
                good.append(P1[:i] + (s2,) + P1[i + 1:])
                if len(good) >= limit: break
        return good

stats = collections.Counter(); fails = []
SAMPLE = 40

def check(inst, P, rng):
    """mex property of F at the regular position P.  Returns the list of (option, restoring replies or None)."""
    F = inst.F(P); attained = set(); nxt = []
    stats["regular positions checked"] += 1
    stats["... with g = %d" % inst.g(tuple(stype(s) for s in P))] += 1
    stats["... with %d damaged entrance-only sites" % sum(1 for s in P if stype(s) == "A" and dict(s.copies) != expected(core, s))] += 1
    stats["... with %d entrance-only sites" % sum(1 for s in P if stype(s) == "A")] += 1
    nB0 = sum(1 for s in P if stype(s) == "B")
    for touched, P1, r1 in inst.moves(P, rng, SAMPLE):
        stats["options examined"] += 1
        nB1 = nB0 + sum((stype(P1[i]) == "B") - (stype(P[i]) == "B") for i in touched)
        if nB1 <= 1 and all(local_regular(core, P1[i]) for i in touched):
            stats["options that are regular"] += 1
            v = inst.F(P1) ^ r1
            if v == F: fails.append((inst.name, "regular option with the old value", touched))
            attained.add(v); nxt.append((P1, None, touched))
            continue
        good = []
        for i in touched:
            good += inst.replies_at(P1, i, F ^ r1, rng, 3)
        if good:
            stats["options answered by a reply at a touched site"] += 1
        else:
            good = [P2 for t2, P2, r2 in inst.moves(P1) if inst.regular(P2) and (inst.F(P2) ^ r1 ^ r2) == F]
            if good: stats["options answered only by a reply elsewhere"] += 1
            else:
                fails.append((inst.name, "no reply restores the value", touched)); continue
        nxt.append((P1, good, touched))
    missing = [t for t in range(F) if t not in attained]
    stats["smaller targets checked"] += F
    if missing: fails.append((inst.name, "values below F=%d not reached: %s" % (F, missing)))
    return nxt

def walk(inst, rng, maxpos=14):
    P = inst.initial(); assert inst.regular(P)
    assert inst.F(P) == inst.g(tuple(stype(s) for s in P))          # initially F = g, the Geography value
    for _ in range(rng.randint(0, 3)):                              # the token advances by restricted moves
        b = [i for i, s in enumerate(P) if stype(s) == "B"]
        arcs = [(u, v) for (u, v) in inst.arcs if len(b) == 1 and u == b[0] and stype(P[v]) == "AB"]
        if not arcs: break
        u, v = rng.choice(arcs)
        su, ru = kill_posts(core, P[u], killB=True); sv, rv = kill_posts(core, P[v], killA=True)
        Q = list(P); Q[u] = su; Q[v] = sv; P = tuple(Q)
        assert (ru ^ rv) == 0 and inst.regular(P)
        stats["restricted moves played before the random part"] += 1
    for _ in range(maxpos):
        nxt = check(inst, P, rng)
        if not nxt: break
        r = rng.random(); pool = nxt
        if r < 0.15: pool = [x for x in nxt if len(x[2]) == 2] or nxt                 # an external edge
        elif r < 0.45: pool = [x for x in nxt if any((a.A, a.B) != (b.A, b.B) for a, b in zip(x[0], P))] or nxt   # a post goes
        P1, good, touched = rng.choice(pool)
        P = P1 if good is None else rng.choice(good)
    stats["walks"] += 1

SOURCES = [
    ("one arc", 2, [(0, 1)], 0),
    ("path of 3", 3, [(0, 1), (1, 2)], 0),
    ("reachable 2-cycle (Astra's sample)", 3, [(0, 1), (1, 2), (2, 1)], 0),
    ("fork", 3, [(0, 1), (0, 2)], 0),
    ("token vertex with value 2", 5, [(0, 1), (1, 2), (1, 3), (3, 4)], 0),
    ("diamond", 5, [(0, 1), (1, 2), (1, 3), (2, 4), (3, 4)], 0),
]
if __name__ == "__main__":
    nwalks = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    labels = (int(sys.argv[2]),) if len(sys.argv) > 2 else (4, 8)
    if len(sys.argv) > 3 and sys.argv[3] == "all": SAMPLE = None
    print("options examined:", "every edge of the core" if SAMPLE is None else "all external edges, spokes and edges of damaged copies, and %d random edges of intact copies per site" % SAMPLE)
    for name, n, arcs, s in SOURCES:
        for hstart in labels:
            inst = Instance(name, n, arcs, s, hstart)
            rng = random.Random("%s|%d" % (name, hstart))           # one random stream per instance
            before = stats["regular positions checked"]
            for _ in range(nwalks): walk(inst, rng)
            print("%-36s start label %d  Geography value %d  walks %d  regular positions checked %4d  failures so far %d  [%5.0f s]" % (
                  name, hstart, inst.g(tuple(stype(x) for x in inst.initial())), nwalks, stats["regular positions checked"] - before, len(fails), time.time() - T0), flush=True)
    for k, v in sorted(stats.items()): print("    %-50s %d" % (k, v))
    print("failures:", len(fails))
    for f in fails[:20]: print("   ", f)
