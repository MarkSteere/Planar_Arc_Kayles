"""universal.py - move-by-move test of the induction step (pages 5-7), independent of the
restricted value g.  Written by Claude, Dec 19 2026.

For a regular position write its value as  g xor N, where N = XOR of the entrance-only
contributions c_v and of all released pieces.  ell = g xor g' is treated as unknown:

  option regular, only an entrance-only site changed (g' = g):     need  N1 != N0
  option regular, restricted move (exit-only site -> full site):    need  N1 == N0
  option regular, posts of a full or exit-only site changed:        need  N1 xor N0 not in {0,1,2,3}
  option not regular: need replies with ONE common final post pattern whose values
      N2 xor N0 cover {0,1,2,3}   (only {0} if g cannot have changed)
  entrance-only site with contribution c: every value below c must be reached by a regular
      option at that site (these leave g unchanged).
"""
import collections
from sim import *

LSET = set(L)

def nB(*types):
    return sum(1 for t in types if t == "B")

def replies(core, s1, otherB, spokes_first=True):
    """yield (s2, rel2) for replies at this site, spokes first"""
    mv = site_moves(core, s1)
    first = [m for m in mv if m[0][0] == "spoke"]
    rest = [m for m in mv if m[0][0] != "spoke"]
    for m in first: yield m
    for m in rest: yield m

def test_single(core, s0, otherB, stats, fails, tag, edge_filter=None, remnant=None):
    """remnant: (kind, q, mask) of the damaged copy D of an entrance-only site.  If given, the test is made
    independent of D beyond S(D) and k(D) (the class argument):
      - a first move outside D must be answered WITHOUT touching D;
      - a smaller target outside the block of c must be reached by a move outside D.
    Smaller targets inside the block of c are reached by moves inside D; these are checked for
    every D by the exhaustive pass pak_remnant_check in pakcore.cpp."""
    t0 = stype(s0)
    assert local_regular(core, s0) and otherB + nB(t0) <= 1
    c0 = contrib(core, s0)
    attained = set(); attained_out = set()
    for desc, s1, rel1 in site_moves(core, s0):
        if edge_filter is not None and not edge_filter(desc):
            continue
        outside = remnant is not None and tuple(desc[1:4]) != tuple(remnant)
        t1 = stype(s1)
        reg1 = local_regular(core, s1) and otherB + nB(t1) <= 1
        stats["options"] += 1
        if reg1:
            stats["regular options"] += 1
            d1 = rel1 ^ contrib(core, s1) ^ c0
            if t0 == "A":
                attained.add(rel1 ^ contrib(core, s1))
                if outside: attained_out.add(rel1 ^ contrib(core, s1))
                if d1 == 0: fails.append((tag, desc, "regular option with the old value"))
            elif t1 == t0:
                fails.append((tag, desc, "regular without a post change"))
            elif d1 in LSET:
                fails.append((tag, desc, "regular option, change %d can be cancelled by ell" % d1))
            continue
        stats["options needing a reply"] += 1
        groups = collections.defaultdict(set); found = None
        for desc2, s2, rel2 in replies(core, s1, otherB):
            if outside and tuple(desc2[1:4]) == tuple(remnant):
                continue
            t2 = stype(s2)
            if local_regular(core, s2) and otherB + nB(t2) <= 1:
                groups[t2].add(rel1 ^ rel2 ^ contrib(core, s2) ^ c0)
                need = {0} if (t0 == "A" or t2 == t0) else LSET
                if need <= groups[t2]:
                    found = (t2, desc2[0]); break
        if found is None:
            fails.append((tag, desc, "no reply restores the value", {k: sorted(v) for k, v in groups.items()}))
        else:
            stats["reply ends at " + found[0] + " by " + found[1]] += 1
    if t0 == "A" and edge_filter is None:
        if remnant is None:
            missing = [v for v in range(c0) if v not in attained]
        else:
            missing = [v for v in range(c0) if v not in (attained if (v & ~3) == (c0 & ~3) else attained_out)]
            stats["smaller targets outside the block, reached by moves outside the remnant"] += c0 & ~3
        stats["smaller targets checked"] += c0
        if missing:
            fails.append((tag, "lower targets", "values below c=%d not reached: %s" % (c0, missing)))

def test_external(core, su, sv, otherB, stats, fails, tag):
    tu0, tv0 = stype(su), stype(sv)
    assert su.B and sv.A and su.h != sv.h
    assert local_regular(core, su) and local_regular(core, sv) and otherB + nB(tu0, tv0) <= 1
    c0 = contrib(core, su) ^ contrib(core, sv)
    su1, ru = kill_posts(core, su, killB=True)
    sv1, rv = kill_posts(core, sv, killA=True)
    rel1 = ru ^ rv
    tu1, tv1 = stype(su1), stype(sv1)
    reg1 = local_regular(core, su1) and local_regular(core, sv1) and otherB + nB(tu1, tv1) <= 1
    stats["external options"] += 1
    if reg1:
        d1 = rel1 ^ contrib(core, su1) ^ contrib(core, sv1) ^ c0
        if tu0 == "B" and tv0 == "AB":
            stats["restricted moves"] += 1
            if d1 != 0: fails.append((tag, "restricted move changes N by %d" % d1))
        elif d1 in LSET:
            fails.append((tag, "regular external option, change %d can be cancelled" % d1))
        else:
            stats["external regular, change outside 0-3"] += 1
        return
    groups = collections.defaultdict(set); found = None
    for which, s1 in (("v", sv1), ("u", su1)):
        for desc2, s2, rel2 in replies(core, s1, otherB):
            a, b = (su1, s2) if which == "v" else (s2, sv1)
            ta, tb = stype(a), stype(b)
            if local_regular(core, a) and local_regular(core, b) and otherB + nB(ta, tb) <= 1:
                groups[(ta, tb)].add(rel1 ^ rel2 ^ contrib(core, a) ^ contrib(core, b) ^ c0)
                if LSET <= groups[(ta, tb)]:
                    found = (ta, tb, which, desc2[0]); break
        if found: break
    if found is None:
        fails.append((tag, "external: no reply restores the value", {k: sorted(v) for k, v in groups.items()}))
    else:
        stats["external reply at %s ends (%s,%s)" % (found[2], found[0], found[1])] += 1

def a_site(core, h, exc=None):
    """entrance-only site of label h, clean or with one exceptional copy"""
    cp = {}
    for q in Uh(h): cp[('E', q, core.trees[(h, q)]["full"])] = 4
    for q in L: cp[('S', q, core.trees[(h, q)]["full"])] = 2
    if exc is not None:
        kind, q, mask = exc
        cp[(kind, q, core.trees[(h, q)]["full"])] -= 1
        if mask:
            cp[(kind, q, mask)] = 1
    return Site(h, False, True, False, frozenset(cp.items()))
