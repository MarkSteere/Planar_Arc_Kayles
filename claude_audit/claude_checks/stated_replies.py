#!/usr/bin/env python3
"""stated_replies.py - the replies exactly as the draft states them (Claude, 20 December 2026).

Run after run_all.py (needs libpakcore.so and trees_from_page9.txt in this folder).

universal.py accepts ANY reply that works.  This script plays the reply that the draft names
on pages 6 and 7, with the offset given by the draft's formula, for every value of ell where
the formula depends on ell, and checks three things:
    the stated reply is a legal move on a copy that is still untouched,
    the position after it is regular, with the post pattern the draft says,
    N has changed by exactly ell (by 0 at an entrance-only site).
N is the XOR of the entrance-only contributions and of all released pieces, as in universal.py.

Cases
  P1  early move B_u A_v from a full site into a full site:  exit-only copy at v, offset h(u) xor ell
  P2  entrance spoke at a full site:  private copy of offset q -> exit-only copy of offset q xor ell;
      shared copy -> the spoke B y_ell of that same copy
  P3  edge of an intact tree at a site with an exit:  untouched exit-only copy,
      offset d xor ell (exit-only site, start site) or d xor h xor eps xor ell (full site)
  P4  edge of an intact tree at an entrance-only site:  another intact entrance-only copy,
      offset d xor k xor S(D)
  P5  edge of the remnant with offset >= 4:  another intact entrance spoke, offset k xor S(R)
The remaining cases of the draft are regular options or replies inside a full child; they are
covered by universal.py and by pak_remnant_check.
"""
import os, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sim import *
from universal import a_site, nB

core = Core(os.path.join(HERE, "libpakcore.so"), os.path.join(HERE, "trees_from_page9.txt"))
stats = collections.Counter(); fails = []

def full(h, q):
    return core.trees[(h, q)]["full"]

def find(moves, want):
    for desc, s2, rel2 in moves:
        if desc == want:
            return s2, rel2
    return None

def check_reply(tag, c0, otherB, s1, rel1, h, kind, q, name, mask, expect_change, expect_type, others=()):
    """others: local states of other sites touched by the first move (they must be regular too)"""
    stats[tag] += 1
    if (kind == "S") != (q in L) or (kind != "S" and q not in Uh(h)):
        fails.append((tag, (kind, q, name), "no tree with this offset at this label")); return
    want = ("spoke", kind, q, full(h, q) if mask is None else mask, name)
    r = find(site_moves(core, s1), want)
    if r is None:
        fails.append((tag, want, "the stated reply is not available")); return
    s2, rel2 = r; t2 = stype(s2)
    if not (local_regular(core, s2) and all(local_regular(core, o) for o in others)
            and otherB + nB(t2, *[stype(o) for o in others]) <= 1):
        fails.append((tag, want, "the position after the stated reply is not regular")); return
    if t2 != expect_type:
        fails.append((tag, want, "post pattern %s, the draft says %s" % (t2, expect_type))); return
    ch = rel1 ^ rel2 ^ contrib(core, s2) ^ c0
    for o in others: ch ^= contrib(core, o)
    if ch != expect_change:
        fails.append((tag, want, "N changes by %d, required %d" % (ch, expect_change)))

def exit_site_cases(s0, otherB, name):
    h = s0.h; z = 12 ^ h; t0 = stype(s0); c0 = contrib(core, s0)
    for desc, s1, rel1 in site_moves(core, s0):
        kind, q, mask = desc[1:4]
        if desc[0] == "edge":                                              # P3
            R = mask & ~(1 << desc[4]) & ~(1 << desc[5])
            SR = core.sg((h, q), R); d = z ^ SR
            if t0 == "AB":
                eps = (core.K((h, q), R) ^ SR ^ h) if kind in ("E", "S") else 0
                assert 0 <= eps < 4
                base = d ^ h ^ eps; final = "A"
            else:
                base = d; final = "0"
            for ell in L:
                check_reply("P3 %s: edge of an intact tree" % name, c0, otherB, s1, rel1, h, "X", base ^ ell, "Bx", None, ell, final)
        elif desc[4] == "Ax" and t0 == "AB":                                # P2
            if kind == "E":
                for ell in L:
                    check_reply("P2 %s: entrance spoke of a private copy" % name, c0, otherB, s1, rel1, h, "X", q ^ ell, "Bx", None, ell, "0")
            else:
                x = core.trees[(h, q)]["x"]
                keep, _ = core.norm(h, s0.start, "S", q, mask & ~(1 << x), False, True)   # what B still holds of that copy
                for ell in L:
                    check_reply("P2 %s: entrance spoke of a shared copy" % name, c0, otherB, s1, rel1, h, "S", q, "By%d" % ell, keep, ell, "0")

def early_move(hu, otherB):                                                 # P1
    hv = 12 ^ hu
    su1, ru = kill_posts(core, init_site(core, hu, False), killB=True)
    sv1, rv = kill_posts(core, init_site(core, hv, False), killA=True)
    assert stype(su1) == "A" and stype(sv1) == "B"
    for ell in L:
        check_reply("P1 early move from a full site into a full site", 0, otherB, sv1, ru ^ rv, hv, "X", hu ^ ell, "Bx", None, ell, "0", others=(su1,))

def entrance_site_cases(s0, exc, name):
    h = s0.h; z = 12 ^ h; c0 = contrib(core, s0)
    if exc is not None and exc[2]:
        SD = core.sg((h, exc[1]), exc[2]); k = core.visited[(h, exc[1])][exc[2]][1]
    else:
        SD = 0; k = h
    for desc, s1, rel1 in site_moves(core, s0):
        if desc[0] != "edge": continue
        kind, q, mask = desc[1:4]
        SR = core.sg((h, q), mask & ~(1 << desc[4]) & ~(1 << desc[5]))
        if mask == full(h, q):                                              # P4
            qq = (z ^ SR) ^ k ^ SD
            check_reply("P4 %s: edge of an intact tree" % name, c0, 0, s1, rel1, h, "E", qq, "Ax", None, 0, "0")
        elif (SD ^ SR) >= 4:                                                # P5
            qq = k ^ SR
            check_reply("P5 %s: edge of the remnant, offset >= 4" % name, c0, 0, s1, rel1, h, "S" if qq in L else "E", qq, "Ax", None, 0, "0")

nstates = 0
for h in (4, 8):
    full_site = init_site(core, h, False)
    for otherB in (0, 1):
        exit_site_cases(full_site, otherB, "full site" + (", another exit-only site present" if otherB else ""))
        early_move(h, otherB)
    exit_site_cases(kill_posts(core, full_site, killA=True)[0], 0, "exit-only site")
    exit_site_cases(init_site(core, h, True), 0, "start site")
    entrance_site_cases(a_site(core, h), None, "clean entrance-only site")
    for q in list(Uh(h)) + list(L):
        kind = "E" if q >= 4 else "S"
        entrance_site_cases(a_site(core, h, (kind, q, 0)), (kind, q, 0), "entrance-only site with a missing copy")
        cls = {}
        for mask, (S, k, Sx) in core.visited[(h, q)].items():
            if k != FULLLAB: cls.setdefault((S, k), []).append(mask)
        for masks in cls.values():                                          # two representatives per class
            masks.sort()
            for m in ([masks[0], masks[-1]] if len(masks) > 1 else [masks[0]]):
                e = (kind, q, m); s = a_site(core, h, e); assert local_regular(core, s)
                entrance_site_cases(s, e, "entrance-only site with a remnant"); nstates += 1

print("stated replies played:")
for k, v in sorted(stats.items()): print("    %-82s %7d" % (k, v))
print("entrance-only sites with a remnant used:", nstates)
print("failures:", len(fails))
for f in fails[:20]: print("   ", f)
