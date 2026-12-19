#!/usr/bin/env python3
"""recount_R.py - the set of "remnants examined", built literally from its definition (Claude, 20 December 2026).

    python3 recount_R.py path/to/arms.txt path/to/checked.txt

Needs g++ and pakcore.cpp in this folder (libpakcore.so is compiled here if it is missing).

Version 1.0 of the paper adds a sentence on page 3 that defines, for each marked tree T, the
set R of remnants examined:  the least set that contains the x-component of T - e for every
edge e and of T - y_j for every exit mark, and that contains the x-component of D - e whenever
D is in the set and S(D) xor S(D - e) < 4.  A component is taken only when x survives.

This program builds that set from the sentence alone, with its own closure loop, and compares it
    (a) with the set of remnants that my label recursion (pakcore.cpp) visits, mask by mask,
    (b) with the number k_states that check.cpp prints for the same tree (file checked.txt).
It also reads item 4 of the tree lemma over the literal set:  S(D) < 16 for every D in R and
S(D) xor S(D - e) < 16 for every edge e of every D in R.
"""
import ctypes
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
if len(sys.argv) != 3:
    sys.exit(__doc__)
arms_path, checked_path = sys.argv[1], sys.argv[2]
LIB = os.path.join(HERE, "libpakcore.so")
if not os.path.exists(LIB):
    r = subprocess.run(["g++", "-O2", "-std=c++17", "-shared", "-fPIC", os.path.join(HERE, "pakcore.cpp"), "-o", LIB],
                       capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
lib = ctypes.CDLL(LIB)
U = ctypes.c_uint64
lib.pak_load.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
lib.pak_load.restype = ctypes.c_int
lib.pak_sg.argtypes = [ctypes.c_int, U]
lib.pak_sg.restype = ctypes.c_int
lib.pak_K.argtypes = [ctypes.c_int, U]
lib.pak_K.restype = ctypes.c_int
lib.pak_nvisited.argtypes = [ctypes.c_int]
lib.pak_nvisited.restype = ctypes.c_longlong
lib.pak_visited.argtypes = [ctypes.c_int, ctypes.c_longlong, ctypes.POINTER(U)] + [ctypes.POINTER(ctypes.c_int)] * 4
lib.pak_visited.restype = None

kstates = {}
for line in open(checked_path):
    m = re.match(r"h=(\d+) q=(\d+) .* k_states=(\d+) ", line)
    if m:
        kstates[(int(m.group(1)), int(m.group(2)))] = int(m.group(3))

rows = []
for line in open(arms_path):
    v = [int(t) for t in line.split()]
    if not v:
        continue
    h, q, n, x = v[:4]
    rest = v[4:]
    ys = []
    if q < 4:
        ys, rest = rest[:4], rest[4:]
    assert len(rest) == n - 1, (h, q, n, len(rest))
    rows.append((h, q, n, x, ys, rest))
assert len(rows) == 24


def comp(adj, mask, v):
    """vertex set of the component of v inside mask"""
    c = 1 << v
    front = c
    while front:
        low = front & -front
        w = low.bit_length() - 1
        front ^= low
        nw = adj[w] & mask & ~c
        c |= nw
        front |= nw
    return c


tot_lit = tot_mine = tot_astra = 0
all_ok = True
gmaxS = gmaxOff = 0
print("  h  q   n   literal set R   my recursion   check.cpp k_states   same set   max S(D)   max edge offset   edges with offset < 4 followed")
for idx, (h, q, n, x, ys, parents) in enumerate(rows):
    arr = (ctypes.c_int * (n - 1))(*parents)
    assert lib.pak_load(idx, n, h, x, arr) == 0
    adj = [0] * n
    edges = []
    for i in range(1, n):
        p = parents[i - 1]
        adj[i] |= 1 << p
        adj[p] |= 1 << i
        edges.append((p, i))
    full = (1 << n) - 1
    sg = lib.pak_sg
    # the literal set of the sentence on page 3
    seeds = set()
    for a, b in edges:                      # x-components of T - e for all edges
        F = full & ~(1 << a) & ~(1 << b)
        if (F >> x) & 1:
            seeds.add(comp(adj, F, x))
    for y in ys:                            # and of T - y_j for all exit marks
        F = full & ~(1 << y)
        if (F >> x) & 1:
            seeds.add(comp(adj, F, x))
    R = set(seeds)
    stack = list(seeds)
    maxS = maxOff = 0
    followed = 0
    while stack:
        D = stack.pop()
        SD = sg(idx, D)
        if SD > maxS:
            maxS = SD
        for a, b in edges:
            if (D >> a) & 1 and (D >> b) & 1:
                Rm = D & ~(1 << a) & ~(1 << b)
                off = SD ^ sg(idx, Rm)
                if off > maxOff:
                    maxOff = off
                if off < 4 and (Rm >> x) & 1:     # closed under the x-component of D - e when the offset is below 4
                    followed += 1
                    D2 = comp(adj, Rm, x)
                    if D2 not in R:
                        R.add(D2)
                        stack.append(D2)
    # my label recursion, seeded as in run_all.py: K_h(T - e) for every edge, K_h(T - y_j) for every mark
    for a, b in edges:
        lib.pak_K(idx, full & ~(1 << a) & ~(1 << b))
    for y in ys:
        lib.pak_K(idx, full & ~(1 << y))
    nv = lib.pak_nvisited(idx)
    mine = set()
    m = U(0)
    i1, i2, i3, i4 = ctypes.c_int(0), ctypes.c_int(0), ctypes.c_int(0), ctypes.c_int(0)
    for i in range(nv):
        lib.pak_visited(idx, i, ctypes.byref(m), ctypes.byref(i1), ctypes.byref(i2), ctypes.byref(i3), ctypes.byref(i4))
        mine.add(m.value)
    same = (mine == R)
    ka = kstates.get((h, q), -1)
    ok = same and len(R) == ka and maxS < 16 and maxOff < 16
    all_ok &= ok
    tot_lit += len(R)
    tot_mine += len(mine)
    tot_astra += ka
    gmaxS = max(gmaxS, maxS)
    gmaxOff = max(gmaxOff, maxOff)
    print(f" {h:2d} {q:2d}  {n:2d}   {len(R):13d}   {len(mine):12d}   {ka:18d}   {str(same):8s}   {maxS:8d}   {maxOff:15d}   {followed:30d}   {'ok' if ok else 'MISMATCH'}")
    sys.stdout.flush()
print(f"totals: literal set {tot_lit}, my recursion {tot_mine}, check.cpp k_states {tot_astra}")
print(f"item 4 over the literal sets: largest S(D) = {gmaxS}, largest edge offset = {gmaxOff} (both must be below 16)")
print("ALL 24 TREES AGREE:", all_ok)
