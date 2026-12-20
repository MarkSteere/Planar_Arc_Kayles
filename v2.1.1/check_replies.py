#!/usr/bin/env python3
"""Check the exit spokes of every intact AB, B and start site.

Run with Python 3.10+ beside trees.txt. All physical copies are distinguished.
AB is counted once, independent of sites elsewhere. B and the start are
counted separately. The singleton and shared dependence counts are subsets of the internal
move tests. Tree values come from the parent lists. For reply availability
we try all four changes ell in the restricted value, including changes that a
particular post pattern may exclude. Direct moves at B and the start use
g in {0,1,2} and g' = 0. This check concerns local moves at sites retaining B.
It assumes the post rules and leaves the general induction to the paper.
"""
from collections import Counter
from functools import cache
from pathlib import Path
from typing import NamedTuple

PRIVATE = {4: (3, 9, 11, 11, 14, 15), 8: (3, 12, 12, 14, 15, 15)}


class Row(NamedTuple):
    x: int
    y: dict
    entry: int
    exits: dict
    joint: dict
    internal: tuple


def read_row(h, q, n, x, *tail):
    width = 4 if q < 4 else 0
    y = {j: v for j, v in enumerate(tail[:width]) if v != -1}
    assert set(y) == (set(range(4)) - {q ^ 3} if width else set())
    assert len({x, *y.values()}) == len(y) + 1
    assert all(0 <= i < n for i in [x, *y.values()])
    parents = tail[width:]
    assert len(parents) == n - 1
    edges = []
    adj = [0] * n
    for child, parent in enumerate(parents, 1):
        assert 0 <= parent < child
        edges.append((1 << child) | (1 << parent))
        adj[child] |= 1 << parent
        adj[parent] |= 1 << child

    if q == 3:
        # At every site, the y1--y2 path of shared index 3 closes a
        # ten-cycle with the two spokes at B, even at the start.
        frontier = 1 << y[1]
        seen = 0
        distance = 0
        while not (frontier & (1 << y[2])):
            assert frontier
            seen |= frontier
            next_layer = 0
            while frontier:
                b = frontier & -frontier
                frontier ^= b
                next_layer |= adj[b.bit_length() - 1]
            frontier = next_layer & ~seen
            distance += 1
        assert distance == 8

    @cache
    def value(mask):
        if not mask:
            return 0
        # Split off one component before enumerating its options.
        part = 0
        todo = mask & -mask
        while todo:
            b = todo & -todo
            part |= b
            todo = (todo | adj[b.bit_length() - 1]) & mask & ~part
        if part != mask:
            return value(part) ^ value(mask ^ part)
        options = {value(mask ^ e) for e in edges if e & mask == e}
        k = 0
        while k in options:
            k += 1
        return k

    full = (1 << n) - 1
    z = value(full)
    entry = z ^ value(full ^ (1 << x))
    exits = {j: z ^ value(full ^ (1 << v)) for j, v in y.items()}
    joint = {j: z ^ value(full ^ (1 << v) ^ (1 << x)) for j, v in y.items()}
    internal = tuple(z ^ value(full ^ e) for e in edges)
    value.cache_clear()
    assert z == h ^ 12 and entry == q
    assert all(j == d for j, d in joint.items())
    return Row(x, y, entry, exits, joint, internal)


class Copy(NamedTuple):
    role: str
    q: int
    number: int


def check_label(h, rows):
    high = {t for t in range(4, 16) if t // 4 != h // 4}
    assert set(rows) == high | set(range(4))
    entrance = [Copy("A", q, i) for q in sorted(high) for i in range(3)]
    shared = [Copy("S", q, i) for q in range(4) for i in range(2)]
    private = [Copy("B", q, i) for i, q in enumerate(PRIVATE[h])]
    assert len(private) == 6 and PRIVATE[h].count(3) == 1
    assert set(PRIVATE[h]) <= high | {3}
    # A private exit copy has a single Bx spoke, including at index 3.
    spokes = [(c, rows[c.q].x, rows[c.q].entry) for c in private]
    for c in shared:
        row = rows[c.q]
        spokes.extend((c, v, row.exits[j]) for j, v in row.y.items())
    assert len(spokes) == 30 and {d for c, v, d in spokes} == high | {3}

    def replies(t, hit=None):
        # Exclude a whole shared index even when B alone would allow a
        # different copy of that index. A private hit excludes one copy.
        return [(c, v) for c, v, d in spokes if d == t and c != hit
                and not (hit and c.role == hit.role == "S" and c.q == hit.q)]

    counts = Counter()
    for t in sorted(high):
        # Two identical copies of a shared tree have the same forbidden index.
        for hit in private + shared[::2]:
            assert replies(t, hit), (h, t, hit)
            counts["one loss"] += 1

    # An early external edge into this AB site removes A. The origin has
    # label h XOR 12, which now enters H.
    for ell in range(4):
        assert replies((h ^ 12) ^ ell)
        counts["early external"] += 1

    for c in entrance + shared:
        row = rows[c.q]
        for ell in range(4):
            if c.role == "A":
                assert replies(row.entry ^ ell, c)
                counts["private Ax"] += 1
            elif ell in row.y:
                assert row.x != row.y[ell] and row.joint[ell] == ell
                counts["joint"] += 1
            else:
                assert row.entry ^ ell == 3
                assert len(replies(3, c)) == 1
                assert replies(3, c)[0][0].role == "B"
                counts["missing joint"] += 1

    for site in ("AB", "B", "start"):
        label_change = h if site == "AB" else 0
        for c, v, d in spokes:
            for ell in range(4 if site == "AB" else 3):
                assert d ^ label_change ^ ell
                counts["direct"] += 1
        copies = shared + private + (entrance if site == "AB" else [])
        for c in copies:
            for d in rows[c.q].internal:
                assert d in high
                for ell in range(4):
                    t = d ^ label_change ^ ell
                    assert t in high
                    choices = replies(t, c)
                    assert choices, (h, site, c, d, ell)
                    counts["internal " + site] += 1
                    roles = {k.role for k, v in choices}
                    if c.role == "B" and t == c.q and PRIVATE[h].count(t) == 1:
                        assert roles == {"S"}
                        counts["singleton requires shared"] += 1
                    if c.role == "S" and t in rows[c.q].exits.values() and roles == {"B"}:
                        counts["shared index requires private"] += 1
    return counts


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    rows = {4: {}, 8: {}}
    for line in Path(__file__).with_name("trees.txt").read_text().splitlines():
        h, q, *tail = map(int, line.split())
        assert q not in rows[h]
        rows[h][q] = read_row(h, q, *tail)
    counts = sum((check_label(h, rows[h]) for h in rows), Counter())
    for key in sorted(counts):
        print(key, counts[key])
    assert counts["singleton requires shared"] > 0
    assert counts["shared index requires private"] > 0
    # Four-site path. The original value is 1 and g' = 0 after each reply.
    first = rows[4][0]
    assert first.y[1] == 31 and first.exits[1] == 9
    assert rows[4][9].x == 15 and rows[4][9].entry == 9 and 9 in PRIVATE[4]
    assert 0 ^ 8 ^ first.exits[1] == 1
    second, backup = rows[8][2], rows[8][3]
    assert second.x == 0 and 1 not in second.y and backup.x == 1
    assert 0 ^ second.entry ^ backup.entry == 1
    print("All intact-site checks, both ten-cycle witnesses and both four-site examples passed.")


if __name__ == "__main__":
    main()
