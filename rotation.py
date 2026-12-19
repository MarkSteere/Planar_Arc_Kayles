"""Check explicit planar embeddings on the eight sample graphs via Euler's formula.

The order of external arcs here is chosen for these examples only. On general
inputs one should respect the cyclic order of an embedding of the source.
"""
from pathlib import Path
from build import read_arms, build, color_source, require


def verify(n, arcs, s, table, start_label):
    graph = build(n, arcs, s, table, start_label)
    labels, _, _ = color_source(n, arcs, s, start_label)
    a = {v: i+n for i, v in enumerate(w for w in range(n) if w != s)}
    rotations = [[] for _ in graph]
    for u, v in arcs:
        rotations[u].append(a[v])
        rotations[a[v]].append(u)
    # Read each actual tree component from the output graph, retaining its
    # neighbors at posts. Draw it in preorder with x first on the boundary.
    first = 2*n-1
    offset = first
    for v, h in enumerate(labels):
        shared_at_b = []
        for q, (size, x, ys, _) in table[h].items():
            shared = q < 4
            count = 2 if shared or v == s else 6
            for _ in range(count):
                root = offset + x
                preorder = []

                def visit(t, p):
                    preorder.append(t)
                    for u in sorted(graph[t]):
                        if u >= first and u != p:
                            visit(u, t)
                visit(root, -1)
                require(sorted(preorder) == list(range(offset, offset+size)),
                        'tree component mismatch')
                rank = {t: i for i, t in enumerate(preorder)}
                for t in preorder:
                    # Chords in circular order, followed by an exterior spoke.
                    inside = [u for u in graph[t] if u >= first]
                    inside.sort(key=lambda u: (rank[u]-rank[t]) % size)
                    outside = [u for u in graph[t] if u < first]
                    require(len(outside) <= 1, 'two spokes at one tree vertex')
                    rotations[t] = inside + outside
                if shared:
                    if v != s:
                        rotations[a[v]].append(root)
                    shared_at_b.append([t for t in reversed(preorder) if v in graph[t]])
                else:
                    post, = [u for u in graph[root] if u < first]
                    rotations[post].append(root)
                offset += size
        # Parallel pieces have opposite orders at their two ends.
        for block in reversed(shared_at_b):
            rotations[v].extend(block)
    require(offset == len(graph), 'missed copy')
    successor = {}
    for u, row in enumerate(rotations):
        require(len(row) == len(graph[u]) and set(row) == graph[u], 'bad rotation')
        for i, v in enumerate(row):
            successor[v, u] = (u, row[(i+1) % len(row)])
    edges = len(successor) // 2
    faces = 0
    while successor:
        first_dart = next(iter(successor))
        dart = first_dart
        while dart in successor:
            dart = successor.pop(dart)
        require(dart == first_dart, 'facial walk did not close')
        faces += 1
    chi = len(graph) - edges + faces
    require(chi == 2, 'rotation system has positive genus')
    return len(graph), edges, faces, chi


if __name__ == '__main__':
    samples = [
        ('singleton', 1, 0, []),
        ('one-arc', 2, 0, [(0, 1)]),
        ('reachable-2-cycle', 3, 0, [(0, 1), (1, 2), (2, 1)]),
        ('split-merge', 7, 3, [(3, 0), (3, 1), (0, 2), (1, 2),
                               (2, 4), (4, 5), (4, 6)]),
    ]
    table = read_arms(Path(__file__).resolve().with_name('arms.txt'))
    print('case h(s) vertices edges faces Euler_characteristic')
    for name, n, s, arcs in samples:
        for h in (4, 8):
            print(name, h, *verify(n, arcs, s, table, h))
    print('All 8 rotation systems give a sphere.')
