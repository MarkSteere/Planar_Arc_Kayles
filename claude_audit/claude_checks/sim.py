"""sim.py - Claude's site simulator for the audit of "Planar Arc Kayles" (Dec 19 2026).

It plays Arc Kayles on the real graph of one site (two posts A and B and all tree copies)
or of two sites joined by one external edge, using only the construction of page 4.
Tree values and labels come from pakcore (my own C++ core).  Nothing here follows the
case analysis of pages 5-7: moves are generated from the graph, and regularity and the
value formula are implemented from their definitions on page 4 and in the Proposition.
"""
import ctypes, collections

L = (0, 1, 2, 3)
FULLLAB = -1

def Uh(h):
    return tuple(d for d in range(4, 16) if (d & ~3) != h)

class Core:
    def __init__(self, libpath, treefile):
        lib = ctypes.CDLL(libpath)
        U64 = ctypes.c_uint64
        lib.pak_load.argtypes = [ctypes.c_int] * 4 + [ctypes.POINTER(ctypes.c_int)]
        lib.pak_sg.argtypes = [ctypes.c_int, U64]; lib.pak_sg.restype = ctypes.c_int
        lib.pak_K.argtypes = [ctypes.c_int, U64]; lib.pak_K.restype = ctypes.c_int
        lib.pak_comp.argtypes = [ctypes.c_int, U64, ctypes.c_int]; lib.pak_comp.restype = U64
        lib.pak_nvisited.argtypes = [ctypes.c_int]; lib.pak_nvisited.restype = ctypes.c_longlong
        lib.pak_visited.argtypes = [ctypes.c_int, ctypes.c_longlong, ctypes.POINTER(U64)] + [ctypes.POINTER(ctypes.c_int)] * 4
        lib.pak_remnant_check.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_longlong)]
        lib.pak_remnant_check.restype = ctypes.c_longlong
        self.lib = lib
        self.trees = {}
        for i, line in enumerate(open(treefile)):
            a = list(map(int, line.split()))
            h, q, n, x, ny = a[:5]
            ys = a[5:5 + ny]; par = a[5 + ny:]
            arr = (ctypes.c_int * len(par))(*par)
            assert lib.pak_load(i, n, h, x, arr) == 0
            self.trees[(h, q)] = dict(id=i, h=h, q=q, n=n, x=x, ys=ys,
                                      edges=[(p, c) for c, p in enumerate(par, 1)], full=(1 << n) - 1)
        self._sg = {}; self._K = {}; self._norm = {}
        self.visited = {}      # (h,q) -> {mask: (S, k)}   every connected D whose label was computed
        # entry points of the label recursion: T-e for every edge, T-y for every exit mark
        for key, t in self.trees.items():
            for (a, b) in t["edges"]:
                self.K(key, t["full"] & ~(1 << a) & ~(1 << b))
            for y in t["ys"]:
                self.K(key, t["full"] & ~(1 << y))
        self.refresh_visited()

    def refresh_visited(self):
        m = ctypes.c_uint64(); S = ctypes.c_int(); k = ctypes.c_int(); Sx = ctypes.c_int(); off = ctypes.c_int()
        for key, t in self.trees.items():
            d = {}
            for i in range(self.lib.pak_nvisited(t["id"])):
                self.lib.pak_visited(t["id"], i, ctypes.byref(m), ctypes.byref(S), ctypes.byref(k), ctypes.byref(Sx), ctypes.byref(off))
                d[m.value] = (S.value, k.value, Sx.value)
            self.visited[key] = d

    def sg(self, key, mask):
        r = self._sg.get((key, mask))
        if r is None:
            r = self.lib.pak_sg(self.trees[key]["id"], mask); self._sg[(key, mask)] = r
        return r

    def K(self, key, mask):
        r = self._K.get((key, mask))
        if r is None:
            r = self.lib.pak_K(self.trees[key]["id"], mask); self._K[(key, mask)] = r
        return r

    def comps(self, key, mask):
        out = []; tid = self.trees[key]["id"]
        while mask:
            v = (mask & -mask).bit_length() - 1
            c = self.lib.pak_comp(tid, mask, v)
            out.append(c); mask &= ~c
        return out

    # which part of one copy stays attached, and the value of what is released
    def norm(self, h, start, kind, q, mask, A, B):
        keyc = (h, start, kind, q, mask, A, B)
        r = self._norm.get(keyc)
        if r is not None:
            return r
        t = self.trees[(h, q)]; x = t["x"]
        keep = 0; rel = 0
        for c in self.comps((h, q), mask):
            if kind == 'E':
                att = A and (c >> x) & 1
            elif kind == 'X':
                att = B and (c >> x) & 1
            else:
                att = (A and (not start) and (c >> x) & 1) or (B and any((c >> y) & 1 for y in t["ys"]))
            if att:
                keep |= c
            else:
                rel ^= self.sg((h, q), c)
        r = (keep, rel); self._norm[keyc] = r
        return r

Site = collections.namedtuple("Site", "h start A B copies")     # copies: frozenset of ((kind,q,mask),count)

def init_site(core, h, start):
    cp = {}
    for q in Uh(h):
        cp[('X', q, core.trees[(h, q)]["full"])] = 2
        if not start:
            cp[('E', q, core.trees[(h, q)]["full"])] = 4
    for q in L:
        cp[('S', q, core.trees[(h, q)]["full"])] = 2
    return Site(h, start, not start, True, frozenset(cp.items()))

def stype(s):
    return ("AB" if s.B else "A") if s.A else ("B" if s.B else "0")

def _renorm(core, h, start, A, B, cp):
    new = {}; rel = 0
    for (kind, q, mask), cnt in cp.items():
        if cnt == 0:
            continue
        nm, r = core.norm(h, start, kind, q, mask, A, B)
        if cnt & 1:
            rel ^= r
        if nm:
            new[(kind, q, nm)] = new.get((kind, q, nm), 0) + cnt
    return new, rel

def kill_posts(core, s, killA=False, killB=False):
    """posts removed by an external edge; returns (new site, released value)"""
    A = s.A and not killA; B = s.B and not killB
    new, rel = _renorm(core, s.h, s.start, A, B, dict(s.copies))
    return Site(s.h, s.start, A, B, frozenset(new.items())), rel

def site_moves(core, s):
    """every edge of the site that lies inside a tree copy or joins a post to a tree copy"""
    h, start, A, B = s.h, s.start, s.A, s.B
    cp = dict(s.copies)
    out = []
    for (kind, q, mask), cnt in sorted(s.copies):         # sorted: the same order in every run
        t = core.trees[(h, q)]; x = t["x"]
        base = dict(cp)
        if cnt == 1: del base[(kind, q, mask)]
        else: base[(kind, q, mask)] = cnt - 1
        for (a, b) in t["edges"]:
            if (mask >> a) & 1 and (mask >> b) & 1:
                nm = mask & ~(1 << a) & ~(1 << b)
                nm2, rel = core.norm(h, start, kind, q, nm, A, B)
                new = dict(base)
                if nm2: new[(kind, q, nm2)] = new.get((kind, q, nm2), 0) + 1
                out.append((("edge", kind, q, mask, a, b), Site(h, start, A, B, frozenset(new.items())), rel))
        spokes = []
        if kind == 'E' and A and (mask >> x) & 1: spokes.append(("A", x, "Ax"))
        if kind == 'X' and B and (mask >> x) & 1: spokes.append(("B", x, "Bx"))
        if kind == 'S':
            if A and not start and (mask >> x) & 1: spokes.append(("A", x, "Ax"))
            if B:
                for j, y in enumerate(t["ys"]):
                    if (mask >> y) & 1: spokes.append(("B", y, "By%d" % j))
        for post, v, name in spokes:
            A2 = A and post != "A"; B2 = B and post != "B"
            tmp = dict(base)
            nm = mask & ~(1 << v)
            if nm: tmp[(kind, q, nm)] = tmp.get((kind, q, nm), 0) + 1
            new, rel = _renorm(core, h, start, A2, B2, tmp)
            out.append((("spoke", kind, q, mask, name), Site(h, start, A2, B2, frozenset(new.items())), rel))
    return out

def expected(core, s):
    h = s.h; exp = {}
    if s.B:
        for q in Uh(h): exp[('X', q, core.trees[(h, q)]["full"])] = 2
    if s.A and not s.start:
        for q in Uh(h): exp[('E', q, core.trees[(h, q)]["full"])] = 4
    if s.A or s.B:
        for q in L: exp[('S', q, core.trees[(h, q)]["full"])] = 2
    return exp

def exception(core, s):
    """for an entrance-only site: None if not regular, else ('clean',) / ('missing',kind,q) / ('remnant',kind,q,mask)"""
    exp = expected(core, s); cp = dict(s.copies)
    if cp == exp:
        return ("clean",)
    short = [(key, exp[key] - cp.get(key, 0)) for key in exp if cp.get(key, 0) != exp[key]]
    extra = [key for key in cp if key not in exp]
    if len(short) != 1 or short[0][1] != 1:
        return None
    kind, q, _ = short[0][0]
    if not extra:
        return ("missing", kind, q)
    if len(extra) != 1 or cp[extra[0]] != 1 or extra[0][:2] != (kind, q):
        return None
    mask = extra[0][2]
    rec = core.visited[(s.h, q)].get(mask)          # must be a remnant examined by the label recursion
    if rec is None or rec[1] == FULLLAB:
        return None
    return ("remnant", kind, q, mask)

def local_regular(core, s):
    if s.B:
        return dict(s.copies) == expected(core, s)
    if s.A:
        return exception(core, s) is not None
    return len(s.copies) == 0

def contrib(core, s):
    """c_v of the Proposition for a regular site (0 unless the site is entrance-only)"""
    if not (s.A and not s.B):
        return 0
    ex = exception(core, s)
    z = 12 ^ s.h
    intact = sum(cnt for (kind, q, mask), cnt in s.copies if mask == core.trees[(s.h, q)]["full"])
    P = z if intact & 1 else 0
    k = s.h if ex[0] != "remnant" else core.visited[(s.h, ex[2])][ex[3]][1]
    return P ^ k
