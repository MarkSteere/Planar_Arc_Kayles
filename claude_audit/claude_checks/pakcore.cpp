// pakcore.cpp  -  Claude's own core for the audit of "Planar Arc Kayles" (Dec 19 2026).
// Written from the definitions on pages 2-3 of the draft, not from Astra's programs.
// Arc Kayles Grundy values of sub-forests of one tree, and the four-value label k_h / K_h.
// Build:  g++ -O2 -std=c++17 -shared -fPIC pakcore.cpp -o libpakcore.so
#include <cstdint>
#include <cstring>
#include <unordered_map>
#include <vector>

typedef uint64_t U;
static const int FULL = -1;      // label "full"
static const int ERR  = -2;

struct Rec { U mask; int S; int k; int Sx; int maxEdgeOff; };

struct Tree {
    int n = 0, h = 0, x = 0;
    U adj[64];
    std::vector<std::pair<int,int> > edges;
    std::unordered_map<U,int> sgmemo;          // connected masks only
    std::unordered_map<U,int> kmemo;           // connected masks containing x; FULL allowed
    std::vector<Rec> visited;                  // every connected D whose label was computed
    int maxS = 0, maxOff = 0, maxRootOff = 0;  // over the visited D (item 4 of the tree lemma)
    long long sgCalls = 0;

    U comp(U mask, int v) const {              // component of v inside mask
        U c = U(1) << v, front = c;
        while (front) {
            int w = __builtin_ctzll(front);
            front &= front - 1;
            U nw = adj[w] & mask & ~c;
            c |= nw; front |= nw;
        }
        return c;
    }
    int sgConnected(U c) {
        if ((c & (c - 1)) == 0) return 0;      // single vertex
        std::unordered_map<U,int>::iterator it = sgmemo.find(c);
        if (it != sgmemo.end()) return it->second;
        ++sgCalls;
        std::vector<char> seen(64, 0);
        std::vector<int> big;
        for (size_t i = 0; i < edges.size(); ++i) {
            int a = edges[i].first, b = edges[i].second;
            if (((c >> a) & 1) && ((c >> b) & 1)) {
                int v = sg(c & ~(U(1) << a) & ~(U(1) << b));
                if (v < 64) seen[v] = 1; else big.push_back(v);
            }
        }
        int g = 0;
        while (g < 64 && seen[g]) ++g;
        if (g == 64) g = ERR;                  // never happens for these trees; reported upward
        sgmemo[c] = g;
        return g;
    }
    int sg(U mask) {                           // any sub-forest
        int r = 0;
        while (mask) {
            int v = __builtin_ctzll(mask);
            U c = comp(mask, v);
            mask &= ~c;
            r ^= sgConnected(c);
        }
        return r;
    }
    // k_h(D) for a connected D that contains x  (page 3 of the draft)
    int kConnected(U D) {
        std::unordered_map<U,int>::iterator it = kmemo.find(D);
        if (it != kmemo.end()) return it->second;
        int SD = sg(D);
        int base = (SD ^ h) & ~3;
        int inBlock = 0;                       // bit i set  <=>  base+i belongs to M(D)
        int Sx = sg(D & ~(U(1) << x));
        if ((Sx & ~3) == base) inBlock |= 1 << (Sx & 3);
        int mOff = 0;
        for (size_t i = 0; i < edges.size(); ++i) {
            int a = edges[i].first, b = edges[i].second;
            if (((D >> a) & 1) && ((D >> b) & 1)) {
                U R = D & ~(U(1) << a) & ~(U(1) << b);
                int off = SD ^ sg(R);
                if (off > mOff) mOff = off;
                if (off < 4) {
                    int KR = K(R);
                    if (KR != FULL && (KR & ~3) == base) inBlock |= 1 << (KR & 3);
                }
            }
        }
        int k = FULL;
        for (int i = 0; i < 4; ++i) if (!((inBlock >> i) & 1)) { k = base + i; break; }
        kmemo[D] = k;
        Rec r; r.mask = D; r.S = SD; r.k = k; r.Sx = Sx; r.maxEdgeOff = mOff;
        visited.push_back(r);
        if (SD > maxS) maxS = SD;
        if (mOff > maxOff) maxOff = mOff;
        if ((SD ^ Sx) > maxRootOff) maxRootOff = SD ^ Sx;
        return k;
    }
    // K_h(F) for any sub-forest F
    int K(U F) {
        if (!((F >> x) & 1)) return h ^ sg(F);
        U D = comp(F, x);
        int kd = kConnected(D);
        if (kd == FULL) return FULL;
        return kd ^ sg(F & ~D);
    }
};

static Tree* T[64];

extern "C" {
int pak_load(int id, int n, int h, int x, const int* parents) {
    if (id < 0 || id >= 64 || n < 1 || n > 63) return ERR;
    Tree* t = new Tree();
    t->n = n; t->h = h; t->x = x;
    std::memset(t->adj, 0, sizeof(t->adj));
    for (int i = 1; i < n; ++i) {
        int p = parents[i - 1];
        if (p < 0 || p >= i) return ERR;
        t->adj[i] |= U(1) << p; t->adj[p] |= U(1) << i;
        t->edges.push_back(std::make_pair(p, i));
    }
    T[id] = t;
    return 0;
}
int  pak_sg(int id, U mask)            { return T[id]->sg(mask); }
int  pak_K(int id, U mask)             { return T[id]->K(mask); }
int  pak_k(int id, U mask)             { return T[id]->kConnected(mask); }   // mask connected, contains x
U    pak_comp(int id, U mask, int v)   { return T[id]->comp(mask, v); }
long long pak_nvisited(int id)         { return (long long)T[id]->visited.size(); }
void pak_visited(int id, long long i, U* mask, int* S, int* k, int* Sx, int* off) {
    const Rec& r = T[id]->visited[i];
    *mask = r.mask; *S = r.S; *k = r.k; *Sx = r.Sx; *off = r.maxEdgeOff;
}
int  pak_maxS(int id)                  { return T[id]->maxS; }
int  pak_maxOff(int id)                { return T[id]->maxOff; }
int  pak_maxRootOff(int id)            { return T[id]->maxRootOff; }
long long pak_sgstates(int id)         { return (long long)T[id]->sgmemo.size(); }
long long pak_kstates(int id)          { return (long long)T[id]->kmemo.size(); }

// Exhaustive test of every move inside an attached remnant D with a finite label (page 7,
// "An edge of the remnant itself", and the spoke to x on page 6).  Site total is counted
// without the common term P.  counts: 0 finite D, 1 edges, 2 edges with offset >= 4,
// 3 offset < 4 with finite child, 4 offset < 4 with full child, 5 spokes to x,
// 6 smaller block members required, 7 failures, 8 first failing mask (low 32 bits), 9 code.
long long pak_remnant_check(int id, long long* counts) {
    Tree* t = T[id];
    for (int i = 0; i < 10; ++i) counts[i] = 0;
    std::vector<Rec> list = t->visited;            // copy: the loop below must not grow it
    size_t before = t->visited.size();
    int h = t->h, x = t->x;
    for (size_t idx = 0; idx < list.size(); ++idx) {
        U D = list[idx].mask; int k = list[idx].k; int SD = list[idx].S;
        if (k == FULL) continue;
        ++counts[0];
        int fail = 0;
        if (((k ^ SD ^ h) & ~3) != 0) fail = 1;              // k must lie in the block of S(D) xor h
        if (k >= 16 || SD >= 16) fail = 2;
        int base = k & ~3, reached = 0;                      // block members reached by regular options
        // spoke A-x : the site empties, total S(D-x)
        int Sx = t->sg(D & ~(U(1) << x));
        ++counts[5];
        if (Sx == k) fail = 3;
        if ((Sx & ~3) == base) reached |= 1 << (Sx & 3);
        for (size_t i = 0; i < t->edges.size() && !fail; ++i) {
            int a = t->edges[i].first, b = t->edges[i].second;
            if (!(((D >> a) & 1) && ((D >> b) & 1))) continue;
            ++counts[1];
            U R = D & ~(U(1) << a) & ~(U(1) << b);
            int SR = t->sg(R), d = SD ^ SR;
            if (d >= 16) { fail = 4; break; }
            if (d >= 4) {
                ++counts[2];
                int q = k ^ SR;                               // offset of the replying entrance spoke
                if (q >= 16 || (q & ~3) == h) { fail = 5; break; }
            } else {
                int KR = t->K(R);
                if (KR != FULL) {
                    ++counts[3];
                    if (KR == k) { fail = 6; break; }         // a regular option with the old value
                    if ((KR & ~3) == base) reached |= 1 << (KR & 3);
                } else {
                    ++counts[4];
                    U Dp = t->comp(R, x);                     // x is in R here, else the label is finite
                    int SW = t->sg(R & ~Dp);
                    int target = k ^ SW, SDp = t->sg(Dp);
                    bool found = (t->sg(Dp & ~(U(1) << x)) == target);
                    for (size_t j = 0; j < t->edges.size() && !found; ++j) {
                        int c = t->edges[j].first, e = t->edges[j].second;
                        if (!(((Dp >> c) & 1) && ((Dp >> e) & 1))) continue;
                        U R2 = Dp & ~(U(1) << c) & ~(U(1) << e);
                        if ((SDp ^ t->sg(R2)) >= 4) continue;
                        int K2 = t->K(R2);
                        if (K2 != FULL && K2 == target) found = true;
                    }
                    if (!found) { fail = 7; break; }
                }
            }
        }
        if (!fail) {                                           // every smaller block member is reachable
            for (int v = base; v < k; ++v) { ++counts[6]; if (!((reached >> (v & 3)) & 1)) fail = 8; }
        }
        if (fail) { if (!counts[7]) { counts[8] = (long long)(D & 0xffffffffULL); counts[9] = fail; } ++counts[7]; }
    }
    if (t->visited.size() != before) counts[7] += 1000000;     // the closure grew: report as failure
    return counts[7];
}
}
