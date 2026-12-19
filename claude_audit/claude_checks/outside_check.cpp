// outside_check.cpp  -  Claude, 20 December 2026.
// Exhaustive test of every move OUTSIDE the damaged copy at an entrance-only site, for EVERY remnant D
// with a finite label, not only for class representatives.  Written from the graph of page 4 of the
// draft, independently of sim.py and universal.py.  It uses pakcore.cpp unchanged, for the Grundy values
// of sub-forests and for the list of remnants.
// Build:  g++ -O2 -std=c++17 -shared -fPIC outside_check.cpp -o liboutside.so
#include "pakcore.cpp"

extern "C" {
// A site of label h whose exit post is gone.  It has ntypes tree types.  ids[i] is the tree, qs[i] its
// index, cnt[i] the number of copies prescribed at an entrance-only site (4 for a private entrance-only
// tree, 2 for a shared tree).  Every copy hangs on the post A by the spoke A-x.  One copy of type dmg is
// damaged.  mode 1:  its attached part D runs over all remnants of that tree with a finite label.
// mode 0:  its x is gone (missing copy), D is empty, k = h, S(D) = 0.
//
// For each such state, with P = XOR of the values of the intact copies and c = P xor k:
//   spoke A-x of an intact copy:  the site empties.  The total must differ from c.
//   edge of an intact copy:  two copies are damaged, the position is not regular.  A reply that does not
//       touch D must empty the site with total exactly c.  Replies tried:  the spoke of any other intact
//       copy, and the spoke of the copy just hit.
//   every value below c outside the block of c must be the total of one of the spokes of intact copies.
//   external edge into the site (A consumed):  the change k xor S(D) must lie in the block of h.
//
// counts: 0 states, 1 spokes of intact copies, 2 edges of intact copies, 3 edges answered by the reply the
// draft states (an intact private entrance-only copy), 4 edges answered only by another reply, 5 smaller
// targets outside the block, 6 failures, 7 code of the first failure, 8 low 32 bits of its remnant mask
long long pak_outside_check(int ntypes, const int* ids, const int* qs, const int* cnt, int dmg, int mode, long long* counts) {
    for (int i = 0; i < 9; ++i) counts[i] = 0;
    struct EdgeInfo { int sgR, relE, sgDpx; bool hasx; };
    std::vector<int> sgFull(ntypes), sgTx(ntypes);
    std::vector<std::vector<EdgeInfo> > E(ntypes);
    int h = T[ids[dmg]]->h;
    for (int i = 0; i < ntypes; ++i) {
        Tree* t = T[ids[i]];
        if (t->h != h) { counts[6] = 1; counts[7] = 90; return 1; }
        U full = (t->n == 64) ? ~U(0) : ((U(1) << t->n) - 1), xb = U(1) << t->x;
        sgFull[i] = t->sg(full); sgTx[i] = t->sg(full & ~xb);
        for (size_t j = 0; j < t->edges.size(); ++j) {
            U R = full & ~(U(1) << t->edges[j].first) & ~(U(1) << t->edges[j].second);
            EdgeInfo e; e.sgR = t->sg(R); e.hasx = (R & xb) != 0;
            if (e.hasx) { U Dp = t->comp(R, t->x); e.relE = t->sg(R & ~Dp); e.sgDpx = t->sg(Dp & ~xb); }
            else { e.relE = e.sgR; e.sgDpx = 0; }
            E[i].push_back(e);
        }
    }
    std::vector<int> c2(cnt, cnt + ntypes);
    c2[dmg] -= 1;                                        // intact copies
    int P = 0;
    for (int i = 0; i < ntypes; ++i) if (c2[i] & 1) P ^= sgFull[i];
    std::vector<Rec> list;
    if (mode == 1) list = T[ids[dmg]]->visited;
    else { Rec r; r.mask = 0; r.S = 0; r.k = h; r.Sx = 0; r.maxEdgeOff = 0; list.push_back(r); }
    for (size_t idx = 0; idx < list.size(); ++idx) {
        int k = list[idx].k, sD = list[idx].S;
        if (k == FULL) continue;
        ++counts[0];
        int c = P ^ k, fail = 0;
        if (((k ^ sD) & ~3) != h) fail = 1;              // external edge into the site
        unsigned long long attained = 0;
        for (int i = 0; i < ntypes && !fail; ++i) {      // spokes of intact copies
            if (c2[i] < 1) continue;
            ++counts[1];
            int total = sgTx[i] ^ P ^ sgFull[i] ^ sD;
            if (total == c) fail = 2;
            if (total >= 0 && total < 64) attained |= 1ULL << total;
        }
        for (int i = 0; i < ntypes && !fail; ++i) {      // edges of intact copies
            if (c2[i] < 1) continue;
            int Pi = P ^ sgFull[i];
            for (size_t j = 0; j < E[i].size(); ++j) {
                ++counts[2];
                const EdgeInfo& e = E[i][j];
                bool stated = false, other = false;
                for (int i2 = 0; i2 < ntypes; ++i2) {
                    if (c2[i2] - (i2 == i ? 1 : 0) < 1) continue;
                    if ((e.sgR ^ sgTx[i2] ^ Pi ^ sgFull[i2] ^ sD) == c) { if (qs[i2] >= 4) stated = true; else other = true; }
                }
                if (e.hasx && (e.relE ^ e.sgDpx ^ Pi ^ sD) == c) other = true;
                if (stated) ++counts[3]; else if (other) ++counts[4]; else { fail = 3; break; }
            }
        }
        if (!fail) {
            for (int v = 0; v < c; ++v) {
                if ((v & ~3) == (c & ~3)) continue;
                ++counts[5];
                if (!((attained >> v) & 1)) fail = 4;
            }
        }
        if (fail) { if (!counts[6]) { counts[7] = fail; counts[8] = (long long)(list[idx].mask & 0xffffffffULL); } ++counts[6]; }
    }
    return counts[6];
}
}
