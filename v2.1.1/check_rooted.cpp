// Independent planar bipartite degree-34 girth-10 tree certificate check. No third-party dependencies.
// g++ -std=c++17 -O3 check_rooted.cpp -o check_rooted
// ./check_rooted < trees.txt
//
// Adapted from the degree-50 rooted checker. Rooted trees are identified by
// sorted lists of child types. No vertex subsets or auxiliary labels are used.
#include <algorithm>
#include <charconv>
#include <cstddef>
#include <deque>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using Graph = vector<vector<int>>;
using Id = size_t;

void require(bool ok, const string& msg) {
    if (!ok) throw runtime_error(msg);
}

bool inU(int h, int t) {
    return t >= 4 && t < 16 && (t & ~3) != h;
}

struct Row {
    istringstream input;
    explicit Row(const string& line) : input(line) {}

    int number() {
        string tok;
        require(bool(input >> tok), "missing integer");
        int v = 0;
        const char* end = tok.data() + tok.size();
        const auto r = from_chars(tok.data(), end, v);
        require(r.ptr == end && r.ec == errc{}, "invalid integer");
        return v;
    }

    void finish() {
        string extra;
        require(!(input >> extra), "extra field");
    }
};

// Each edge has an option (r,f), the type of the component still containing
// the root and the XOR of the values of all other components. Type 0 means
// the root was removed, leaving only those other components.
struct Type {
    int sg = 0, withoutRoot = 0;
    vector<pair<Id, int>> options;
    bool examined = false;
};

struct Totals {
    size_t initialEdges = 0, exitMarks = 0, remnantTypes = 0;
    size_t low = 0, high = 0, maxDegree = 0;
    map<pair<int, int>, set<int>> coverage;
    map<pair<int,int>, int> sizes;
};

class Checker {
    const int h;
    Totals& sums;
    map<vector<Id>, Id> types;
    deque<Type> data{Type{}};  // References survive push_back.
    size_t remnantTypes = 0;

    Id intern(vector<Id> children) {
        sort(children.begin(), children.end());
        auto known = types.find(children);
        if (known != types.end()) return known->second;

        Type node;
        for (Id c : children) node.withoutRoot ^= data[c].sg;
        for (size_t i = 0; i < children.size(); ++i) {
            const Type& c = data[children[i]];

            // Delete root and child. All sibling subtrees detach intact.
            node.options.emplace_back(0, node.withoutRoot ^ c.sg ^ c.withoutRoot);

            // Play inside the child. The current root survives. Replace
            // this child by the part still linked to it, if there is one.
            for (auto [remaining, detached] : c.options) {
                vector<Id> next = children;
                if (remaining == 0) next.erase(next.begin() + i);
                else next[i] = remaining;
                node.options.emplace_back(intern(move(next)), detached);
            }
        }

        set<int> values;
        for (auto [remaining, detached] : node.options)
            values.insert(data[remaining].sg ^ detached);
        while (values.count(node.sg)) ++node.sg;
        Id id = data.size();
        data.push_back(move(node));
        types.emplace(move(children), id);
        return id;
    }

    // Return the component at v in the original tree with one optional cut.
    Id build(const Graph& graph, int v, int parent = -1, int cut = -1) {
        vector<Id> children;
        for (int u : graph[v])
            if (u != parent && u != cut)
                children.push_back(build(graph, u, v, cut));
        return intern(move(children));
    }

    // The only surviving mark that matters after a cut is x. Therefore
    // every occurrence of a given rooted type has identical tests and
    // identical successor types under low-offset edges.
    void examine(Id id) {
        if (!id || data[id].examined) return;
        Type& d = data[id];
        d.examined = true;
        ++remnantTypes;
        require(d.sg < 16, "remnant value exceeds 15");
        require((d.sg ^ d.withoutRoot) != h, "forbidden remnant root offset");
        for (auto [remaining, detached] : d.options) {
            int delta = d.sg ^ data[remaining].sg ^ detached;
            require(0 < delta && delta < 16, "invalid remnant edge offset");
            if (delta < 4) {
                ++sums.low;
                examine(remaining);
            } else {
                ++sums.high;
            }
        }
    }

public:
    Checker(int label, Totals& totals) : h(label), sums(totals) {}

    void check(Row& row, int q) {
        int n = row.number(), x = row.number();
        require(n > 0 && n <= 43 && x >= 0 && x < n, "invalid size or entry");
        set<int> marked{x};
        vector<int> exits;
        if (q < 4) {
            for (int j = 0; j < 4; ++j) {
                int y = row.number();
                if (j == (q ^ 3)) {
                    require(y == -1, "incorrect missing exit slot");
                    exits.push_back(-1);
                    continue;
                }
                require(y >= 0 && y < n && marked.insert(y).second,
                        "invalid or repeated exit");
                exits.push_back(y);
            }
        }
        sums.sizes[{h,q}] = n;

        Graph graph(n);
        vector<int> parity(n);
        for (int i = 1; i < n; ++i) {
            int p = row.number();
            require(p >= 0 && p < i, "invalid parent");
            parity[i] = 1 ^ parity[p];
            graph[i].push_back(p);
            graph[p].push_back(i);
        }
        row.finish();
        for (int v : marked)
            require(parity[v] == parity[x], "marks in different bipartition classes");
        for (int y : exits) if (y >= 0) {
            vector<int> dist(n, -1);
            deque<int> queue{y};
            dist[y] = 0;
            while (!queue.empty()) {
                int v = queue.front();
                queue.pop_front();
                for (int w : graph[v]) if (dist[w] < 0) {
                    dist[w] = dist[v] + 1;
                    queue.push_back(w);
                }
            }
            require(dist[x] >= 4, "entry and exit too close");
            for (int w : exits) if (w > y)
                require(dist[w] >= 8, "two exits too close");
        }
        for (int i = 0; i < n; ++i) {
            size_t deg = graph[i].size() + marked.count(i);
            require(deg <= 34, "tree vertex degree exceeds 34");
            sums.maxDegree = max(sums.maxDegree, deg);
        }

        Id root = build(graph, x);
        const Type& tree = data[root];
        require(tree.sg == (h ^ 12), "incorrect tree value");
        require((tree.sg ^ tree.withoutRoot) == q, "incorrect entry offset");
        require(tree.options.size() == size_t(n-1), "edge count mismatch");
        sums.initialEdges += tree.options.size();
        for (auto [remaining, detached] : tree.options) {
            int delta = tree.sg ^ data[remaining].sg ^ detached;
            require(inU(h, delta), "edge offset outside U");
            examine(remaining);
        }

        vector<int> offsets;
        for (size_t j = 0; j < exits.size(); ++j) {
            int y = exits[j];
            if (y == -1) continue;
            const Type& atY = data[build(graph, y)];
            require(atY.sg == tree.sg, "rerooting changed value");
            int t = tree.sg ^ atY.withoutRoot;
            require(inU(h, t), "exit offset outside U");
            Id rest = build(graph, x, -1, y);
            // A component of T-y away from x occurs in both T-y and
            // T-x-y, so cancels in their XOR.
            int dx = data[rest].sg ^ data[rest].withoutRoot;
            require((t ^ dx) == int(j), "incorrect joint offset");
            examine(rest);
            offsets.push_back(t);
            sums.coverage[{h,t}].insert(q);
        }
        require(offsets.size() == (q < 4 ? 3U : 0U), "wrong number of marks");
        sums.exitMarks += offsets.size();
        sums.remnantTypes += remnantTypes;
        cout << "h=" << h << " q=" << q << " n=" << n << " SG=" << tree.sg
             << " remnant_types=" << remnantTypes;
        if (!offsets.empty()) {
            cout << " omitted_j=" << (q ^ 3) << " exit_offsets=";
            for (size_t i = 0; i < offsets.size(); ++i)
                cout << (i ? "," : "") << offsets[i];
        }
        cout << " OK\n";
    }
};

int main() {
    size_t lineNumber = 0;
    try {
        Totals sums;
        set<pair<int,int>> needed;
        for (int h : {4,8})
            for (int q = 0; q < 16; ++q)
                if (q < 4 || inU(h,q)) needed.emplace(h,q);

        string line;
        while (getline(cin, line)) {
            ++lineNumber;
            Row row(line);
            int h = row.number(), q = row.number();
            require(needed.erase({h,q}) == 1, "invalid or repeated (h,q) pair");
            Checker(h,sums).check(row,q);
        }
        require(cin.eof(), "input error");
        require(needed.empty(), "missing rows");

        // Each separate exit-only copy is joined to B by Bx alone, so its
        // offset is the entry offset q checked above, even for q = 3.
        // The three y marks of that row are unused in its exit-only copies.
        const map<int,vector<int>> exits {
            {4, {3,9,11,11,14,15}},
            {8, {3,12,12,14,15,15}}
        };
        for (int h : {4,8}) {
            int atA = 0, atB = 0, entrance = 0, shared = 0, exitOnly = 0;
            map<int,int> single;
            for (int q : exits.at(h)) {
                require(q == 3 || inU(h,q), "invalid exit-only index");
                ++single[q];
                ++atB;
                exitOnly += sums.sizes.at({h,q});
            }
            require(single[3] >= 1, "missing offset-3 copy");
            require(atB % 2 == 0, "odd exit-only count");
            for (int q = 0; q < 4; ++q) {
                atA += 2;
                atB += 2 * 3;
                shared += 2 * sums.sizes.at({h,q});
            }
            for (int t = 4; t < 16; ++t) if (inU(h,t)) {
                atA += 3;
                entrance += 3 * sums.sizes.at({h,t});
                const auto& qs = sums.coverage[{h,t}];
                // Count shared indices, not occurrences of an offset. An
                // attack on one shared copy may exclude its entire index.
                require(qs.size() + single[t] >= 2,
                        "insufficient coverage for h=" +
                        to_string(h) + ", t=" + to_string(t));
                cout << "h=" << h << " t=" << t << " exit_only=" << single[t]
                     << " shared_indices=";
                if (qs.empty()) cout << "-";
                for (int q : qs) cout << (q == *qs.begin() ? "" : ",") << q;
                cout << "\n";
            }
            require(atA + 2 <= 34 && atB + 2 <= 34, "post degree exceeds 34");
            int start = 1 + shared + exitOnly;
            int ordinary = start + 1 + entrance;
            cout << "h=" << h << " start_size=" << start
                 << " other_size=" << ordinary << " A_spokes=" << atA
                 << " B_spokes=" << atB << "\n";
        }
        cout << "initial_edges=" << sums.initialEdges << " exit_marks=" << sums.exitMarks
             << " max_tree_vertex_degree_with_spoke=" << sums.maxDegree << "\n";
        cout << "remnant_types_summed_over_rows=" << sums.remnantTypes
             << " low_edges=" << sums.low << " high_edges=" << sums.high << "\n";
        cout << "All 24 rooted trees and all 16 exit coverage tests passed.\n";
    } catch (const exception& e) {
        cerr << "Failed after reading line " << lineNumber << ". " << e.what() << "\n";
        return 1;
    }
}
