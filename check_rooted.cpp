// Independent C++17 checker for arms.txt.
// g++ -std=c++17 -O3 -DNDEBUG check_rooted.cpp -o check_rooted
// ./check_rooted < arms.txt
//
// Decompose each tree at the root. A sorted multiset of child identifiers
// determines its rooted isomorphism type. No subsets of vertices are encoded.
#include <algorithm>
#include <array>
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

void require(bool condition, const char* message) {
    if (!condition) throw runtime_error(message);
}

using Id = size_t;
using Graph = vector<vector<int>>;
constexpr int full = -1;
constexpr int unknown = -2;

// An option (r,f) leaves the root component r and detached forest of value f.
// Identifier 0 means that the root itself was removed.
struct Type {
    int sg = 0;
    int withoutRoot = 0;
    vector<pair<Id, int>> options;
    int label = unknown;
};

class Checker {
    const int h;
    map<vector<Id>, Id> types;
    deque<Type> data{Type{}};  // References remain valid as new types are added.
    size_t labelCount = 0;
    int largestDelta = 0;
    int largestRootOffset = 0;

    bool inU(int delta) const {
        return delta >= 4 && delta < 16 && (delta & ~3) != h;
    }

    Id intern(vector<Id> children) {
        sort(children.begin(), children.end());
        auto it = types.find(children);
        if (it != types.end()) return it->second;

        Type node;
        for (Id child : children) node.withoutRoot ^= data[child].sg;
        for (size_t i = 0; i < children.size(); ++i) {
            if (i && children[i] == children[i - 1]) continue;
            const Type& child = data[children[i]];

            // Play the edge from the root to this child.
            int forest = node.withoutRoot ^ child.sg ^ child.withoutRoot;
            node.options.emplace_back(0, forest);

            // Alternatively, play strictly inside this child's subtree.
            for (auto [remaining, detached] : child.options) {
                vector<Id> next = children;
                if (remaining == 0) next.erase(next.begin() + i);
                else next[i] = remaining;
                node.options.emplace_back(intern(move(next)), detached);
            }
        }

        // Equal outcomes have the same effect on both mex and the label.
        auto& moves = node.options;
        sort(moves.begin(), moves.end());
        moves.erase(unique(moves.begin(), moves.end()), moves.end());
        array<bool, 64> seen{};
        for (auto [root, detached] : moves) {
            int value = data[root].sg ^ detached;
            require(0 <= value && value < 64, "option value out of range");
            seen[value] = true;
        }
        while (node.sg < 64 && seen[node.sg]) ++node.sg;
        require(node.sg < 64, "Grundy value out of range");
        Id id = data.size();
        data.push_back(move(node));
        types.emplace(move(children), id);
        return id;
    }

    // The component containing v, rooted at v, with one optional vertex removed.
    Id build(const Graph& graph, int v, int parent = -1, int removed = -1) {
        vector<Id> children;
        for (int u : graph[v])
            if (u != parent && u != removed)
                children.push_back(build(graph, u, v, removed));
        return intern(move(children));
    }

    // Label of the surviving root component. When that component disappears,
    // the bare terminal contributes h. Detached pieces are XORed separately.
    int k(Id id) {
        if (id == 0) return h;
        Type& node = data[id];
        if (node.label != unknown) return node.label;
        ++labelCount;
        require(node.sg < 16, "large residual Grundy value");
        // Direct deletion of x leaves a detached forest. Its value need
        // only be excluded if it belongs to the current four-value block.
        // The bound of 15 applies to internal edge offsets below.
        int rootOffset = node.sg ^ node.withoutRoot;
        require(rootOffset < 64, "residual root offset out of range");
        largestRootOffset = max(largestRootOffset, rootOffset);

        int base = (node.sg ^ h) & ~3;
        set<int> excluded{node.withoutRoot};
        for (auto [root, detached] : node.options) {
            int delta = node.sg ^ data[root].sg ^ detached;
            require(delta < 16, "large residual edge offset");
            largestDelta = max(largestDelta, delta);
            if (delta >= 4) continue;
            int child = k(root);
            if (child != full) excluded.insert(child ^ detached);
        }
        node.label = full;
        for (int value = base; value < base + 4; ++value) {
            if (!excluded.count(value)) {
                node.label = value;
                break;
            }
        }
        return node.label;
    }

public:
    explicit Checker(int weight) : h(weight) {}

    void check(istringstream& row, int q) {
        int n, x;
        require(bool(row >> n >> x) && n > 0 && n <= 63 && x >= 0 && x < n,
                "invalid size or entry");
        set<int> marked{x};
        vector<int> exits;
        if (q < 4) {
            for (int j = 0; j < 4; ++j) {
                int y;
                require(bool(row >> y) && y >= 0 && y < n && marked.insert(y).second,
                        "invalid or repeated exit");
                exits.push_back(y);
            }
        }

        Graph graph(n);
        for (int i = 1; i < n; ++i) {
            int p;
            require(bool(row >> p) && p >= 0 && p < i, "invalid parent");
            graph[i].push_back(p);
            graph[p].push_back(i);
        }
        string extra;
        require(!(row >> extra), "unexpected fields");
        for (int i = 0; i < n; ++i)
            require(graph[i].size() + marked.count(i) <= 50, "degree exceeds 50");

        Id root = build(graph, x);
        const Type& tree = data[root];
        require(tree.sg == (h ^ 12), "incorrect tree value");
        require((tree.sg ^ tree.withoutRoot) == q, "incorrect entry offset");
        for (auto [remaining, detached] : tree.options) {
            int delta = tree.sg ^ data[remaining].sg ^ detached;
            require(inU(delta), "edge offset outside U");
            require(k(remaining) != full, "full block after edge");
        }

        for (size_t j = 0; j < exits.size(); ++j) {
            int y = exits[j];
            const Type& atY = data[build(graph, y)];
            require(atY.sg == tree.sg, "rerooting changed the value");
            int dy = tree.sg ^ atY.withoutRoot;
            require(inU(dy), "exit offset outside U");
            Id rest = build(graph, x, -1, y);
            // In T-y the components away from x cancel in the offset at x.
            int dxAfterY = data[rest].sg ^ data[rest].withoutRoot;
            require((dy ^ dxAfterY) == int(j), "incorrect joint offset");
            require(k(rest) != full, "full block after exit");
        }
        cout << "h=" << h << " q=" << q << " n=" << n << " SG=" << tree.sg
             << " rooted_types=" << types.size() << " k_types=" << labelCount
             << " max_residual_edge_offset=" << largestDelta
             << " max_residual_root_offset=" << largestRootOffset << " OK" << endl;
    }
};

int main() {
    int lineNumber = 0;
    try {
        set<pair<int, int>> needed;
        for (int h : {4, 8})
            for (int q = 0; q < 16; ++q)
                if ((q & ~3) != h) needed.emplace(h, q);
        string line;
        while (getline(cin, line)) {
            ++lineNumber;
            istringstream row(line);
            int h, q;
            require(bool(row >> h >> q) && needed.erase({h, q}) == 1,
                    "invalid or repeated (h,q) pair");
            Checker(h).check(row, q);
        }
        require(cin.eof(), "input error");
        require(needed.empty(), "missing rows");
        cout << "All 24 rooted trees passed." << endl;
    } catch (const exception& e) {
        cerr << "Failure at input line " << lineNumber << ". " << e.what() << endl;
        return 1;
    }
}
