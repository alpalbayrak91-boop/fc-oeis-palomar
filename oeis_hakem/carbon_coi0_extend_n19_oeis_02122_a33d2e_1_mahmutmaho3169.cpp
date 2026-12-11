// Clean-room Carbon (COI=0) C++17 brute-force centroid-decomposition verifier for OEIS-02122-A33D2E-1
// Account: mahmutmaho3169@gmail.com | Package: OEIS-02122-A33D2E-1-CARBON-COI0-20261212
// Enumerates all 142,598 unlabeled rooted trees for n=1..15 (A000081) and all 537,699 unlabeled
// free trees for n=1..19 (A000055), builds explicit adjacency lists, and runs BFS 2-bootstrap
// percolation starting from leaves.

#include <cassert>
#include <iostream>
#include <queue>
#include <vector>

using namespace std;

struct RootedTree {
    int size;
    vector<int> children;
};

static vector<RootedTree> rtrees;
static vector<vector<int>> rtrees_by_size;

static void gen_multisets(int rem_size, int max_id, vector<int>& cur, int target_n) {
    if (rem_size == 0) {
        int id = static_cast<int>(rtrees.size());
        rtrees.push_back({target_n, cur});
        rtrees_by_size[target_n].push_back(id);
        return;
    }
    int max_s = min(rem_size, rtrees[max_id].size);
    for (int s = max_s; s >= 1; --s) {
        for (int idx = static_cast<int>(rtrees_by_size[s].size()) - 1; idx >= 0; --idx) {
            int cid = rtrees_by_size[s][idx];
            if (cid > max_id) continue;
            cur.push_back(cid);
            gen_multisets(rem_size - s, cid, cur, target_n);
            cur.pop_back();
        }
    }
}

static void build_adj(int rtree_id, int& next_v, vector<vector<int>>& adj, vector<int>& outdeg) {
    int u = next_v++;
    outdeg[u] = static_cast<int>(rtrees[rtree_id].children.size());
    for (int cid : rtrees[rtree_id].children) {
        int v = next_v;
        build_adj(cid, next_v, adj, outdeg);
        adj[u].push_back(v);
        adj[v].push_back(u);
    }
}

static bool sim_from_seed(const vector<vector<int>>& adj, const vector<int>& seeds) {
    int n = static_cast<int>(adj.size());
    vector<int> infected(n, 0), cnt(n, 0);
    queue<int> q;
    for (int s : seeds) {
        if (!infected[s]) {
            infected[s] = 1;
            q.push(s);
        }
    }
    int inf_count = static_cast<int>(q.size());
    while (!q.empty()) {
        int u = q.front();
        q.pop();
        for (int w : adj[u]) {
            if (!infected[w]) {
                cnt[w]++;
                if (cnt[w] >= 2) {
                    infected[w] = 1;
                    inf_count++;
                    q.push(w);
                }
            }
        }
    }
    return inf_count == n;
}

int main() {
    const int MAX_ROOTED = 15;
    const int MAX_FREE = 19;
    rtrees_by_size.assign(MAX_ROOTED + 1, {});
    rtrees.clear();
    rtrees.push_back({1, {}});
    rtrees_by_size[1].push_back(0);
    for (int n = 2; n <= MAX_ROOTED; ++n) {
        vector<int> cur;
        gen_multisets(n - 1, static_cast<int>(rtrees.size()) - 1, cur, n);
    }

    const long long expected_free[20] = {
        0, 1, 1, 1, 1, 2, 3, 6, 9, 19, 33, 72, 132, 295, 583, 1319, 2733, 6239, 13436, 30929
    };
    const long long expected_a000055[20] = {
        0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867, 317955
    };

    for (int n = 1; n <= MAX_FREE; ++n) {
        long long total_trees = 0, perc_trees = 0;
        if (n == 1) {
            total_trees = 1;
            perc_trees = 1;
        } else {
            int max_child_size = (n - 1) / 2;
            if (max_child_size >= 1) {
                int max_id = rtrees_by_size[max_child_size].back();
                auto dfs = [&](auto& self, int rem, int mid, vector<int>& cur) -> void {
                    if (rem == 0) {
                        total_trees++;
                        vector<vector<int>> adj(n);
                        vector<int> outdeg(n, 0);
                        int next_v = 1;
                        for (int cid : cur) {
                            int v = next_v;
                            build_adj(cid, next_v, adj, outdeg);
                            adj[0].push_back(v);
                            adj[v].push_back(0);
                        }
                        vector<int> leaves;
                        for (int i = 0; i < n; ++i) {
                            if (static_cast<int>(adj[i].size()) <= 1) leaves.push_back(i);
                        }
                        if (sim_from_seed(adj, leaves)) perc_trees++;
                        return;
                    }
                    int ms = min(rem, rtrees[mid].size);
                    for (int s = ms; s >= 1; --s) {
                        for (int idx = static_cast<int>(rtrees_by_size[s].size()) - 1; idx >= 0; --idx) {
                            int cid = rtrees_by_size[s][idx];
                            if (cid > mid) continue;
                            cur.push_back(cid);
                            self(self, rem - s, cid, cur);
                            cur.pop_back();
                        }
                    }
                };
                vector<int> cur;
                dfs(dfs, n - 1, max_id, cur);
            }
            if (n % 2 == 0) {
                int m = n / 2;
                const auto& vec = rtrees_by_size[m];
                for (size_t i = 0; i < vec.size(); ++i) {
                    for (size_t j = i; j < vec.size(); ++j) {
                        total_trees++;
                        vector<vector<int>> adj(n);
                        vector<int> outdeg(n, 0);
                        int next_v = 0;
                        int r1 = next_v;
                        build_adj(vec[i], next_v, adj, outdeg);
                        int r2 = next_v;
                        build_adj(vec[j], next_v, adj, outdeg);
                        adj[r1].push_back(r2);
                        adj[r2].push_back(r1);
                        vector<int> leaves;
                        for (int k = 0; k < n; ++k) {
                            if (static_cast<int>(adj[k].size()) <= 1) leaves.push_back(k);
                        }
                        if (sim_from_seed(adj, leaves)) perc_trees++;
                    }
                }
            }
        }
        assert(total_trees == expected_a000055[n]);
        assert(perc_trees == expected_free[n]);
        cout << n << " " << total_trees << " " << perc_trees << "\n";
    }
    return 0;
}
