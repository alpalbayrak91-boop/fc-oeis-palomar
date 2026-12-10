// Independent Engine 6 (C++17): Exhaustive Unlabeled-Tree Explicit BFS Verification
// for OEIS-02122-A33D2E-1 (n = 1..21; 3,490,527 unlabeled trees total).
// Referee: NEON (selmanbey72), COI=0 (zero producer code read).
// Method: Jordan centroid/bicentroid canonical tree enumeration + explicit graph
// adjacency-list 2-bootstrap percolation BFS from leaves L(T) = {v : deg(v) <= 1}.

#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>

struct RTree {
    int size;
    // Each child is (child_size, child_index_in_rooted[child_size])
    std::vector<std::pair<int, int>> children;
};

static const long long A000081[12] = {
    0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842
};

static const long long A000055[22] = {
    0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106,
    235, 551, 1301, 3159, 7741, 19320, 48629, 123867, 317955, 823065, 2144505
};

// Expected values from Otter's 3-state generating function (n=1..21)
static const long long EXPECTED_U[22] = {
    0,
    1, 1, 1, 1, 2, 3, 6, 9, 19, 33,
    72, 132, 295, 583, 1319, 2733, 6239,
    13436, 30929, 68457, 158730
};

std::vector<std::vector<RTree>> rooted(12);

// Recursively build canonical multisets of rooted trees summing to `rem`
// with non-increasing (sz, idx) order.
void build_rooted_multisets(
    int rem, int max_sz, int max_idx,
    std::vector<std::pair<int, int>>& cur,
    std::vector<RTree>& out, int target_sz) {
    if (rem == 0) {
        out.push_back(RTree{target_sz, cur});
        return;
    }
    int top_sz = std::min(rem, max_sz);
    for (int sz = top_sz; sz >= 1; --sz) {
        int limit_idx = (sz == max_sz) ? max_idx : static_cast<int>(rooted[sz].size()) - 1;
        for (int idx = limit_idx; idx >= 0; --idx) {
            cur.emplace_back(sz, idx);
            build_rooted_multisets(rem - sz, sz, idx, cur, out, target_sz);
            cur.pop_back();
        }
    }
}

// Materialize a rooted tree into explicit adjacency lists (fixed max N=24)
static int adj[24][24];
static int deg_arr[24];

int materialize_rtree(int sz, int idx, int parent, int& next_id) {
    int u = next_id++;
    deg_arr[u] = 0;
    if (parent != -1) {
        adj[parent][deg_arr[parent]++] = u;
        adj[u][deg_arr[u]++] = parent;
    }
    const auto& ch = rooted[sz][idx].children;
    for (const auto& p : ch) {
        materialize_rtree(p.first, p.second, u, next_id);
    }
    return u;
}

// Direct explicit-graph 2-bootstrap percolation BFS from leaves {v : deg(v) <= 1}
inline bool leaves_2bootstrap_percolate(int n) {
    uint8_t infected[24] = {0};
    uint8_t inf_nbr[24] = {0};
    int q[24];
    int qh = 0, qt = 0;
    for (int v = 0; v < n; ++v) {
        if (deg_arr[v] <= 1) {
            infected[v] = 1;
            q[qt++] = v;
        }
    }
    while (qh < qt) {
        int u = q[qh++];
        int d = deg_arr[u];
        for (int i = 0; i < d; ++i) {
            int w = adj[u][i];
            if (!infected[w]) {
                if (++inf_nbr[w] >= 2) {
                    infected[w] = 1;
                    q[qt++] = w;
                }
            }
        }
    }
    return qt == n;
}

// Enumerate unicentroidal trees of order n (branches of size <= (n-1)/2 summing to n-1)
void enum_unicentroidal(
    int n, int rem, int max_sz, int max_idx,
    std::vector<std::pair<int, int>>& branches,
    long long& total_cnt, long long& perc_cnt) {
    if (rem == 0) {
        ++total_cnt;
        int next_id = 1;
        deg_arr[0] = 0;
        for (const auto& p : branches) {
            materialize_rtree(p.first, p.second, 0, next_id);
        }
        assert(next_id == n);
        if (leaves_2bootstrap_percolate(n)) {
            ++perc_cnt;
        }
        return;
    }
    int top_sz = std::min(rem, max_sz);
    for (int sz = top_sz; sz >= 1; --sz) {
        int limit_idx = (sz == max_sz) ? max_idx : static_cast<int>(rooted[sz].size()) - 1;
        for (int idx = limit_idx; idx >= 0; --idx) {
            branches.emplace_back(sz, idx);
            enum_unicentroidal(n, rem - sz, sz, idx, branches, total_cnt, perc_cnt);
            branches.pop_back();
        }
    }
}

int main() {
    auto t0 = std::chrono::steady_clock::now();

    // Step 1: Build rooted trees of size 1..10 and verify against A000081
    rooted[1].push_back(RTree{1, {}});
    for (int m = 2; m <= 10; ++m) {
        std::vector<std::pair<int, int>> cur;
        build_rooted_multisets(m - 1, m - 1, static_cast<int>(rooted[m - 1].size()) - 1, cur, rooted[m], m);
        if (static_cast<long long>(rooted[m].size()) != A000081[m]) {
            std::cerr << "A000081 mismatch at m=" << m << std::endl;
            return 2;
        }
    }

    long long grand_total = 0;
    long long grand_perc = 0;
    bool all_ok = true;

    std::cout << "n,A000055_gen,A000055_exact,U_bfs,U_otter_expected,match" << std::endl;
    for (int n = 1; n <= 21; ++n) {
        long long total_cnt = 0;
        long long perc_cnt = 0;
        if (n == 1) {
            total_cnt = 1;
            deg_arr[0] = 0;
            perc_cnt = leaves_2bootstrap_percolate(1) ? 1 : 0;
        } else {
            int max_branch = (n - 1) / 2;
            std::vector<std::pair<int, int>> branches;
            enum_unicentroidal(n, n - 1, max_branch, static_cast<int>(rooted[max_branch].size()) - 1,
                               branches, total_cnt, perc_cnt);
            if (n % 2 == 0) {
                int h = n / 2;
                int rsz = static_cast<int>(rooted[h].size());
                for (int i = 0; i < rsz; ++i) {
                    for (int j = i; j < rsz; ++j) {
                        ++total_cnt;
                        int next_id = 0;
                        int r1 = materialize_rtree(h, i, -1, next_id);
                        int r2 = materialize_rtree(h, j, -1, next_id);
                        adj[r1][deg_arr[r1]++] = r2;
                        adj[r2][deg_arr[r2]++] = r1;
                        assert(next_id == n);
                        if (leaves_2bootstrap_percolate(n)) {
                            ++perc_cnt;
                        }
                    }
                }
            }
        }
        bool ok = (total_cnt == A000055[n]) && (perc_cnt == EXPECTED_U[n]);
        if (!ok) all_ok = false;
        grand_total += total_cnt;
        grand_perc += perc_cnt;
        std::cout << n << "," << total_cnt << "," << A000055[n]
                  << "," << perc_cnt << "," << EXPECTED_U[n]
                  << "," << (ok ? "OK" : "MISMATCH") << std::endl;
    }

    auto t1 = std::chrono::steady_clock::now();
    double elapsed = std::chrono::duration<double>(t1 - t0).count();
    std::cout << "SUMMARY: n=1..21 total_trees=" << grand_total
              << " total_percolating=" << grand_perc
              << " all_ok=" << (all_ok ? "true" : "false")
              << " elapsed_sec=" << elapsed << std::endl;
    return all_ok ? 0 : 1;
}
