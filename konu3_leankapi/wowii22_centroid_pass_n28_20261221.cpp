#include <bits/stdc++.h>
using namespace std;

// Cleanroom Centroid-Decomposition + Diameter-Pass-Through Equivalence-Class DP
// Author: Alp Albayrak / AlpLab (faruki985310, Gemini Carbon — COI=0 blind referee & n<=28 census)
// License: Apache-2.0
//
// Evaluates Written on the Wall II Conjecture 22 (strict ratio w_22 and ceiling form c_22)
// across all unlabeled trees on 1 <= n <= N_MAX (3,222,181,088 trees for N_MAX = 28) by
// decomposing each unrooted tree uniquely at its bicentroid edge (even n = 2m, |S1|=|S2|=m)
// or unique centroid vertex (all child subtrees |S_i| <= floor((n-1)/2)), requiring explicit
// rooted tree generation only up to s <= floor(N_MAX / 2) (= 14 for N_MAX = 28).

using u128 = unsigned __int128;

string to_str(u128 x) {
    if (x == 0) return "0";
    string s;
    while (x > 0) { s.push_back('0' + (int)(x % 10)); x /= 10; }
    reverse(s.begin(), s.end());
    return s;
}

u128 binom_multiset(u128 M, int m) {
    u128 num = 1;
    for (int i = 0; i < m; ++i) num = num * (M + i) / (i + 1);
    return num;
}

struct ExplicitRootedTree {
    int s;
    vector<pair<int,int>> edges;
    int h, D_in, Dr, WS;
    int k_L, P_L;
    int k_Q, P_Q, R_Q;
    int k_U, P_U, R_U;
};

struct LeafClass {
    uint8_t h;
    uint16_t Dr, WS;
    uint8_t k_L;
    uint16_t P_L;
    bool operator==(const LeafClass& o) const {
        return h == o.h && Dr == o.Dr && WS == o.WS && k_L == o.k_L && P_L == o.P_L;
    }
};
struct LeafClassHash {
    size_t operator()(const LeafClass& t) const noexcept {
        uint64_t x = ((uint64_t)t.h << 48) | ((uint64_t)t.Dr << 32) | ((uint64_t)t.WS << 16) | t.P_L;
        return (size_t)(x ^ ((uint64_t)t.k_L * 11400714819323198485ULL));
    }
};

struct FullClass {
    uint8_t h, D_in;
    uint16_t Dr, WS;
    uint8_t k_L, k_Q, k_U;
    uint16_t P_L, P_Q, R_Q, P_U, R_U;
    bool operator==(const FullClass& o) const {
        return h == o.h && D_in == o.D_in && Dr == o.Dr && WS == o.WS &&
               k_L == o.k_L && k_Q == o.k_Q && k_U == o.k_U &&
               P_L == o.P_L && P_Q == o.P_Q && R_Q == o.R_Q && P_U == o.P_U && R_U == o.R_U;
    }
};
struct FullClassHash {
    size_t operator()(const FullClass& t) const noexcept {
        uint64_t h1 = ((uint64_t)t.h << 56) | ((uint64_t)t.D_in << 48) | ((uint64_t)t.Dr << 32) |
                      ((uint64_t)t.WS << 16) | ((uint64_t)t.k_L << 8) | t.k_Q;
        uint64_t h2 = ((uint64_t)t.P_L << 48) | ((uint64_t)t.P_Q << 32) | ((uint64_t)t.R_Q << 16) | t.P_U;
        uint64_t h3 = ((uint64_t)t.R_U << 16) | t.k_U;
        return (size_t)((h1 * 1315423911ULL) ^ (h2 * 2654435761ULL) ^ (h3 * 11400714819323198485ULL));
    }
};

struct ForestState {
    uint8_t sum_s;
    int8_t max_h;
    uint8_t max_h_cnt;
    uint8_t sum_k;
    uint16_t sum_Dr;
    uint16_t sum_W;
    int32_t sum_alpha;
    bool operator==(const ForestState& o) const {
        return sum_s == o.sum_s && max_h == o.max_h && max_h_cnt == o.max_h_cnt &&
               sum_k == o.sum_k && sum_Dr == o.sum_Dr && sum_W == o.sum_W && sum_alpha == o.sum_alpha;
    }
};
struct ForestStateHash {
    size_t operator()(const ForestState& f) const noexcept {
        uint64_t a = ((uint64_t)f.sum_s << 56) | ((uint64_t)(uint8_t)f.max_h << 48) |
                     ((uint64_t)f.max_h_cnt << 40) | ((uint64_t)f.sum_k << 32) |
                     ((uint64_t)f.sum_Dr << 16) | f.sum_W;
        uint64_t b = (uint64_t)(uint32_t)f.sum_alpha * 11400714819323198485ULL;
        return (size_t)(a ^ (b + 0x9e3779b97f4a7c15ULL + (a << 6) + (a >> 2)));
    }
};

void compute_invariants(ExplicitRootedTree& T) {
    int s = T.s;
    vector<vector<int>> adj(s);
    for (auto [u, v] : T.edges) {
        adj[u].push_back(v);
        adj[v].push_back(u);
    }
    vector<vector<int>> dist(s, vector<int>(s, -1));
    for (int src = 0; src < s; ++src) {
        dist[src][src] = 0;
        int q[32], head = 0, tail = 0;
        q[tail++] = src;
        while (head < tail) {
            int u = q[head++];
            for (int w : adj[u]) {
                if (dist[src][w] == -1) {
                    dist[src][w] = dist[src][u] + 1;
                    q[tail++] = w;
                }
            }
        }
    }
    vector<int> ecc(s, 0);
    int h = 0, D_in = 0, Dr = 0, WS = 0;
    for (int u = 0; u < s; ++u) {
        h = max(h, dist[0][u]);
        Dr += dist[0][u];
        for (int v = 0; v < s; ++v) {
            ecc[u] = max(ecc[u], dist[u][v]);
            if (u < v) WS += dist[u][v];
        }
        D_in = max(D_in, ecc[u]);
    }
    int k_L = 0, P_L = 0, k_Q = 0, P_Q = 0, R_Q = 0, k_U = 0, P_U = 0, R_U = 0;
    for (int u = 0; u < s; ++u) {
        int row_sum = 0;
        for (int v = 0; v < s; ++v) row_sum += dist[u][v];
        bool inL = (dist[0][u] == h);
        bool inQ = (ecc[u] == D_in);
        if (inL) { k_L++; P_L += row_sum; }
        if (inQ) { k_Q++; P_Q += row_sum; R_Q += dist[0][u]; }
        if (inL || inQ) { k_U++; P_U += row_sum; R_U += dist[0][u]; }
    }
    T.h = h; T.D_in = D_in; T.Dr = Dr; T.WS = WS;
    T.k_L = k_L; T.P_L = P_L;
    T.k_Q = k_Q; T.P_Q = P_Q; T.R_Q = R_Q;
    T.k_U = k_U; T.P_U = P_U; T.R_U = R_U;
}

int main(int argc, char** argv) {
    int N_MAX = (argc > 1) ? atoi(argv[1]) : 28;
    int S_LIM = N_MAX / 2;
    auto t0 = chrono::steady_clock::now();

    vector<vector<ExplicitRootedTree>> trees(S_LIM + 1);
    {
        ExplicitRootedTree base;
        base.s = 1;
        compute_invariants(base);
        trees[1].push_back(base);
    }

    for (int target_s = 2; target_s <= S_LIM; ++target_s) {
        vector<pair<int,int>> chosen;
        function<void(int, int, int)> gen = [&](int rem, int max_cs, int max_idx) {
            if (rem == 0) {
                ExplicitRootedTree T;
                T.s = target_s;
                int offset = 1;
                for (auto [cs, idx] : chosen) {
                    const auto& sub = trees[cs][idx];
                    T.edges.push_back({0, offset});
                    for (auto [u, v] : sub.edges) {
                        T.edges.push_back({u + offset, v + offset});
                    }
                    offset += cs;
                }
                compute_invariants(T);
                trees[target_s].push_back(move(T));
                return;
            }
            for (int cs = min(rem, max_cs); cs >= 1; --cs) {
                int start_idx = (cs == max_cs) ? max_idx : ((int)trees[cs].size() - 1);
                for (int idx = start_idx; idx >= 0; --idx) {
                    chosen.push_back({cs, idx});
                    gen(rem - cs, cs, idx);
                    chosen.pop_back();
                }
            }
        };
        gen(target_s - 1, target_s - 1, (int)trees[target_s - 1].size() - 1);
    }

    vector<unordered_map<LeafClass, u128, LeafClassHash>> leaf_classes(S_LIM + 1);
    vector<unordered_map<FullClass, u128, FullClassHash>> full_classes(S_LIM + 1);
    for (int s = 1; s <= S_LIM; ++s) {
        for (const auto& T : trees[s]) {
            LeafClass lc{(uint8_t)T.h, (uint16_t)T.Dr, (uint16_t)T.WS, (uint8_t)T.k_L, (uint16_t)T.P_L};
            leaf_classes[s][lc] += 1;
            FullClass fc{(uint8_t)T.h, (uint8_t)T.D_in, (uint16_t)T.Dr, (uint16_t)T.WS,
                         (uint8_t)T.k_L, (uint8_t)T.k_Q, (uint8_t)T.k_U,
                         (uint16_t)T.P_L, (uint16_t)T.P_Q, (uint16_t)T.R_Q, (uint16_t)T.P_U, (uint16_t)T.R_U};
            full_classes[s][fc] += 1;
        }
    }
    trees.clear(); trees.shrink_to_fit();

    vector<u128> total_trees(N_MAX + 1, 0), w22_cnt(N_MAX + 1, 0), c22_cnt(N_MAX + 1, 0);
    total_trees[1] = 1;

    auto record_tree = [&](int n, long long W, int kB, long long sumB, u128 mult) {
        total_trees[n] += mult;
        if (2LL * W * kB > sumB * n) w22_cnt[n] += mult;
        long long denV = 1LL * n * (n - 1);
        long long ceil2V = (4LL * W + denV - 1) / denV;
        long long denB = 1LL * kB * (n - 1);
        long long ceil2B = (2LL * sumB + denB - 1) / denB;
        if (ceil2V > ceil2B) c22_cnt[n] += mult;
    };

    // Part A: Bicentroid unrooted trees (even n = 2*m, edge {r1, r2} with |S1| = |S2| = m)
    for (int m = 1; 2 * m <= N_MAX; ++m) {
        int n = 2 * m;
        vector<pair<FullClass, u128>> vec(full_classes[m].begin(), full_classes[m].end());
        size_t sz = vec.size();
        for (size_t i = 0; i < sz; ++i) {
            const FullClass& t1 = vec[i].first;
            u128 M1 = vec[i].second;
            for (size_t j = i; j < sz; ++j) {
                const FullClass& t2 = vec[j].first;
                u128 M2 = vec[j].second;
                u128 mult = (i == j) ? (M1 * (M1 + 1) / 2) : (M1 * M2);
                long long W_T = (long long)t1.WS + (long long)t2.WS +
                                1LL * m * t1.Dr + 1LL * m * t2.Dr + 1LL * m * m;
                int D_cross = (int)t1.h + (int)t2.h + 1;
                int D_T = max({D_cross, (int)t1.D_in, (int)t2.D_in});
                int k1 = 0, P1 = 0, R1 = 0;
                if (D_T > D_cross) {
                    if (t1.D_in == D_T) { k1 = t1.k_Q; P1 = t1.P_Q; R1 = t1.R_Q; }
                } else {
                    if (t1.D_in == D_T) { k1 = t1.k_U; P1 = t1.P_U; R1 = t1.R_U; }
                    else { k1 = t1.k_L; P1 = t1.P_L; R1 = (int)t1.k_L * (int)t1.h; }
                }
                int k2 = 0, P2 = 0, R2 = 0;
                if (D_T > D_cross) {
                    if (t2.D_in == D_T) { k2 = t2.k_Q; P2 = t2.P_Q; R2 = t2.R_Q; }
                } else {
                    if (t2.D_in == D_T) { k2 = t2.k_U; P2 = t2.P_U; R2 = t2.R_U; }
                    else { k2 = t2.k_L; P2 = t2.P_L; R2 = (int)t2.k_L * (int)t2.h; }
                }
                int kB = k1 + k2;
                long long sumB = (long long)P1 + 1LL * m * R1 + 1LL * k1 * (m + (long long)t2.Dr) +
                                 (long long)P2 + 1LL * m * R2 + 1LL * k2 * (m + (long long)t1.Dr);
                record_tree(n, W_T, kB, sumB, mult);
            }
        }
    }

    // Part B: Unique-centroid unrooted trees (all child subtrees <= floor((n-1)/2))
    int K_MAX = (N_MAX - 1) / 2;
    vector<unordered_map<ForestState, u128, ForestStateHash>> forest(N_MAX);
    forest[0][ForestState{0, -1, 0, 0, 0, 0, 0}] = 1;

    auto harvest_n = [&](int n, int K) {
        if (n < 3 || n > N_MAX) return;
        for (const auto& kv : forest[n - 1]) {
            const ForestState& f = kv.first;
            if (f.max_h < 0 || f.max_h_cnt < 2) continue;
            int H = f.max_h;
            long long Dr_c = (long long)f.sum_Dr + f.sum_s;
            long long W_T = (long long)f.sum_W + Dr_c;
            int kB = f.sum_k;
            long long total_all = 1LL * f.sum_s * (H + 2) + f.sum_Dr;
            long long sumB = 1LL * kB * (H + 1 + total_all) + f.sum_alpha;
            record_tree(n, W_T, kB, sumB, kv.second);
        }

        for (int s1 = 1; s1 <= K; ++s1) {
            int rem_s = (n - 1) - s1;
            if (rem_s < 1) continue;
            vector<vector<pair<FullClass, u128>>> fc_by_h(S_LIM + 1);
            for (const auto& kv : full_classes[s1]) {
                if (kv.first.h >= 1) fc_by_h[kv.first.h].push_back(kv);
            }
            for (const auto& fkv : forest[rem_s]) {
                const ForestState& pf = fkv.first;
                int H2 = pf.max_h;
                if (H2 < 0) continue;
                u128 f_ways = fkv.second;
                long long D_c_rest = (long long)pf.sum_Dr + rem_s;
                long long total_all_rest = 1LL * rem_s * (H2 + 2) + pf.sum_Dr;
                long long P_rest_with_c = 1LL * pf.sum_k * (H2 + 1 + total_all_rest) + pf.sum_alpha;

                for (int h1 = H2 + 1; h1 <= S_LIM; ++h1) {
                    if (fc_by_h[h1].empty()) continue;
                    int D_cross = h1 + H2 + 2;
                    for (const auto& skv : fc_by_h[h1]) {
                        const FullClass& t1 = skv.first;
                        u128 mult = f_ways * skv.second;
                        long long W_A = (long long)pf.sum_W + D_c_rest;
                        long long sz_A = 1 + rem_s;
                        long long W_T = W_A + (long long)t1.WS +
                                        1LL * s1 * D_c_rest + sz_A * (long long)t1.Dr + sz_A * s1;
                        int k1 = 0, P1 = 0, R1 = 0;
                        bool include_rest = false;
                        if ((int)t1.D_in < D_cross) {
                            k1 = t1.k_L; P1 = t1.P_L; R1 = (int)t1.k_L * h1;
                            include_rest = true;
                        } else if ((int)t1.D_in == D_cross) {
                            k1 = t1.k_U; P1 = t1.P_U; R1 = t1.R_U;
                            include_rest = true;
                        } else {
                            k1 = t1.k_Q; P1 = t1.P_Q; R1 = t1.R_Q;
                            include_rest = false;
                        }
                        long long sumB = (long long)P1 + sz_A * R1 + 1LL * k1 * (sz_A + D_c_rest);
                        int kB = k1;
                        if (include_rest) {
                            int k2 = pf.sum_k;
                            kB += k2;
                            sumB += P_rest_with_c + 1LL * k2 * (1LL * s1 * (H2 + 2) + t1.Dr);
                        }
                        record_tree(n, W_T, kB, sumB, mult);
                    }
                }
            }
        }
    };

    for (int cs = 1; cs <= K_MAX; ++cs) {
        for (const auto& rkv : leaf_classes[cs]) {
            const LeafClass& rt = rkv.first;
            u128 M = rkv.second;
            int max_m = (N_MAX - 1) / cs;
            vector<u128> mult_ways(max_m + 1);
            for (int m = 1; m <= max_m; ++m) mult_ways[m] = binom_multiset(M, m);
            int32_t alpha_single = (int32_t)rt.P_L - (int32_t)rt.k_L * ((int32_t)cs * ((int32_t)rt.h + 2) + (int32_t)rt.Dr);

            for (int target_s = N_MAX - 1; target_s >= cs; --target_s) {
                for (int m = 1; m * cs <= target_s; ++m) {
                    int prev_s = target_s - m * cs;
                    if (forest[prev_s].empty()) continue;
                    int add_s = m * cs;
                    int add_Dr = m * (int)rt.Dr;
                    int add_W_in = m * (int)rt.WS + m * (m - 1) * cs * ((int)rt.Dr + cs);
                    u128 mw = mult_ways[m];
                    for (const auto& fkv : forest[prev_s]) {
                        const ForestState& pf = fkv.first;
                        int8_t new_h;
                        uint8_t new_cnt, new_k;
                        int32_t new_alpha;
                        if ((int)rt.h > (int)pf.max_h) {
                            new_h = (int8_t)rt.h;
                            new_cnt = (uint8_t)min(2, m);
                            new_k = (uint8_t)(m * rt.k_L);
                            new_alpha = m * alpha_single;
                        } else if ((int)rt.h == (int)pf.max_h) {
                            new_h = pf.max_h;
                            new_cnt = (uint8_t)min(2, (int)pf.max_h_cnt + m);
                            new_k = (uint8_t)(pf.sum_k + m * rt.k_L);
                            new_alpha = pf.sum_alpha + m * alpha_single;
                        } else {
                            new_h = pf.max_h;
                            new_cnt = pf.max_h_cnt;
                            new_k = pf.sum_k;
                            new_alpha = pf.sum_alpha;
                        }
                        int cross_W = add_s * (int)pf.sum_Dr + (int)pf.sum_s * add_Dr + 2 * (int)pf.sum_s * add_s;
                        ForestState nf{
                            (uint8_t)target_s, new_h, new_cnt, new_k,
                            (uint16_t)(pf.sum_Dr + add_Dr),
                            (uint16_t)(pf.sum_W + add_W_in + cross_W),
                            new_alpha
                        };
                        forest[target_s][nf] += fkv.second * mw;
                    }
                }
            }
        }
        harvest_n(2 * cs + 1, cs);
        harvest_n(2 * cs + 2, cs);
    }

    auto t_end = chrono::steady_clock::now();
    cout << "n | A000055(n) | w_22_tree(n) | c_22_tree(n)\n";
    u128 cum_trees = 0;
    for (int n = 1; n <= N_MAX; ++n) {
        cum_trees += total_trees[n];
        cout << n << " | " << to_str(total_trees[n]) << " | "
             << to_str(w22_cnt[n]) << " | " << to_str(c22_cnt[n]) << "\n";
    }
    cerr << "CUMULATIVE_TREES_1_TO_" << N_MAX << "=" << to_str(cum_trees)
         << " ELAPSED_SEC=" << fixed << setprecision(2)
         << chrono::duration<double>(t_end - t0).count() << "\n";
    return 0;
}
