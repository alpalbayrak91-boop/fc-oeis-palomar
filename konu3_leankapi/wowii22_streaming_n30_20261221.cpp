#include <bits/stdc++.h>
using namespace std;

// Terminal-Streaming Centroid-Decomposition + Diameter-Pass-Through Equivalence-Class DP
// Author: Alp Albayrak / AlpLab (faruki985310, Gemini Carbon — exact n<=30 unlabeled tree census)
// License: Apache-2.0
//
// Exact mathematical optimization: for a target order N (sum_goal = N - 1, K = (N - 1) / 2),
// any forest state created during step `cs` at `target_s > sum_goal - cs` satisfies
// `target_s + cs' >= target_s + cs > sum_goal` for all remaining steps (same `cs` or `cs' > cs`),
// so it is strictly terminal and is harvested inline in registers without any hash-table insertion!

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

static inline uint64_t pack_lo(int8_t max_h, uint8_t cnt, uint8_t sum_k, uint16_t sum_Dr, uint16_t sum_W) {
    return ((uint64_t)(uint8_t)(max_h + 1) << 56) |
           ((uint64_t)cnt << 48) |
           ((uint64_t)sum_k << 40) |
           ((uint64_t)sum_Dr << 16) |
           (uint64_t)sum_W;
}

struct DenseForestMap {
    struct Item {
        uint64_t lo;
        int32_t alpha;
        uint32_t pad;
        u128 val;
    };
    vector<Item> items;
    vector<uint32_t> buckets;
    size_t mask = 0;

    static inline uint64_t hash_key(uint64_t lo, int32_t alpha) noexcept {
        uint64_t h = (lo * 11400714819323198485ULL) ^ ((uint64_t)(uint32_t)alpha * 14029467366897019727ULL);
        return h ^ (h >> 33);
    }

    void rehash(size_t new_cap) {
        buckets.assign(new_cap, 0);
        mask = new_cap - 1;
        for (uint32_t i = 0; i < (uint32_t)items.size(); ++i) {
            size_t idx = (size_t)hash_key(items[i].lo, items[i].alpha) & mask;
            while (buckets[idx] != 0) idx = (idx + 1) & mask;
            buckets[idx] = i + 1;
        }
    }

    inline void add(uint64_t lo, int32_t alpha, u128 delta) {
        if ((items.size() + 1) * 10 >= buckets.size() * 7) {
            size_t new_cap = buckets.empty() ? 32 : (buckets.size() * 2);
            rehash(new_cap);
        }
        size_t idx = (size_t)hash_key(lo, alpha) & mask;
        while (true) {
            uint32_t b = buckets[idx];
            if (b == 0) {
                items.push_back(Item{lo, alpha, 0, delta});
                buckets[idx] = (uint32_t)items.size();
                return;
            }
            Item& it = items[b - 1];
            if (it.lo == lo && it.alpha == alpha) {
                it.val += delta;
                return;
            }
            idx = (idx + 1) & mask;
        }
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
    int N_TARGET = (argc > 1) ? atoi(argv[1]) : 30;
    int N_MIN_ARG = (argc > 2) ? atoi(argv[2]) : 1;
    if (N_MIN_ARG > N_TARGET) swap(N_MIN_ARG, N_TARGET);
    int S_LIM = N_TARGET / 2;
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

    vector<vector<pair<LeafClass, u128>>> leaf_vec(S_LIM + 1);
    vector<vector<pair<FullClass, u128>>> full_vec(S_LIM + 1);
    vector<vector<vector<pair<FullClass, u128>>>> fc_by_s_h(S_LIM + 1, vector<vector<pair<FullClass, u128>>>(S_LIM + 1));
    {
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
            leaf_vec[s].assign(leaf_classes[s].begin(), leaf_classes[s].end());
            full_vec[s].assign(full_classes[s].begin(), full_classes[s].end());
            for (const auto& kv : full_vec[s]) {
                if (kv.first.h >= 1) fc_by_s_h[s][kv.first.h].push_back(kv);
            }
        }
    }
    trees.clear(); trees.shrink_to_fit();

    auto solve_single_n = [&](int N) -> tuple<u128, u128, u128> {
        if (N == 1) return {1, 0, 0};
        u128 tot = 0, w22 = 0, c22 = 0;
        long long denV = 1LL * N * (N - 1);
        auto record_tree = [&](long long W, int kB, long long sumB, u128 mult) {
            tot += mult;
            if (2LL * W * kB > sumB * N) w22 += mult;
            long long ceil2V = (4LL * W + denV - 1) / denV;
            long long denB = 1LL * kB * (N - 1);
            long long ceil2B = (2LL * sumB + denB - 1) / denB;
            if (ceil2V > ceil2B) c22 += mult;
        };

        if (N % 2 == 0) {
            int m = N / 2;
            const auto& vec = full_vec[m];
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
                    record_tree(W_T, kB, sumB, mult);
                }
            }
        }

        if (N < 3) return {tot, w22, c22};

        int sum_goal = N - 1;
        int K = (N - 1) / 2;
        vector<DenseForestMap> forest(sum_goal + 1);
        forest[0].add(pack_lo(-1, 0, 0, 0, 0), 0, 1);

        auto eval_state_at_target = [&](int target_s, uint64_t lo, int32_t alpha, u128 f_ways) {
            if (target_s == sum_goal) {
                int max_h = (int)((lo >> 56) & 0xFF) - 1;
                int max_h_cnt = (int)((lo >> 48) & 0xFF);
                if (max_h >= 0 && max_h_cnt >= 2) {
                    int sum_k = (int)((lo >> 40) & 0xFF);
                    int sum_Dr = (int)((lo >> 16) & 0xFFFF);
                    int sum_W = (int)(lo & 0xFFFF);
                    long long Dr_c = (long long)sum_Dr + sum_goal;
                    long long W_T = (long long)sum_W + Dr_c;
                    long long total_all = 1LL * sum_goal * (max_h + 2) + sum_Dr;
                    long long sumB = 1LL * sum_k * (max_h + 1 + total_all) + alpha;
                    record_tree(W_T, sum_k, sumB, f_ways);
                }
                return;
            }
            int s1 = sum_goal - target_s;
            if (s1 < 1 || s1 > K) return;
            int H2 = (int)((lo >> 56) & 0xFF) - 1;
            if (H2 < 0 || H2 >= s1 - 1) return;
            int pf_k = (int)((lo >> 40) & 0xFF);
            int pf_Dr = (int)((lo >> 16) & 0xFFFF);
            int pf_W = (int)(lo & 0xFFFF);
            long long D_c_rest = (long long)pf_Dr + target_s;
            long long total_all_rest = 1LL * target_s * (H2 + 2) + pf_Dr;
            long long P_rest_with_c = 1LL * pf_k * (H2 + 1 + total_all_rest) + alpha;
            long long W_A = (long long)pf_W + D_c_rest;
            long long sz_A = 1 + target_s;

            for (int h1 = H2 + 1; h1 <= s1 - 1; ++h1) {
                const auto& bucket = fc_by_s_h[s1][h1];
                if (bucket.empty()) continue;
                int D_cross = h1 + H2 + 2;
                for (const auto& skv : bucket) {
                    const FullClass& t1 = skv.first;
                    u128 mult = f_ways * skv.second;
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
                        kB += pf_k;
                        sumB += P_rest_with_c + 1LL * pf_k * (1LL * s1 * (H2 + 2) + t1.Dr);
                    }
                    record_tree(W_T, kB, sumB, mult);
                }
            }
        };

        for (int cs = 1; cs <= K; ++cs) {
            int store_cap = sum_goal - cs;
            for (const auto& rkv : leaf_vec[cs]) {
                const LeafClass& rt = rkv.first;
                u128 M = rkv.second;
                int max_m = sum_goal / cs;
                vector<u128> mult_ways(max_m + 1);
                for (int m = 1; m <= max_m; ++m) mult_ways[m] = binom_multiset(M, m);
                int32_t alpha_single = (int32_t)rt.P_L - (int32_t)rt.k_L * ((int32_t)cs * ((int32_t)rt.h + 2) + (int32_t)rt.Dr);

                for (int target_s = sum_goal; target_s >= cs; --target_s) {
                    bool is_terminal = (target_s > store_cap);
                    if (is_terminal && target_s < sum_goal - K) continue;

                    for (int m = 1; m * cs <= target_s; ++m) {
                        int prev_s = target_s - m * cs;
                        const auto& src_items = forest[prev_s].items;
                        if (src_items.empty()) continue;
                        int add_s = m * cs;
                        int add_Dr = m * (int)rt.Dr;
                        int add_W_in = m * (int)rt.WS + m * (m - 1) * cs * ((int)rt.Dr + cs);
                        u128 mw = mult_ways[m];
                        size_t n_src = src_items.size();
                        for (size_t idx = 0; idx < n_src; ++idx) {
                            const auto& s = src_items[idx];
                            int pf_h = (int)((s.lo >> 56) & 0xFF) - 1;
                            int pf_cnt = (int)((s.lo >> 48) & 0xFF);
                            int pf_k = (int)((s.lo >> 40) & 0xFF);
                            int pf_Dr = (int)((s.lo >> 16) & 0xFFFF);
                            int pf_W = (int)(s.lo & 0xFFFF);

                            int8_t new_h;
                            uint8_t new_cnt, new_k;
                            int32_t new_alpha;
                            if ((int)rt.h > pf_h) {
                                new_h = (int8_t)rt.h;
                                new_cnt = (uint8_t)min(2, m);
                                new_k = (uint8_t)(m * rt.k_L);
                                new_alpha = m * alpha_single;
                            } else if ((int)rt.h == pf_h) {
                                new_h = (int8_t)pf_h;
                                new_cnt = (uint8_t)min(2, pf_cnt + m);
                                new_k = (uint8_t)(pf_k + m * rt.k_L);
                                new_alpha = s.alpha + m * alpha_single;
                            } else {
                                new_h = (int8_t)pf_h;
                                new_cnt = (uint8_t)pf_cnt;
                                new_k = (uint8_t)pf_k;
                                new_alpha = s.alpha;
                            }
                            int cross_W = add_s * pf_Dr + prev_s * add_Dr + 2 * prev_s * add_s;
                            uint64_t nlo = pack_lo(new_h, new_cnt, new_k,
                                                   (uint16_t)(pf_Dr + add_Dr),
                                                   (uint16_t)(pf_W + add_W_in + cross_W));
                            if (is_terminal) {
                                eval_state_at_target(target_s, nlo, new_alpha, s.val * mw);
                            } else {
                                forest[target_s].add(nlo, new_alpha, s.val * mw);
                            }
                        }
                    }
                }
            }
            for (int dead_s = sum_goal - cs; dead_s < sum_goal - K; ++dead_s) {
                if (dead_s >= 0) {
                    vector<DenseForestMap::Item>().swap(forest[dead_s].items);
                    vector<uint32_t>().swap(forest[dead_s].buckets);
                }
            }
        }

        for (int target_s = max(1, sum_goal - K); target_s <= sum_goal; ++target_s) {
            for (const auto& s : forest[target_s].items) {
                eval_state_at_target(target_s, s.lo, s.alpha, s.val);
            }
        }
        return {tot, w22, c22};
    };

    cout << "n | A000055(n) | w_22_tree(n) | c_22_tree(n) | sec\n";
    u128 cum = 0;
    for (int n = N_MIN_ARG; n <= N_TARGET; ++n) {
        auto tn0 = chrono::steady_clock::now();
        auto [tot, w22, c22] = solve_single_n(n);
        cum += tot;
        double dt = chrono::duration<double>(chrono::steady_clock::now() - tn0).count();
        cout << n << " | " << to_str(tot) << " | " << to_str(w22) << " | " << to_str(c22)
             << " | " << fixed << setprecision(2) << dt << "s\n" << flush;
    }
    cerr << "CUMULATIVE_TREES=" << to_str(cum) << " TOTAL_ELAPSED_SEC=" << fixed << setprecision(2)
         << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "\n";
    return 0;
}
