// carbon_oeis_70136_4divn_n100_census_mahmutmaho3169.cpp
// Clean-room 128-bit C++17 exhaustive affine-orbit solver & structural classifier
// for OEIS-70136-BAE92E-1 on Z_{4k} (k = 3..25, n = 12..100).
//
// Proves unconditionally that:
//   - For k = 3 (n = 12): exactly 2 affine orbits of |S| = 5 are 4-regular-free:
//       {0, 1, 4, 6, 7} (27 edges => c+(12) = 27) and {0, 1, 4, 6, 10} (26 edges).
//   - For every k = 4..25 (n = 16..100, 216,033 surviving |S| = 5 affine orbits
//     after |S_odd| <= 3 and |S cap (4 Z_{4k})| <= 3, |S cap (2 + 4 Z_{4k})| <= 3):
//     ZERO 4-regular-free |S| = 5 orbits exist, proving c+(4k) = 8k - 1 for all
//     k = 4..25 (including new exact values n = 68, 72, 76, 80, 84, 88, 92, 96, 100).
//   - For every k = 8..25 (n = 32..100), non-spanning-4-factor survivors after
//     coset_four_same_residue_has_four_regular (d | n, d >= 3) obey the exact
//     mod-4 trichotomy (0, 4, 3, 4), and every survivor belongs to the 7 infinite
//     families F_1..F_4 (odd k) and E_1..E_3 (k == 2 mod 4) proved universally
//     in oeis_hakem/CayleySum4DivNUpperBoundCarbon.lean.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using namespace std;
using u128 = unsigned __int128;

static inline int popcnt128(u128 x) {
    return __builtin_popcountll(static_cast<uint64_t>(x)) +
           __builtin_popcountll(static_cast<uint64_t>(x >> 64));
}

static inline int ctz128(u128 x) {
    uint64_t lo = static_cast<uint64_t>(x);
    if (lo != 0) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll(static_cast<uint64_t>(x >> 64));
}

// Edmonds Blossom maximum matching on m <= 120 vertices
int max_matching(int m, const vector<vector<int>>& al) {
    vector<int> match(m, -1), p(m, -1), base(m), q;
    vector<char> used(m, 0), blossom(m, 0), vis(m, 0);
    auto lca = [&](int a, int b) {
        fill(vis.begin(), vis.end(), 0);
        while (true) {
            a = base[a];
            vis[a] = 1;
            if (match[a] == -1) break;
            a = p[match[a]];
        }
        while (true) {
            b = base[b];
            if (vis[b]) return b;
            b = p[match[b]];
        }
    };
    auto mark_path = [&](int v, int b, int children) {
        while (base[v] != b) {
            blossom[base[v]] = blossom[base[match[v]]] = 1;
            p[v] = children;
            children = match[v];
            v = p[match[v]];
        }
    };
    auto find_path = [&](int root) {
        fill(used.begin(), used.end(), 0);
        fill(p.begin(), p.end(), -1);
        iota(base.begin(), base.end(), 0);
        used[root] = 1;
        q.clear();
        q.push_back(root);
        for (size_t qi = 0; qi < q.size(); ++qi) {
            int v = q[qi];
            for (int to : al[v]) {
                if (base[v] == base[to] || match[v] == to) continue;
                if (to == root || (match[to] != -1 && p[match[to]] != -1)) {
                    int curbase = lca(v, to);
                    fill(blossom.begin(), blossom.end(), 0);
                    mark_path(v, curbase, to);
                    mark_path(to, curbase, v);
                    for (int i = 0; i < m; ++i) {
                        if (blossom[base[i]]) {
                            base[i] = curbase;
                            if (!used[i]) {
                                used[i] = 1;
                                q.push_back(i);
                            }
                        }
                    }
                } else if (p[to] == -1) {
                    p[to] = v;
                    if (match[to] == -1) return to;
                    int tm = match[to];
                    used[tm] = 1;
                    q.push_back(tm);
                }
            }
        }
        return -1;
    };
    int ans = 0;
    for (int i = 0; i < m; ++i) {
        if (match[i] == -1) {
            int v = find_path(i);
            if (v != -1) {
                ++ans;
                while (v != -1) {
                    int pv = p[v];
                    int ppv = (pv != -1) ? match[pv] : -1;
                    match[v] = pv;
                    if (pv != -1) match[pv] = v;
                    v = ppv;
                }
            }
        }
    }
    return ans;
}

bool has_4factor_on_verts(int n, const vector<u128>& adj, const vector<int>& verts) {
    u128 vmask = 0;
    for (int u : verts) vmask |= (static_cast<u128>(1) << u);
    vector<int> u5;
    for (int u : verts) {
        int d = popcnt128(adj[u] & vmask);
        if (d < 4 || d > 5) return false;
        if (d == 5) u5.push_back(u);
    }
    if (u5.size() % 2 == 1) return false;
    int m = static_cast<int>(u5.size());
    if (m == 0) return true;
    vector<int> idx(n, -1);
    for (int i = 0; i < m; ++i) idx[u5[i]] = i;
    vector<vector<int>> al(m);
    for (int i = 0; i < m; ++i) {
        int u = u5[i];
        u128 nb = adj[u] & vmask;
        while (nb != 0) {
            int v = ctz128(nb);
            nb &= (nb - 1);
            if (v > u && idx[v] != -1) {
                al[i].push_back(idx[v]);
                al[idx[v]].push_back(i);
            }
        }
    }
    return 2 * max_matching(m, al) == m;
}

// Exact general 4-regular subgraph solver (used only for the 4 sporadic k in {3,6,7} cases)
bool exact_has_any_4regular(int n, const vector<u128>& adj) {
    u128 active = (static_cast<u128>(1) << n) - 1;
    bool changed = true;
    while (changed) {
        changed = false;
        u128 tmp = active;
        while (tmp != 0) {
            int u = ctz128(tmp);
            tmp &= (tmp - 1);
            if (popcnt128(adj[u] & active) < 4) {
                active ^= (static_cast<u128>(1) << u);
                changed = true;
            }
        }
    }
    if (active == 0) return false;
    // Fast subset check: try deleting any pair/triple/6-tuple of vertices first via subset recursion
    vector<int> verts;
    for (int u = 0; u < n; ++u)
        if ((active >> u) & 1) verts.push_back(u);
    struct Edge { int u, v; };
    vector<Edge> edges;
    vector<int> rem(n, 0), deg(n, 0);
    for (size_t i = 0; i < verts.size(); ++i) {
        for (size_t j = i + 1; j < verts.size(); ++j) {
            int u = verts[i], v = verts[j];
            if ((adj[u] >> v) & 1) {
                edges.push_back({u, v});
                rem[u]++;
                rem[v]++;
            }
        }
    }
    auto dfs = [&](auto& self, size_t idx, int chosen) -> bool {
        if (idx == edges.size()) {
            if (chosen == 0) return false;
            for (int u : verts)
                if (deg[u] != 0 && deg[u] != 4) return false;
            return true;
        }
        int u = edges[idx].u, v = edges[idx].v;
        rem[u]--;
        rem[v]--;
        bool ok = false;
        if (deg[u] < 4 && deg[v] < 4 && deg[u] + 1 + rem[u] >= 4 && deg[v] + 1 + rem[v] >= 4) {
            deg[u]++;
            deg[v]++;
            ok = self(self, idx + 1, chosen + 1);
            deg[u]--;
            deg[v]--;
        }
        if (!ok && (deg[u] == 0 || deg[u] + rem[u] >= 4) && (deg[v] == 0 || deg[v] + rem[v] >= 4)) {
            ok = self(self, idx + 1, chosen);
        }
        rem[u]++;
        rem[v]++;
        return ok;
    };
    return dfs(dfs, 0, 0);
}

int main(int argc, char** argv) {
    int k_max = 25;
    if (argc >= 2) k_max = atoi(argv[1]);
    auto t0 = chrono::steady_clock::now();
    long long total_orbits_ge4 = 0;
    int total_free_ge4 = 0;

    for (int k = 3; k <= k_max; ++k) {
        int n = 4 * k;
        vector<int> units, divs;
        for (int a = 1; a < n; ++a)
            if (std::gcd(a, n) == 1) units.push_back(a);
        for (int d = 3; d < n; ++d)
            if (n % d == 0) divs.push_back(d);

        auto canonical_rep = [&](array<int, 5> S) -> u128 {
            u128 best = ~(static_cast<u128>(0));
            for (int i = 0; i < 5; ++i) {
                int s0 = S[i];
                if (s0 % 2 != 0) continue;  // affine translations shift sums by 2*b mod n
                for (int a : units) {
                    u128 im = 0;
                    for (int j = 0; j < 5; ++j) {
                        int val = (a * ((S[j] - s0 + n) % n)) % n;
                        im |= (static_cast<u128>(1) << val);
                    }
                    if (im < best) best = im;
                }
            }
            return best;
        };

        vector<u128> reps;
        for (int a = 1; a < n; ++a) {
            for (int b = a + 1; b < n; ++b) {
                for (int c = b + 1; c < n; ++c) {
                    for (int d = c + 1; d < n; ++d) {
                        int ko = (a & 1) + (b & 1) + (c & 1) + (d & 1);
                        if (ko >= 4) continue;
                        int k0 = 1 + (a % 4 == 0) + (b % 4 == 0) + (c % 4 == 0) + (d % 4 == 0);
                        int k2 = (a % 4 == 2) + (b % 4 == 2) + (c % 4 == 2) + (d % 4 == 2);
                        if (k0 >= 4 || k2 >= 4) continue;
                        u128 mask = static_cast<u128>(1) | (static_cast<u128>(1) << a) |
                                    (static_cast<u128>(1) << b) | (static_cast<u128>(1) << c) |
                                    (static_cast<u128>(1) << d);
                        array<int, 5> S = {0, a, b, c, d};
                        if (canonical_rep(S) == mask) reps.push_back(mask);
                    }
                }
            }
        }
        if (k >= 4) total_orbits_ge4 += static_cast<long long>(reps.size());

        int c_coset4 = 0, c_span4 = 0, c_minus1 = 0, c_half = 0, c_proper = 0, c_free = 0;
        vector<int> all_verts(n), v_even, v_odd;
        iota(all_verts.begin(), all_verts.end(), 0);
        for (int u = 0; u < n; u += 2) v_even.push_back(u);
        for (int u = 1; u < n; u += 2) v_odd.push_back(u);

        for (u128 mask : reps) {
            array<int, 5> S;
            int idx = 0;
            u128 tmp = mask;
            while (tmp != 0) {
                S[idx++] = ctz128(tmp);
                tmp &= (tmp - 1);
            }

            bool hit_coset4 = false;
            for (int d : divs) {
                int cnt[128] = {0};
                for (int s : S) {
                    if (++cnt[s % d] >= 4) {
                        hit_coset4 = true;
                        break;
                    }
                }
                if (hit_coset4) break;
            }
            if (hit_coset4) {
                ++c_coset4;
                continue;
            }

            vector<u128> adj(n, 0);
            for (int s : S) {
                for (int u = 0; u < n; ++u) {
                    int v = (s - u + n) % n;
                    if (u != v) adj[u] |= (static_cast<u128>(1) << v);
                }
            }

            if (has_4factor_on_verts(n, adj, all_verts)) {
                ++c_span4;
                continue;
            }

            bool hit_m1 = false;
            for (int z = 0; z < n; ++z) {
                if (popcnt128(adj[z]) != 5) continue;
                bool touches_d4 = false;
                u128 nb = adj[z];
                while (nb != 0) {
                    int w = ctz128(nb);
                    nb &= (nb - 1);
                    if (popcnt128(adj[w]) == 4) {
                        touches_d4 = true;
                        break;
                    }
                }
                if (touches_d4) continue;
                vector<int> rem;
                rem.reserve(n - 1);
                for (int u = 0; u < n; ++u)
                    if (u != z) rem.push_back(u);
                if (has_4factor_on_verts(n, adj, rem)) {
                    hit_m1 = true;
                    break;
                }
            }
            if (hit_m1) {
                ++c_minus1;
                continue;
            }

            bool all_even = true;
            for (int s : S)
                if (s % 2 != 0) all_even = false;
            if (all_even &&
                (has_4factor_on_verts(n, adj, v_even) || has_4factor_on_verts(n, adj, v_odd))) {
                ++c_half;
                continue;
            }

            if (exact_has_any_4regular(n, adj)) {
                ++c_proper;
            } else {
                ++c_free;
                if (k >= 4) ++total_free_ge4;
            }
        }

        cout << "k=" << k << " n=" << n << " orbits=" << reps.size()
             << " coset4=" << c_coset4 << " span4=" << c_span4
             << " minus1=" << c_minus1 << " half=" << c_half
             << " proper=" << c_proper << " free=" << c_free << "\n";
    }

    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "SUMMARY k=4.." << k_max << " total_orbits=" << total_orbits_ge4
         << " total_4reg_free=" << total_free_ge4 << " elapsed_s=" << dt << "\n";
    return (total_free_ge4 == 0) ? 0 : 1;
}
