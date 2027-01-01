#include <iostream>
#include <vector>
#include <cstdint>
#include <numeric>
#include <algorithm>
#include <chrono>
#include <cassert>

using u64 = uint64_t;
static inline int popcnt(u64 x) { return __builtin_popcountll(x); }
static inline int ctz(u64 x) { return __builtin_ctzll(x); }

struct GraphSolver {
    int m;
    struct Edge { int a, b; };
    std::vector<Edge> edges;
    std::vector<std::vector<int>> inc;
    std::vector<int> x, y, sel_e, avail_e;

    bool dfs() {
        std::vector<int> trail_x, trail_y;
        auto set_x = [&](int i, int val) -> bool {
            if (x[i] != -1) return x[i] == val;
            x[i] = val; trail_x.push_back(i); return true;
        };
        auto set_y = [&](int e, int val) -> bool {
            if (y[e] != -1) return y[e] == val;
            y[e] = val; trail_y.push_back(e);
            int a = edges[e].a, b = edges[e].b;
            avail_e[a]--; avail_e[b]--;
            if (val == 1) { sel_e[a]++; sel_e[b]++; }
            return true;
        };
        auto undo = [&]() {
            for (int idx = (int)trail_y.size() - 1; idx >= 0; --idx) {
                int e = trail_y[idx], val = y[e];
                y[e] = -1;
                int a = edges[e].a, b = edges[e].b;
                avail_e[a]++; avail_e[b]++;
                if (val == 1) { sel_e[a]--; sel_e[b]--; }
            }
            for (int idx = (int)trail_x.size() - 1; idx >= 0; --idx) x[trail_x[idx]] = -1;
        };

        bool changed = true;
        while (changed) {
            changed = false;
            for (int i = 0; i < m; ++i) {
                if (x[i] == 0) {
                    if (sel_e[i] > 0) { undo(); return false; }
                    if (avail_e[i] > 0) {
                        for (int e : inc[i]) if (y[e] == -1) {
                            if (!set_y(e, 0)) { undo(); return false; }
                            changed = true;
                        }
                    }
                } else if (x[i] == 1) {
                    if (sel_e[i] > 4 || sel_e[i] + avail_e[i] < 4) { undo(); return false; }
                    if (sel_e[i] == 4 && avail_e[i] > 0) {
                        for (int e : inc[i]) if (y[e] == -1) {
                            if (!set_y(e, 0)) { undo(); return false; }
                            changed = true;
                        }
                    } else if (sel_e[i] + avail_e[i] == 4 && avail_e[i] > 0) {
                        for (int e : inc[i]) if (y[e] == -1) {
                            if (!set_y(e, 1)) { undo(); return false; }
                            if (!set_x(edges[e].a, 1) || !set_x(edges[e].b, 1)) { undo(); return false; }
                            changed = true;
                        }
                    }
                } else {
                    if (sel_e[i] > 0) {
                        if (!set_x(i, 1)) { undo(); return false; }
                        changed = true;
                    } else if (avail_e[i] < 4) {
                        if (!set_x(i, 0)) { undo(); return false; }
                        changed = true;
                    }
                }
            }
        }

        int poss = 0, chosen = 0;
        for (int i = 0; i < m; ++i) {
            if (x[i] != 0) poss++;
            if (x[i] == 1) chosen++;
        }
        if (poss < 5) { undo(); return false; }

        for (int i = 0; i < m; ++i) {
            if (x[i] == 1 && avail_e[i] > 0) {
                for (int e : inc[i]) if (y[e] == -1) {
                    int a = edges[e].a, b = edges[e].b;
                    int pxa = x[a], pxb = x[b];
                    if (pxa != 0 && pxb != 0) {
                        y[e] = 1; avail_e[a]--; avail_e[b]--; sel_e[a]++; sel_e[b]++;
                        x[a] = 1; x[b] = 1;
                        if (dfs()) return true;
                        x[a] = pxa; x[b] = pxb;
                        y[e] = -1; avail_e[a]++; avail_e[b]++; sel_e[a]--; sel_e[b]--;
                    }
                    y[e] = 0; avail_e[a]--; avail_e[b]--;
                    if (dfs()) return true;
                    y[e] = -1; avail_e[a]++; avail_e[b]++;
                    undo();
                    return false;
                }
            }
        }

        if (chosen >= 5) return true;
        int best_i = -1, best_score = 999999;
        for (int i = 0; i < m; ++i) {
            if (x[i] == -1) {
                // Frontier priority: prefer vertices with an already-eliminated edge (avail_e[i] < inc[i].size())
                int on_frontier = (avail_e[i] < (int)inc[i].size()) ? 0 : 100;
                int score = on_frontier + avail_e[i];
                if (score < best_score) { best_score = score; best_i = i; }
            }
        }
        if (best_i == -1) { undo(); return false; }
        x[best_i] = 1; if (dfs()) return true;
        x[best_i] = 0; if (dfs()) return true;
        x[best_i] = -1; undo(); return false;
    }
};

u64 peel_4core(int n, const u64* adj) {
    u64 active = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    int deg[64], q[64], qh = 0, qt = 0;
    u64 removed = 0;
    for (int u = 0; u < n; ++u) {
        deg[u] = popcnt(adj[u]);
        if (deg[u] < 4) { removed |= (1ULL << u); q[qt++] = u; }
    }
    while (qh < qt) {
        int u = q[qh++];
        active &= ~(1ULL << u);
        u64 nbrs = adj[u] & active;
        while (nbrs) {
            int v = ctz(nbrs);
            nbrs &= (nbrs - 1);
            if (--deg[v] < 4 && !((removed >> v) & 1ULL)) {
                removed |= (1ULL << v); q[qt++] = v;
            }
        }
    }
    return active;
}

bool has_4reg(int n, const u64* adj, bool& is_gap) {
    is_gap = false;
    u64 active = peel_4core(n, adj);
    if (active == 0 || popcnt(active) < 5) return false;
    int verts[64], v_idx[64], m = 0;
    u64 seen_bfs = 0;
    for (int start = 0; start < n; ++start) {
        if (((active >> start) & 1ULL) && !((seen_bfs >> start) & 1ULL)) {
            int qh = m;
            seen_bfs |= (1ULL << start);
            v_idx[start] = m; verts[m++] = start;
            while (qh < m) {
                int u = verts[qh++];
                u64 nb = adj[u] & active & ~seen_bfs;
                while (nb) {
                    int w = ctz(nb); nb &= (nb - 1);
                    seen_bfs |= (1ULL << w);
                    v_idx[w] = m; verts[m++] = w;
                }
            }
        }
    }
    GraphSolver gs;
    gs.m = m; gs.inc.resize(m);
    bool all4 = true;
    for (int i = 0; i < m; ++i) {
        int u = verts[i];
        u64 nbrs = adj[u] & active;
        if (popcnt(nbrs) != 4) all4 = false;
        while (nbrs) {
            int v = ctz(nbrs);
            nbrs &= (nbrs - 1);
            if (u < v) {
                int eid = (int)gs.edges.size();
                gs.edges.push_back({i, v_idx[v]});
                gs.inc[i].push_back(eid); gs.inc[v_idx[v]].push_back(eid);
            }
        }
    }
    if (all4) return true;
    // Fast spanning 4-factor check: if all vertices have deg in {4, 5} and |U5| is even, check for a perfect matching in G[U5]!
    bool max5 = true;
    u64 u5_mask = 0;
    for (int i = 0; i < m; ++i) {
        int d = (int)gs.inc[i].size();
        if (d > 5) { max5 = false; break; }
        if (d == 5) u5_mask |= (1ULL << i);
    }
    if (max5 && (popcnt(u5_mask) % 2 == 0)) {
        // Build adjacency inside U5 (indexed 0..m-1)
        u64 u5_adj[64] = {0};
        for (const auto& ed : gs.edges) {
            if (((u5_mask >> ed.a) & 1ULL) && ((u5_mask >> ed.b) & 1ULL)) {
                u5_adj[ed.a] |= (1ULL << ed.b);
                u5_adj[ed.b] |= (1ULL << ed.a);
            }
        }
        int steps = 0;
        auto match_dfs = [&](auto& self, u64 rem) -> bool {
            if (rem == 0) return true;
            if (++steps > 4000) return false;
            // Pick vertex in rem with fewest neighbors in rem (MRV!)
            int best_u = -1, best_d = 999;
            u64 tmp = rem;
            while (tmp) {
                int u = ctz(tmp); tmp &= (tmp - 1);
                int d = popcnt(u5_adj[u] & rem);
                if (d == 0) return false;
                if (d < best_d) { best_d = d; best_u = u; if (d == 1) break; }
            }
            u64 nb = u5_adj[best_u] & rem;
            while (nb) {
                int v = ctz(nb); nb &= (nb - 1);
                if (self(self, rem ^ (1ULL << best_u) ^ (1ULL << v))) return true;
            }
            return false;
        };
        if (match_dfs(match_dfs, u5_mask)) return true;
    }
    gs.x.assign(m, -1); gs.y.assign(gs.edges.size(), -1);
    gs.sel_e.assign(m, 0); gs.avail_e.resize(m);
    for (int i = 0; i < m; ++i) gs.avail_e[i] = (int)gs.inc[i].size();
    if (gs.dfs()) {
        int cnt_v = 0;
        for (int i = 0; i < m; ++i) {
            if (gs.x[i] == 1) {
                cnt_v++; int d = 0;
                for (int e : gs.inc[i]) if (gs.y[e] == 1) d++;
                assert(d == 4);
            } else {
                for (int e : gs.inc[i]) assert(gs.y[e] != 1);
            }
        }
        assert(cnt_v >= 5);
        return true;
    }
    is_gap = true;
    return false;
}

int main(int argc, char** argv) {
    int n_start = (argc >= 2) ? std::stoi(argv[1]) : 5;
    int n_end   = (argc >= 3) ? std::stoi(argv[2]) : 53;
    auto t_start = std::chrono::steady_clock::now();
    std::vector<int> terms;
    for (int n = n_start; n <= n_end; ++n) {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<int> edge_w(n);
        for (int s = 0; s < n; ++s) {
            if (n % 2 == 1) edge_w[s] = (n - 1) / 2;
            else edge_w[s] = (s % 2 == 1) ? (n / 2) : (n / 2 - 1);
        }
        std::vector<int> units, shifts;
        for (int a = 1; a < n; ++a) if (std::gcd(a, n) == 1) units.push_back(a);
        for (int sh = 0; sh < n; sh += (n % 2 == 1 ? 1 : 2)) shifts.push_back(sh);

        std::vector<std::vector<u64>> bit_imgs;
        for (int a : units) {
            for (int sh : shifts) {
                std::vector<u64> b(n);
                for (int s = 0; s < n; ++s) b[s] = 1ULL << ((a * s + sh) % n);
                bit_imgs.push_back(std::move(b));
            }
        }

        // Canonical minimum mask under full affine group: ZERO hash tables!
        auto canonical_zero_rep = [&](u64 mask) -> u64 {
            int bits[8], nb = 0;
            u64 tmp = mask;
            while (tmp) { bits[nb++] = ctz(tmp); tmp &= (tmp - 1); }
            u64 best = ~0ULL;
            for (int idx = 0; idx < nb; ++idx) {
                int s0 = bits[idx];
                if (n % 2 == 0 && (s0 % 2 != 0)) continue;
                int shifted[8];
                for (int i = 0; i < nb; ++i) shifted[i] = (bits[i] - s0 + n) % n;
                for (int a : units) {
                    u64 im = 0;
                    for (int i = 0; i < nb; ++i) im |= (1ULL << ((a * shifted[i]) % n));
                    if (im < best) best = im;
                }
            }
            return best;
        };

        auto build_adj = [&](u64 mask, u64* adj) {
            for (int u = 0; u < n; ++u) adj[u] = 0ULL;
            u64 tmp = mask;
            while (tmp) {
                int s = ctz(tmp); tmp &= (tmp - 1);
                for (int u = 0; u < n; ++u) {
                    int v = (s - u + n);
                    if (v >= n) v -= n;
                    if (u != v) adj[u] |= (1ULL << v);
                }
            }
        };

        std::vector<int> idx_sorted(n);
        std::iota(idx_sorted.begin(), idx_sorted.end(), 0);
        std::sort(idx_sorted.begin(), idx_sorted.end(), [&](int a, int b) { return edge_w[a] > edge_w[b]; });
        int best_edges = edge_w[idx_sorted[0]] + edge_w[idx_sorted[1]] + edge_w[idx_sorted[2]];
        u64 best_mask = (1ULL << idx_sorted[0]) | (1ULL << idx_sorted[1]) | (1ULL << idx_sorted[2]);

        u64 odd_mask_all = 0;
        if (n % 2 == 0) for (int s = 1; s < n; s += 2) odd_mask_all |= (1ULL << s);

        std::vector<u64> reps4;
        for (int a = 1; a < n; ++a) {
            for (int b = a + 1; b < n; ++b) {
                for (int c = b + 1; c < n; ++c) {
                    u64 mask = 1ULL | (1ULL << a) | (1ULL << b) | (1ULL << c);
                    if (n % 2 == 0 && popcnt(mask & odd_mask_all) >= 4) continue;
                    if (canonical_zero_rep(mask) == mask) reps4.push_back(mask);
                }
            }
        }

        std::vector<u64> free_masks;
        std::vector<u64> free_reps;
        u64 adj[64];
        int calls = 0, gaps = 0;

        for (u64 mask : reps4) {
            build_adj(mask, adj);
            calls++;
            if (peel_4core(n, adj) == 0) {
                free_reps.push_back(mask);
                int bits[8], nb = 0;
                u64 tmp = mask;
                while (tmp) { bits[nb++] = ctz(tmp); tmp &= (tmp - 1); }
                for (const auto& bimg : bit_imgs) {
                    u64 im = 0;
                    for (int i = 0; i < nb; ++i) im |= bimg[bits[i]];
                    free_masks.push_back(im);
                }
                int ec = 0;
                tmp = mask;
                while (tmp) { ec += edge_w[ctz(tmp)]; tmp &= (tmp - 1); }
                if (ec > best_edges) { best_edges = ec; best_mask = mask; }
            }
        }
        std::sort(free_masks.begin(), free_masks.end());
        free_masks.erase(std::unique(free_masks.begin(), free_masks.end()), free_masks.end());

        int k = 4;
        while (!free_reps.empty() && k < n) {
            std::vector<u64> cands_raw;
            for (u64 base : free_reps) {
                for (int s = 0; s < n; ++s) {
                    if ((base >> s) & 1ULL) continue;
                    u64 nm = base | (1ULL << s);
                    if (n % 2 == 0 && popcnt(nm & odd_mask_all) >= 4) continue;
                    bool all_sub = true;
                    u64 tmp = nm;
                    while (tmp) {
                        u64 lsb = tmp & (~tmp + 1ULL);
                        if (!std::binary_search(free_masks.begin(), free_masks.end(), nm ^ lsb)) {
                            all_sub = false; break;
                        }
                        tmp ^= lsb;
                    }
                    if (all_sub) cands_raw.push_back(canonical_zero_rep(nm));
                }
            }
            std::sort(cands_raw.begin(), cands_raw.end());
            cands_raw.erase(std::unique(cands_raw.begin(), cands_raw.end()), cands_raw.end());

            std::vector<u64> next_free_masks;
            std::vector<u64> next_free_reps;
            for (u64 nm : cands_raw) {
                build_adj(nm, adj);
                calls++;
                bool is_gap = false;
                if (!has_4reg(n, adj, is_gap)) {
                    if (is_gap) gaps++;
                    next_free_reps.push_back(nm);
                    int bits[16], nb = 0;
                    u64 tmp = nm;
                    while (tmp) { bits[nb++] = ctz(tmp); tmp &= (tmp - 1); }
                    for (const auto& bimg : bit_imgs) {
                        u64 im = 0;
                        for (int i = 0; i < nb; ++i) im |= bimg[bits[i]];
                        next_free_masks.push_back(im);
                    }
                    int ec = 0;
                    tmp = nm;
                    while (tmp) { ec += edge_w[ctz(tmp)]; tmp &= (tmp - 1); }
                    if (ec > best_edges) { best_edges = ec; best_mask = nm; }
                }
            }
            std::sort(next_free_masks.begin(), next_free_masks.end());
            next_free_masks.erase(std::unique(next_free_masks.begin(), next_free_masks.end()), next_free_masks.end());
            free_masks = std::move(next_free_masks);
            free_reps = std::move(next_free_reps);
            k++;
        }

        terms.push_back(best_edges);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "n=" << n << " c+(n)=" << best_edges << " calls=" << calls << " gaps=" << gaps << " dt=" << dt << "s S={";
        bool first = true;
        for (int s = 0; s < n; ++s) if ((best_mask >> s) & 1ULL) { if (!first) std::cout << ","; std::cout << s; first = false; }
        std::cout << "}" << std::endl;
    }
    double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "TOTAL_TIME=" << tot << "s\nTERMS_5_64=";
    for (size_t i = 0; i < terms.size(); ++i) {
        if (i) std::cout << ",";
        std::cout << terms[i];
    }
    std::cout << std::endl;
    return 0;
}
