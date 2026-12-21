#include <bits/stdc++.h>
using namespace std;

// High-speed 32-bit bitboard graph6 stdin evaluator for WOWII Conjecture 22
// Author: Alp Albayrak / AlpLab (faruki985310, Gemini Carbon)
// Usage:
//   nauty-geng -cq 13 13:18 | ./wowii22_global_emin_scan_20261221
//   nauty-gentreeg -q 19 | nauty-copyg -gq | ./wowii22_global_emin_scan_20261221

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    const int max_m_track = 80;
    vector<uint64_t> tot_by_m(max_m_track + 1, 0);
    vector<uint64_t> w22_by_m(max_m_track + 1, 0);
    vector<uint64_t> c22_by_m(max_m_track + 1, 0);
    vector<string> c22_witnesses;

    string line;
    uint32_t adj[32];
    int row_sum[32];
    int ecc[32];

    while (getline(cin, line)) {
        if (line.empty() || line[0] == '>') continue;
        int n = 0, m = 0, pos = 0;
        if (line[0] == 126) {
            n = ((line[1] - 63) << 12) | ((line[2] - 63) << 6) | (line[3] - 63);
            pos = 4;
        } else {
            n = line[0] - 63;
            pos = 1;
        }
        if (n < 1 || n > 32) continue;
        for (int i = 0; i < n; ++i) adj[i] = 0;
        int bit_idx = 0, cur_byte = 0;
        for (int j = 1; j < n; ++j) {
            for (int i = 0; i < j; ++i) {
                if (bit_idx == 0) {
                    cur_byte = (pos < (int)line.size()) ? (line[pos++] - 63) : 0;
                    bit_idx = 6;
                }
                --bit_idx;
                if ((cur_byte >> bit_idx) & 1) {
                    adj[i] |= (1u << j);
                    adj[j] |= (1u << i);
                    ++m;
                }
            }
        }

        if (m <= max_m_track) tot_by_m[m]++;
        if (n <= 1) continue;

        int D = 0, sumAll = 0;
        bool disconnected = false;
        uint32_t full_mask = (n == 32) ? 0xFFFFFFFFu : ((1u << n) - 1u);

        for (int s = 0; s < n; ++s) {
            uint32_t vis = (1u << s), cur = vis;
            int d = 0, s_sum = 0;
            while (cur) {
                uint32_t nxt = 0, tmp = cur;
                while (tmp) {
                    int u = __builtin_ctz(tmp);
                    tmp &= (tmp - 1);
                    nxt |= adj[u];
                }
                nxt &= ~vis;
                if (!nxt) break;
                ++d;
                vis |= nxt;
                cur = nxt;
                s_sum += d * __builtin_popcount(nxt);
            }
            if (vis != full_mask) { disconnected = true; break; }
            row_sum[s] = s_sum;
            ecc[s] = d;
            if (d > D) D = d;
            sumAll += s_sum;
        }
        if (disconnected) continue;

        int kB = 0, sumB = 0;
        for (int s = 0; s < n; ++s) {
            if (ecc[s] == D) {
                ++kB;
                sumB += row_sum[s];
            }
        }

        if (1LL * sumAll * kB > 1LL * sumB * n) {
            if (m <= max_m_track) w22_by_m[m]++;
        }

        int denV = n * (n - 1);
        int ceil2V = (2 * sumAll + denV - 1) / denV;
        int denB = kB * (n - 1);
        int ceil2B = (2 * sumB + denB - 1) / denB;
        if (ceil2V > ceil2B) {
            if (m <= max_m_track) c22_by_m[m]++;
            if (c22_witnesses.size() < 20) {
                c22_witnesses.push_back(line + " [n=" + to_string(n) + ",m=" + to_string(m) +
                    ",D=" + to_string(D) + ",kB=" + to_string(kB) +
                    ",sumAll=" + to_string(sumAll) + ",sumB=" + to_string(sumB) + "]");
            }
        }
    }

    for (int m = 0; m <= max_m_track; ++m) {
        if (tot_by_m[m] > 0) {
            cout << "m=" << m << " tot=" << tot_by_m[m]
                 << " w22=" << w22_by_m[m]
                 << " c22=" << c22_by_m[m] << "\n";
        }
    }
    for (const auto& w : c22_witnesses) {
        cout << "WITNESS: " << w << "\n";
    }
    return 0;
}
