#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <utility>
#include <vector>
using namespace std;

int N, K, FORBID_C3, FORBID_C5;
uint64_t adj[8][64];
int col[64][64], best_col[64][64];

inline int count_c3_edge(int c, int u, int v) {
    return __builtin_popcountll(adj[c][u] & adj[c][v]);
}
inline int count_c5_edge(int c, int u, int v) {
    uint64_t mu = adj[c][u] & ~(1ULL << v);
    uint64_t mv = adj[c][v] & ~(1ULL << u);
    uint64_t forbid_uv = ~((1ULL << u) | (1ULL << v));
    int tot = 0;
    while (mu) {
        int a = __builtin_ctzll(mu); mu &= mu - 1;
        uint64_t adj_a = adj[c][a] & forbid_uv;
        uint64_t mw = mv & ~(1ULL << a);
        while (mw) {
            int w = __builtin_ctzll(mw); mw &= mw - 1;
            tot += __builtin_popcountll(adj_a & adj[c][w]);
        }
    }
    return tot;
}
inline int edge_cost(int c, int u, int v, int w3) {
    int cost = 0;
    if (FORBID_C3) cost += count_c3_edge(c, u, v) * w3;
    if (FORBID_C5) cost += count_c5_edge(c, u, v);
    return cost;
}
long long total_cost(int w3) {
    long long c3 = 0, c5 = 0;
    for (int c = 0; c < K; ++c)
        for (int u = 0; u < N; ++u) {
            uint64_t m = adj[c][u] & (~0ULL << (u + 1));
            while (m) {
                int v = __builtin_ctzll(m); m &= m - 1;
                if (FORBID_C3) c3 += count_c3_edge(c, u, v);
                if (FORBID_C5) c5 += count_c5_edge(c, u, v);
            }
        }
    return (c3 / 3) * w3 + (c5 / 5);
}
bool verify_zero() {
    for (int c = 0; c < K; ++c)
        for (int u = 0; u < N; ++u) {
            uint64_t m = adj[c][u] & (~0ULL << (u + 1));
            while (m) {
                int v = __builtin_ctzll(m); m &= m - 1;
                if (FORBID_C3 && count_c3_edge(c, u, v) > 0) return false;
                if (FORBID_C5 && count_c5_edge(c, u, v) > 0) return false;
            }
        }
    return true;
}

void init_warm(int mode, mt19937_64& rng) {
    memset(adj, 0, sizeof(adj));
    // Known Cay(Z_17, {±1,±3}) 4-coloring
    int c17[17];
    for (int d = 1; d <= 8; ++d) {
        if (d==1||d==3) c17[d] = 0;
        else if (d==2||d==6) c17[d] = 1;
        else if (d==4||d==5) c17[d] = 2;
        else c17[d] = 3;
    }
    for (int u = 0; u < N; ++u) for (int v = u + 1; v < N; ++v) {
        int c = rng() % K;
        if (mode == 1 && N == 18 && K == 4) {
            if (u < 17 && v < 17) { int d = min(v - u, 17 - (v - u)); c = c17[d]; }
            else c = rng() % 4;
        } else if (mode == 1 && N == 35 && K == 5) {
            if (u < 34 && v < 34) {
                if ((u < 17) != (v < 17)) c = 4;
                else { int du = u % 17, dv = v % 17; int d = min(abs(du-dv), 17 - abs(du-dv)); c = c17[d]; }
            } else c = rng() % 5;
        } else if (mode == 1 && N == 33 && K == 4) {
            if (u < 32 && v < 32) {
                if ((u < 16) != (v < 16)) c = 3;
                else if (((u%16) < 8) != ((v%16) < 8)) c = 2;
                else if (((u%8) < 4) != ((v%8) < 4)) c = 1;
                else c = 0;
            } else c = rng() % 4;
        }
        col[u][v] = col[v][u] = c;
        adj[c][u] |= (1ULL << v); adj[c][v] |= (1ULL << u);
    }
}

int main(int argc, char** argv) {
    N = atoi(argv[1]); K = atoi(argv[2]);
    FORBID_C3 = atoi(argv[3]); FORBID_C5 = atoi(argv[4]);
    double max_sec = atof(argv[5]); string out_file = argv[6];
    uint64_t seed = stoull(argv[7]);
    mt19937_64 rng(seed);

    vector<pair<int,int>> edges;
    for (int u = 0; u < N; ++u)
        for (int v = u + 1; v < N; ++v) edges.push_back({u, v});
    int M = edges.size();
    auto t0 = chrono::steady_clock::now();
    long long global_best = 1e18;
    int restarts = 0;
    vector<int> tabu(M * K, 0);
    int w3 = 2; // softer weight on C3 so search moves freely between C3 and C5!

    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < max_sec) {
        restarts++;
        init_warm((restarts % 2 == 0) ? 1 : 0, rng);
        fill(tabu.begin(), tabu.end(), 0);
        // Perturb a bit if warm
        if (restarts % 2 == 0) {
            int pert = 4 + (rng() % 18);
            for (int p = 0; p < pert; ++p) {
                auto [u, v] = edges[rng() % M];
                int oc = col[u][v], nc = (oc + 1 + rng() % (K - 1)) % K;
                adj[oc][u] ^= (1ULL << v); adj[oc][v] ^= (1ULL << u);
                adj[nc][u] |= (1ULL << v); adj[nc][v] |= (1ULL << u);
                col[u][v] = col[v][u] = nc;
            }
        }
        long long cur_cost = total_cost(w3);
        long long run_best = cur_cost;
        if (cur_cost < global_best) { global_best = cur_cost; memcpy(best_col, col, sizeof(col)); }

        int max_it = (N <= 20) ? 60000 : 25000;
        int stale = 0;
        for (int it = 1; it <= max_it; ++it) {
            if ((it & 255) == 0 && chrono::duration<double>(chrono::steady_clock::now() - t0).count() >= max_sec) break;
            if (cur_cost == 0 && verify_zero()) {
                cerr << "🔥🔥🔥 ZERO VIOLATIONS!! N=" << N << " K=" << K << " C3=" << FORBID_C3
                     << " C5=" << FORBID_C5 << " restart=" << restarts << " it=" << it << " 🔥🔥🔥\n";
                ofstream fout(out_file);
                fout << N << " " << K << " " << FORBID_C3 << " " << FORBID_C5 << " 0\n";
                for (int i = 0; i < N; ++i)
                    for (int j = 0; j < N; ++j)
                        fout << (i == j ? -1 : col[i][j]) << (j + 1 == N ? "\n" : " ");
                return 0;
            }
            int best_idx = -1, best_c = -1, best_delta = 1e9, ties = 0;
            for (int idx = 0; idx < M; ++idx) {
                auto [u, v] = edges[idx];
                int old_c = col[u][v];
                int old_e = edge_cost(old_c, u, v, w3);
                if (old_e == 0) continue;
                for (int c = 0; c < K; ++c) {
                    if (c == old_c) continue;
                    int delta = edge_cost(c, u, v, w3) - old_e;
                    if (tabu[idx * K + c] > it && cur_cost + delta >= run_best) continue;
                    if (delta < best_delta) { best_delta = delta; best_idx = idx; best_c = c; ties = 1; }
                    else if (delta == best_delta && (int)(rng() % (++ties)) == 0) { best_idx = idx; best_c = c; }
                }
            }
            if (best_idx == -1) {
                for (int idx = 0; idx < M; ++idx) {
                    auto [u, v] = edges[idx];
                    int old_c = col[u][v];
                    int old_e = edge_cost(old_c, u, v, w3);
                    if (old_e == 0) continue;
                    for (int c = 0; c < K; ++c) if (c != old_c) {
                        int delta = edge_cost(c, u, v, w3) - old_e;
                        if (delta < best_delta) { best_delta = delta; best_idx = idx; best_c = c; }
                    }
                }
            }
            if (best_idx == -1) break;
            auto [u, v] = edges[best_idx];
            int old_c = col[u][v];
            adj[old_c][u] ^= (1ULL << v); adj[old_c][v] ^= (1ULL << u);
            adj[best_c][u] |= (1ULL << v); adj[best_c][v] |= (1ULL << u);
            col[u][v] = col[v][u] = best_c;
            cur_cost += best_delta;
            tabu[best_idx * K + old_c] = it + 6 + (rng() % 18);
            if (cur_cost < run_best) {
                run_best = cur_cost; stale = 0;
                if (cur_cost < global_best) {
                    global_best = cur_cost;
                    memcpy(best_col, col, sizeof(col));
                    cerr << "  [WARM_TABU N=" << N << " K=" << K << " C3=" << FORBID_C3
                         << "] BEST=" << global_best << " restart=" << restarts << " it=" << it << "\n";
                }
            } else {
                stale++;
                if (stale > 2500) break;
            }
        }
    }
    // Always dump best near-miss for SAT-repair!
    ofstream fout(out_file + ".best");
    fout << N << " " << K << " " << FORBID_C3 << " " << FORBID_C5 << " " << global_best << "\n";
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j)
            fout << (i == j ? -1 : best_col[i][j]) << (j + 1 == N ? "\n" : " ");
    cerr << "DONE_WARM N=" << N << " K=" << K << " C3=" << FORBID_C3 << " C5=" << FORBID_C5
         << " restarts=" << restarts << " global_best=" << global_best << "\n";
    return 0;
}
