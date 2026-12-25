#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

// Independent C++17 verifier for K_18 odd-girth-7 4-coloring and C_5-free blow-ups K_72, K_144.
// Uses direct explicit simple-cycle enumeration (independent of matrix-trace verification in verify.py).

static bool has_c3_or_c5(int N, int K, const vector<vector<int>>& mat, bool check_c3, bool check_c5, string& witness) {
    for (int c = 0; c < K; ++c) {
        vector<vector<int>> adj(N);
        vector<vector<char>> has(N, vector<char>(N, 0));
        for (int u = 0; u < N; ++u) {
            for (int v = u + 1; v < N; ++v) {
                if (mat[u][v] == c) {
                    adj[u].push_back(v);
                    adj[v].push_back(u);
                    has[u][v] = has[v][u] = 1;
                }
            }
        }
        if (check_c3) {
            for (int u = 0; u < N; ++u)
                for (int v : adj[u]) if (v > u)
                    for (int w : adj[v]) if (w > v && has[u][w]) {
                        witness = "C3 color " + to_string(c) + ": (" + to_string(u) + "," + to_string(v) + "," + to_string(w) + ")";
                        return true;
                    }
        }
        if (check_c5) {
            for (int u = 0; u < N; ++u) {
                for (int a : adj[u]) if (a > u) {
                    for (int e : adj[u]) if (e > a) {
                        for (int b : adj[a]) if (b > u && b != e) {
                            for (int d : adj[b]) if (d > u && d != a && d != e && has[d][e]) {
                                witness = "C5 color " + to_string(c) + ": (" + to_string(u) + "," + to_string(a) + "," +
                                          to_string(b) + "," + to_string(d) + "," + to_string(e) + ")";
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    return false;
}

static vector<vector<int>> lex_blowup(const vector<vector<int>>& outer, int Ko,
                                      const vector<vector<int>>& inner) {
    int N1 = outer.size(), N2 = inner.size();
    int N = N1 * N2;
    vector<vector<int>> mat(N, vector<int>(N, -1));
    for (int x1 = 0; x1 < N1; ++x1)
        for (int y1 = 0; y1 < N2; ++y1)
            for (int x2 = 0; x2 < N1; ++x2)
                for (int y2 = 0; y2 < N2; ++y2) {
                    int u = x1 * N2 + y1, v = x2 * N2 + y2;
                    if (u >= v) continue;
                    int c = (x1 == x2) ? (Ko + inner[y1][y2]) : outer[x1][x2];
                    mat[u][v] = mat[v][u] = c;
                }
    return mat;
}

int main() {
    ifstream fin("data/k18_og7_4col.txt");
    if (!fin) { cerr << "Failed to open data/k18_og7_4col.txt\n"; return 1; }
    int N, K, c3, c5, cost;
    fin >> N >> K >> c3 >> c5 >> cost;
    if (N != 18 || K != 4) { cerr << "Unexpected dimensions\n"; return 1; }
    vector<vector<int>> m18(N, vector<int>(N));
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j) fin >> m18[i][j];

    for (int i = 0; i < N; ++i) {
        if (m18[i][i] != -1) { cerr << "Bad diag\n"; return 1; }
        for (int j = i + 1; j < N; ++j) {
            if (m18[i][j] != m18[j][i] || m18[i][j] < 0 || m18[i][j] >= K) {
                cerr << "Invalid entry\n"; return 1;
            }
        }
    }

    string wit;
    if (has_c3_or_c5(18, 4, m18, true, true, wit)) {
        cerr << "FAIL K_18: " << wit << "\n"; return 1;
    }
    cout << "[CPP OK] K_18 (4 colors): 0 monochromatic C_3 and 0 monochromatic C_5 (odd girth >= 7) -> R_4({C_3, C_5}) >= 19\n";

    // Build K_4 (1-color C_5-free) and K_72 = K_18 * K_4 (5-color C_5-free)
    vector<vector<int>> m4(4, vector<int>(4, 0));
    for (int i = 0; i < 4; ++i) m4[i][i] = -1;
    auto m72 = lex_blowup(m18, 4, m4);
    if (has_c3_or_c5(72, 5, m72, false, true, wit)) {
        cerr << "FAIL K_72: " << wit << "\n"; return 1;
    }
    cout << "[CPP OK] K_72 (5 colors): 0 monochromatic C_5 -> R_5(C_5) >= 73 (blow-up consequence; matches Boza 2026)\n";

    // Build K_8 (2-color C_5-free) and K_144 = K_18 * K_8 (6-color C_5-free)
    vector<vector<int>> m8(8, vector<int>(8, -1));
    for (int i = 0; i < 8; ++i)
        for (int j = i + 1; j < 8; ++j)
            m8[i][j] = m8[j][i] = ((i / 4 == j / 4) ? 0 : 1);
    auto m144 = lex_blowup(m18, 4, m8);
    if (has_c3_or_c5(144, 6, m144, false, true, wit)) {
        cerr << "FAIL K_144: " << wit << "\n"; return 1;
    }
    cout << "[CPP OK] K_144 (6 colors): 0 monochromatic C_5 -> R_6(C_5) >= 145 (blow-up consequence; matches Boza 2026)\n";

    // Negative control: flip edge (0, 1) of K_18
    bool caught = false;
    for (int nc = 0; nc < 4; ++nc) {
        if (nc == m18[0][1]) continue;
        auto mb = m18;
        mb[0][1] = mb[1][0] = nc;
        if (has_c3_or_c5(18, 4, mb, true, true, wit)) {
            cout << "[CPP OK] Negative control K_18 (flip (0,1) -> " << nc << "): caught " << wit << "\n";
            caught = true;
            break;
        }
    }
    if (!caught) { cerr << "Negative control failed!\n"; return 1; }
    cout << "CPP INDEPENDENT VERIFICATION PASSED.\n";
    return 0;
}
