#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <set>
#include <string>

constexpr int n = 18, layers = 16, vertices = n * layers;
int graph[n][n];
unsigned mask[vertices][vertices];

void check(bool valid, const char* message) {
    if (!valid) {
        std::cerr << "VIOLATION: " << message << '\n';
        std::exit(10);
    }
}

int main(int argc, char** argv) {
    std::ifstream input("martini.txt");
    std::string header;
    std::getline(input, header);
    check(header == "18 4 1 1 0", "shape");
    for (auto& row : graph)
        for (auto& entry : row)
            check(bool(input >> entry), "matrix");
    for (int x = 0; x < n; ++x)
        for (int y = 0; y < n; ++y) {
            int c = graph[x][y];
            check(c == graph[y][x], "symmetry");
            check(x == y ? c == -1 : (0 <= c && c < 4), "edge");
        }

    for (int i = 0; i < vertices; ++i)
        for (int j = 0; j < vertices; ++j) {
            int x = i / layers, y = j / layers, d = (i ^ j) % layers;
            if (x == y) {
                mask[i][j] = d;
                continue;
            }
            int c = graph[x][y];
            mask[i][j] = (1u << c) & ~d;
            for (int z = 0; z < n; ++z)
                if (graph[x][z] == graph[y][z])
                    mask[i][j] |= d & (1u << graph[x][z]);
        }
    for (int i = 0; i < vertices; ++i)
        for (int j = 0; j < i; ++j)
            for (int k = 0; k < j; ++k)
                check(!(mask[i][j] & mask[j][k] & mask[k][i]), "triangle");

    std::ifstream witness("witness.txt");
    std::array<int, 19> clique;
    for (int& v : clique)
        check(bool(witness >> v) && 0 <= v && v < vertices, "clique vertex");
    if (argc == 2 && std::string(argv[1]) == "--bad")
        clique[1] = 49;
    for (int i = 0; i < 19; ++i)
        for (int j = 0; j < i; ++j)
            check(mask[clique[i]][clique[j]], "missing edge");
    std::cout << "{\"clique\":[";
    for (int i = 0; i < 19; ++i)
        std::cout << (i ? "," : "") << clique[i];
    std::cout << "],\"matchings\":[";
    for (int d = 1; d < layers; ++d) {
        std::set<int> used;
        std::cout << (d == 1 ? "[" : ",[");
        for (int y = 0; y < n; ++y) {
            int x;
            check(bool(witness >> x) && 0 <= x && x < n, "matching endpoint");
            check(used.insert(x).second, "repeated endpoint");
            for (int a = 0; a < layers; ++a)
                check(!mask[layers*x+a][layers*y+(a^d)], "compatible matched pair");
            std::cout << (y ? "," : "") << x;
        }
        std::cout << "]";
    }
    std::cout << "]}\n";
    if (argc == 2 && std::string(argv[1]) == "--self-test")
        std::cout << "CONTROL_OK\n";
}
