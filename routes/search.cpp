// Bounded witness search, independent of the replay and its certificate file.
#include <bitset>
#include <cstdlib>
#include <iostream>

constexpr int n = 18, layers = 16, size_lift = n * layers;
using Set = std::bitset<size_lift>;
Set neighbours[size_lift];
int chosen[size_lift];
int nodes = 0;

void extend(Set candidates, int depth) {
    if (depth > n) {
        for (int i = 0; i < depth; ++i)
            std::cout << chosen[i] << (i + 1 == depth ? '\n' : ' ');
        std::exit(0);
    }
    if (++nodes > 5000000) {
        std::cerr << "inconclusive: node limit\n";
        std::exit(3);
    }
    int order[size_lift], count = 0, colours = 0;
    Set remaining = candidates;
    while (remaining.any()) {
        ++colours;
        Set independent = remaining;
        while (independent.any()) {
            int v = 0;
            while (!independent[v]) ++v;
            remaining.reset(v);
            independent.reset(v);
            independent &= ~neighbours[v];
            if (colours + depth > n) order[count++] = v;
        }
    }
    while (count) {
        int v = order[--count];
        chosen[depth] = v;
        extend(candidates & neighbours[v], depth+1);
        candidates.reset(v);
    }
}

int main() {
    int a[n][n], header;
    for (int i = 0; i < 5; ++i)
        if (!(std::cin >> header)) return 2;
    for (int x = 0; x < n; ++x)
        for (int y = 0; y < n; ++y)
            if (!(std::cin >> a[x][y]) || (x == y ? a[x][y] != -1 :
                    (a[x][y] < 0 || a[x][y] >= 4))) return 2;
    for (int i = 0; i < size_lift; ++i)
        for (int j = 0; j < size_lift; ++j) {
            int x = i / layers, y = j / layers, d = (i ^ j) % layers;
            if (x == y) {
                neighbours[i][j] = i != j;
                continue;
            }
            bool edge = !(d >> a[x][y] & 1);
            for (int z = 0; z < n; ++z)
                if (a[x][z] == a[y][z] && (d >> a[x][z] & 1))
                    edge = true;
            neighbours[i][j] = edge;
        }
    Set remaining;
    remaining.set();
    for (int x = 0; x < n; ++x) {
        chosen[0] = x * layers;
        extend(remaining & neighbours[chosen[0]], 1);
        for (int a = 0; a < layers; ++a) remaining.reset(x*layers+a);
    }
    return 3;
}
