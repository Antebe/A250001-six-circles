// For each arrangement in data/arr_N.txt: list curves c such that T-c is a connected
// (N-1)-arrangement contained in data/nonreal_{N-1}.txt  -> T is non-circularizable.
#include "arrlib.h"
struct Circ { double x, y, r; };
#include "circmap.h"
#include "sub.h"
int main(int argc, char** argv) {
    int N = atoi(argv[1]);
    vector<string> pc; { char fn[64]; sprintf(fn, "data/arr_%d.txt", N - 1); ifstream in(fn); string s; while (in >> s) pc.push_back(s); }
    set<string> bad; { char fn[64]; sprintf(fn, "data/nonreal_%d.txt", N - 1); ifstream in(fn); int a, b; while (in >> a >> b) bad.insert(pc[b]); }
    char fn[64]; sprintf(fn, "data/arr_%d.txt", N); ifstream in(fn); string s; int id = 0, cnt = 0;
    while (in >> s) {
        Map T = from_code(str_code(s));
        for (int c = 0; c < N; c++) {
            vector<int> xc, nv; Map R = remove_curve_x(T, c, xc, nv);
            vector<int> cc; if (!mapconnected(R) || curves(R, cc) != N - 1) continue;
            if (bad.count(code_str(canonical(R, false).code))) { printf("%d %d\n", N, id); cnt++; break; }
        }
        id++;
    }
    fprintf(stderr, "n=%d: %d of %d arrangements contain a non-circularizable %d-subarrangement\n", N, cnt, id, N - 1);
}
