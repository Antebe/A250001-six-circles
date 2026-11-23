// For each arrangement in data/arr_N.txt print its automorphism group acting on faces.
// Output line: F A  then A groups of: o p_0 ... p_{F-1}   (o=1 orientation preserving, 0 reversing)
#include "arrlib.h"
static void labeling(const Map& m, int s, int o, vector<int>& vlab, vector<int>& ref) {
    vector<int> order; vlab.assign(m.V, -1); ref.assign(m.V, 0);
    vlab[s >> 2] = 0; ref[s >> 2] = s & 3; order.push_back(s >> 2);
    for (size_t q = 0; q < order.size(); q++) { int v = order[q];
        for (int j = 0; j < 4; j++) { int t = m.tw[4*v + ((ref[v] + o*j + 8) & 3)], w = t >> 2;
            if (vlab[w] < 0) { vlab[w] = order.size(); ref[w] = t & 3; order.push_back(w); } } }
}
int main(int argc, char** argv) {
    int N = atoi(argv[1]); char fn[64]; sprintf(fn, "data/arr_%d.txt", N);
    ifstream in(fn); string s;
    while (in >> s) {
        Map m = from_code(str_code(s));
        Canon c = canonical(m, true);
        if (code_str(c.code) != s) { fprintf(stderr, "not canonical!\n"); return 1; }
        vector<int> fs; int F; vector<int> fd = face_of_dart(m, fs, F);
        printf("%d %zu", F, c.autos.size());
        auto [s0, o0] = c.autos[0];
        vector<int> l0, r0; labeling(m, s0, o0, l0, r0);
        for (auto [s1, o1] : c.autos) {
            vector<int> l1, r1; labeling(m, s1, o1, l1, r1);
            vector<int> inv1(m.V); for (int v = 0; v < m.V; v++) inv1[l1[v]] = v;
            vector<int> fp(F, -1);
            for (int v = 0; v < m.V; v++) { int w = inv1[l0[v]];
                for (int j = 0; j < 4; j++) {
                    int d = 4*v + ((r0[v] + o0*j + 8) & 3), e = 4*w + ((r1[w] + o1*j + 8) & 3);
                    int img = (o0 == o1) ? fd[e] : fd[m.tw[e]];
                    if (fp[fd[d]] >= 0 && fp[fd[d]] != img) { fprintf(stderr, "inconsistent face map\n"); return 1; }
                    fp[fd[d]] = img; } }
            printf(" %d", o0 == o1 ? 1 : 0); for (int f : fp) printf(" %d", f);
        }
        printf("\n");
    }
}
