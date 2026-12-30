// ineq.cpp -- the linear inequalities between the angles of an arrangement that follow from triples and quadruples of circles
// (spherical triangles for Krupp triples, hyperbolic triangles for NonKrupp triples, compact hyperbolic tetrahedra for Krupp quadruples).
// Output per arrangement: "A tag", then lines "K|N|Q const  i j coef  i j coef ..." meaning  const + sum coef*theta_ij > 0.
// theta_ij = angle (in units of pi) of the lens (inside i) and (inside j).  Mode "codes": inside = the side that does not contain face 0.
// Mode "seqs": labels and insides of the drawing.
#include "ops.h"
using namespace std;
static vector<string> read_lines(const char* fn) { vector<string> v; ifstream f(fn); string s; while (getline(f, s)) if (!s.empty()) v.push_back(s); return v; }

static string ineqs(const AMap& m, const Info& I, const vector<int>& label, const vector<int>& inbit) {
    string out; int n = I.n; char buf[64];
    auto in = [&](int f, int c) { return ((I.side[f] >> c) & 1) == inbit[c] ? 1 : 0; };
    auto term = [&](string& s, int a, int b, int sa, int sb, int sign, int& cst) {      // sign * angle(a,b in the region with sides sa, sb)
        int la = label[a], lb = label[b]; if (la > lb) swap(la, lb);
        if (sa == sb) { snprintf(buf, sizeof buf, " %d %d %d", la, lb, sign); }
        else { cst += sign; snprintf(buf, sizeof buf, " %d %d %d", la, lb, -sign); }
        s += buf;
    };
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) for (int c = b + 1; c < n; c++) if (I.cross[a][b] && I.cross[a][c] && I.cross[b][c]) {
        int mask = 0; for (int f = 0; f < I.F; f++) mask |= 1 << (in(f, a) | (in(f, b) << 1) | (in(f, c) << 2));
        if (mask == 255) {
            for (int s = 0; s < 8; s++) { int sa = s & 1, sb = (s >> 1) & 1, sc = (s >> 2) & 1; int cst = -1; string t; term(t, a, b, sa, sb, 1, cst); term(t, a, c, sa, sc, 1, cst); term(t, b, c, sb, sc, 1, cst); out += "K " + to_string(cst) + t + "\n"; }
        } else {
            int miss = -1; for (int s = 0; s < 8; s++) if (!((mask >> s) & 1)) miss = s;
            int s = 7 - miss, sa = s & 1, sb = (s >> 1) & 1, sc = (s >> 2) & 1; int cst = 1; string t; term(t, a, b, sa, sb, -1, cst); term(t, a, c, sa, sc, -1, cst); term(t, b, c, sb, sc, -1, cst); out += "N " + to_string(cst) + t + "\n";
        }
    }
    for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) for (int c = b + 1; c < n; c++) for (int d = c + 1; d < n; d++) {
        int q[4] = {a, b, c, d}; bool ok = true;
        for (int i = 0; i < 4 && ok; i++) for (int j = i + 1; j < 4; j++) if (!I.cross[q[i]][q[j]]) ok = false;
        if (!ok) continue;
        if (!(I.krupp[a][b][c] && I.krupp[a][b][d] && I.krupp[a][c][d] && I.krupp[b][c][d])) continue;
        int mask = 0; for (int f = 0; f < I.F; f++) mask |= 1 << (in(f, a) | (in(f, b) << 1) | (in(f, c) << 2) | (in(f, d) << 3));
        if (__builtin_popcount(mask) != 14) { fprintf(stderr, "quadruple with %d combinations\n", __builtin_popcount(mask)); exit(1); }
        int t0 = -1; for (int s = 0; s < 16; s++) if (!((mask >> s) & 1)) { t0 = s; break; }
        if (((mask >> (15 - t0)) & 1)) { fprintf(stderr, "missing combinations not opposite\n"); exit(1); }
        int sd[4]; for (int i = 0; i < 4; i++) sd[i] = (t0 >> i) & 1;
        static const int cyc[3][4] = {{0, 1, 2, 3}, {0, 1, 3, 2}, {0, 2, 1, 3}};
        for (auto& cy : cyc) { int cst = 2; string t; for (int e = 0; e < 4; e++) { int u = cy[e], v = cy[(e + 1) % 4]; term(t, q[u], q[v], sd[u], sd[v], -1, cst); } out += "Q " + to_string(cst) + t + "\n"; }
    }
    return out;
}

int main(int argc, char** argv) {
    string cmd = argv[1];
    if (cmd == "codes") {       // codes file, [index file]
        auto L = read_lines(argv[2]); vector<int> todo; if (argc > 3) for (auto& s : read_lines(argv[3])) todo.push_back(atoi(s.c_str())); else { todo.resize(L.size()); iota(todo.begin(), todo.end(), 0); }
        vector<string> out(todo.size());
        #pragma omp parallel for schedule(dynamic, 64)
        for (long k = 0; k < (long)todo.size(); k++) {
            AMap m; parse_code(L[todo[k]], m); Info I = analyse(m); vector<int> label(I.n), inbit(I.n, 1); iota(label.begin(), label.end(), 0);
            string pr = "P"; for (int a = 0; a < I.n; a++) for (int b = a + 1; b < I.n; b++) if (I.cross[a][b]) pr += " " + to_string(a) + " " + to_string(b);
            out[k] = "A " + to_string(todo[k]) + "\n" + pr + "\n" + ineqs(m, I, label, inbit);
        }
        for (auto& s : out) fputs(s.c_str(), stdout);
    } else {                    // seqs: lines "tag;n;seq" on stdin
        string line;
        while (getline(cin, line)) {
            vector<string> f; { stringstream ss(line); string t; while (getline(ss, t, ';')) f.push_back(t); }
            int n = atoi(f[1].c_str()); vector<vector<pair<int, int>>> seq; AMap m; parse_seq(f[2], seq); if (!from_sequences(seq, m) || !check_arrangement(m, n).empty()) { printf("A %s BAD\n", f[0].c_str()); continue; }
            Info I = analyse(m);
            map<array<int, 3>, int> vid; int V = 0;
            auto vkey = [](int a, int b, int t) { int i = min(a, b), j = max(a, b); int which = (a == i) ? t : 1 - t; return array<int, 3>{i, j, which}; };
            for (int a = 0; a < n; a++) for (auto& tk : seq[a]) { auto k = vkey(a, tk.first, tk.second); if (!vid.count(k)) vid[k] = V++; }
            vector<int> label(I.n, -1), inbit(I.n, -1);
            for (int a = 0; a < n; a++) { auto& tk = seq[a][0]; auto k = vkey(a, tk.first, tk.second); int v = vid[k]; bool small = (a == k[0]); int pos = (k[2] == 0) ? (small ? 1 : 0) : (small ? 0 : 1); int d = 4 * v + pos; label[I.cid[d]] = a; inbit[I.cid[d]] = (I.side[I.fid[d]] >> I.cid[d]) & 1; }
            printf("A %s\n%s", f[0].c_str(), ineqs(m, I, label, inbit).c_str());
        }
    }
    return 0;
}
