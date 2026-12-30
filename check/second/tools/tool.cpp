// tool.cpp -- canonical forms, automorphisms, orbits of faces, sub-arrangements
#include "amap.h"
using namespace std;

static vector<string> read_lines(const char* fn) { vector<string> v; ifstream f(fn); string s; while (getline(f, s)) if (!s.empty()) v.push_back(s); return v; }

int main(int argc, char** argv) {
    string cmd = argc > 1 ? argv[1] : "";
    if (cmd == "codes") {              // codes file, n -> per line: hex, |Aut|, |Aut+|, V, F, orbits of faces under Aut, orbits under Aut+, check
        auto lines = read_lines(argv[2]); int n = atoi(argv[3]);
        vector<string> out(lines.size());
        #pragma omp parallel for schedule(dynamic, 256)
        for (long i = 0; i < (long)lines.size(); i++) {
            AMap m; if (!parse_code(lines[i], m)) { out[i] = "BADCODE"; continue; }
            string why = check_arrangement(m, n); Canon C = canon(m);
            vector<vector<int>> P; vector<char> O; automorphisms(m, C, P, O);
            vector<int> fid; int F = faces(m, fid); UF u(F), up(F); int np = 0;
            for (size_t a = 0; a < P.size(); a++) { auto fp = face_perm(m, fid, F, P[a], O[a]); for (int f = 0; f < F; f++) { u.u(f, fp[f]); if (O[a]) up.u(f, fp[f]); } np += O[a]; }
            int orb = 0, orbp = 0; for (int f = 0; f < F; f++) { orb += u.f(f) == f; orbp += up.f(f) == f; }
            char buf[256]; snprintf(buf, sizeof buf, " %zu %d %d %d %d %d %s", P.size(), np, m.V, F, orb, orbp, why.empty() ? "ok" : why.c_str());
            out[i] = hexs(C.code) + buf;
        }
        for (auto& s : out) puts(s.c_str());
    } else if (cmd == "seqs") {        // sequence file (idx;n;src;name;seq) -> idx;src;name;hex or reason
        auto lines = read_lines(argv[2]); vector<string> out(lines.size());
        #pragma omp parallel for schedule(dynamic, 256)
        for (long i = 0; i < (long)lines.size(); i++) {
            vector<string> f; { stringstream ss(lines[i]); string t; while (getline(ss, t, ';')) f.push_back(t); }
            string head = f[0] + ";" + f[2] + ";" + f[3] + ";";
            if (f.size() < 5 || f[4].compare(0, 4, "FAIL") == 0) { out[i] = head + "FAIL"; continue; }
            int n = atoi(f[1].c_str()); vector<vector<pair<int, int>>> seq; AMap m;
            if (!parse_seq(f[4], seq) || (int)seq.size() != n || !from_sequences(seq, m)) { out[i] = head + "BADSEQ"; continue; }
            string why = check_arrangement(m, n); if (!why.empty()) { out[i] = head + "NOTARR " + why; continue; }
            out[i] = head + hexs(canon(m).code);
        }
        for (auto& s : out) puts(s.c_str());
    } else if (cmd == "auts") {        // codes file -> for each map: "M index V F nAut" then per automorphism: "A pres fp[0..F-1]"; and "S f size" lines are not needed
        auto lines = read_lines(argv[2]);
        for (size_t i = 0; i < lines.size(); i++) {
            AMap m; parse_code(lines[i], m); Canon C = canon(m); vector<vector<int>> P; vector<char> O; automorphisms(m, C, P, O);
            vector<int> fid; int F = faces(m, fid);
            printf("M %zu %d %d %zu\n", i, m.V, F, P.size());
            for (size_t a = 0; a < P.size(); a++) { auto fp = face_perm(m, fid, F, P[a], O[a]); printf("A %d", (int)O[a]); for (int f = 0; f < F; f++) printf(" %d", fp[f]); puts(""); }
        }
    } else if (cmd == "sub") {         // codes file of n curves, n -> per line: for each removed curve the hex code of the rest, or '-' if the rest is not connected with n-1 curves
        auto lines = read_lines(argv[2]); int n = atoi(argv[3]); vector<string> out(lines.size());
        #pragma omp parallel for schedule(dynamic, 256)
        for (long i = 0; i < (long)lines.size(); i++) {
            AMap m; parse_code(lines[i], m); vector<int> cid; int nc = curves(m, cid); string s;
            for (int c = 0; c < nc; c++) {
                vector<char> alive(m.V); for (int v = 0; v < m.V; v++) alive[v] = (cid[4 * v] != c && cid[4 * v + 1] != c);
                vector<AMap> comps; vector<int> ncv; int fc; components(m, alive, comps, ncv, &fc);
                if (comps.size() == 1 && ncv[0] == n - 1) { string why = check_arrangement(comps[0], n - 1); s += (why.empty() ? hexs(canon(comps[0]).code) : string("INVALID")); }
                else s += "-";
                s += (c + 1 < nc ? " " : "");
            }
            out[i] = s;
        }
        for (auto& s : out) puts(s.c_str());
    } else { fprintf(stderr, "usage: tool codes|seqs|auts|sub ...\n"); return 1; }
    return 0;
}
