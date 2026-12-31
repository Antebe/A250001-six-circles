// flow2.cpp -- a separate implementation of all motion rules of section 6 of the paper: shrink, inward, outward (as in ops.h) and
// pencil (turn C towards A about their crossings), pivot (turn C about two of its vertices), parallel motion, edge pivot.
// modes:  sets arr6 arr5 indexfile      -> for each listed arrangement the target sets of all instances ("idx rule where : targets"), duplicates removed
//            where: c = the circle that moves; side = 0: the side with the face to the left of dart 0; at, edge, edges = numbers of crossings / darts of the code
//         control arr6 arr5 undrawnfile -> every arrangement NOT in the file is tested: is there an instance all of whose targets are in the file?
#include "ops.h"
using namespace std;
static vector<string> read_lines(const char* fn) { vector<string> v; ifstream f(fn); string s; while (getline(f, s)) if (!s.empty()) v.push_back(s); return v; }
static unordered_map<string, int> H6, H5;
static const set<int> BAD5 = {331, 356, 487, 648};
static const int NONE = -9;

static int target(const Ev& e, int n) {
    if (e.connected) {
        string why = check_arrangement(e.m, n); if (!why.empty()) { fprintf(stderr, "invalid result (%s)\n", why.c_str()); exit(1); }
        auto it = H6.find(hexs(canon(e.m).code)); if (it == H6.end()) { fprintf(stderr, "result not in the list\n"); exit(1); }
        return it->second;
    }
    int tot = e.freec; bool bad = false;
    for (size_t i = 0; i < e.comps.size(); i++) {
        tot += e.ncv[i]; string why = check_arrangement(e.comps[i], e.ncv[i]); if (!why.empty()) { fprintf(stderr, "invalid component\n"); exit(1); }
        if (e.ncv[i] == 5) { auto it = H5.find(hexs(canon(e.comps[i]).code)); if (it == H5.end()) { fprintf(stderr, "component not in the list\n"); exit(1); } if (BAD5.count(it->second)) bad = true; }
    }
    if (tot != n) { fprintf(stderr, "curves lost\n"); exit(1); }
    return bad ? -2 : -1;
}

struct Instance { char rule; vector<int> t; string w; };
static string S(int x) { return to_string(x); }

static vector<Instance> all_instances(const AMap& m, const Info& I) {
    vector<Instance> R; int n = I.n, V = m.V;
    // the three global / one-circle motions of ops.h
    for (auto& in : instances(m, I)) { Instance q; q.rule = in.rule; q.w = in.rule == 'S' ? "c=" + S(in.curve) + ";side=" + S(in.sidebit) : string("-"); for (auto& e : in.ev) q.t.push_back(target(e, n)); R.push_back(q); }
    // face events, computed once
    vector<int> faceEv(I.F, NONE);
    for (int f = 0; f < I.F; f++) { if (I.fsize[f] == 3) faceEv[f] = target(ev_flip(m, I.fd[f][0]), n); else if (I.fsize[f] == 2) faceEv[f] = target(ev_collapse(m, I.fd[f][0]), n); }
    vector<vector<int>> faceCurves(I.F); for (int f = 0; f < I.F; f++) for (int x : I.fd[f]) faceCurves[f].push_back(I.cid[x]);
    auto faceHas = [&](int f, int c) { for (int k : faceCurves[f]) if (k == c) return true; return false; };
    // digons of pairs
    bool digon[8][8]; memset(digon, 0, sizeof digon);
    for (int f = 0; f < I.F; f++) if (I.fsize[f] == 2) { int a = faceCurves[f][0], b = faceCurves[f][1]; digon[a][b] = digon[b][a] = true; }
    vector<int> vbit(V);      // side bits at a vertex: the bits of a face around it, for the curves that do not pass through it
    for (int v = 0; v < V; v++) vbit[v] = I.side[I.fid[4 * v]];
    for (int c = 0; c < n; c++) {
        // the edges of C
        int d0 = -1; for (int d = 0; d < 4 * V; d++) if (I.cid[d] == c && I.fwd[d]) { d0 = d; break; }
        vector<int> xs; { int x = d0; do { xs.push_back(x); x = opp(m.e[x]); } while (x != d0); }
        int L = (int)xs.size();
        // per edge and side (0 = left of the forward dart, 1 = right): face, flip/collapse target, creation targets
        vector<array<int, 2>> fc(L); vector<array<vector<int>, 2>> cr(L); vector<array<int, 2>> fa(L);
        for (int k = 0; k < L; k++) for (int s = 0; s < 2; s++) {
            int x = s == 0 ? xs[k] : m.e[xs[k]]; int f = I.fid[x]; fa[k][s] = f; fc[k][s] = faceEv[f];
            for (int z : I.fd[f]) { int D = I.cid[z]; if (D != c && !I.cross[c][D]) cr[k][s].push_back(target(ev_create(m, x, z), n)); }
        }
        int bitL = (I.side[fa[0][0]] >> c) & 1;                       // side bit of the left faces
        auto add = [&](Instance& q, int k, int s, bool withFC) { if (withFC && fc[k][s] != NONE) q.t.push_back(fc[k][s]); for (int t : cr[k][s]) q.t.push_back(t); };
        // vertices and whole circles off C, by side
        bool offV[2] = {false, false}, offC[2] = {false, false};
        for (int v = 0; v < V; v++) if (I.cid[4 * v] != c && I.cid[4 * v + 1] != c) offV[(((vbit[v] >> c) & 1) == bitL) ? 0 : 1] = true;
        vector<int> anyDart(n, -1); for (int d = 0; d < 4 * V; d++) if (anyDart[I.cid[d]] < 0) anyDart[I.cid[d]] = d;
        for (int D = 0; D < n; D++) if (D != c && !I.cross[c][D]) offC[((((I.side[I.fid[anyDart[D]]] >> c) & 1) == bitL) ? 0 : 1)] = true;
        // ---- pencil: turn C towards A about their two crossings, through the double sector W ----
        for (int A = 0; A < n; A++) if (A != c && I.cross[c][A]) for (int dl = 0; dl < 2; dl++) {
            auto inW = [&](int bits) { return ((((bits >> c) ^ (bits >> A)) & 1) == (dl == 0 ? 1 : 0)); };
            bool trig = false;
            for (int v = 0; v < V && !trig; v++) { int a = I.cid[4 * v], b = I.cid[4 * v + 1]; if (a != c && b != c && a != A && b != A && inW(vbit[v])) trig = true; }
            for (int D = 0; D < n && !trig; D++) if (D != c && D != A && !I.cross[c][D] && !I.cross[A][D] && inW(I.side[I.fid[anyDart[D]]])) trig = true;
            if (!trig) continue;
            Instance q; q.rule = 'P'; q.w = "c=" + S(c) + ";towards=" + S(A) + ";sector=" + S(dl);
            for (int k = 0; k < L; k++) { int s = inW(I.side[fa[k][0]]) ? 0 : 1; if (!inW(I.side[fa[k][s]])) { fprintf(stderr, "pencil: no side in W\n"); exit(1); } add(q, k, s, !faceHas(fa[k][s], A)); }
            R.push_back(q);
        }
        // ---- pivot: turn C about two of its vertices p (on A) and q (on B), A != B, no digon of C with A or B ----
        for (int s0 = 0; s0 < L; s0++) for (int t0 = s0 + 1; t0 < L; t0++) {
            int A = I.cid[rot(xs[s0], 1)], B = I.cid[rot(xs[t0], 1)];
            if (A == B || digon[c][A] || digon[c][B]) continue;
            for (int dl = 0; dl < 2; dl++) {
                Instance q; q.rule = 'V'; q.w = "c=" + S(c) + ";at=" + S(xs[s0] >> 2) + "+" + S(xs[t0] >> 2) + ";turn=" + S(dl);
                for (int k = 0; k < L; k++) { bool arc1 = (k >= s0 && k < t0); int s = arc1 ? dl : 1 - dl; add(q, k, s, true); }
                R.push_back(q);
            }
        }
        // ---- parallel motion: a point of the edge e1 at infinity, C moves to the side X ----
        for (int e1 = 0; e1 < L; e1++) for (int s = 0; s < 2; s++) {
            if (!offV[s] && !offC[s]) continue;
            Instance q; q.rule = 'L'; q.w = "c=" + S(c) + ";edge=" + S(xs[e1]) + ";side=" + S(s);
            for (int k = 0; k < L; k++) add(q, k, s, k != e1);
            R.push_back(q);
        }
        // ---- edge pivot: turn C about points of the edges e1, e2 ----
        if (offV[0] || offV[1] || offC[0] || offC[1])
        for (int e1 = 0; e1 < L; e1++) for (int e2 = e1; e2 < L; e2++) for (int dl = 0; dl < 2; dl++) {
            Instance q; q.rule = 'E'; q.w = "c=" + S(c) + ";edges=" + S(xs[e1]) + "+" + S(xs[e2]) + ";turn=" + S(dl);
            for (int k = 0; k < L; k++) {
                if (k == e1 || k == e2) { add(q, k, 0, false); add(q, k, 1, false); continue; }
                bool arcA = (k > e1 && k < e2); add(q, k, arcA ? dl : 1 - dl, true);
            }
            R.push_back(q);
        }
    }
    for (auto& q : R) { sort(q.t.begin(), q.t.end()); q.t.erase(unique(q.t.begin(), q.t.end()), q.t.end()); }
    return R;
}

int main(int argc, char** argv) {
    string cmd = argv[1];
    auto L6 = read_lines(argv[2]), L5 = read_lines(argv[3]);
    vector<AMap> M6(L6.size());
    { vector<string> hx(L6.size());
      #pragma omp parallel for schedule(dynamic, 512)
      for (long i = 0; i < (long)L6.size(); i++) { parse_code(L6[i], M6[i]); hx[i] = hexs(canon(M6[i]).code); }
      for (size_t i = 0; i < L6.size(); i++) H6[hx[i]] = (int)i; }
    for (size_t i = 0; i < L5.size(); i++) { AMap m; parse_code(L5[i], m); H5[hexs(canon(m).code)] = (int)i; }
    vector<int> lst; for (auto& s : read_lines(argv[4])) lst.push_back(atoi(s.c_str()));
    if (cmd == "sets") {
        vector<string> out(lst.size());
        #pragma omp parallel for schedule(dynamic, 16)
        for (long k = 0; k < (long)lst.size(); k++) {
            const AMap& m = M6[lst[k]]; Info I = analyse(m); auto R = all_instances(m, I); set<pair<char, vector<int>>> seen; string s;
            for (auto& q : R) {
                if (!q.t.empty() && q.t.front() == -1) continue;                  // contains a result that is drawable for sure (sorted: -2 < -1 < indices)
                if (find(q.t.begin(), q.t.end(), -1) != q.t.end()) continue;
                vector<int> t(q.t);                                         // -2: a result that is not connected and contains an undrawable arrangement of five circles
                if (!seen.insert({q.rule, t}).second) continue;
                s += to_string(lst[k]) + " " + q.rule + " " + q.w + " :"; for (int x : t) s += " " + to_string(x); s += "\n";
            }
            out[k] = s;
        }
        for (auto& s : out) fputs(s.c_str(), stdout);
    } else if (cmd == "control") {
        vector<char> U(L6.size(), 0); for (int i : lst) U[i] = 1;
        vector<string> out(L6.size()); long ninst = 0;
        #pragma omp parallel for schedule(dynamic, 64) reduction(+:ninst)
        for (long i = 0; i < (long)L6.size(); i++) {
            if (U[i]) continue;
            const AMap& m = M6[i]; Info I = analyse(m); auto R = all_instances(m, I); ninst += (long)R.size();
            for (auto& q : R) { bool dead = true; for (int x : q.t) if (x == -1 || (x >= 0 && !U[x])) { dead = false; break; } if (dead) { out[i] += to_string(i) + " excluded by rule " + q.rule + "\n"; break; } }
        }
        long bad = 0; for (auto& s : out) if (!s.empty()) { fputs(s.c_str(), stdout); bad++; }
        printf("control: %ld instances on arrangements outside the list, %ld arrangements excluded\n", ninst, bad);
    }
    return 0;
}
