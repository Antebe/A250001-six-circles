// Flow-based non-circularizability propagation (generalising Felsner-Scheucher
// Thms 16/19).  Realize T on the unit sphere, circle k = plane P_k ∩ S.
// Scaling all planes by t (t up = outward, t down = inward) the isomorphism
// class changes only at events:
//   outward: flip of a triangle whose triple is Krupp, or collapse of a digon
//            (or vanishing of an isolated circle - impossible as first event
//             in a connected arrangement)
//   inward : flip of a triangle whose triple is NonKrupp, or creation of a digon
//            between two non-crossing circles bounding a common face
// and unless T is a great-pseudocircle arrangement some event happens.
// Hence  T circularizable  =>  some outward successor circularizable  and
//                              some inward successor circularizable.
// usage: flow N   reads data/arr_N.txt, status files; writes data/flow_nonreal_N.txt
#include "arrlib.h"
struct Circ { double x, y, r; };
#include "circmap.h"
#include "sub.h"

static Map keep_curves(const Map& m, const vector<int>& keep) {  // restrict to curves in keep
    vector<int> cid; curves(m, cid);
    Map r = m; for (int c = 0; c < (int)keep.size(); c++) ;
    // remove all other curves one by one (indices are stable via cid of original)
    vector<int> nv(m.V, -1); int V = 0;
    vector<char> kp(32, 0); for (int c : keep) kp[c] = 1;
    for (int v = 0; v < m.V; v++) if (kp[cid[4 * v]] && kp[cid[4 * v + 1]]) nv[v] = V++;
    Map o; o.V = V; o.tw.assign(4 * V, -1);
    for (int v = 0; v < m.V; v++) if (nv[v] >= 0) for (int j = 0; j < 4; j++) {
        int t = m.tw[4 * v + j];
        while (nv[t >> 2] < 0) t = m.tw[opp(t)];
        o.tw[4 * nv[v] + j] = 4 * nv[t >> 2] + (t & 3);
    }
    return o;
}

// remove vertices marked dead (renumber)
static Map compact(const Map& m, const vector<char>& dead) {
    vector<int> nv(m.V, -1); int V = 0;
    for (int v = 0; v < m.V; v++) if (!dead[v]) nv[v] = V++;
    Map o; o.V = V; o.tw.assign(4 * V, -1);
    for (int v = 0; v < m.V; v++) if (!dead[v]) for (int j = 0; j < 4; j++) {
        int t = m.tw[4 * v + j];
        if (t < 0 || dead[t >> 2]) { fprintf(stderr, "compact: dangling\n"); exit(1); }
        o.tw[4 * nv[v] + j] = 4 * nv[t >> 2] + (t & 3);
    }
    return o;
}

// triangle flip of face given by a dart d on it (face of size 3)
static Map tri_flip(const Map& m, int d0) {
    Map r = m;
    int ds[3]; ds[0] = d0; ds[1] = cwd(m.tw[ds[0]]); ds[2] = cwd(m.tw[ds[1]]);
    // edge i goes from vertex of ds[i] (u) to vertex of tw[ds[i]] (w) along one curve
    int newtw[3][4];
    for (int i = 0; i < 3; i++) {
        int uint_ = ds[i], wint = m.tw[ds[i]];
        int uext = opp(uint_), wext = opp(wint);
        int U = m.tw[uext], W = m.tw[wext];      // outside neighbours
        newtw[i][0] = uext; newtw[i][1] = wext;  // new internal edge
        newtw[i][2] = uint_; newtw[i][3] = W;    // u_int <-> beyond w
        (void)U;
        r.tw[uext] = wext; r.tw[wext] = uext;
        r.tw[uint_] = W; r.tw[W] = uint_;
        r.tw[wint] = U; r.tw[U] = wint;
    }
    return r;
}

// digon collapse: face of size 2 given by dart d
static Map digon_collapse(const Map& m, int d) {
    int e = cwd(m.tw[d]);           // other dart of the digon
    int u = d >> 2, v = e >> 2;     // d: u->v along curve A ; e: v->u along curve B
    Map r = m;
    // curve A: dart d at u goes to v; continue: before u is tw[opp(d)], after v is tw[opp(tw[d])]
    int a1 = m.tw[opp(d)], a2 = m.tw[opp(m.tw[d])];
    int b1 = m.tw[opp(e)], b2 = m.tw[opp(m.tw[e])];
    vector<char> dead(m.V, 0); dead[u] = dead[v] = 1;
    if ((a1 >> 2) == u || (a1 >> 2) == v || (b1 >> 2) == u || (b1 >> 2) == v) {
        // a curve consisting only of u,v: it becomes isolated -> caller handles via curve count
    }
    r.tw[a1] = a2; r.tw[a2] = a1;
    r.tw[b1] = b2; r.tw[b2] = b1;
    // degenerate: a1 at u or v means curve A had only vertices u,v
    if (dead[a1 >> 2] || dead[b1 >> 2]) { Map z; z.V = -1; return z; }
    return compact(r, dead);
}

// digon creation: darts d1 (curve a) and d2 (curve b) on the same face (face on left)
static Map digon_create(const Map& m, int d1, int d2) {
    Map r = m; int V = m.V; r.V = V + 2; r.tw.resize(4 * (V + 2), -1);
    int u = V, v = V + 1;
    // slots: 0 east (b, towards r/v side), 1 north, 2 west, 3 south
    int t1 = m.tw[d1], t2 = m.tw[d2];
    auto link = [&](int x, int y) { r.tw[x] = y; r.tw[y] = x; };
    link(d2, 4 * v + 0);          // r -> v (east of v)
    link(4 * v + 2, 4 * u + 0);   // v west <-> u east (b edge)
    link(4 * u + 2, t2);          // u west -> s
    link(d1, 4 * u + 3);          // p -> u south
    link(4 * u + 1, 4 * v + 1);   // a edge above b
    link(4 * v + 3, t1);          // v south -> q
    return r;
}

struct Status {
    unordered_map<string, int> idx6, idx5;
    vector<char> st6;              // 0 unknown, 1 realizable, 2 non-circularizable
    set<string> nc5;
};

// classify an arrangement (possibly disconnected / fewer curves) given the map; returns 0/1/2
// isolated curves (no vertices) are invisible in the map: they never matter.
static int classify(Status& S, const Map& m, int N, int* id6) {
    *id6 = -1;
    if (m.V == 0) return 1;
    // components of the map
    vector<int> comp(m.V, -1); int C = 0;
    for (int s = 0; s < m.V; s++) if (comp[s] < 0) {
        vector<int> st{s}; comp[s] = C;
        while (!st.empty()) { int x = st.back(); st.pop_back();
            for (int j = 0; j < 4; j++) { int w = m.tw[4 * x + j] >> 2; if (comp[w] < 0) { comp[w] = C; st.push_back(w); } } }
        C++;
    }
    int res = 1;
    for (int c = 0; c < C; c++) {
        vector<char> dead(m.V); for (int v = 0; v < m.V; v++) dead[v] = comp[v] != c;
        Map q = compact(m, dead);
        vector<int> cid; int k = curves(q, cid);
        if (k <= 4) continue;
        string code = code_str(canonical(q, false).code);
        if (k == 5) { if (S.nc5.count(code)) return 2; continue; }
        auto it = S.idx6.find(code);
        if (it == S.idx6.end()) { fprintf(stderr, "classify: 6-arrangement not found!\n"); exit(1); }
        *id6 = it->second;
        int s = S.st6[it->second];
        if (s == 2) return 2;
        if (s == 0) res = 0;
    }
    return res;
}

int main(int argc, char** argv) {
    int N = 6;
    Status S;
    vector<string> codes;
    { ifstream in("data/arr_6.txt"); string s; while (in >> s) { S.idx6[s] = codes.size(); codes.push_back(s); } }
    vector<string> c5; { ifstream in("data/arr_5.txt"); string s; while (in >> s) c5.push_back(s); }
    { ifstream in("data/nonreal_5.txt"); int a, b; while (in >> a >> b) S.nc5.insert(c5[b]); }
    S.st6.assign(codes.size(), 0);
    { ifstream in("data/verified_6.txt"); string ln; while (getline(in, ln)) if (!ln.empty()) S.st6[atoi(ln.c_str())] = 1; }
    long nnc = 0;
    for (const char* f : {"data/inherit_6.txt", "data/external_nonreal_6.txt", "data/angle_nonreal_6.txt", "data/lorentz_nonreal_6.txt", "data/aux_nonreal_6.txt", "data/hyp_nonreal_6.txt", (argc > 1 && string(argv[1]) == "test") ? "data/flow_nonreal_6.txt" : "/dev/null"}) {
        ifstream in(f); string ln; while (getline(in, ln)) { if (ln.empty()) continue; stringstream ss(ln); int a, b; ss >> a >> b;
            if (S.st6[b] == 1) { fprintf(stderr, "conflict %d\n", b); return 1; } S.st6[b] = 2; }
    }
    for (auto x : S.st6) nnc += (x == 2);
    bool test = argc > 1 && string(argv[1]) == "test";
    vector<int> und;
    size_t stride = getenv("STRIDE") ? atoi(getenv("STRIDE")) : 20, offset = getenv("OFFSET") ? atoi(getenv("OFFSET")) : 0;   // test: every stride-th realized arrangement
    if (test) { for (size_t i = 0; i < codes.size(); i++) if (S.st6[i] == 1 && i % stride == offset) und.push_back(i); }
    else for (size_t i = 0; i < codes.size(); i++) if (S.st6[i] == 0) und.push_back(i);
    fprintf(stderr, "start: realizable %ld, non-circ %ld, undecided %zu\n",
            (long)count(S.st6.begin(), S.st6.end(), 1), nnc, und.size());
    // successor lists
    struct Succ { int st; int id; };
    vector<vector<Succ>> outs(und.size()), ins(und.size());
    vector<vector<vector<Succ>>> shr(und.size());   // per (circle, side) successor list
    vector<char> great(und.size(), 0);
    long ncap = 0;   // pencil-rule instances that only the cap trigger admits (CAPTRIG)
    long nflat = 0, nflat0 = 0;   // flattening-rule instances, and those with no possible first event (FLAT)
    long nflat3 = 0, nflat30 = 0; // the same for the three-digon variant (FLAT3)
    for (size_t ui = 0; ui < und.size(); ui++) {
        Map T = from_code(str_code(codes[und[ui]]));
        vector<int> cid; curves(T, cid);
        vector<int> fs; int F; vector<int> fd = face_of_dart(T, fs, F);
        // crossing pairs
        vector<vector<int>> cr(N, vector<int>(N, 0));
        for (int v = 0; v < T.V; v++) cr[cid[4 * v]][cid[4 * v + 1]] = cr[cid[4 * v + 1]][cid[4 * v]] = 1;
        // Krupp status of crossing triples
        map<int, int> krupp;
        bool allK = true, inter = true;
        for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) if (!cr[a][b]) inter = false;
        for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) for (int c = b + 1; c < N; c++) {
            if (!(cr[a][b] && cr[b][c] && cr[a][c])) continue;
            Map q = keep_curves(T, {a, b, c});
            vector<int> qs; int QF; face_of_dart(q, qs, QF);
            bool K = all_of(qs.begin(), qs.end(), [](int x) { return x == 3; });
            krupp[a * 64 + b * 8 + c] = K; if (!K) allK = false;
        }
        // ---- single-circle shrink flows ----
        {
            vector<int> lst;  // successor results per dart computed lazily below
            for (int C = 0; C < N; C++) {
                bool crossesAny = false; for (int k = 0; k < N; k++) if (k != C && cr[C][k]) crossesAny = true;
                if (!crossesAny) continue;
                // side of each face wrt C
                vector<int> side(F, -1); side[fd[0]] = 0; vector<int> st{fd[0]};
                while (!st.empty()) { int f = st.back(); st.pop_back();
                    for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f && cid[d] != C) { int g = fd[T.tw[d]]; if (side[g] < 0) { side[g] = side[f]; st.push_back(g); } } }
                for (int f = 0; f < F; f++) if (side[f] < 0) side[f] = 1;
                for (int sd = 0; sd < 2; sd++) {
                    vector<Succ> L;
                    vector<char> sf(F, 0);
                    for (int d = 0; d < 4 * T.V; d++) {
                        int f = fd[d]; if (side[f] != sd || sf[f]) continue;
                        // does face f have an edge on C?
                        bool onC = false; int x = d; do { if (cid[x] == C) onC = true; x = cwd(T.tw[x]); } while (x != d);
                        if (!onC) continue; sf[f] = 1;
                        int id; int sres;
                        if (fs[f] == 3) { Map r = tri_flip(T, d); sres = classify(S, r, N, &id); L.push_back({sres, id}); }
                        else if (fs[f] == 2) {
                            Map r = digon_collapse(T, d); id = -1;
                            if (r.V < 0) { int A = cid[d], B = cid[cwd(T.tw[d])];
                                int cntA = 0; for (int v = 0; v < T.V; v++) if (cid[4*v] == A || cid[4*v+1] == A) cntA++;
                                int iso = (cntA == 2) ? A : B; vector<int> xc, nv; Map R = remove_curve_x(T, iso, xc, nv); sres = classify(S, R, N, &id); }
                            else sres = classify(S, r, N, &id);
                            L.push_back({sres, id});
                        }
                    }
                    // digon creation with circles lying on side sd and not crossing C
                    for (int D = 0; D < N; D++) {
                        if (D == C || cr[C][D]) continue;
                        int dd = -1; for (int d = 0; d < 4 * T.V; d++) if (cid[d] == D) { dd = d; break; }
                        if (dd < 0 || side[fd[dd]] != sd) continue;
                        for (int f = 0; f < F; f++) { if (side[f] != sd) continue;
                            vector<int> DC, DD; for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f) { if (cid[d] == C) DC.push_back(d); if (cid[d] == D) DD.push_back(d); }
                            for (int d1 : DC) for (int d2 : DD) { for (int o = 0; o < 2; o++) {
                                Map r = o ? digon_create(T, d2, d1) : digon_create(T, d1, d2);
                                if (!check_arr(r, N)) { fprintf(stderr, "bad creation\n"); exit(1); }
                                int id; int sres = classify(S, r, N, &id); L.push_back({sres, id}); } }
                        }
                    }
                    shr[ui].push_back(L);
                    if (L.empty()) shr[ui].back().push_back({2, -1}), shr[ui].back().clear();  // keep empty = immediate contradiction
                }
            }
        }
        // ---- pencil rotation rule: rotate C about its two crossings with A towards A ----
        if (!getenv("NOPENCIL")) {
            // side of each face w.r.t. each curve
            vector<vector<int>> side(N, vector<int>(F, -1));
            for (int k = 0; k < N; k++) {
                side[k][fd[0]] = 0; vector<int> st{fd[0]};
                while (!st.empty()) { int f = st.back(); st.pop_back();
                    for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f && cid[d] != k) { int g = fd[T.tw[d]]; if (side[k][g] < 0) { side[k][g] = side[k][f]; st.push_back(g); } } }
                for (int f = 0; f < F; f++) if (side[k][f] < 0) side[k][f] = 1;
            }
            auto inReg = [&](int f, int C, int A, int par) { return (side[C][f] ^ side[A][f]) == par; };
            for (int C = 0; C < N; C++) for (int A = 0; A < N; A++) {
                if (C == A || !cr[C][A]) continue;
                for (int par = 0; par < 2; par++) {
                    // trigger: an interior vertex of the region (vertex on neither C nor A, all 4 faces in region)
                    bool trig = false;
                    for (int v = 0; v < T.V && !trig; v++) {
                        int a = cid[4 * v], b = cid[4 * v + 1]; if (a == C || a == A || b == C || b == A) continue;
                        if (inReg(fd[4 * v], C, A, par)) trig = true;
                    }
                    // or a whole circle (no crossing with C or A) lying in the region
                    for (int D = 0; D < N && !trig; D++) { if (D == C || D == A || cr[D][C] || cr[D][A]) continue;
                        int dd = -1; for (int d = 0; d < 4 * T.V; d++) if (cid[d] == D) { dd = d; break; }
                        if (dd >= 0 && inReg(fd[dd], C, A, par)) trig = true; }
                    // CAPTRIG: or an empty cap, a digon face of the region other than a C-A lune.  Its arc on the third circle D stays at a positive
                    // distance from A (D-A digon), or its two ends would have to meet at a transversal crossing of D and A (D-C digon); in both cases
                    // the rotation cannot reach A without an event.  (A digon of two other circles has interior vertices: covered above.)
                    if (!trig && getenv("CAPTRIG")) for (int d = 0; d < 4 * T.V && !trig; d++) {
                        int f = fd[d]; if (fs[f] != 2 || !inReg(f, C, A, par)) continue;
                        int a = cid[d], b = cid[cwd(T.tw[d])];
                        if ((a == C || a == A) && (b == C || b == A)) continue;
                        trig = true; ncap++; }
                    if (!trig) continue;
                    vector<Succ> L;
                    vector<char> sf(F, 0);
                    for (int d = 0; d < 4 * T.V; d++) {
                        int f = fd[d]; if (sf[f] || !inReg(f, C, A, par)) continue;
                        bool onC = false, onA = false; int x = d; do { if (cid[x] == C) onC = true; if (cid[x] == A) onA = true; x = cwd(T.tw[x]); } while (x != d);
                        if (!onC) continue; sf[f] = 1;
                        int id; int sres;
                        if (fs[f] == 3) {
                            if (onA) continue;   // opposite vertex lies on A: cannot be passed before the end
                            // a dart of this triangle on C, flip
                            Map r = tri_flip(T, d); sres = classify(S, r, N, &id); L.push_back({sres, id});
                        } else if (fs[f] == 2) {
                            if (onA) continue;   // the C-A digon itself is not an event
                            Map r = digon_collapse(T, d); id = -1;
                            if (r.V < 0) { int A1 = cid[d], B1 = cid[cwd(T.tw[d])];
                                int cntA = 0; for (int v = 0; v < T.V; v++) if (cid[4*v] == A1 || cid[4*v+1] == A1) cntA++;
                                int iso = (cntA == 2) ? A1 : B1; vector<int> xc, nv; Map R = remove_curve_x(T, iso, xc, nv); sres = classify(S, R, N, &id); }
                            else sres = classify(S, r, N, &id);
                            L.push_back({sres, id});
                        }
                    }
                    for (int D = 0; D < N; D++) {
                        if (D == C || cr[C][D]) continue;
                        for (int f = 0; f < F; f++) { if (!inReg(f, C, A, par)) continue;
                            vector<int> DC, DD; for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f) { if (cid[d] == C) DC.push_back(d); if (cid[d] == D) DD.push_back(d); }
                            for (int d1 : DC) for (int d2 : DD) for (int o = 0; o < 2; o++) {
                                Map r = o ? digon_create(T, d2, d1) : digon_create(T, d1, d2);
                                if (!check_arr(r, N)) continue;
                                int id; int sres = classify(S, r, N, &id); L.push_back({sres, id}); } }
                    }
                    shr[ui].push_back(L);
                }
            }
        }
        // ---- pivot rule: rotate C in the pencil through two of its vertices p (on A) and q (on B), A != B ----
        if (getenv("PIVOT")) {
            vector<vector<int>> side(N, vector<int>(F, -1));
            for (int k = 0; k < N; k++) {
                side[k][fd[0]] = 0; vector<int> st{fd[0]};
                while (!st.empty()) { int f = st.back(); st.pop_back();
                    for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f && cid[d] != k) { int g = fd[T.tw[d]]; if (side[k][g] < 0) { side[k][g] = side[k][f]; st.push_back(g); } } }
                for (int f = 0; f < F; f++) if (side[k][f] < 0) side[k][f] = 1;
            }
            for (int C = 0; C < N; C++) {
                // darts along C in order
                int d0 = -1; for (int d = 0; d < 4 * T.V; d++) if (cid[d] == C) { d0 = d; break; }
                vector<int> darts; { int d = d0; do { darts.push_back(d); d = opp(T.tw[d]); } while (d != d0); }
                int m = darts.size();
                vector<int> other(m);   // other circle at the tail vertex of each dart
                for (int i = 0; i < m; i++) { int v = darts[i] >> 2; other[i] = cid[4 * v] == C ? cid[4 * v + 1] : cid[4 * v]; }
                // circles having a digon with C
                set<int> digWith;
                for (int d : darts) for (int dd : {d, T.tw[d]}) if (fs[fd[dd]] == 2) { int e = cwd(T.tw[dd]); digWith.insert(cid[e] == C ? cid[dd] : cid[e]); }
                // cached successor lists per face adjacent to C
                map<int, vector<Succ>> cache;
                auto faceEvents = [&](int f) -> vector<Succ>& {
                    auto it = cache.find(f); if (it != cache.end()) return it->second;
                    vector<Succ> L; int dC = -1;
                    for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f && cid[d] == C) { dC = d; break; }
                    int id, sres;
                    if (fs[f] == 3) { Map r = tri_flip(T, dC); sres = classify(S, r, N, &id); L.push_back({sres, id}); }
                    else if (fs[f] == 2) {
                        Map r = digon_collapse(T, dC); id = -1;
                        if (r.V < 0) { int A1 = cid[dC], B1 = cid[cwd(T.tw[dC])];
                            int cntA = 0; for (int v = 0; v < T.V; v++) if (cid[4*v] == A1 || cid[4*v+1] == A1) cntA++;
                            int iso = (cntA == 2) ? A1 : B1; vector<int> xc, nv; Map R = remove_curve_x(T, iso, xc, nv); sres = classify(S, R, N, &id); }
                        else sres = classify(S, r, N, &id);
                        L.push_back({sres, id});
                    }
                    for (int D = 0; D < N; D++) { if (D == C || cr[C][D]) continue;
                        vector<int> DC, DD; for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f) { if (cid[d] == C) DC.push_back(d); if (cid[d] == D) DD.push_back(d); }
                        for (int d1 : DC) for (int d2 : DD) for (int o = 0; o < 2; o++) {
                            Map r = o ? digon_create(T, d2, d1) : digon_create(T, d1, d2);
                            if (!check_arr(r, N)) continue;
                            int id2; int s2 = classify(S, r, N, &id2); L.push_back({s2, id2}); } }
                    return cache[f] = L;
                };
                for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) {
                    int A = other[i], B = other[j];
                    if (A == B || digWith.count(A) || digWith.count(B)) continue;
                    for (int X = 0; X < 2; X++) {
                        set<int> faces;
                        for (int k = 0; k < m; k++) {
                            bool arc1 = (k >= i && k < j);
                            int want = arc1 ? X : 1 - X;
                            int d = darts[k];
                            for (int dd : {d, T.tw[d]}) if (side[C][fd[dd]] == want) faces.insert(fd[dd]);
                        }
                        vector<Succ> L;
                        for (int f : faces) { auto& E = faceEvents(f);
                            // a digon face adjacent to C is a C-D digon; D is not A or B here
                            L.insert(L.end(), E.begin(), E.end()); }
                        shr[ui].push_back(L);
                    }
                }
            }
        }
        // ---- parabolic and hyperbolic pencil rules ----
        if (getenv("PARA") || getenv("HYPER")) {
            vector<vector<int>> side(N, vector<int>(F, -1));
            for (int k = 0; k < N; k++) {
                side[k][fd[0]] = 0; vector<int> st{fd[0]};
                while (!st.empty()) { int f = st.back(); st.pop_back();
                    for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f && cid[d] != k) { int g = fd[T.tw[d]]; if (side[k][g] < 0) { side[k][g] = side[k][f]; st.push_back(g); } } }
                for (int f = 0; f < F; f++) if (side[k][f] < 0) side[k][f] = 1;
            }
            map<pair<int,int>, vector<Succ>> cache;   // (C, face) -> events incident to C in face (excl. nothing)
            auto faceEvents = [&](int C, int f, int exclDigon, int exclCreate) -> vector<Succ> {
                vector<Succ> L; int dC = -1;
                for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f && cid[d] == C) { dC = d; break; }
                if (dC < 0) return L;
                int id, sres;
                if (fs[f] == 3) { Map r = tri_flip(T, dC); sres = classify(S, r, N, &id); L.push_back({sres, id}); }
                else if (fs[f] == 2) {
                    int e = cwd(T.tw[dC]); int O = cid[e] == C ? cid[dC] : cid[e];
                    if (O != exclDigon) {
                        Map r = digon_collapse(T, dC); id = -1;
                        if (r.V < 0) { int A1 = cid[dC], B1 = cid[e];
                            int cntA = 0; for (int v = 0; v < T.V; v++) if (cid[4*v] == A1 || cid[4*v+1] == A1) cntA++;
                            int iso = (cntA == 2) ? A1 : B1; vector<int> xc, nv; Map R = remove_curve_x(T, iso, xc, nv); sres = classify(S, R, N, &id); }
                        else sres = classify(S, r, N, &id);
                        L.push_back({sres, id});
                    }
                }
                for (int D = 0; D < N; D++) { if (D == C || D == exclCreate || cr[C][D]) continue;
                    vector<int> DC, DD; for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f) { if (cid[d] == C) DC.push_back(d); if (cid[d] == D) DD.push_back(d); }
                    for (int d1 : DC) for (int d2 : DD) for (int o = 0; o < 2; o++) {
                        Map r = o ? digon_create(T, d2, d1) : digon_create(T, d1, d2);
                        if (!check_arr(r, N)) continue;
                        int id2; int s2 = classify(S, r, N, &id2); L.push_back({s2, id2}); } }
                return L;
            };
            auto facesAdj = [&](int C) { set<int> r; for (int d = 0; d < 4 * T.V; d++) if (cid[d] == C) r.insert(fd[d]); return r; };
            if (getenv("PARA")) for (int C = 0; C < N; C++) {
                set<int> adj = facesAdj(C);
                for (int X = 0; X < 2; X++) {
                    // trigger: a vertex not on C on side X, or a circle wholly on side X
                    bool trig = false;
                    for (int v = 0; v < T.V && !trig; v++) { if (cid[4*v] == C || cid[4*v+1] == C) continue; if (side[C][fd[4*v]] == X) trig = true; }
                    for (int D = 0; D < N && !trig; D++) { if (D == C || cr[C][D]) continue; int dd = -1; for (int d = 0; d < 4 * T.V; d++) if (cid[d] == D) { dd = d; break; } if (dd >= 0 && side[C][fd[dd]] == X) trig = true; }
                    if (!trig) continue;
                    // circles A with a C-A digon on side X
                    set<int> dA;
                    for (int f : adj) if (side[C][f] == X && fs[f] == 2) { int dC = -1; for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f && cid[d] == C) { dC = d; break; }
                        int e = cwd(T.tw[dC]); dA.insert(cid[e] == C ? cid[dC] : cid[e]); }
                    for (int A : dA) {
                        vector<Succ> L;
                        for (int f : adj) if (side[C][f] == X) { auto E = faceEvents(C, f, A, -1); L.insert(L.end(), E.begin(), E.end()); }
                        shr[ui].push_back(L);
                    }
                }
            }
            if (getenv("HYPER")) for (int C = 0; C < N; C++) for (int D = 0; D < N; D++) {
                if (C == D || cr[C][D]) continue;
                int dD = -1, dC = -1; for (int d = 0; d < 4 * T.V; d++) { if (cid[d] == D && dD < 0) dD = d; if (cid[d] == C && dC < 0) dC = d; }
                if (dD < 0 || dC < 0) continue;
                int sC = side[C][fd[dD]], sD = side[D][fd[dC]];   // side of C containing D, side of D containing C
                auto inReg = [&](int f) { return side[C][f] == sC && side[D][f] == sD; };
                bool trig = false;
                for (int v = 0; v < T.V && !trig; v++) { int a = cid[4*v], b = cid[4*v+1]; if (a == C || b == C || a == D || b == D) continue; if (inReg(fd[4*v])) trig = true; }
                for (int E = 0; E < N && !trig; E++) { if (E == C || E == D || cr[C][E] || cr[D][E]) continue; int dd = -1; for (int d = 0; d < 4 * T.V; d++) if (cid[d] == E) { dd = d; break; } if (dd >= 0 && inReg(fd[dd])) trig = true; }
                if (!trig) continue;
                vector<Succ> L;
                for (int f : facesAdj(C)) if (inReg(f)) { auto E = faceEvents(C, f, -1, D); L.insert(L.end(), E.begin(), E.end()); }
                shr[ui].push_back(L);
            }
        }
        // ---- edge-pinned rules: pencils through interior points of edges of C ----
        if (getenv("EDGEPIN") || getenv("EDGEPIVOT")) {
            vector<vector<int>> side(N, vector<int>(F, -1));
            for (int k = 0; k < N; k++) {
                side[k][fd[0]] = 0; vector<int> st{fd[0]};
                while (!st.empty()) { int f = st.back(); st.pop_back();
                    for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f && cid[d] != k) { int g = fd[T.tw[d]]; if (side[k][g] < 0) { side[k][g] = side[k][f]; st.push_back(g); } } }
                for (int f = 0; f < F; f++) if (side[k][f] < 0) side[k][f] = 1;
            }
            for (int C = 0; C < N; C++) {
                bool crossesAny = false; for (int k = 0; k < N; k++) if (k != C && cr[C][k]) crossesAny = true;
                if (!crossesAny) continue;
                int d0 = -1; for (int d = 0; d < 4 * T.V; d++) if (cid[d] == C) { d0 = d; break; }
                vector<int> darts; { int d = d0; do { darts.push_back(d); d = opp(T.tw[d]); } while (d != d0); }
                int m = darts.size();
                // per edge k (dart darts[k]) and per side: events (flip / collapse / creations) of the face on that side
                // flips & collapses are attached to the edge (the face's C-edge); creations to (edge, face)
                vector<array<vector<Succ>, 2>> fc(m), cre(m);
                for (int k = 0; k < m; k++) for (int dd : {darts[k], T.tw[darts[k]]}) {
                    int f = fd[dd], sd = side[C][f];
                    int id, sres;
                    if (fs[f] == 3) { Map r = tri_flip(T, dd); sres = classify(S, r, N, &id); fc[k][sd].push_back({sres, id}); }
                    else if (fs[f] == 2) {
                        Map r = digon_collapse(T, dd); id = -1;
                        if (r.V < 0) { int A1 = cid[dd], B1 = cid[cwd(T.tw[dd])];
                            int cntA = 0; for (int v = 0; v < T.V; v++) if (cid[4*v] == A1 || cid[4*v+1] == A1) cntA++;
                            int iso = (cntA == 2) ? A1 : B1; vector<int> xc, nv; Map R = remove_curve_x(T, iso, xc, nv); sres = classify(S, R, N, &id); }
                        else sres = classify(S, r, N, &id);
                        fc[k][sd].push_back({sres, id});
                    }
                    for (int D = 0; D < N; D++) { if (D == C || cr[C][D]) continue;
                        for (int e = 0; e < 4 * T.V; e++) if (fd[e] == f && cid[e] == D) for (int o = 0; o < 2; o++) {
                            Map r = o ? digon_create(T, e, dd) : digon_create(T, dd, e);
                            if (!check_arr(r, N)) continue;
                            int id2; int s2 = classify(S, r, N, &id2); cre[k][sd].push_back({s2, id2}); } }
                }
                // vertices / whole circles strictly on a side (trigger for the parabolic version)
                bool sideHas[2] = {false, false};
                for (int v = 0; v < T.V; v++) { if (cid[4*v] == C || cid[4*v+1] == C) continue; sideHas[side[C][fd[4*v]]] = true; }
                for (int D = 0; D < N; D++) { if (D == C || cr[C][D]) continue; int dd = -1; for (int d = 0; d < 4 * T.V; d++) if (cid[d] == D) { dd = d; break; } if (dd >= 0) sideHas[side[C][fd[dd]]] = true; }
                if (getenv("EDGEPIN")) for (int X = 0; X < 2; X++) { if (!sideHas[X]) continue;
                    for (int e1 = 0; e1 < m; e1++) {
                        vector<Succ> L;
                        for (int k = 0; k < m; k++) { if (k != e1) L.insert(L.end(), fc[k][X].begin(), fc[k][X].end()); L.insert(L.end(), cre[k][X].begin(), cre[k][X].end()); }
                        shr[ui].push_back(L);
                    } }
                // C turns about two points of its own edges, a full turn if nothing happens:  it passes every vertex and every whole circle off C.  Without any
                // of them no event is needed:  arrangement 267, five disjoint circles in a row that all cross C, is such a case (found by "flow test" on 26 December)
                if (getenv("EDGEPIVOT") && (sideHas[0] || sideHas[1])) for (int X = 0; X < 2; X++) for (int e1 = 0; e1 < m; e1++) for (int e2 = e1; e2 < m; e2++) {
                    // arc1: edges strictly between e1 and e2 (forward); arc2: the rest except e1,e2
                    vector<Succ> L;
                    for (int k = 0; k < m; k++) {
                        if (k == e1 || k == e2) { for (int sd = 0; sd < 2; sd++) L.insert(L.end(), cre[k][sd].begin(), cre[k][sd].end()); continue; }
                        bool arc1 = (k > e1 && k < e2);
                        int want = arc1 ? X : 1 - X;
                        L.insert(L.end(), fc[k][want].begin(), fc[k][want].end());
                        L.insert(L.end(), cre[k][want].begin(), cre[k][want].end());
                    }
                    shr[ui].push_back(L);
                }
            }
        }
        // ---- grassfire flows: all caps (sides sigma_k) shrink by the same angle ----
        if (getenv("GRASS")) {
            vector<vector<int>> side(N, vector<int>(F, -1));
            for (int k = 0; k < N; k++) {
                side[k][fd[0]] = 0; vector<int> st{fd[0]};
                while (!st.empty()) { int f = st.back(); st.pop_back();
                    for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f && cid[d] != k) { int g = fd[T.tw[d]]; if (side[k][g] < 0) { side[k][g] = side[k][f]; st.push_back(g); } } }
                for (int f = 0; f < F; f++) if (side[k][f] < 0) side[k][f] = 1;
            }
            // successors of every triangle / digon face (computed once)
            vector<int> fdart(F, -1); for (int d = 0; d < 4 * T.V; d++) if (fdart[fd[d]] < 0) fdart[fd[d]] = d;
            vector<vector<Succ>> fsucc(F);
            vector<vector<int>> fcirc(F);
            for (int f = 0; f < F; f++) {
                int d = fdart[f]; { int x = d; do { fcirc[f].push_back(cid[x]); x = cwd(T.tw[x]); } while (x != d); }
                int id, sres;
                if (fs[f] == 3) { Map r = tri_flip(T, d); sres = classify(S, r, N, &id); fsucc[f].push_back({sres, id}); }
                else if (fs[f] == 2) {
                    Map r = digon_collapse(T, d); id = -1;
                    if (r.V < 0) { int A1 = cid[d], B1 = cid[cwd(T.tw[d])];
                        int cntA = 0; for (int v = 0; v < T.V; v++) if (cid[4*v] == A1 || cid[4*v+1] == A1) cntA++;
                        int iso = (cntA == 2) ? A1 : B1; vector<int> xc, nv; Map R = remove_curve_x(T, iso, xc, nv); sres = classify(S, R, N, &id); }
                    else sres = classify(S, r, N, &id);
                    fsucc[f].push_back({sres, id});
                }
            }
            for (int mask = 0; mask < (1 << N); mask++) {
                vector<Succ> L;
                for (int f = 0; f < F; f++) {
                    if (fs[f] == 3) { bool inAny = false; for (int c : fcirc[f]) if (side[c][f] == ((mask >> c) & 1)) inAny = true;
                        if (inAny) L.insert(L.end(), fsucc[f].begin(), fsucc[f].end()); }
                    else if (fs[f] == 2) { bool inBoth = true; for (int c : fcirc[f]) if (side[c][f] != ((mask >> c) & 1)) inBoth = false;
                        if (inBoth) L.insert(L.end(), fsucc[f].begin(), fsucc[f].end()); }
                }
                // creations: non-crossing pairs whose caps cover the sphere (complements disjoint) grow together
                for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) {
                    if (cr[a][b]) continue;
                    int da = -1, db = -1; for (int d = 0; d < 4 * T.V; d++) { if (cid[d] == a && da < 0) da = d; if (cid[d] == b && db < 0) db = d; }
                    if (da < 0 || db < 0) continue;
                    bool bInA = side[a][fd[db]] == ((mask >> a) & 1), aInB = side[b][fd[da]] == ((mask >> b) & 1);
                    if (!(bInA && aInB)) continue;
                    for (int f = 0; f < F; f++) {
                        if (side[a][f] != ((mask >> a) & 1) || side[b][f] != ((mask >> b) & 1)) continue;
                        vector<int> DA, DB; for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f) { if (cid[d] == a) DA.push_back(d); if (cid[d] == b) DB.push_back(d); }
                        for (int d1 : DA) for (int d2 : DB) for (int o = 0; o < 2; o++) {
                            Map r = o ? digon_create(T, d2, d1) : digon_create(T, d1, d2);
                            if (!check_arr(r, N)) continue;
                            int id2; int s2 = classify(S, r, N, &id2); L.push_back({s2, id2}); }
                    }
                }
                shr[ui].push_back(L);    // an event must occur (the smallest cap vanishes); empty list = contradiction
            }
        }
        // ---- flattening rules (FLAT): Q_t = Q + t l^2, l a plane that cuts the ball; the bodies {Q_t < 0} decrease to the flat disc in the plane l ----
        // The planes stay fixed and each Q_t is projectively a sphere.  A triple point leaves the body (Krupp -> NonKrupp) unless it lies in the
        // plane l, never enters; a chord shrinks and its digon collapses unless the line lies in l or meets l inside the ball; nothing is created.
        // With l the plane of circle k everything on C_k is frozen: no flip of a triangle with an edge on C_k, no collapse of a digon of C_k, and no
        // collapse of a digon of C_i, C_j when (i, j, k) is Krupp (the line passes through an inside point of the plane).  In the limit a pair i, j
        // crosses only if (i, j, k) is Krupp, no triple without k is Krupp and a circle that misses C_k is gone; unless T has that form already an
        // event happens, and the first one is the flip of a Krupp triangle without k or the collapse of a digon that is not frozen.
        if (getenv("FLAT")) {
            auto kr = [&](int a, int b, int c) { int t[3] = {a, b, c}; sort(t, t + 3);
                if (!(cr[t[0]][t[1]] && cr[t[1]][t[2]] && cr[t[0]][t[2]])) return false; return krupp[t[0] * 64 + t[1] * 8 + t[2]] != 0; };
            vector<int> fdart(F, -1); for (int d = 0; d < 4 * T.V; d++) if (fdart[fd[d]] < 0) fdart[fd[d]] = d;
            vector<vector<int>> fcirc(F); vector<Succ> fsucc(F, Succ{-1, -1});
            for (int f = 0; f < F; f++) { if (fs[f] > 3) continue;
                int d = fdart[f]; { int x = d; do { fcirc[f].push_back(cid[x]); x = cwd(T.tw[x]); } while (x != d); }
                int id = -1, sres;
                if (fs[f] == 3) { Map r = tri_flip(T, d); sres = classify(S, r, N, &id); }
                else { Map r = digon_collapse(T, d);
                    if (r.V < 0) { int A1 = cid[d], B1 = cid[cwd(T.tw[d])];
                        int cntA = 0; for (int v = 0; v < T.V; v++) if (cid[4*v] == A1 || cid[4*v+1] == A1) cntA++;
                        int iso = (cntA == 2) ? A1 : B1; vector<int> xc, nv; Map R = remove_curve_x(T, iso, xc, nv); sres = classify(S, R, N, &id); }
                    else sres = classify(S, r, N, &id); }
                fsucc[f] = {sres, id}; }
            vector<char> present(N, 0); for (int v = 0; v < T.V; v++) present[cid[4 * v]] = present[cid[4 * v + 1]] = 1;
            for (int k = 0; k < N; k++) { if (!present[k]) continue;
                bool terminal = true;
                for (int a = 0; a < N && terminal; a++) { if (a == k || !present[a]) continue;
                    if (!cr[a][k]) terminal = false;
                    for (int b = a + 1; b < N && terminal; b++) { if (b == k || !cr[a][b]) continue;
                        if (!kr(a, b, k)) terminal = false;
                        for (int c = b + 1; c < N && terminal; c++) if (c != k && kr(a, b, c)) terminal = false; } }
                if (terminal) continue;
                vector<Succ> L;
                for (int f = 0; f < F; f++) { if (fs[f] > 3) continue; auto& C3 = fcirc[f];
                    if (find(C3.begin(), C3.end(), k) != C3.end()) continue;
                    if (fs[f] == 3) { if (kr(C3[0], C3[1], C3[2])) L.push_back(fsucc[f]); }
                    else if (!kr(C3[0], C3[1], k)) L.push_back(fsucc[f]); }
                shr[ui].push_back(L); nflat++; if (L.empty()) nflat0++;
            }
            // FLAT3: l through one crossing point of each of three digon pairs.  A chord with an end in the plane l shrinks towards that end
            // and never vanishes, so the three digons cannot collapse; every Krupp triangle may flip and every other digon may collapse.
            // An event is certain when T has a Krupp triple (its point is not in l for a generic drawing), or when some circle C_a has no
            // pair of positions (gaps or vertices) that splits the two crossing points of every other circle on it: the circle l cuts C_a at
            // most twice, so some pair then has both points strictly on one side of l and must uncross.
            if (getenv("FLAT3")) {
                bool sure = false; for (auto& e : krupp) if (e.second) sure = true;
                for (int a = 0; a < N && !sure; a++) { if (!present[a]) continue;
                    int d0 = -1; for (int d = 0; d < 4 * T.V; d++) if (cid[d] == a) { d0 = d; break; }
                    vector<int> seq; { int d = d0; do { int v = d >> 2; seq.push_back(cid[4 * v] == a ? cid[4 * v + 1] : cid[4 * v]); d = opp(T.tw[d]); } while (d != d0); }
                    int m = seq.size(); bool can = false;                                      // positions 2i: vertex i, 2i+1: gap after vertex i
                    for (int y1 = 0; y1 < 2 * m && !can; y1++) for (int y2 = y1; y2 < 2 * m && !can; y2++) {
                        bool ok = true; vector<int> cnt1(N, 0), cnt2(N, 0), onl(N, 0);
                        for (int i = 0; i < m; i++) { int p = 2 * i;
                            if (p == y1 || p == y2) onl[seq[i]] = 1; else if (p > y1 && p < y2) cnt1[seq[i]]++; else cnt2[seq[i]]++; }
                        for (int b = 0; b < N && ok; b++) if (cnt1[b] + cnt2[b] + onl[b] > 0 && !onl[b] && !(cnt1[b] == 1 && cnt2[b] == 1)) ok = false;
                        if (ok) can = true; }
                    if (!can) sure = true; }
                if (sure) {
                    vector<int> dig, tri;
                    for (int f = 0; f < F; f++) { if (fs[f] == 2) dig.push_back(f); else if (fs[f] == 3 && kr(fcirc[f][0], fcirc[f][1], fcirc[f][2])) tri.push_back(f); }
                    int nd = dig.size();
                    auto common = [&](int x, int y, int z) { for (int c : fcirc[dig[x]]) if (find(fcirc[dig[y]].begin(), fcirc[dig[y]].end(), c) != fcirc[dig[y]].end() && find(fcirc[dig[z]].begin(), fcirc[dig[z]].end(), c) != fcirc[dig[z]].end()) return true; return false; };
                    auto emit = [&](int x, int y, int z) { vector<Succ> L; for (int f : tri) L.push_back(fsucc[f]);
                        for (int i = 0; i < nd; i++) if (i != x && i != y && i != z) L.push_back(fsucc[dig[i]]);
                        shr[ui].push_back(L); nflat3++; if (L.empty()) nflat30++; };
                    if (nd <= 2) emit(0, 1, 2);
                    else for (int x = 0; x < nd; x++) for (int y = x + 1; y < nd; y++) for (int z = y + 1; z < nd; z++) if (!common(x, y, z)) emit(x, y, z);
                }
            }
        }
        if (inter && allK) { great[ui] = 1; continue; }
        vector<char> seenf(F, 0);
        for (int d = 0; d < 4 * T.V; d++) {
            int f = fd[d]; if (seenf[f]) continue; seenf[f] = 1;
            if (fs[f] == 3) {
                int c3[3] = {cid[d], cid[cwd(T.tw[d])], cid[cwd(T.tw[cwd(T.tw[d])])]};
                sort(c3, c3 + 3);
                int K = krupp[c3[0] * 64 + c3[1] * 8 + c3[2]];
                Map r = tri_flip(T, d);
                if (!check_arr(r, N)) { fprintf(stderr, "bad flip result\n"); return 1; }
                {   // self-test: flipping the new triangle restores T
                    bool okb = false;
                    vector<int> rs; int RF; vector<int> rfd = face_of_dart(r, rs, RF);
                    for (int cand : {opp(d), r.tw[opp(d)]}) if (rs[rfd[cand]] == 3) {
                        Map back = tri_flip(r, cand);
                        if (check_arr(back, N) && canonical(back, false).code == canonical(T, false).code) okb = true; }
                    if (!okb) { fprintf(stderr, "flip self-test FAILED\n"); return 1; }
                }
                int id; int s = classify(S, r, N, &id);
                (K ? outs : ins)[ui].push_back({s, id});
            } else if (fs[f] == 2) {
                Map r = digon_collapse(T, d);
                int id = -1, s;
                if (r.V < 0) {
                    // one of the two circles crossed only the other: it becomes an isolated
                    // circle; arrangement = (T minus that circle) + isolated circle
                    int A = cid[d], B = cid[cwd(T.tw[d])];
                    int cntA = 0; for (int v = 0; v < T.V; v++) if (cid[4*v] == A || cid[4*v+1] == A) cntA++;
                    int iso = (cntA == 2) ? A : B;
                    vector<int> xc, nv; Map R = remove_curve_x(T, iso, xc, nv);
                    s = classify(S, R, N, &id);
                } else s = classify(S, r, N, &id);
                outs[ui].push_back({s, id});
                            }
        }
        // digon creations between non-crossing pairs sharing a face
        for (int f = 0; f < F; f++) {
            vector<int> D; for (int d = 0; d < 4 * T.V; d++) if (fd[d] == f) D.push_back(d);
            for (int d1 : D) for (int d2 : D) {
                int a = cid[d1], b = cid[d2];
                if (a == b || cr[a][b]) continue;
                Map r = digon_create(T, d1, d2);
                if (!check_arr(r, N)) { fprintf(stderr, "bad creation result\n"); return 1; }
                int id; int s = classify(S, r, N, &id);
                ins[ui].push_back({s, id});
            }
        }
        if (ui % 1000 == 0) fprintf(stderr, "  successors computed %zu/%zu\n", ui, und.size());
    }
    // DUMPLISTS=file: every successor list of every undecided arrangement, one line "T kind st:id ..." (kind O outward, I inward, S any other
    // rule; st 1 drawn, 2 not drawable, 0 undecided; id -1: fewer than six circles).  T is settled once every entry of one line is not drawable.
    if (getenv("DUMPLISTS") && !test) {
        FILE* dl = fopen(getenv("DUMPLISTS"), "w");
        for (size_t ui = 0; ui < und.size(); ui++) { if (great[ui]) continue;
            auto wr = [&](const char* kind, const vector<Succ>& L) { fprintf(dl, "%d %s", und[ui], kind); for (auto& q : L) fprintf(dl, " %d:%d", q.st, q.id); fprintf(dl, "\n"); };
            wr("O", outs[ui]); wr("I", ins[ui]); for (auto& L : shr[ui]) wr("S", L); }
        fclose(dl);
    }
    // fixed point
    vector<int> pos(codes.size(), -1); for (size_t i = 0; i < und.size(); i++) pos[und[i]] = i;
    FILE* out = fopen(test ? "/dev/null" : "data/flow_nonreal_6.txt", "w");
    int round = 0; long total = 0;
    while (true) {
        long newnc = 0;
        for (size_t ui = 0; ui < und.size(); ui++) {
            if ((!test && S.st6[und[ui]] != 0) || great[ui]) continue;
            auto allnc = [&](const vector<Succ>& L) {
                if (L.empty()) return true;   // no possible first event: contradiction (T is not great)
                for (auto& s : L) { int st = s.st; if (s.id >= 0 && st != 1) st = S.st6[s.id] == 2 ? 2 : (S.st6[s.id] == 1 ? 1 : 0);
                    if (st != 2) return false; }
                return true; };
            bool o = allnc(outs[ui]), i = allnc(ins[ui]);
            bool sh = false;
            for (auto& L : shr[ui]) { bool all = true;
                for (auto& q : L) { int st = q.st; if (q.id >= 0 && st != 1) st = S.st6[q.id] == 2 ? 2 : (S.st6[q.id] == 1 ? 1 : 0); if (st != 2) { all = false; break; } }
                if (all) { sh = true; break; } }
            if (test) { if (o || i || sh) { fprintf(stderr, "SOUNDNESS VIOLATION on realized %d (%s)\n", und[ui], o ? "out" : "in"); newnc++; } continue; }
            if (o || i || sh) { S.st6[und[ui]] = 2; newnc++; fprintf(out, "6 %d %s\n", und[ui], o ? "outward" : i ? "inward" : "shrink"); }
        }
        round++; total += newnc;
        fprintf(stderr, "round %d: %ld new non-circularizable (total %ld)\n", round, newnc, total);
        if (!newnc || test) break;
    }
    // ---- greatest fixed points for the two global scaling flows (single flow, terminating potential) ----
    if (getenv("GFP")) {
        for (int which = 0; which < 2; which++) {
            auto& LISTS = which == 0 ? outs : ins;
            vector<char> inU(codes.size(), 0);
            for (size_t ui = 0; ui < und.size(); ui++) if ((test ? S.st6[und[ui]] == 1 : S.st6[und[ui]] == 0) && !great[ui]) inU[und[ui]] = 1;
            bool changed = true; int iter = 0;
            while (changed) { changed = false; iter++;
                for (size_t ui = 0; ui < und.size(); ui++) { int T = und[ui]; if (!inU[T]) continue;
                    bool keep = true;
                    for (auto& q : LISTS[ui]) {
                        int st = q.st; if (q.id >= 0) st = S.st6[q.id];
                        if (st == 2) continue;                                  // proven non-circularizable
                        if (q.id >= 0 && inU[q.id] && !(test && st == 1)) continue;  // stays inside U
                        if (test && q.id >= 0 && inU[q.id]) continue;
                        keep = false; break;
                    }
                    if (!keep) { inU[T] = 0; changed = true; }
                }
            }
            long cnt = 0;
            for (size_t ui = 0; ui < und.size(); ui++) if (inU[und[ui]]) { cnt++;
                if (test) fprintf(stderr, "GFP SOUNDNESS VIOLATION (%s) on realised %d\n", which ? "inward" : "outward", und[ui]);
                else { S.st6[und[ui]] = 2; fprintf(out, "6 %d gfp_%s\n", und[ui], which ? "inward" : "outward"); } }
            fprintf(stderr, "greatest fixed point (%s): %ld arrangements after %d iterations\n", which ? "inward" : "outward", cnt, iter);
        }
    }
    fclose(out);
    {   // realised neighbours of each still-undecided arrangement
        FILE* nb = fopen(test ? "/dev/null" : "data/nbr_6.txt", "w");
        for (size_t ui = 0; ui < und.size(); ui++) {
            if (test || S.st6[und[ui]] != 0) continue;
            set<int> R;
            for (auto* L : {&outs[ui], &ins[ui]}) for (auto& q : *L) if (q.id >= 0 && S.st6[q.id] == 1) R.insert(q.id);
            for (auto& L : shr[ui]) for (auto& q : L) if (q.id >= 0 && S.st6[q.id] == 1) R.insert(q.id);
            fprintf(nb, "%d", und[ui]); for (int r : R) fprintf(nb, " %d", r); fprintf(nb, "\n");
        }
        fclose(nb);
    }
    long g = 0; for (auto x : great) g += x;
    if (getenv("CAPTRIG")) fprintf(stderr, "pencil instances admitted by the cap trigger only: %ld\n", ncap);
    if (getenv("FLAT")) fprintf(stderr, "flattening-rule instances: %ld, with an empty list: %ld\n", nflat, nflat0);
    if (getenv("FLAT3")) fprintf(stderr, "three-digon flattening instances: %ld, with an empty list: %ld\n", nflat3, nflat30);
    fprintf(stderr, "great-pseudocircle arrangements among undecided: %ld\n", g);
}
