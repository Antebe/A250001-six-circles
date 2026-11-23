// Enumerate connected arrangements of n pseudocircles on the sphere, up to
// homeomorphism (mirror images identified), by inserting a new curve into
// every connected (n-1)-arrangement in every possible way.
//
// Representation: 4-regular plane map. Vertex v owns darts 4v..4v+3 in ccw
// rotation order; darts 4v+i and 4v+(i+2)%4 continue the same curve.
// tw[d] = dart at the other end of the edge.  Face to the left of dart d is
// traced by next(d) = cw(tw[d]).
//
// usage: enum N  (reads data/arr_{N-1}.txt unless N==3, writes data/arr_N.txt)
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

struct Map {
    int V;
    vector<int> tw;
};

static inline int cwd(int d) { return (d & ~3) | ((d + 3) & 3); }
static inline int opp(int d) { return (d & ~3) | ((d + 2) & 3); }

// ---------- canonical form ----------
// code: for each vertex in BFS order, for each of its 4 darts in order:
// (label of neighbour, index of twin dart in neighbour's order)  -> one byte each
static bool bfs_code(const Map& m, int s, int o, vector<uint8_t>& out,
                     const vector<uint8_t>* best, vector<int>& label, vector<int>& ref,
                     vector<int>& order) {
    int V = m.V;
    fill(label.begin(), label.end(), -1);
    order.clear();
    label[s >> 2] = 0; ref[s >> 2] = s & 3; order.push_back(s >> 2);
    out.clear();
    bool less = false;  // already strictly less than best
    for (size_t qi = 0; qi < order.size(); qi++) {
        int v = order[qi];
        for (int j = 0; j < 4; j++) {
            int dd = 4 * v + ((ref[v] + o * j + 8) & 3);
            int t = m.tw[dd], w = t >> 2;
            if (label[w] < 0) { label[w] = order.size(); ref[w] = t & 3; order.push_back(w); }
            int jj = (((t & 3) - ref[w]) * o + 8) & 3;
            uint8_t a = label[w], b = jj;
            size_t k = out.size();
            out.push_back(a); out.push_back(b);
            if (best && !less) {
                if (a != (*best)[k]) { if (a > (*best)[k]) return false; less = true; }
                else if (b != (*best)[k + 1]) { if (b > (*best)[k + 1]) return false; less = true; }
            }
        }
    }
    (void)V;
    return true;
}

// vertex invariant used to restrict starting darts: sorted sizes of the 4 faces
static vector<int> face_of_dart(const Map& m, vector<int>& fsize, int& F) {
    int D = 4 * m.V;
    vector<int> f(D, -1);
    F = 0; fsize.clear();
    for (int d = 0; d < D; d++) if (f[d] < 0) {
        int c = 0, x = d;
        do { f[x] = F; c++; x = cwd(m.tw[x]); } while (x != d);
        fsize.push_back(c); F++;
    }
    return f;
}

struct Canon {
    vector<uint8_t> code;
    vector<pair<int,int>> autos;  // (start dart, orientation) achieving min
};

static Canon canonical(const Map& m, bool want_autos) {
    int V = m.V, D = 4 * V;
    vector<int> fsize; int F;
    vector<int> fd = face_of_dart(m, fsize, F);
    // invariant per vertex: sorted face sizes around it
    vector<uint64_t> inv(V);
    uint64_t mn = UINT64_MAX;
    for (int v = 0; v < V; v++) {
        int a[4]; for (int i = 0; i < 4; i++) a[i] = fsize[fd[4 * v + i]];
        sort(a, a + 4);
        inv[v] = ((uint64_t)a[0] << 48) | ((uint64_t)a[1] << 32) | ((uint64_t)a[2] << 16) | a[3];
        mn = min(mn, inv[v]);
    }
    vector<int> label(V), ref(V), order;
    Canon c; vector<uint8_t> cur;
    bool have = false;
    for (int s = 0; s < D; s++) {
        if (inv[s >> 2] != mn) continue;
        for (int o = 1; o >= -1; o -= 2) {
            if (!have) {
                bfs_code(m, s, o, c.code, nullptr, label, ref, order);
                have = true; c.autos.push_back({s, o});
            } else if (bfs_code(m, s, o, cur, &c.code, label, ref, order)) {
                if (cur < c.code) { c.code.swap(cur); c.autos.clear(); }
                c.autos.push_back({s, o});
            }
        }
    }
    if (!want_autos) c.autos.clear();
    return c;
}

static Map from_code(const vector<uint8_t>& code) {
    Map m; m.V = code.size() / 8; m.tw.assign(4 * m.V, -1);
    for (int v = 0; v < m.V; v++) for (int j = 0; j < 4; j++) {
        int a = code[8 * v + 2 * j], b = code[8 * v + 2 * j + 1];
        m.tw[4 * v + j] = 4 * a + b;
    }
    return m;
}

static string code_str(const vector<uint8_t>& c) {
    string s; s.reserve(c.size());
    for (auto x : c) s.push_back((char)('0' + x));  // labels < 75
    return s;
}
static vector<uint8_t> str_code(const string& s) {
    vector<uint8_t> c; for (char ch : s) c.push_back(ch - '0'); return c;
}

// curve id of each dart
static int curves(const Map& m, vector<int>& cid) {
    int D = 4 * m.V; cid.assign(D, -1); int C = 0;
    for (int d = 0; d < D; d++) if (cid[d] < 0) {
        int x = d;
        do { cid[x] = C; int t = m.tw[x]; cid[t] = C; x = opp(t); } while (x != d);
        C++;
    }
    return C;
}

// ---------- insertion ----------
struct Ins {
    const Map& m;
    int V, D, E, F, NC;
    vector<int> edge_of;   // dart -> edge
    vector<int> edart;     // edge -> canonical dart (d < tw[d])
    vector<int> fd, pos;   // face of dart, position in face cycle
    vector<int> ecurve;
    // dfs state
    struct Pt { int e, val; bool ltor; };
    vector<Pt> pts;
    vector<int> ecnt, ccnt, eval1;
    vector<vector<pair<int,int>>> chords;
    int e0, startFace;
    function<void(const vector<Pt>&)> emit;

    Ins(const Map& mm) : m(mm) {
        V = m.V; D = 4 * V;
        edge_of.assign(D, -1);
        for (int d = 0; d < D; d++) if (d < m.tw[d]) { edge_of[d] = edge_of[m.tw[d]] = edart.size(); edart.push_back(d); }
        E = edart.size();
        vector<int> fsize; fd = face_of_dart(m, fsize, F);
        pos.assign(D, 0);
        vector<int> seen(F, 0);
        for (int d = 0; d < D; d++) if (!seen[fd[d]]) {
            seen[fd[d]] = 1; int x = d, p = 0;
            do { pos[x] = p++; x = cwd(m.tw[x]); } while (x != d);
        }
        vector<int> cid; NC = curves(m, cid);
        ecurve.resize(E); for (int e = 0; e < E; e++) ecurve[e] = cid[edart[e]];
        ecnt.assign(E, 0); ccnt.assign(NC, 0); chords.assign(F, {});
    }
    int key(int pi, int f) {
        const Pt& p = pts[pi]; int d = edart[p.e];
        if (fd[d] == f) return pos[d] * 4 + p.val;
        return pos[m.tw[d]] * 4 + (4 - p.val);
    }
    static bool between(int a, int b, int x) {  // x strictly inside cyclic (a,b)
        if (a < b) return a < x && x < b;
        return x > a || x < b;
    }
    bool ok_chord(int f, int a, int b) {
        for (auto& c : chords[f]) {
            bool x = between(a, b, c.first), y = between(a, b, c.second);
            if (x != y) return false;
        }
        return true;
    }
    void dfs(int f, int pin) {
        // try closing
        if (f == startFace && pts.size() >= 2) {
            int a = key(pin, f), b = key(0, f);
            if (ok_chord(f, a, b)) {
                bool good = true;
                for (int c = 0; c < NC; c++) if (ccnt[c] & 1) good = false;
                if (!good) { fprintf(stderr, "parity violation\n"); exit(1); }
                emit(pts);
            }
        }
        int a = key(pin, f);
        // iterate over darts of face f
        int d0 = -1;
        for (int d = 0; d < D; d++) if (fd[d] == f) { d0 = d; break; }
        int x = d0;
        do {
            int e = edge_of[x];
            int c = ecurve[e];
            if (e >= e0 && ccnt[c] < 2 && ecnt[e] < 2) {
                bool ltor = (fd[edart[e]] == f);
                int nf = ltor ? fd[m.tw[edart[e]]] : fd[edart[e]];
                int vals[2]; int nv;
                if (ecnt[e] == 0) { vals[0] = 2; nv = 1; } else { vals[0] = 1; vals[1] = 3; nv = 2; }
                for (int k = 0; k < nv; k++) {
                    pts.push_back({e, vals[k], ltor});
                    int pi = pts.size() - 1;
                    int b = key(pi, f);
                    if (ok_chord(f, a, b)) {
                        ecnt[e]++; ccnt[c]++;
                        chords[f].push_back({a, b});
                        dfs(nf, pi);
                        chords[f].pop_back();
                        ecnt[e]--; ccnt[c]--;
                    }
                    pts.pop_back();
                }
            }
            x = cwd(m.tw[x]);
        } while (x != d0);
    }
    void run() {
        for (e0 = 0; e0 < E; e0++) {
            int d = edart[e0];
            startFace = fd[d];
            pts.clear(); pts.push_back({e0, 2, true});
            ecnt[e0] = 1; ccnt[ecurve[e0]] = 1;
            dfs(fd[m.tw[d]], 0);
            ecnt[e0] = 0; ccnt[ecurve[e0]] = 0;
        }
    }
    Map build(const vector<Pt>& P) {
        int k = P.size();
        Map r; r.V = V + k; r.tw = m.tw; r.tw.resize(4 * r.V, -1);
        vector<vector<int>> onedge(E);
        for (int i = 0; i < k; i++) onedge[P[i].e].push_back(i);
        auto XW = [&](int i) { return 4 * (V + i) + 0; };
        auto XU = [&](int i) { return 4 * (V + i) + 2; };
        auto XA = [&](int i) { return 4 * (V + i) + (P[i].ltor ? 1 : 3); };
        auto XB = [&](int i) { return 4 * (V + i) + (P[i].ltor ? 3 : 1); };
        for (int e = 0; e < E; e++) if (!onedge[e].empty()) {
            auto& L = onedge[e];
            sort(L.begin(), L.end(), [&](int x, int y) { return P[x].val < P[y].val; });
            int d = edart[e], t = m.tw[d];
            int prev = d;
            for (int i : L) { r.tw[prev] = XU(i); r.tw[XU(i)] = prev; prev = XW(i); }
            r.tw[prev] = t; r.tw[t] = prev;
        }
        for (int i = 0; i < k; i++) { int j = (i + 1) % k; r.tw[XB(i)] = XA(j); r.tw[XA(j)] = XB(i); }
        return r;
    }
};

static bool check_arr(const Map& m, int n) {
    // each curve simple (automatic), pairs cross 0 or 2 times, connected
    vector<int> cid; int C = curves(m, cid);
    if (C != n) return false;
    vector<vector<int>> cnt(C, vector<int>(C, 0));
    for (int v = 0; v < m.V; v++) {
        int a = cid[4 * v], b = cid[4 * v + 1];
        if (a == b) return false;
        cnt[a][b]++; cnt[b][a]++;
    }
    for (int a = 0; a < C; a++) for (int b = 0; b < C; b++) if (a != b && cnt[a][b] != 0 && cnt[a][b] != 2) return false;
    int F; vector<int> fs; face_of_dart(m, fs, F);
    if (m.V - 2 * m.V + F != 2) return false;  // Euler: V - E + F = 2
    return true;
}

int main(int argc, char** argv) {
    int N = atoi(argv[1]);
    vector<string> seeds;
    if (N == 3) {
        Map m; m.V = 2; m.tw = {4, 7, 6, 5, 0, 3, 2, 1};
        if (!check_arr(m, 2)) { fprintf(stderr, "bad base\n"); return 1; }
        seeds.push_back(code_str(canonical(m, false).code));
        FILE* f = fopen("data/arr_2.txt", "w"); fprintf(f, "%s\n", seeds[0].c_str()); fclose(f);
    } else {
        char fn[64]; sprintf(fn, "data/arr_%d.txt", N - 1);
        ifstream in(fn); string s; while (in >> s) seeds.push_back(s);
    }
    fprintf(stderr, "n=%d: %zu seeds\n", N, seeds.size());
    int T = omp_get_max_threads();
    vector<unordered_set<string>> sets(T);
    vector<long long> gen(T, 0);
    atomic<long> done(0);
    auto t0 = chrono::steady_clock::now();
#pragma omp parallel for schedule(dynamic, 1)
    for (size_t i = 0; i < seeds.size(); i++) {
        int t = omp_get_thread_num();
        Map m = from_code(str_code(seeds[i]));
        Ins ins(m);
        ins.emit = [&](const vector<Ins::Pt>& P) {
            Map r = ins.build(P);
            if (!check_arr(r, N)) { fprintf(stderr, "invalid arrangement produced\n"); exit(1); }
            gen[t]++;
            sets[t].insert(code_str(canonical(r, false).code));
        };
        ins.run();
        long dn = ++done;
        if (dn % 100 == 0 || dn == (long)seeds.size()) {
            double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
#pragma omp critical
            fprintf(stderr, "  seeds %ld/%zu  elapsed %.1fs\n", dn, seeds.size(), el);
        }
    }
    unordered_set<string> all;
    long long g = 0;
    for (int t = 0; t < T; t++) { g += gen[t]; for (auto& s : sets[t]) all.insert(s); sets[t].clear(); }
    vector<string> out(all.begin(), all.end());
    sort(out.begin(), out.end());
    char fn[64]; sprintf(fn, "data/arr_%d.txt", N);
    FILE* f = fopen(fn, "w"); for (auto& s : out) fprintf(f, "%s\n", s.c_str()); fclose(f);
    fprintf(stderr, "n=%d: generated %lld insertions, %zu distinct connected sphere arrangements\n", N, g, out.size());
    return 0;
}
