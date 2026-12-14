// arrlib.h: core map library shared by the tools (representation, canonical form, curves, validity).
// Reconstructed from enum.cpp, which holds the same code inline.
#pragma once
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

// is the map connected (as a graph on its vertices)?  the empty map counts as connected
static bool mapconnected(const Map& m) {
    if (m.V == 0) return true;
    vector<char> seen(m.V, 0); vector<int> st{0}; seen[0] = 1; int cnt = 1;
    while (!st.empty()) { int x = st.back(); st.pop_back();
        for (int j = 0; j < 4; j++) { int w = m.tw[4 * x + j] >> 2; if (!seen[w]) { seen[w] = 1; cnt++; st.push_back(w); } } }
    return cnt == m.V;
}
