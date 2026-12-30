// ops.h -- events on arrangements (flip of a triangle, collapse and creation of a digon) and the lists of first events of three motions.
// My own code; the rules are those stated in sections 5.3 and 5.4 of the paper (and of Felsner and Scheucher).
#pragma once
#include "amap.h"

struct Info {
    int n = 0, F = 0;
    std::vector<int> cid; std::vector<char> fwd;         // curve of a dart, direction of the numbering walk
    std::vector<int> fid, fsize, side;                    // face on the left of a dart; number of edges of a face; bit c of side[f] = side of curve c
    std::vector<std::vector<int>> fd;                     // the darts of a face (face on their left), in order
    bool cross[8][8];
    bool krupp[8][8][8];
};

static Info analyse(const AMap& m) {
    Info I; I.n = curves(m, I.cid, &I.fwd); I.F = faces(m, I.fid, &I.fsize);
    I.fd.assign(I.F, {}); std::vector<char> seen(4 * m.V, 0);
    for (int d = 0; d < 4 * m.V; d++) if (!seen[d]) { int x = d; do { seen[x] = 1; I.fd[I.fid[x]].push_back(x); x = rot(m.e[x], 3); } while (x != d); }
    I.side.assign(I.F, -1); I.side[0] = 0; std::vector<int> st{0};
    while (!st.empty()) {
        int f = st.back(); st.pop_back();
        for (int x : I.fd[f]) { int g = I.fid[m.e[x]], s = I.side[f] ^ (1 << I.cid[x]); if (I.side[g] < 0) { I.side[g] = s; st.push_back(g); } else if (I.side[g] != s) { fprintf(stderr, "sides inconsistent\n"); exit(1); } }
    }
    memset(I.cross, 0, sizeof I.cross);
    for (int v = 0; v < m.V; v++) { int a = I.cid[4 * v], b = I.cid[4 * v + 1]; I.cross[a][b] = I.cross[b][a] = true; }
    memset(I.krupp, 0, sizeof I.krupp);
    for (int a = 0; a < I.n; a++) for (int b = a + 1; b < I.n; b++) for (int c = b + 1; c < I.n; c++) if (I.cross[a][b] && I.cross[a][c] && I.cross[b][c]) {
        int mask = 0; for (int f = 0; f < I.F; f++) mask |= 1 << (((I.side[f] >> a) & 1) | (((I.side[f] >> b) & 1) << 1) | (((I.side[f] >> c) & 1) << 2));
        int cnt = __builtin_popcount(mask); if (cnt != 7 && cnt != 8) { fprintf(stderr, "triple with %d combinations\n", cnt); exit(1); }
        bool k = (cnt == 8); I.krupp[a][b][c] = I.krupp[a][c][b] = I.krupp[b][a][c] = I.krupp[b][c][a] = I.krupp[c][a][b] = I.krupp[c][b][a] = k;
    }
    return I;
}

// flip of the triangular face on the left of dart x0
static AMap op_flip(const AMap& m, int x0) {
    int x[3], y[3], a[3], b[3]; x[0] = x0; x[1] = rot(m.e[x[0]], 3); x[2] = rot(m.e[x[1]], 3);
    if (rot(m.e[x[2]], 3) != x0) { fprintf(stderr, "op_flip: not a triangle\n"); exit(1); }
    for (int t = 0; t < 3; t++) { y[t] = m.e[x[t]]; a[t] = m.e[opp(x[t])]; b[t] = m.e[opp(y[t])]; }
    AMap r = m;
    for (int t = 0; t < 3; t++) {
        r.e[y[t]] = a[t]; r.e[a[t]] = y[t];
        r.e[opp(y[t])] = opp(x[t]); r.e[opp(x[t])] = opp(y[t]);
        r.e[x[t]] = b[t]; r.e[b[t]] = x[t];
    }
    return r;
}

// collapse of the digon on the left of dart x: the two vertices disappear; the result may fall into components
static void op_collapse(const AMap& m, int x, std::vector<AMap>& comps, std::vector<int>& ncv, int& freec) {
    int z = rot(m.e[x], 3); if (rot(m.e[z], 3) != x) { fprintf(stderr, "op_collapse: not a digon\n"); exit(1); }
    std::vector<char> alive(m.V, 1); alive[x >> 2] = 0; alive[z >> 2] = 0;
    components(m, alive, comps, ncv, &freec);
}

// creation of a digon: the edge of dart x (curve C) is pushed across the common face on the left of x and z over the edge of dart z (curve D)
static AMap op_create(const AMap& m, int x, int z) {
    AMap r = m; int V = m.V; r.V = V + 2; r.e.resize(4 * (V + 2));
    int P = 4 * V, Q = 4 * (V + 1), x2 = m.e[x], z2 = m.e[z];
    auto link = [&](int a, int b) { r.e[a] = b; r.e[b] = a; };
    link(x, P + 2); link(P + 0, Q + 2); link(Q + 0, x2);
    link(z, Q + 1); link(Q + 3, P + 3); link(P + 1, z2);
    return r;
}

// One event of a list: a connected arrangement, or one that has fallen into components
struct Ev { char kind; bool connected; AMap m; std::vector<AMap> comps; std::vector<int> ncv; int freec = 0; };
struct Inst { char rule; int curve, sidebit; std::vector<Ev> ev; };

static Ev ev_flip(const AMap& m, int x) { Ev e; e.kind = 'F'; e.connected = true; e.m = op_flip(m, x); return e; }
static Ev ev_create(const AMap& m, int x, int z) { Ev e; e.kind = 'N'; e.connected = true; e.m = op_create(m, x, z); return e; }
static Ev ev_collapse(const AMap& m, int x) {
    Ev e; e.kind = 'C'; op_collapse(m, x, e.comps, e.ncv, e.freec);
    e.connected = (e.comps.size() == 1 && e.freec == 0); if (e.connected) e.m = e.comps[0];
    return e;
}

// all instances of the three motions for the map m
static std::vector<Inst> instances(const AMap& m, const Info& I) {
    std::vector<Inst> R; int n = I.n;
    auto tri_curves = [&](int f, int c[3]) { for (int t = 0; t < 3; t++) c[t] = I.cid[I.fd[f][t]]; };
    // shrink curve C into the side with bit b
    for (int C = 0; C < n; C++) for (int b = 0; b < 2; b++) {
        Inst in; in.rule = 'S'; in.curve = C; in.sidebit = b;
        for (int f = 0; f < I.F; f++) {
            if (((I.side[f] >> C) & 1) != b) continue;
            bool onC = false; for (int x : I.fd[f]) if (I.cid[x] == C) onC = true;
            if (!onC) continue;
            if (I.fsize[f] == 3) in.ev.push_back(ev_flip(m, I.fd[f][0]));
            else if (I.fsize[f] == 2) in.ev.push_back(ev_collapse(m, I.fd[f][0]));
            for (int x : I.fd[f]) if (I.cid[x] == C) for (int z : I.fd[f]) { int D = I.cid[z]; if (D != C && !I.cross[C][D]) in.ev.push_back(ev_create(m, x, z)); }
        }
        R.push_back(in);
    }
    // outward: flips of Krupp triangles, collapses of digons
    { Inst in; in.rule = 'O'; in.curve = -1; in.sidebit = 0;
      for (int f = 0; f < I.F; f++) {
          if (I.fsize[f] == 2) in.ev.push_back(ev_collapse(m, I.fd[f][0]));
          else if (I.fsize[f] == 3) { int c[3]; tri_curves(f, c); if (I.krupp[c[0]][c[1]][c[2]]) in.ev.push_back(ev_flip(m, I.fd[f][0])); }
      }
      R.push_back(in); }
    // inward: flips of NonKrupp triangles, creations of digons; only if the arrangement is not one of great circles
    { bool great = true;
      for (int a = 0; a < n; a++) for (int b2 = a + 1; b2 < n; b2++) { if (!I.cross[a][b2]) great = false; for (int c = b2 + 1; c < n; c++) if (I.cross[a][b2] && I.cross[a][c] && I.cross[b2][c] && !I.krupp[a][b2][c]) great = false; }
      if (!great) {
          Inst in; in.rule = 'I'; in.curve = -1; in.sidebit = 0;
          for (int f = 0; f < I.F; f++) {
              if (I.fsize[f] == 3) { int c[3]; tri_curves(f, c); if (!I.krupp[c[0]][c[1]][c[2]]) in.ev.push_back(ev_flip(m, I.fd[f][0])); }
              for (size_t i = 0; i < I.fd[f].size(); i++) for (size_t j = i + 1; j < I.fd[f].size(); j++) { int x = I.fd[f][i], z = I.fd[f][j]; if (I.cid[x] != I.cid[z] && !I.cross[I.cid[x]][I.cid[z]]) in.ev.push_back(ev_create(m, x, z)); }
          }
          R.push_back(in);
      } }
    return R;
}
