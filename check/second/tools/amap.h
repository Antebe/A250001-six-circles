// amap.h -- my own library for arrangements of pseudocircles on the sphere (independent of the repository's code).
// A connected arrangement is a 4-regular map: vertex v has the darts 4v+k, k = 0..3 counterclockwise; the darts k and k+2
// lie on one curve.  e[d] is the other end of the edge of d.
#pragma once
#include <vector>
#include <string>
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <unordered_map>
#include <iostream>
#include <fstream>
#include <sstream>
#include <numeric>

struct AMap { int V = 0; std::vector<int> e; };
static inline int opp(int d) { return d ^ 2; }
static inline int rot(int d, int o) { return (d & ~3) | ((d + o) & 3); }       // o = 1 counterclockwise, o = 3 clockwise

static bool parse_code(const std::string& s, AMap& m) {
    size_t L = s.size(); if (L == 0 || L % 8) return false;
    m.V = (int)(L / 8); m.e.assign(4 * m.V, -1);
    for (int d = 0; d < 4 * m.V; d++) {
        int v = (unsigned char)s[2 * d] - '0', k = (unsigned char)s[2 * d + 1] - '0';
        if (v < 0 || v >= m.V || k < 0 || k > 3) return false;
        m.e[d] = 4 * v + k;
    }
    for (int d = 0; d < 4 * m.V; d++) if (m.e[d] == d || m.e[m.e[d]] != d) return false;
    return true;
}

// curves: cid[d] = number of the curve of dart d; fwd[d] = 1 if d points in the direction of the walk that numbered the curve
static int curves(const AMap& m, std::vector<int>& cid, std::vector<char>* fwd = nullptr) {
    cid.assign(4 * m.V, -1); if (fwd) fwd->assign(4 * m.V, 0); int n = 0;
    for (int d = 0; d < 4 * m.V; d++) if (cid[d] < 0) {
        int x = d;
        do { int y = m.e[x]; cid[x] = n; cid[y] = n; if (fwd) (*fwd)[x] = 1; x = opp(y); } while (x != d);
        n++;
    }
    return n;
}

// faces: fid[d] = face on the left of dart d (seen from its vertex along the edge); returns the number of faces
static int faces(const AMap& m, std::vector<int>& fid, std::vector<int>* fsize = nullptr) {
    fid.assign(4 * m.V, -1); int F = 0; if (fsize) fsize->clear();
    for (int d = 0; d < 4 * m.V; d++) if (fid[d] < 0) {
        int x = d, c = 0;
        do { fid[x] = F; c++; x = rot(m.e[x], 3); } while (x != d);
        if (fsize) fsize->push_back(c);
        F++;
    }
    return F;
}

struct Lab { std::vector<int> lab, ent, order; std::vector<uint8_t> code; };

// code of the map read from the flag (d0, o); false if the map is not connected
static bool code_from(const AMap& m, int d0, int o, Lab& L) {
    int V = m.V; L.lab.assign(V, -1); L.ent.assign(V, -1); L.order.assign(V, -1); L.code.assign(4 * V, 0);
    int cnt = 0; L.lab[d0 >> 2] = 0; L.ent[d0 >> 2] = d0; L.order[cnt++] = d0 >> 2;
    for (int l = 0; l < cnt; l++) {
        int a = L.ent[L.order[l]];
        for (int t = 0; t < 4; t++) {
            int x = rot(a, (o * t) & 3), y = m.e[x], w = y >> 2;
            if (L.lab[w] < 0) { L.lab[w] = cnt; L.ent[w] = y; L.order[cnt++] = w; }
            int rel = (o == 1) ? ((y - L.ent[w]) & 3) : ((L.ent[w] - y) & 3);
            L.code[4 * l + t] = (uint8_t)(L.lab[w] * 4 + rel);
        }
    }
    return cnt == V;
}

struct Canon { std::vector<uint8_t> code; std::vector<std::array<int, 2>> flags; bool connected = true; };

static Canon canon(const AMap& m) {
    Canon C; Lab L; bool first = true;
    for (int d0 = 0; d0 < 4 * m.V; d0++) for (int o = 1; o <= 3; o += 2) {
        if (!code_from(m, d0, o, L)) { C.connected = false; return C; }
        if (first || L.code < C.code) { C.code = L.code; C.flags.clear(); C.flags.push_back({d0, o}); first = false; }
        else if (L.code == C.code) C.flags.push_back({d0, o});
    }
    return C;
}

static std::string hexs(const std::vector<uint8_t>& c) {
    static const char* H = "0123456789abcdef"; std::string s; s.reserve(2 * c.size());
    for (uint8_t b : c) { s.push_back(H[b >> 4]); s.push_back(H[b & 15]); }
    return s;
}

// automorphisms as permutations of the darts; orient[i] = 1 if the i-th one preserves the orientation.  The first one is the identity.
static void automorphisms(const AMap& m, const Canon& C, std::vector<std::vector<int>>& perms, std::vector<char>& orient) {
    perms.clear(); orient.clear(); Lab A, B; code_from(m, C.flags[0][0], C.flags[0][1], A);
    for (auto& f : C.flags) {
        code_from(m, f[0], f[1], B); std::vector<int> p(4 * m.V, -1);
        for (int l = 0; l < m.V; l++) for (int t = 0; t < 4; t++)
            p[rot(A.ent[A.order[l]], (C.flags[0][1] * t) & 3)] = rot(B.ent[B.order[l]], (f[1] * t) & 3);
        perms.push_back(p); orient.push_back(f[1] == C.flags[0][1]);
    }
}

// the permutation of the faces that belongs to an automorphism
static std::vector<int> face_perm(const AMap& m, const std::vector<int>& fid, int F, const std::vector<int>& p, bool pres) {
    std::vector<int> fp(F, -1);
    for (int d = 0; d < 4 * m.V; d++) { int img = pres ? fid[p[d]] : fid[m.e[p[d]]]; if (fp[fid[d]] >= 0 && fp[fid[d]] != img) { fprintf(stderr, "face_perm: inconsistent\n"); exit(1); } fp[fid[d]] = img; }
    return fp;
}

struct UF { std::vector<int> p; UF(int n) : p(n) { std::iota(p.begin(), p.end(), 0); } int f(int x) { while (p[x] != x) x = p[x] = p[p[x]]; return x; } void u(int a, int b) { p[f(a)] = f(b); } };

// checks that m is a connected arrangement of n pseudocircles on the sphere; returns "" or the reason
static std::string check_arrangement(const AMap& m, int n) {
    for (int d = 0; d < 4 * m.V; d++) if (m.e[d] < 0 || m.e[d] >= 4 * m.V || m.e[d] == d || m.e[m.e[d]] != d) return "not an involution";
    std::vector<int> cid; int nc = curves(m, cid);
    if (nc != n) return "number of curves";
    std::map<std::pair<int, int>, int> cr;
    for (int v = 0; v < m.V; v++) {
        int a = cid[4 * v], b = cid[4 * v + 1];
        if (cid[4 * v + 2] != a || cid[4 * v + 3] != b) return "curves at a vertex";
        if (a == b) return "self-crossing";
        cr[{std::min(a, b), std::max(a, b)}]++;
    }
    for (auto& kv : cr) if (kv.second != 2) return "pair does not cross twice";
    Lab L; if (!code_from(m, 0, 1, L)) return "not connected";
    std::vector<int> fid; int F = faces(m, fid);
    if (m.V - 2 * m.V + F != 2) return "not on the sphere";
    return "";
}

// map from the cyclic sequences of crossings: seq[i] = tokens (j, type), type 0 = circle i (counterclockwise) enters the disc of j, 1 = leaves it
static bool from_sequences(const std::vector<std::vector<std::pair<int, int>>>& seq, AMap& m) {
    int n = (int)seq.size(); std::map<std::array<int, 3>, int> vid; int V = 0;
    auto vkey = [](int a, int b, int t) { int i = std::min(a, b), j = std::max(a, b); int which = (a == i) ? t : 1 - t; return std::array<int, 3>{i, j, which}; };   // which = 0: the smaller circle enters the larger one
    for (int a = 0; a < n; a++) for (auto& tk : seq[a]) { auto k = vkey(a, tk.first, tk.second); if (!vid.count(k)) vid[k] = V++; }
    m.V = V; m.e.assign(4 * V, -1);
    // darts at a vertex (i<j, which): which = 0: [j fwd, i fwd, j bwd, i bwd];  which = 1: [i fwd, j fwd, i bwd, j bwd]
    auto dart = [&](int a, int b, int t, bool forward) {
        auto k = vkey(a, b, t); int v = vid[k]; int i = k[0], which = k[2]; bool small = (a == i); int pos;
        if (which == 0) pos = small ? 1 : 0; else pos = small ? 0 : 1;
        if (!forward) pos += 2;
        return 4 * v + pos;
    };
    for (int a = 0; a < n; a++) {
        int L = (int)seq[a].size();
        for (int t = 0; t < L; t++) {
            auto& p = seq[a][t]; auto& q = seq[a][(t + 1) % L];
            int x = dart(a, p.first, p.second, true), y = dart(a, q.first, q.second, false);
            if (m.e[x] >= 0 || m.e[y] >= 0) return false;
            m.e[x] = y; m.e[y] = x;
        }
    }
    for (int d = 0; d < 4 * V; d++) if (m.e[d] < 0) return false;
    return true;
}

static bool parse_seq(const std::string& s, std::vector<std::vector<std::pair<int, int>>>& seq) {
    seq.clear(); std::stringstream ss(s); std::string part;
    while (std::getline(ss, part, '|')) {
        std::vector<std::pair<int, int>> c; std::stringstream ps(part); std::string tk;
        while (ps >> tk) { if (tk.size() != 2) return false; c.push_back({tk[0] - '0', tk[1] == 'E' ? 0 : 1}); }
        seq.push_back(c);
    }
    if (!s.empty() && s.back() == '|') seq.push_back({});
    return true;
}

// components of a structure in which some vertices are removed (alive[v] = 0): the connected maps of the rest, with their numbers of curves.
// Curves of the original map that have no vertex left are counted in *freecurves.
static void components(const AMap& m, const std::vector<char>& alive, std::vector<AMap>& comps, std::vector<int>& ncurves, int* freecurves) {
    // first reconnect the darts across removed vertices
    int V = m.V; std::vector<int> e2(4 * V, -1);
    std::vector<int> cid; int n = curves(m, cid); std::vector<char> has(n, 0);
    for (int v = 0; v < V; v++) if (alive[v]) { has[cid[4 * v]] = 1; has[cid[4 * v + 1]] = 1; }
    if (freecurves) { *freecurves = 0; for (int c = 0; c < n; c++) if (!has[c]) (*freecurves)++; }
    for (int d = 0; d < 4 * V; d++) if (alive[d >> 2]) { int y = m.e[d]; while (!alive[y >> 2]) y = m.e[opp(y)]; e2[d] = y; }
    std::vector<int> comp(V, -1); comps.clear(); ncurves.clear();
    for (int v0 = 0; v0 < V; v0++) if (alive[v0] && comp[v0] < 0) {
        std::vector<int> st{v0}, vs; comp[v0] = (int)comps.size();
        while (!st.empty()) { int v = st.back(); st.pop_back(); vs.push_back(v); for (int k = 0; k < 4; k++) { int w = e2[4 * v + k] >> 2; if (comp[w] < 0) { comp[w] = comp[v0]; st.push_back(w); } } }
        std::sort(vs.begin(), vs.end()); std::vector<int> idx(V, -1); for (size_t i = 0; i < vs.size(); i++) idx[vs[i]] = (int)i;
        AMap c; c.V = (int)vs.size(); c.e.assign(4 * c.V, -1);
        for (size_t i = 0; i < vs.size(); i++) for (int k = 0; k < 4; k++) { int y = e2[4 * vs[i] + k]; c.e[4 * i + k] = 4 * idx[y >> 2] + (y & 3); }
        std::set<int> cs; for (int v : vs) { cs.insert(cid[4 * v]); cs.insert(cid[4 * v + 1]); }
        comps.push_back(c); ncurves.push_back((int)cs.size());
    }
}
