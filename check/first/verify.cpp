// Exact verification of circle witnesses.
// Each witness (doubles) is rounded to integer circles (scale 2^40, retried at 2^60);
// the combinatorial map of the integer circles is computed with exact arithmetic
// (GMP; all predicates reduce to signs of a + b*sqrt(G) or of
//  P + Q sqrt(G1) + R sqrt(G2) + S sqrt(G1 G2)), canonicalised, and compared with
// the claimed arrangement.  Degenerate cases (tangency, triple points, coincident
// points) are rejected.
// usage: verify N witnessfile... > verified_ids ; stderr summary
#include "arrlib.h"
#include <gmpxx.h>
#include <omp.h>

typedef mpz_class Z;
static int sgnZ(const Z& x) { return mpz_sgn(x.get_mpz_t()); }
// sign of a + b sqrt(G), G > 0 not necessarily square
static int sgn1(const Z& a, const Z& b, const Z& G) {
    int sa = sgnZ(a), sb = sgnZ(b);
    if (sb == 0) return sa;
    if (sa == 0) return sb;
    if (sa == sb) return sa;
    Z d = a * a - b * b * G;           // compare |a| with |b| sqrt(G)
    int sd = sgnZ(d);
    if (sd == 0) return 0;
    return sd > 0 ? sa : sb;
}
// sign of (P + Q sqrt G1) + (R + S sqrt G1) sqrt G2
static int sgn2(const Z& P, const Z& Q, const Z& R, const Z& S, const Z& G1, const Z& G2) {
    int sx = sgn1(P, Q, G1), sy = sgn1(R, S, G1);
    if (sy == 0) return sx;
    if (sx == 0) return sy;
    if (sx == sy) return sx;
    // x^2 - y^2 G2 = (P^2 + Q^2 G1 - (R^2 + S^2 G1) G2) + (2PQ - 2RS G2) sqrt G1
    Z a = P * P + Q * Q * G1 - (R * R + S * S * G1) * G2;
    Z b = 2 * P * Q - 2 * R * S * G2;
    int sd = sgn1(a, b, G1);
    if (sd == 0) return 0;
    return sd > 0 ? sx : sy;
}

struct IC { Z x, y, r; };
// vertex of circles i<j as seen from circle k in {i,j}: W = A e + s sqrt(G) eperp, direction from c_k
struct Dir { Z A, G, ex, ey; int s; };

// returns false if degenerate or disconnected
static bool exact_map(const vector<IC>& C, Map& m) {
    int n = C.size();
    struct V { int i, j, s; };
    vector<V> verts;
    vector<vector<Z>> d2(n, vector<Z>(n));
    int par[16]; for (int i = 0; i < n; i++) par[i] = i;
    function<int(int)> fnd = [&](int x) { return par[x] == x ? x : par[x] = fnd(par[x]); };
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        Z dx = C[j].x - C[i].x, dy = C[j].y - C[i].y; Z dd = dx * dx + dy * dy; d2[i][j] = d2[j][i] = dd;
        Z sp = (C[i].r + C[j].r) * (C[i].r + C[j].r), sm = (C[i].r - C[j].r) * (C[i].r - C[j].r);
        if (dd == sp || dd == sm || dd == 0) return false;
        if (dd > sp || dd < sm) continue;
        verts.push_back({i, j, 1}); verts.push_back({i, j, -1});
        par[fnd(i)] = fnd(j);
    }
    for (int i = 1; i < n; i++) if (fnd(i) != fnd(0)) return false;
    int NV = verts.size();
    auto dirFrom = [&](int v, int k) -> Dir {   // direction of vertex v from centre of circle k (k = i or j)
        int i = verts[v].i, j = verts[v].j, s = verts[v].s;
        int o = (k == i) ? j : i;
        Z ex = C[o].x - C[k].x, ey = C[o].y - C[k].y;
        Z dd = d2[k][o];
        Z A = C[k].r * C[k].r - C[o].r * C[o].r + dd;
        Z G = 4 * C[k].r * C[k].r * dd - A * A;
        // the vertex with s=+1 is left of c_i -> c_j; seen from c_j with e = c_i - c_j it is right
        int ss = (k == i) ? s : -s;
        return {A, G, ex, ey, ss};
    };
    // side tests: power of vertex w.r.t. every other circle (triple point -> degenerate)
    for (int v = 0; v < NV; v++) {
        Dir D = dirFrom(v, verts[v].i); int i = verts[v].i;
        Z dd = d2[i][verts[v].j];
        for (int k = 0; k < n; k++) if (k != verts[v].i && k != verts[v].j) {
            Z fx = C[i].x - C[k].x, fy = C[i].y - C[k].y;
            // 2 d^2 * power = 2 d^2 (Ri^2 + |ci-ck|^2 - Rk^2) + 2 (A e + s sqrtG eperp).(ci - ck)
            Z alpha = 2 * dd * (C[i].r * C[i].r + fx * fx + fy * fy - C[k].r * C[k].r) + 2 * D.A * (D.ex * fx + D.ey * fy);
            Z beta = 2 * D.s * (-D.ey * fx + D.ex * fy);
            if (sgn1(alpha, beta, D.G) == 0) return false;
        }
    }
    // cyclic order on each circle
    m.V = NV; m.tw.assign(4 * NV, -1);
    for (int k = 0; k < n; k++) {
        vector<int> on; for (int v = 0; v < NV; v++) if (verts[v].i == k || verts[v].j == k) on.push_back(v);
        vector<Dir> D; for (int v : on) D.push_back(dirFrom(v, k));
        auto upper = [&](const Dir& d) {   // y > 0, or y == 0 and x > 0
            // W = A e + s sqrtG eperp ; eperp = (-ey, ex)
            int sy = sgn1(d.A * d.ey, Z(d.s) * d.ex, d.G);
            if (sy != 0) return sy > 0;
            int sx = sgn1(d.A * d.ex, Z(-d.s) * d.ey, d.G);
            return sx > 0;
        };
        bool degenerate = false;
        auto crossSign = [&](const Dir& a, const Dir& b) {
            Z c = a.ex * b.ey - a.ey * b.ex, dt = a.ex * b.ex + a.ey * b.ey;
            // cross = A1A2 c + A1 s2 sqrtG2 dt - s1 A2 sqrtG1 dt + s1 s2 sqrt(G1G2) c
            Z P = a.A * b.A * c, Q = Z(-a.s) * b.A * dt, R = a.A * Z(b.s) * dt, S = Z(a.s * b.s) * c;
            return sgn2(P, Q, R, S, a.G, b.G);
        };
        vector<int> ord(on.size()); iota(ord.begin(), ord.end(), 0);
        sort(ord.begin(), ord.end(), [&](int p, int q) {
            bool up = upper(D[p]), uq = upper(D[q]);
            if (up != uq) return up;
            int cs = crossSign(D[p], D[q]);
            if (cs == 0 && p != q) degenerate = true;
            return cs > 0;
        });
        if (degenerate) return false;
        int s = ord.size();
        for (int t = 0; t < s; t++) {
            int a = on[ord[t]], b = on[ord[(t + 1) % s]];
            // forward slot on circle k at vertex: circle i -> slot 0, circle j -> slot 1 if s=+1 else 3
            auto fslot = [&](int v) { return verts[v].i == k ? 0 : (verts[v].s > 0 ? 1 : 3); };
            auto bslot = [&](int v) { return verts[v].i == k ? 2 : (verts[v].s > 0 ? 3 : 1); };
            int da = 4 * a + fslot(a), db = 4 * b + bslot(b);
            m.tw[da] = db; m.tw[db] = da;
        }
    }
    for (int x : m.tw) if (x < 0) return false;
    return true;
}

int main(int argc, char** argv) {
    int N = atoi(argv[1]);
    vector<string> codes; { char fn[64]; sprintf(fn, "data/arr_%d.txt", N); ifstream in(fn); string s; while (in >> s) codes.push_back(s); }
    vector<pair<int, vector<double>>> W;
    for (int f = 2; f < argc; f++) { ifstream in(argv[f]); int id; while (in >> id) { vector<double> v(3 * N); for (auto& x : v) in >> x; W.push_back({id, v}); } }
    vector<char> ok(codes.size(), 0);
    long fail = 0, fail_mismatch = 0;
#pragma omp parallel for schedule(dynamic, 64)
    for (size_t w = 0; w < W.size(); w++) {
        int id = W[w].first; const auto& v = W[w].second;
        if (ok[id]) continue;
        double mn = 1e300, mx = -1e300;
        for (int k = 0; k < N; k++) { mn = min({mn, v[3*k] - fabs(v[3*k+2]), v[3*k+1] - fabs(v[3*k+2])}); mx = max({mx, v[3*k] + fabs(v[3*k+2]), v[3*k+1] + fabs(v[3*k+2])}); }
        bool good = false; bool mism = false;
        for (int sh : {40, 60}) {
            vector<IC> C(N);
            for (int k = 0; k < N; k++) {
                double sc = ldexp(1.0, sh) / (mx - mn);
                mpf_class X((v[3*k] - mn) * sc, 128), Y((v[3*k+1] - mn) * sc, 128), R(fabs(v[3*k+2]) * sc, 128);
                C[k] = {Z(X), Z(Y), Z(R)};
            }
            Map m; if (!exact_map(C, m)) continue;
            if (code_str(canonical(m, false).code) == codes[id]) { good = true; break; } else mism = true;
        }
#pragma omp critical
        { if (good) ok[id] = 1; else { fail++; if (mism) fail_mismatch++; } }
    }
    long cnt = 0; for (size_t i = 0; i < codes.size(); i++) if (ok[i]) { printf("%zu\n", i); cnt++; }
    fprintf(stderr, "n=%d: %zu witnesses read, %ld arrangements exactly verified, %ld witness failures (%ld map mismatches)\n",
            N, W.size(), cnt, fail, fail_mismatch);
}
