// geo.h -- my own geometry for the falsification test (written from Section 2 and 6 of the paper, not from the programs).
// Circles on S^2 are unit spacelike vectors c of R^{3,1}, <x,y> = x1y1+x2y2+x3y3-x4y4; the point p of S^2 is the null
// vector (p,1); the disc of c is {<P,c> < 0}.  In R^3 the same circle is {n.x = h}, disc {n.x < h}.
// A circle is traversed with its disc on the left (S^2 oriented by the outward normal); the map is built with the
// conventions of amap.h (darts 4v+k counterclockwise, k and k+2 on one curve), with vertices numbered by sorted keys
// (i<j, which), which = 0 iff circle i enters the disc of j there.  The rotation at every vertex is checked geometrically.
#pragma once
#include <cmath>
#include <vector>
#include <array>
#include <algorithm>
#include <random>
typedef double LD;
struct V4 { LD v[4]; };
static inline LD lip(const V4& a, const V4& b) { return a.v[0]*b.v[0] + a.v[1]*b.v[1] + a.v[2]*b.v[2] - a.v[3]*b.v[3]; }
static inline V4 lin(LD a, const V4& x, LD b, const V4& y) { V4 r; for (int i = 0; i < 4; i++) r.v[i] = a * x.v[i] + b * y.v[i]; return r; }
static inline V4 scl(LD a, const V4& x) { V4 r; for (int i = 0; i < 4; i++) r.v[i] = a * x.v[i]; return r; }
static inline V4 neg(const V4& x) { return scl(-1, x); }
static inline V4 unit_s(const V4& x) { LD q = lip(x, x); return scl(1 / std::sqrt(q), x); }       // spacelike
static inline V4 ptv(const LD* p) { V4 r = {{p[0], p[1], p[2], 1}}; return r; }
static inline V4 nullnorm(const V4& x) { return scl(1 / x.v[3], x); }                            // future null, 4th coordinate 1

// plane circle (x0,y0,r) -> unit vector; plane point Z <-> null vector (2X, 2Y, |Z|^2-1, |Z|^2+1); disc = inside of the circle
static V4 circle_from_plane(LD x0, LD y0, LD r) {
    LD z2 = x0 * x0 + y0 * y0; V4 c = {{-x0 / r, -y0 / r, (1 - z2 + r * r) / (2 * r), -(1 + z2 - r * r) / (2 * r)}}; return c;
}
// Euclidean generalized cross product of three vectors of R^4; with the metric applied first it gives a vector
// Lorentz-orthogonal to a, b, c
static V4 cross4(const V4& a, const V4& b, const V4& c) {
    V4 A = a, B = b, Cc = c; A.v[3] = -A.v[3]; B.v[3] = -B.v[3]; Cc.v[3] = -Cc.v[3];
    auto det3 = [](LD a1, LD a2, LD a3, LD b1, LD b2, LD b3, LD c1, LD c2, LD c3) { return a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1); };
    V4 w;
    w.v[0] =  det3(A.v[1], A.v[2], A.v[3], B.v[1], B.v[2], B.v[3], Cc.v[1], Cc.v[2], Cc.v[3]);
    w.v[1] = -det3(A.v[0], A.v[2], A.v[3], B.v[0], B.v[2], B.v[3], Cc.v[0], Cc.v[2], Cc.v[3]);
    w.v[2] =  det3(A.v[0], A.v[1], A.v[3], B.v[0], B.v[1], B.v[3], Cc.v[0], Cc.v[1], Cc.v[3]);
    w.v[3] = -det3(A.v[0], A.v[1], A.v[2], B.v[0], B.v[1], B.v[2], Cc.v[0], Cc.v[1], Cc.v[2]);
    return w;
}

struct C3 { LD n[3], h, a[3], b[3], rho; };      // plane n.x = h (|n| = 1), disc n.x < h, frame a x b = -n, radius rho
static inline LD dot3(const LD* x, const LD* y) { return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]; }
static inline void cross3(const LD* x, const LD* y, LD* z) { z[0] = x[1] * y[2] - x[2] * y[1]; z[1] = x[2] * y[0] - x[0] * y[2]; z[2] = x[0] * y[1] - x[1] * y[0]; }
static inline void norm3(LD* x) { LD s = std::sqrt(dot3(x, x)); for (int i = 0; i < 3; i++) x[i] /= s; }
static C3 to3(const V4& c) {
    C3 r; LD s = std::sqrt(c.v[0] * c.v[0] + c.v[1] * c.v[1] + c.v[2] * c.v[2]);
    for (int i = 0; i < 3; i++) r.n[i] = c.v[i] / s;
    r.h = c.v[3] / s; r.rho = std::sqrt(std::max((LD)0, 1 - r.h * r.h));
    LD t[3] = {1, 0, 0}; if (std::fabs(r.n[0]) > 0.6) { t[0] = 0; t[1] = 1; }
    LD d = dot3(t, r.n); for (int i = 0; i < 3; i++) r.a[i] = t[i] - d * r.n[i];
    norm3(r.a); LD mn[3] = {-r.n[0], -r.n[1], -r.n[2]}; cross3(mn, r.a, r.b);     // b = -n x a  =>  a x b = -n
    return r;
}
static inline LD angle_on(const C3& C, const LD* x) { LD y[3]; for (int i = 0; i < 3; i++) y[i] = x[i] - C.h * C.n[i]; return std::atan2(dot3(y, C.b), dot3(y, C.a)); }
static inline void point_on(const C3& C, LD phi, LD* x) { for (int i = 0; i < 3; i++) x[i] = C.h * C.n[i] + C.rho * (std::cos(phi) * C.a[i] + std::sin(phi) * C.b[i]); }
static inline void tangent_at(const C3& C, const LD* x, LD* T) { cross3(x, C.n, T); }     // direction of traversal (disc on the left)
static inline bool inside(const C3& C, const LD* x) { return dot3(C.n, x) < C.h; }

// crossing points of two circles in R^3; returns false if they do not cross
static bool crossings3(const C3& A, const C3& B, LD P[2][3], LD* qmargin = nullptr) {
    LD g = dot3(A.n, B.n), det = 1 - g * g; if (det <= 1e-300) return false;
    LD a = (A.h - g * B.h) / det, b = (B.h - g * A.h) / det;
    LD x0[3]; for (int i = 0; i < 3; i++) x0[i] = a * A.n[i] + b * B.n[i];
    LD q = 1 - dot3(x0, x0); if (qmargin) *qmargin = q;
    if (q <= 0) return false;
    LD u[3]; cross3(A.n, B.n, u); norm3(u); LD s = std::sqrt(q);
    for (int i = 0; i < 3; i++) { P[0][i] = x0[i] + s * u[i]; P[1][i] = x0[i] - s * u[i]; }
    return true;
}

struct Geo {                                    // a drawing with its map
    int n = 0; std::vector<V4> c; std::vector<C3> c3;
    AMap m; bool ok = false; std::string why;
    std::vector<std::array<int, 3>> key;         // vertex -> (i, j, which)
    std::vector<std::array<LD, 3>> X;            // vertex -> point
    std::vector<int> dcirc, dsig;                // dart -> circle label, +1 if along the traversal (disc on the left), -1 otherwise
    std::vector<std::vector<std::pair<LD, int>>> onc;   // circle -> (angle, vertex) sorted
    LD minsep = 1;                               // smallest separation found (diagnostics)
    int freec = 0;
};

static Geo build_geo(const std::vector<V4>& circles, LD eps = 1e-10) {
    Geo G; G.n = (int)circles.size(); G.c = circles; G.c3.resize(G.n);
    for (int i = 0; i < G.n; i++) G.c3[i] = to3(circles[i]);
    struct Pt { int i, j, which; LD x[3]; };
    std::vector<Pt> pts;
    for (int i = 0; i < G.n; i++) for (int j = i + 1; j < G.n; j++) {
        LD k = lip(G.c[i], G.c[j]); LD margin = 1 - std::fabs(k);
        G.minsep = std::min(G.minsep, std::fabs(margin));
        if (std::fabs(margin) < eps) { G.why = "near tangency"; return G; }
        LD P[2][3], q; bool cr = crossings3(G.c3[i], G.c3[j], P, &q);
        if (cr != (margin > 0)) { G.why = "crossing test disagrees"; return G; }
        if (!cr) continue;
        int ty[2];
        for (int s = 0; s < 2; s++) { LD T[3]; tangent_at(G.c3[i], P[s], T); LD dd = dot3(G.c3[j].n, T); ty[s] = dd < 0 ? 0 : 1;
            LD Tj[3]; tangent_at(G.c3[j], P[s], Tj); LD dj = dot3(G.c3[i].n, Tj); int tyj = dj < 0 ? 0 : 1;
            if (tyj == ty[s]) { G.why = "types inconsistent"; return G; } }
        if (ty[0] == ty[1]) { G.why = "both crossings of one type"; return G; }
        for (int s = 0; s < 2; s++) { Pt p; p.i = i; p.j = j; p.which = ty[s]; for (int t = 0; t < 3; t++) p.x[t] = P[s][t]; pts.push_back(p); }
    }
    // triple points
    for (auto& p : pts) for (int k = 0; k < G.n; k++) if (k != p.i && k != p.j) {
        LD d = std::fabs(dot3(G.c3[k].n, p.x) - G.c3[k].h); G.minsep = std::min(G.minsep, d);
        if (d < eps) { G.why = "near triple point"; return G; }
    }
    std::sort(pts.begin(), pts.end(), [](const Pt& a, const Pt& b) { return std::make_tuple(a.i, a.j, a.which) < std::make_tuple(b.i, b.j, b.which); });
    int V = (int)pts.size(); G.m.V = V; G.m.e.assign(4 * V, -1); G.key.resize(V); G.X.resize(V); G.dcirc.assign(4 * V, -1); G.dsig.assign(4 * V, 0);
    std::map<std::array<int, 3>, int> vid;
    for (int v = 0; v < V; v++) { G.key[v] = {pts[v].i, pts[v].j, pts[v].which}; for (int t = 0; t < 3; t++) G.X[v][t] = pts[v].x[t]; vid[G.key[v]] = v; }
    // dart of circle a at vertex v, forward or backward (positions as in from_sequences of amap.h)
    auto dart = [&](int a, int v, bool forward) { int i = G.key[v][0], which = G.key[v][2]; bool small = (a == i); int pos;
        if (which == 0) pos = small ? 1 : 0; else pos = small ? 0 : 1; if (!forward) pos += 2; return 4 * v + pos; };
    G.onc.assign(G.n, {});
    for (int v = 0; v < V; v++) for (int a : {G.key[v][0], G.key[v][1]}) G.onc[a].push_back({angle_on(G.c3[a], G.X[v].data()), v});
    G.freec = 0;
    for (int a = 0; a < G.n; a++) {
        auto& L = G.onc[a]; std::sort(L.begin(), L.end());
        if (L.empty()) { G.freec++; continue; }
        for (size_t t = 0; t < L.size(); t++) {
            LD gap = (t + 1 < L.size() ? L[t + 1].first : L[0].first + 2 * M_PI) - L[t].first;
            G.minsep = std::min(G.minsep, gap * G.c3[a].rho);
            if (gap * G.c3[a].rho < eps) { G.why = "points too close on a circle"; return G; }
            int x = dart(a, L[t].second, true), y = dart(a, L[(t + 1) % L.size()].second, false);
            if (G.m.e[x] >= 0 || G.m.e[y] >= 0) { G.why = "dart used twice"; return G; }
            G.m.e[x] = y; G.m.e[y] = x;
            G.dcirc[x] = a; G.dsig[x] = 1; G.dcirc[y] = a; G.dsig[y] = -1;
        }
    }
    for (int d = 0; d < 4 * V; d++) if (G.m.e[d] < 0) { G.why = "unassigned dart"; return G; }
    // rotation check: the four darts at every vertex are counterclockwise around the outward normal
    for (int v = 0; v < V; v++) {
        LD u[4][3];
        for (int k = 0; k < 4; k++) { int d = 4 * v + k; LD T[3]; tangent_at(G.c3[G.dcirc[d]], G.X[v].data(), T); for (int t = 0; t < 3; t++) u[k][t] = G.dsig[d] * T[t]; }
        for (int k = 0; k < 4; k++) { LD w[3]; cross3(u[k], u[(k + 1) % 4], w); if (dot3(w, G.X[v].data()) <= 0) { G.why = "rotation not counterclockwise"; return G; } }
    }
    G.ok = true; return G;
}

// circle at an angle phi given as a point of R^3
static void circ_point(const C3& C, LD phi, LD* x) { point_on(C, phi, x); }

// random Lorentz transformation (rotation and boost) applied to all circles
static void random_lorentz(std::vector<V4>& cs, std::mt19937_64& rng, LD maxeta) {
    std::normal_distribution<LD> N(0, 1); std::uniform_real_distribution<LD> U(0, 1);
    // rotation from a random unit quaternion
    LD q[4]; LD s = 0; for (int i = 0; i < 4; i++) { q[i] = N(rng); s += q[i] * q[i]; } s = std::sqrt(s); for (int i = 0; i < 4; i++) q[i] /= s;
    LD a = q[0], b = q[1], c = q[2], d = q[3];
    LD Rm[3][3] = {{a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)}, {2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)}, {2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d}};
    LD u[3] = {N(rng), N(rng), N(rng)}; norm3(u); LD eta = maxeta * U(rng), ch = std::cosh(eta), sh = std::sinh(eta);
    for (auto& x : cs) {
        LD y[3]; for (int i = 0; i < 3; i++) y[i] = Rm[i][0] * x.v[0] + Rm[i][1] * x.v[1] + Rm[i][2] * x.v[2];
        LD ux = dot3(u, y), t = x.v[3];
        for (int i = 0; i < 3; i++) x.v[i] = y[i] + (ch - 1) * ux * u[i] - sh * t * u[i];
        x.v[3] = ch * t - sh * ux;
    }
}
