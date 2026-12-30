// geotest.cpp -- falsification test of the seven motion rules (paper, Section 6) on real drawings.
// For a drawing of arrangement T (data/wit_6.txt) and every rule instance that the programs list (lists.h = flow2.cpp of the
// independent check, instrumented), the motion of the paper is carried out with exact formulas for the times of all
// possible events (a moving circle through a vertex, two circles touching, a circle vanishing), the first one is taken,
// the arrangement T' just after it is built from the circles, and it is checked
//   (geo) the map just before the event is T itself (no event was missed),
//   (op)  the event, identified from the geometry, applied to the map of T with the operations of ops.h gives T',
//   (i)   the event is of a kind and at a face that the paper's list for this rule allows (my reading of the text),
//   (ii)  T' is among the targets that the program lists for this instance,
//   (iii) T' is not one of the 8,761 excluded arrangements, and every instance has a target that is not excluded.
// usage: geotest ARR6 ARR5 WIT6 CLASSES NSAMPLE SEED [NSCALE] > report
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <map>
#include <set>
#include <unordered_map>
#include <fstream>
#include <sstream>
#include <algorithm>
#include <numeric>
#include <random>
#include <tuple>
#include <mutex>
#include <ctime>
#include <cstring>
#include "lists.h"
#include "geo.h"
using namespace std;
unordered_map<string, int> H6, H5;
static vector<char> EXCL;          // 8,761 excluded

static vector<string> read_lines(const char* fn) { vector<string> v; ifstream f(fn); string s; while (getline(f, s)) if (!s.empty()) v.push_back(s); return v; }

// target of a geometric configuration: index, -1 (components all drawable), -2 (contains a bad five), -3 invalid
static int geo_target(const Geo& G, string* err) {
    vector<char> alive(G.m.V, 1); vector<AMap> comps; vector<int> ncv; int fc = 0;
    if (G.m.V) components(G.m, alive, comps, ncv, &fc);
    int tot = G.freec; bool bad = false;
    if (comps.size() == 1 && G.freec == 0) {
        string w = check_arrangement(comps[0], 6); if (!w.empty()) { *err = "invalid: " + w; return -3; }
        auto it = H6.find(hexs(canon(comps[0]).code)); if (it == H6.end()) { *err = "not in list"; return -3; }
        return it->second;
    }
    for (size_t i = 0; i < comps.size(); i++) {
        tot += ncv[i]; string w = check_arrangement(comps[i], ncv[i]); if (!w.empty()) { *err = "invalid comp: " + w; return -3; }
        if (ncv[i] == 5) { auto it = H5.find(hexs(canon(comps[i]).code)); if (it == H5.end()) { *err = "comp not in list"; return -3; } if (BAD5L.count(it->second)) bad = true; }
    }
    if (tot != 6) { *err = "curves lost"; return -3; }
    return bad ? -2 : -1;
}

struct Motion {
    char fam = 0;                    // 'e' elliptic pencil, 'h' hyperbolic (limit point), 'p' parabolic, 's' scaling
    int a = -1;                      // moving circle (label)
    V4 e1, e2; LD kappa = 0; int dir = 1; LD sgn = 1; LD tend = 1e300; bool outward = true;
    vector<V4> base; vector<C3> pl;  // circles at the start; planes for scaling
    vector<V4> at(LD tau) const {
        vector<V4> r = base;
        if (fam == 'e') { LD th = dir * tau; r[a] = lin(cos(th), e1, sin(th), e2); }
        else if (fam == 'h') { r[a] = scl(sgn / sqrt(1 + 2 * tau * kappa), lin(1, e1, -tau, e2)); }
        else if (fam == 'p') { r[a] = lin(1, e1, dir * tau, e2); }
        else if (fam == 's') { LD t = outward ? 1 + tau : 1 - tau;
            for (size_t i = 0; i < r.size(); i++) { LD h = t * pl[i].h, s = sqrt(1 - h * h); V4 c = {{pl[i].n[0] / s, pl[i].n[1] / s, pl[i].n[2] / s, h / s}}; r[i] = c; } }
        return r;
    }
};
struct Cand { LD tau; char kind; int i, j, k, v; };   // 'T': circle i through vertex v of j,k (or triple i,j,k for scaling); 'G': i touches j; 'Z': circle i vanishes

static void add_tau(vector<Cand>& out, LD tau, const Cand& c0, LD tend) { if (tau > 1e-14 && tau < tend * (1 - 1e-12)) { Cand c = c0; c.tau = tau; out.push_back(c); } }

static vector<Cand> candidates(const Motion& M, const Geo& G0, int excludeA) {
    vector<Cand> out;
    if (M.fam == 's') {
        int n = (int)M.pl.size();
        for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
            const C3 &A = M.pl[i], &B = M.pl[j]; LD g = dot3(A.n, B.n), det = 1 - g * g;
            LD a = (A.h - g * B.h) / det, b = (B.h - g * A.h) / det; LD d = sqrt(a * A.h + b * B.h);
            Cand c0{0, 'G', i, j, -1, -1};
            if (M.outward && d < 1) add_tau(out, 1 / d - 1, c0, M.tend);
            if (!M.outward && d > 1) add_tau(out, 1 - 1 / d, c0, M.tend);
            for (int k = j + 1; k < n; k++) {
                const C3& Cc = M.pl[k];
                LD m[3][4] = {{A.n[0], A.n[1], A.n[2], A.h}, {B.n[0], B.n[1], B.n[2], B.h}, {Cc.n[0], Cc.n[1], Cc.n[2], Cc.h}};
                LD D = m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1]) - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0]) + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]);
                if (fabs(D) < 1e-15) continue;
                LD X[3];
                for (int t = 0; t < 3; t++) { LD mm[3][3]; for (int r = 0; r < 3; r++) for (int s = 0; s < 3; s++) mm[r][s] = (s == t) ? m[r][3] : m[r][s];
                    X[t] = (mm[0][0] * (mm[1][1] * mm[2][2] - mm[1][2] * mm[2][1]) - mm[0][1] * (mm[1][0] * mm[2][2] - mm[1][2] * mm[2][0]) + mm[0][2] * (mm[1][0] * mm[2][1] - mm[1][1] * mm[2][0])) / D; }
                LD r = sqrt(dot3(X, X)); Cand c1{0, 'T', i, j, k, -1};
                if (M.outward && r < 1) add_tau(out, 1 / r - 1, c1, M.tend);
                if (!M.outward && r > 1) add_tau(out, 1 - 1 / r, c1, M.tend);
            }
            (void)c0;
        }
        sort(out.begin(), out.end(), [](const Cand& x, const Cand& y) { return x.tau < y.tau; });
        return out;
    }
    int a = M.a;
    // a vertex of two other circles
    for (int v = 0; v < G0.m.V; v++) {
        int j = G0.key[v][0], k = G0.key[v][1]; if (j == a || k == a) continue;
        if (excludeA >= 0 && (j == excludeA || k == excludeA)) continue;
        V4 P = ptv(G0.X[v].data()); Cand c0{0, 'T', a, j, k, v};
        if (M.fam == 'e') {
            LD al = lip(P, M.e1), be = lip(P, M.e2); LD th = atan2(-al, be);
            LD tau = fmod(M.dir * th, (LD)M_PI); if (tau < 0) tau += M_PI; add_tau(out, tau, c0, M.tend);
        } else if (M.fam == 'h') { LD s = lip(P, M.e1) / lip(P, M.e2); add_tau(out, s, c0, M.tend); }
        else if (M.fam == 'p') { LD s = -lip(P, M.e1) / lip(P, M.e2); add_tau(out, M.dir * s, c0, M.tend); }
    }
    for (int D = 0; D < (int)G0.c.size(); D++) {
        if (D == a || D == excludeA) continue;
        const V4& d = G0.c[D]; Cand c0{0, 'G', a, D, -1, -1};
        if (M.fam == 'e') {
            LD al = lip(M.e1, d), be = lip(M.e2, d), R = hypot(al, be); if (R <= 1) continue;
            LD ph = atan2(be, al), de = acos(1 / R);
            for (LD th : {ph + de, ph - de}) { LD tau = fmod(M.dir * th, (LD)M_PI); if (tau < 0) tau += M_PI; add_tau(out, tau, c0, M.tend); }
        } else if (M.fam == 'h') {
            LD ga = lip(M.e1, d), de = lip(M.e2, d), ka = M.kappa;
            LD A = de * de, B = -2 * (ga * de + ka), Cq = ga * ga - 1, disc = B * B - 4 * A * Cq;
            if (A < 1e-300 || disc < 0) continue;
            LD sq = sqrt(disc); LD q = -0.5 * (B + (B >= 0 ? sq : -sq));
            LD r1 = q / A, r2 = (q != 0) ? Cq / q : r1;
            add_tau(out, r1, c0, M.tend); if (fabs(r2 - r1) > 0) add_tau(out, r2, c0, M.tend);
        } else if (M.fam == 'p') {
            LD w = lip(M.e2, d), g = lip(M.e1, d);
            for (LD sgn : {1.0, -1.0}) { LD s = (sgn - g) / w; add_tau(out, M.dir * s, c0, M.tend); }
        }
    }
    sort(out.begin(), out.end(), [](const Cand& x, const Cand& y) { return x.tau < y.tau; });
    return out;
}

// ---------------- per-arrangement data ----------------
struct Ctx {
    const Geo* G; AMap m; Info I;
    vector<int> curveOf, labelOf, inbit, dirsign;       // label -> curve id, curve id -> label, map bit of the inside face, +1 if map-forward = traversal
    vector<vector<int>> xs;                             // curve id -> forward darts in order
    vector<int> edgeOf, sideOf;                         // dart of curve c -> edge index k, side (0: face on its left is left of forward)
};
static int mapbit(const Ctx& X, int lab, bool ins) { return ins ? X.inbit[lab] : 1 - X.inbit[lab]; }

static Ctx make_ctx(const Geo& G) {
    Ctx X; X.G = &G; X.m = G.m; X.I = analyse(G.m); int n = X.I.n;
    X.curveOf.assign(6, -1); X.labelOf.assign(n, -1); X.inbit.assign(6, 0); X.dirsign.assign(6, 0);
    for (int d = 0; d < 4 * G.m.V; d++) { int a = G.dcirc[d], cc = X.I.cid[d];
        if (X.curveOf[a] < 0) X.curveOf[a] = cc; else if (X.curveOf[a] != cc) { fprintf(stderr, "curve labels inconsistent\n"); exit(1); }
        X.labelOf[cc] = a;
        if (G.dsig[d] == 1) { X.inbit[a] = (X.I.side[X.I.fid[d]] >> cc) & 1; X.dirsign[a] = X.I.fwd[d] ? 1 : -1; } }
    X.xs.assign(n, {}); X.edgeOf.assign(4 * G.m.V, -1); X.sideOf.assign(4 * G.m.V, -1);
    for (int c = 0; c < n; c++) {
        int d0 = -1; for (int d = 0; d < 4 * G.m.V; d++) if (X.I.cid[d] == c && X.I.fwd[d]) { d0 = d; break; }
        int x = d0; do { X.xs[c].push_back(x); x = opp(G.m.e[x]); } while (x != d0);
        for (size_t k = 0; k < X.xs[c].size(); k++) { int f = X.xs[c][k], b = G.m.e[f]; X.edgeOf[f] = (int)k; X.sideOf[f] = 0; X.edgeOf[b] = (int)k; X.sideOf[b] = 1; }
    }
    return X;
}
// point on edge k of curve c at fraction lam (map-forward direction)
static void edge_point(const Ctx& X, int c, int k, LD lam, LD* out) {
    const Geo& G = *X.G; int a = X.labelOf[c]; int d = X.xs[c][k]; int u = d >> 2, u2 = G.m.e[d] >> 2;
    LD p1 = angle_on(G.c3[a], G.X[u].data()), p2 = angle_on(G.c3[a], G.X[u2].data());
    LD phi;
    if (X.dirsign[a] > 0) { LD D = fmod(p2 - p1 + 4 * M_PI, 2 * M_PI); if (X.xs[c].size() == 1) D = 2 * M_PI; phi = p1 + lam * D; }
    else { LD D = fmod(p1 - p2 + 4 * M_PI, 2 * M_PI); if (X.xs[c].size() == 1) D = 2 * M_PI; phi = p1 - lam * D; }
    point_on(G.c3[a], phi, out);
}

// ---------------- identification of the first event from the geometry just before it ----------------
struct Ident { char kind = '?'; int face = -1, x = -1, z = -1; string err; };
static int nearest_cross(const C3& A, const C3& B, const LD* P, LD* out) {
    LD Q[2][3]; if (!crossings3(A, B, Q)) return -1;
    LD d0 = 0, d1 = 0; for (int t = 0; t < 3; t++) { d0 += (Q[0][t] - P[t]) * (Q[0][t] - P[t]); d1 += (Q[1][t] - P[t]) * (Q[1][t] - P[t]); }
    int s = d0 <= d1 ? 0 : 1; for (int t = 0; t < 3; t++) out[t] = Q[s][t]; return s;
}
static void sphere_norm(LD* y) { norm3(y); }
// the dart of circle lab (in the map of Gm, built from configuration Gm) on the edge that contains the direction of point P,
// oriented so that the face on its left lies on the side "ins" of the circle
static int edge_dart_at(const Geo& Gm, int lab, const LD* P, bool ins) {
    auto& L = Gm.onc[lab]; if (L.empty()) return -1;
    LD ph = angle_on(Gm.c3[lab], P); int idx = -1;
    for (size_t t = 0; t < L.size(); t++) { LD a0 = L[t].first, a1 = (t + 1 < L.size()) ? L[t + 1].first : L[0].first + 2 * M_PI;
        LD p = ph; while (p < a0) p += 2 * M_PI; while (p >= a0 + 2 * M_PI) p -= 2 * M_PI; if (p < a1) { idx = (int)t; break; } }
    if (idx < 0) return -1;
    int v = L[idx].second; int i = Gm.key[v][0], which = Gm.key[v][2]; bool small = (lab == i); int pos = (which == 0) ? (small ? 1 : 0) : (small ? 0 : 1);
    int fwdd = 4 * v + pos;                      // traversal-forward dart at v: its left face is inside the disc
    return ins ? fwdd : Gm.m.e[fwdd];
}

static Ident identify(const Ctx& X, const Motion& M, const Cand& ev, const vector<V4>& cminus, const Geo& Gm) {
    Ident R; const Info& I = X.I;
    vector<C3> c3(cminus.size()); for (size_t i = 0; i < cminus.size(); i++) c3[i] = to3(cminus[i]);
    if (ev.kind == 'T') {
        // three circles i, j, k; the point of the event
        int i = ev.i, j = ev.j, k = ev.k; LD P[3];
        if (M.fam == 's') { vector<V4> cs = M.at(ev.tau); C3 A = to3(cs[i]), B = to3(cs[j]); LD Q[2][3]; LD q; crossings3(A, B, Q, &q);
            // at the event the crossing point of i and j that lies on k
            C3 K = to3(cs[k]); LD d0 = fabs(dot3(K.n, Q[0]) - K.h), d1 = fabs(dot3(K.n, Q[1]) - K.h); for (int t = 0; t < 3; t++) P[t] = (d0 < d1 ? Q[0][t] : Q[1][t]); }
        else for (int t = 0; t < 3; t++) P[t] = X.G->X[ev.v][t];
        LD xij[3], xik[3], xjk[3]; int sij = nearest_cross(c3[i], c3[j], P, xij), sik = nearest_cross(c3[i], c3[k], P, xik), sjk = nearest_cross(c3[j], c3[k], P, xjk);
        if (sij < 0 || sik < 0 || sjk < 0) { R.err = "triple: pair does not cross"; return R; }
        LD y[3]; for (int t = 0; t < 3; t++) y[t] = xij[t] + xik[t] + xjk[t]; sphere_norm(y);
        // vertex of j,k (fixed in one-circle motions) in the map
        int jj = min(j, k), kk = max(j, k); LD T[3]; tangent_at(c3[jj], xjk, T); int which = dot3(c3[kk].n, T) < 0 ? 0 : 1;
        int v = -1; for (int w = 0; w < Gm.m.V; w++) if (Gm.key[w][0] == jj && Gm.key[w][1] == kk && Gm.key[w][2] == which) v = w;
        if (v < 0) { R.err = "triple: vertex not found"; return R; }
        int cj = X.curveOf[jj], ck = X.curveOf[kk];
        int third = (i != jj && i != kk) ? i : (j != jj && j != kk) ? j : k; int c3rd = X.curveOf[third];
        // the triangles at v with an edge on the third circle; if there is one, it is the face; otherwise the quadrant of the small triangle decides
        set<int> tri; for (int t = 0; t < 4; t++) { int f = I.fid[4 * v + t]; if (I.fsize[f] == 3) for (int d : I.fd[f]) if (I.cid[d] == c3rd) tri.insert(f); }
        if (tri.empty()) { R.err = "triple: no triangle at the vertex with the third circle"; return R; }
        if (tri.size() == 1) R.face = *tri.begin();
        else {
            // the small triangle at v is bounded by the ray of jj towards its crossing with the third circle and the ray of kk
            // towards its crossing with the third circle; its side of jj is the side into which the kk-ray points, and conversely
            LD xa[3], xb[3]; nearest_cross(c3[third], c3[jj], P, xa); nearest_cross(c3[third], c3[kk], P, xb);
            LD Tj[3], Tk[3]; tangent_at(c3[jj], xjk, Tj); tangent_at(c3[kk], xjk, Tk);      // at the vertex in the configuration just before
            LD dj = 0, dk = 0; for (int t = 0; t < 3; t++) { dj += (xa[t] - xjk[t]) * Tj[t]; dk += (xb[t] - xjk[t]) * Tk[t]; }
            LD rj[3], rk[3]; for (int t = 0; t < 3; t++) { rj[t] = (dj > 0 ? 1 : -1) * Tj[t]; rk[t] = (dk > 0 ? 1 : -1) * Tk[t]; }
            int bj = mapbit(X, jj, dot3(c3[jj].n, rk) < 0), bk = mapbit(X, kk, dot3(c3[kk].n, rj) < 0);
            for (int t = 0; t < 4; t++) { int f = I.fid[4 * v + t]; if ((((I.side[f] >> cj) & 1) == bj) && (((I.side[f] >> ck) & 1) == bk)) R.face = f; }
            if (R.face < 0 || !tri.count(R.face)) {
                if (getenv("DEBUGID")) {
                    fprintf(stderr, "DEBUG triple i=%d j=%d k=%d third=%d v=%d key=(%d,%d,%d) bits y: j%d k%d\n", i, j, k, third, v, Gm.key[v][0], Gm.key[v][1], Gm.key[v][2], bj, bk);
                    for (int t = 0; t < 4; t++) { int f = I.fid[4 * v + t]; fprintf(stderr, "   face %d size %d bits j%d k%d curves:", f, I.fsize[f], (I.side[f] >> cj) & 1, (I.side[f] >> ck) & 1); for (int d : I.fd[f]) fprintf(stderr, " %d", X.labelOf[I.cid[d]]); fprintf(stderr, "\n"); }
                    fprintf(stderr, "   P %.6f %.6f %.6f  xij %.6f %.6f %.6f  xik %.6f %.6f %.6f  xjk %.6f %.6f %.6f\n", (double)P[0], (double)P[1], (double)P[2], (double)xij[0], (double)xij[1], (double)xij[2], (double)xik[0], (double)xik[1], (double)xik[2], (double)xjk[0], (double)xjk[1], (double)xjk[2]);
                }
                R.err = "triple: two triangles, quadrant undecided"; R.face = -1; return R; }
        }
        if (I.fsize[R.face] != 3) { R.err = "triple: face is not a triangle"; return R; }
        set<int> cs; for (int d : I.fd[R.face]) cs.insert(X.labelOf[I.cid[d]]);
        if (cs != set<int>{i, j, k}) { R.err = "triple: triangle of other circles"; return R; }
        R.kind = 'F'; return R;
    }
    if (ev.kind == 'G') {
        int i = ev.i, j = ev.j;
        bool crossed = I.cross[X.curveOf[i]][X.curveOf[j]];
        if (crossed) {
            LD Q[2][3]; if (!crossings3(c3[i], c3[j], Q)) { R.err = "collapse: no crossing before"; return R; }
            LD mid[2][3];
            for (int s = 0; s < 2; s++) { const C3& C = c3[s == 0 ? i : j]; LD a0 = angle_on(C, Q[0]), a1 = angle_on(C, Q[1]); LD dd = a1 - a0; while (dd > M_PI) dd -= 2 * M_PI; while (dd < -M_PI) dd += 2 * M_PI; point_on(C, a0 + dd / 2, mid[s]); }
            LD y[3]; for (int t = 0; t < 3; t++) y[t] = mid[0][t] + mid[1][t]; sphere_norm(y);
            int ci = X.curveOf[i], cj = X.curveOf[j]; int bi = mapbit(X, i, inside(c3[i], y)), bj = mapbit(X, j, inside(c3[j], y));
            vector<int> dg; for (int f = 0; f < I.F; f++) if (I.fsize[f] == 2) { set<int> cs; for (int d : I.fd[f]) cs.insert(I.cid[d]); if (cs == set<int>{ci, cj}) dg.push_back(f); }
            if (dg.empty()) { R.err = "collapse: the two circles have no digon"; return R; }
            if (dg.size() == 1) R.face = dg[0];
            else for (int f : dg) if ((((I.side[f] >> ci) & 1) == bi) && (((I.side[f] >> cj) & 1) == bj)) R.face = f;
            if (R.face < 0) { R.err = "collapse: two digons, undecided"; return R; }
            R.kind = 'C'; return R;
        }
        // creation: the point of contact
        vector<V4> cs = M.at(ev.tau); LD k = lip(cs[i], cs[j]); V4 Pn = (k > 0) ? lin(1, cs[i], -1, cs[j]) : lin(1, cs[i], 1, cs[j]);
        if (Pn.v[3] < 0) Pn = neg(Pn); Pn = nullnorm(Pn); LD P[3] = {Pn.v[0], Pn.v[1], Pn.v[2]};
        // side of i that contains j, and of j that contains i (just before)
        LD pj[3], pi_[3]; point_on(c3[j], 0.3, pj); point_on(c3[i], 0.3, pi_);
        bool jin = inside(c3[i], pj), iin = inside(c3[j], pi_);
        int x = edge_dart_at(Gm, i, P, jin), z = edge_dart_at(Gm, j, P, iin);
        if (x < 0 || z < 0) { R.err = "creation: edge not found"; return R; }
        if (I.fid[x] != I.fid[z]) { R.err = "creation: edges not on one face"; return R; }
        R.kind = 'N'; R.face = I.fid[x]; R.x = x; R.z = z; return R;
    }
    R.err = "kind"; return R;
}
static int predicted(const Ctx& X, const Ident& id) {
    if (id.kind == 'F') return target_of(ev_flip(X.m, X.I.fd[id.face][0]), 6);
    if (id.kind == 'C') return target_of(ev_collapse(X.m, X.I.fd[id.face][0]), 6);
    if (id.kind == 'N') return target_of(ev_create(X.m, id.x, id.z), 6);
    return -9;
}
// ---------------- the paper's list (my reading of Section 6) ----------------
static bool paper_ok(const Ctx& X, const InstP& q, const Ident& id, string* why) {
    const Info& I = X.I; int c = q.c; int f = id.face;
    auto faceHasCurve = [&](int ff, int cc) { for (int d : I.fd[ff]) if (I.cid[d] == cc) return true; return false; };
    // the edge of c on the face and the side of the face (0: left of the forward dart)
    int k = -1, s = -1;
    if (q.rule != 'O' && q.rule != 'I') {
        if (id.kind == 'N') { int dx = (I.cid[id.x] == c) ? id.x : id.z; if (I.cid[dx] != c) { *why = "creation without the moving circle"; return false; } k = X.edgeOf[dx]; s = X.sideOf[dx]; }
        else { for (int d : I.fd[f]) if (I.cid[d] == c) { k = X.edgeOf[d]; s = X.sideOf[d]; } if (k < 0) { *why = "face without an edge on the moving circle"; return false; } }
    }
    int otherN = -1; if (id.kind == 'N') otherN = (I.cid[id.x] == c) ? I.cid[id.z] : I.cid[id.x];
    switch (q.rule) {
    case 'O': if (id.kind == 'N') { *why = "outward: creation"; return false; }
              if (id.kind == 'F') { int cc[3], t = 0; for (int d : I.fd[f]) cc[t++] = I.cid[d]; if (!I.krupp[cc[0]][cc[1]][cc[2]]) { *why = "outward: NonKrupp flip"; return false; } }
              return true;
    case 'I': if (id.kind == 'C') { *why = "inward: collapse"; return false; }
              if (id.kind == 'F') { int cc[3], t = 0; for (int d : I.fd[f]) cc[t++] = I.cid[d]; if (I.krupp[cc[0]][cc[1]][cc[2]]) { *why = "inward: Krupp flip"; return false; } }
              return true;
    case 'S': { int sb = (I.side[f] >> c) & 1; if (sb != q.side) { *why = "shrink: face on the other side"; return false; }
              if (id.kind == 'N') { int D = otherN; int dD = -1; for (int d = 0; d < 4 * X.m.V; d++) if (I.cid[d] == D) { dD = d; break; } if (((I.side[I.fid[dD]] >> c) & 1) != q.side) { *why = "shrink: D on the other side"; return false; } }
              return true; }
    case 'P': { int bits = I.side[f]; bool inW = ((((bits >> c) ^ (bits >> q.A)) & 1) == (q.side == 0 ? 1 : 0));
              if (!inW) { *why = "pencil: face not in W"; return false; }
              if (id.kind != 'N' && faceHasCurve(f, q.A)) { *why = "pencil: face with an edge on A"; return false; }
              if (id.kind == 'N' && I.cross[c][otherN]) { *why = "pencil: creation with a crossing circle"; return false; }
              return true; }
    case 'V': { bool arc1 = (k >= q.s0 && k < q.t0); int want = arc1 ? q.side : 1 - q.side; if (s != want) { *why = "pivot: face behind its edge"; return false; } return true; }
    case 'L': { if (s != q.side) { *why = "parallel: face on the other side"; return false; } if (id.kind != 'N' && k == q.e1) { *why = "parallel: flip/collapse at e1"; return false; } return true; }
    case 'E': { if (k == q.e1 || k == q.e2) { if (id.kind != 'N') { *why = "edge pivot: flip/collapse at e1/e2"; return false; } return true; }
              bool arcA = (k > q.e1 && k < q.e2); int want = arcA ? q.side : 1 - q.side; if (s != want) { *why = "edge pivot: face behind its edge"; return false; } return true; }
    }
    *why = "rule?"; return false;
}

// ---------------- statistics ----------------
struct Stat { long inst = 0, ev = 0, F = 0, C = 0, N = 0, X = 0, noev = 0, simul_retry = 0, simul_left = 0, geofail = 0, premis = 0, idfail = 0, opmis = 0, paperfail = 0, listmiss = 0, excl = 0, bad5 = 0, dead = 0, ok = 0, resolved = 0, byresult = 0; };
static const string RULES = "SOIPVLE";
static int NEG = getenv("NEG") ? atoi(getenv("NEG")) : 0;

int main(int argc, char** argv) {
    if (argc < 7) { fprintf(stderr, "usage: geotest ARR6 ARR5 WIT6 CLASSES NSAMPLE SEED [NSCALE]\n"); return 1; }
    long T0 = time(0);
    auto L6 = read_lines(argv[1]), L5 = read_lines(argv[2]);
    { vector<string> hx(L6.size());
      #pragma omp parallel for schedule(dynamic, 512)
      for (long i = 0; i < (long)L6.size(); i++) { AMap m; parse_code(L6[i], m); hx[i] = hexs(canon(m).code); }
      for (size_t i = 0; i < L6.size(); i++) H6[hx[i]] = (int)i; }
    for (size_t i = 0; i < L5.size(); i++) { AMap m; parse_code(L5[i], m); H5[hexs(canon(m).code)] = (int)i; }
    EXCL.assign(L6.size(), 0); { ifstream f(argv[4]); int a; string c; while (f >> a >> c) EXCL[a] = 1; }
    fprintf(stderr, "lists ready (%ld s)\n", (long)time(0) - T0);
    long NS = atol(argv[5]); unsigned long seed = strtoul(argv[6], 0, 10); int NSC = argc > 7 ? atoi(argv[7]) : 3;
    // sample lines of the drawing file
    bool RANDOM = string(argv[3]) == "RANDOM";        // random circles instead of the stored drawings
    vector<string> W; if (!RANDOM) { ifstream f(argv[3]); string s; while (getline(f, s)) if (!s.empty()) W.push_back(s); }
    vector<long> perm(RANDOM ? NS : W.size()); iota(perm.begin(), perm.end(), 0); mt19937_64 rg(seed); if (!RANDOM) shuffle(perm.begin(), perm.end(), rg);
    if ((long)perm.size() > NS) perm.resize(NS);
    if (getenv("GEOLINES")) { perm.clear(); ifstream f(getenv("GEOLINES")); long x; while (f >> x) perm.push_back(x); }   // rerun given lines with the same random choices
    long nrandom_disconnected = 0, nrandom_excluded = 0; vector<string> randexcl;
    map<char, Stat> ST; long ndraw = 0, nbad = 0; map<string, long> badwhy; set<int> arrs;
    mutex mu; vector<string> anomalies;
    #pragma omp parallel for schedule(dynamic, 4)
    for (long pi = 0; pi < (long)perm.size(); pi++) {
        int idx = -1; vector<V4> cs(6);
        mt19937_64 rng(seed * 1000003 + perm[pi]);
        if (!RANDOM) { stringstream ss(W[perm[pi]]); ss >> idx; for (int i = 0; i < 6; i++) { LD x, y, r; ss >> x >> y >> r; cs[i] = circle_from_plane(x, y, r); } }
        else {   // six random caps: centre uniform on the sphere, angular radius uniform in (0.25, 1.35)
            normal_distribution<LD> Nn(0, 1); uniform_real_distribution<LD> Ur(0.25, 1.35);
            for (int i = 0; i < 6; i++) { LD n[3] = {Nn(rng), Nn(rng), Nn(rng)}; norm3(n); LD h = cos(Ur(rng)); LD s2 = sqrt(1 - h * h); V4 c = {{n[0] / s2, n[1] / s2, n[2] / s2, h / s2}}; cs[i] = c; }
            Geo G0 = build_geo(cs); string e0; int t0 = G0.ok ? geo_target(G0, &e0) : -3;
            if (t0 < 0) { lock_guard<mutex> lk(mu); nrandom_disconnected++; continue; }
            if (EXCL[t0]) { lock_guard<mutex> lk(mu); nrandom_excluded++; randexcl.push_back(to_string(t0)); continue; }
            idx = t0;
        }
        // a random Moebius normalization (the scaling rules depend on it; the other motions are equivariant)
        random_lorentz(cs, rng, 1.0);
        Geo G = build_geo(cs);
        string err; int self = G.ok ? geo_target(G, &err) : -3;
        if (!G.ok || self != idx) { lock_guard<mutex> lk(mu); nbad++; badwhy[G.ok ? ("self " + err + " " + to_string(self)) : G.why]++; continue; }
        Ctx X = make_ctx(G);
        auto R = all_instances_p(X.m, X.I);
        map<char, Stat> st; vector<string> anom;
        // (iii) no instance of a drawn arrangement has only excluded targets
        for (auto& q : R) { bool dead = true; for (int t : q.t) if (t == -1 || (t >= 0 && !EXCL[t])) { dead = false; break; } if (dead) { st[q.rule].dead++; anom.push_back("DEAD " + to_string(idx) + " rule " + q.rule); } }
        // scaling: NSC normalizations (the first is G itself)
        vector<pair<InstP, vector<V4>>> work;
        static const char* ONLY = getenv("ONLY"); static int REPS = getenv("REPS") ? atoi(getenv("REPS")) : 1;   // optional: only some rules; E repeated with new points
        for (auto& q : R) { if (ONLY && !strchr(ONLY, q.rule)) continue; for (int r = 0; r < (q.rule == 'E' ? REPS : 1); r++) work.push_back({q, cs}); }
        for (int extra = 1; extra < NSC; extra++) { vector<V4> c2 = cs; random_lorentz(c2, rng, 1.5); for (auto& q : R) if ((q.rule == 'O' || q.rule == 'I') && (!ONLY || strchr(ONLY, q.rule))) work.push_back({q, c2}); }
        for (auto& wq : work) {
            const InstP& q = wq.first; Stat& S = st[q.rule]; S.inst++;
            bool done = false;
            string firstfail, lastnote;
            for (int attempt = 0; attempt < 6 && !done; attempt++) {
                // configuration for this attempt (scaling: another normalization after a near-simultaneous event)
                vector<V4> base = wq.second;
                if (attempt > 0) {           // after a (nearly) simultaneous event: a small perturbation of the drawing, same map
                    normal_distribution<LD> Nn(0, 1);
                    LD eps = min((LD)1e-6, G.minsep * (LD)1e-2) * (LD)(1 << (attempt - 1));
                    for (auto& cc : base) { for (int t = 0; t < 4; t++) cc.v[t] += eps * Nn(rng); cc = unit_s(cc); }
                    if (q.rule == 'O' || q.rule == 'I') random_lorentz(base, rng, 1.0);
                }
                Geo G2; const Geo* Gp = &G; Ctx X2; const Ctx* Xp = &X;
                if (attempt > 0 || q.rule == 'O' || q.rule == 'I') { G2 = build_geo(base); if (!G2.ok || G2.m.e != G.m.e) { S.geofail++; lastnote = "perturbed drawing has another map"; continue; }
                        X2 = make_ctx(G2); Gp = &G2; Xp = &X2; }
                const Geo& Gb = *Gp; const Ctx& Xb = *Xp;
                Motion M; M.base = base; int exA = -1; uniform_real_distribution<LD> U(0, 1);
                // the instance in terms of the geometry of Gb; for O and I the instance has no parameters
                int a = (q.c >= 0) ? Xb.labelOf[q.c] : -1;
                // curve ids of Xb may differ from X for scaling only (no parameters there); for other rules Xb == X
                if (q.rule == 'O' || q.rule == 'I') {
                    M.fam = 's'; M.outward = (q.rule == 'O'); M.pl.resize(6); LD hmax = 0;
                    for (int i = 0; i < 6; i++) { M.pl[i] = to3(base[i]); hmax = max(hmax, fabs(M.pl[i].h)); }
                    M.tend = M.outward ? 1 / hmax - 1 : 1;
                } else if (q.rule == 'S') {
                    bool disc = (q.side == Xb.inbit[a]); V4 cv = disc ? base[a] : neg(base[a]);
                    C3 cc = to3(cv); LD P[3]; bool got = false;
                    for (int tr = 0; tr < 200 && !got; tr++) {          // O uniform in the cap {n.x < h} of cv, away from all circles
                        LD z = -1 + (1 + cc.h) * U(rng); z = -z;       // m = -n, value m.x = -n.x in (-h, 1)
                        LD mz = -cc.h + (1 + cc.h) * U(rng); LD ps = 2 * M_PI * U(rng), rr = sqrt(max((LD)0, 1 - mz * mz));
                        for (int t = 0; t < 3; t++) P[t] = -mz * cc.n[t] + rr * (cos(ps) * cc.a[t] + sin(ps) * cc.b[t]);
                        (void)z; got = true; for (int i = 0; i < 6; i++) { C3 ci = to3(base[i]); if (fabs(dot3(ci.n, P) - ci.h) < 1e-7) got = false; }
                    }
                    V4 o = ptv(P); if (lip(o, cv) >= 0) { S.geofail++; lastnote = "no point O found"; continue; }
                    M.fam = 'h'; M.a = a; M.e1 = cv; M.e2 = o; M.kappa = -lip(cv, o); M.tend = 1e300; M.sgn = disc ? 1 : -1;
                } else if (q.rule == 'P') {
                    int aA = Xb.labelOf[q.A]; LD k = lip(base[a], base[aA]); V4 e2 = scl(1 / sqrt(1 - k * k), lin(1, base[aA], -k, base[a]));
                    LD thA = acos(k); M.fam = 'e'; M.a = a; M.e1 = base[a]; M.e2 = e2; exA = aA;
                    // which direction sweeps the double sector of the instance: test point on the circle at half the angle
                    V4 cm = lin(cos(thA / 2), M.e1, sin(thA / 2), e2); C3 c3m = to3(cm); LD Q[2][3]; crossings3(c3m, to3(base[a]), Q);
                    LD a0 = angle_on(c3m, Q[0]), a1 = angle_on(c3m, Q[1]); LD Y[3]; point_on(c3m, (a0 + a1) / 2, Y);
                    int bc = mapbit(Xb, a, inside(to3(base[a]), Y)), bA = mapbit(Xb, aA, inside(to3(base[aA]), Y));
                    int parity = bc ^ bA, wantpar = (q.side == 0) ? 1 : 0;
                    if (parity == wantpar) { M.dir = 1; M.tend = thA; } else { M.dir = -1; M.tend = M_PI - thA; }
                } else if (q.rule == 'V' || q.rule == 'E') {
                    LD Pp[3], Qp[3], Tst[3];
                    if (q.rule == 'V') { for (int t = 0; t < 3; t++) { Pp[t] = Gb.X[Xb.xs[q.c][q.s0] >> 2][t]; Qp[t] = Gb.X[Xb.xs[q.c][q.t0] >> 2][t]; } edge_point(Xb, q.c, q.s0, 0.5, Tst); }
                    else { LD l1 = 0.1 + 0.8 * U(rng), l2 = 0.1 + 0.8 * U(rng); if (q.e1 == q.e2 && l1 > l2) swap(l1, l2); if (q.e1 == q.e2 && l2 - l1 < 0.05) { l1 = 0.3; l2 = 0.7; }
                        edge_point(Xb, q.c, q.e1, l1, Pp); edge_point(Xb, q.c, q.e2, l2, Qp);
                        if (q.e1 == q.e2) edge_point(Xb, q.c, q.e1, (l1 + l2) / 2, Tst); else edge_point(Xb, q.c, q.e1, (l1 + 1) / 2, Tst); }
                    V4 P = ptv(Pp), Q = ptv(Qp); V4 w = cross4(P, Q, base[a]); LD nw = lip(w, w); if (nw <= 1e-24) { S.geofail++; lastnote = "the two fixed points of the pencil are too close (edge too short for double precision)"; continue; }
                    V4 e2 = scl(1 / sqrt(nw), w); M.fam = 'e'; M.a = a; M.e1 = base[a]; M.e2 = e2; M.tend = M_PI;
                    bool intoDiscUp = lip(ptv(Tst), e2) > 0;                       // theta increasing: this arc moves into the disc
                    {   // robustness: the midpoints of the two arcs between the fixed points must give opposite signs of <X, e2>, clearly
                        const C3& cc = Gb.c3[a]; LD p1 = angle_on(cc, Pp), p2 = angle_on(cc, Qp), pt = angle_on(cc, Tst);
                        auto inarc = [](LD x, LD lo, LD hi) { LD d = fmod(hi - lo + 4 * M_PI, 2 * M_PI), e = fmod(x - lo + 4 * M_PI, 2 * M_PI); return e < d; };
                        LD lo = p1, hi = p2; if (!inarc(pt, lo, hi)) swap(lo, hi);       // the arc that contains the test point
                        LD dA = fmod(hi - lo + 4 * M_PI, 2 * M_PI); LD mA[3], mB[3]; point_on(cc, lo + dA / 2, mA); point_on(cc, hi + (2 * M_PI - dA) / 2, mB);
                        LD sA = lip(ptv(mA), e2), sB = lip(ptv(mB), e2);
                        if (getenv("DEBUGDIR") && (!(sA * sB < 0) || fabs(sA) < 1e-9 || fabs(sB) < 1e-9 || ((sA > 0) != intoDiscUp)))
                            fprintf(stderr, "DEBUGDIR idx %d rule %c c=%d e1=%d e2=%d s0=%d t0=%d side=%d: <Tst,e2>=%.3e sA=%.3e sB=%.3e |w1-w2|=%.3e arcA=%.3e rad\n", idx, q.rule, q.c, q.e1, q.e2, q.s0, q.t0, q.side, (double)lip(ptv(Tst), e2), (double)sA, (double)sB, (double)sqrt((Pp[0]-Qp[0])*(Pp[0]-Qp[0])+(Pp[1]-Qp[1])*(Pp[1]-Qp[1])+(Pp[2]-Qp[2])*(Pp[2]-Qp[2])), (double)dA);
                        if (!(sA * sB < 0) || fabs(sA) < 1e-9 || fabs(sB) < 1e-9 || ((sA > 0) != intoDiscUp)) { S.geofail++; lastnote = "direction of the pencil not decided in double precision"; continue; }
                    }
                    bool wantDisc = (q.side == 0) == (Xb.dirsign[a] > 0);         // side 0 = left of map-forward
                    M.dir = (intoDiscUp == wantDisc) ? 1 : -1;
                } else if (q.rule == 'L') {
                    LD Wp[3]; edge_point(Xb, q.c, q.e1, 0.1 + 0.8 * U(rng), Wp); V4 Wn = ptv(Wp);
                    bool wantDisc = (q.side == 0) == (Xb.dirsign[a] > 0);
                    M.fam = 'p'; M.a = a; M.e1 = base[a]; M.e2 = Wn; M.dir = wantDisc ? -1 : 1; M.tend = 1e300;
                }
                if (NEG == 1) { if (M.fam == 'e' || M.fam == 'p') { M.dir = -M.dir; if (q.rule == 'P') M.tend = M_PI - M.tend; } else if (M.fam == 'h') { /* other side */ M.e1 = neg(M.e1); M.sgn = -M.sgn; C3 cc = to3(M.e1); LD P2[3]; uniform_real_distribution<LD> U2(0, 1);
                        for (int tr = 0; tr < 200; tr++) { LD mz = -cc.h + (1 + cc.h) * U2(rng); LD ps = 2 * M_PI * U2(rng), rr = sqrt(max((LD)0, 1 - mz * mz)); for (int t = 0; t < 3; t++) P2[t] = -mz * cc.n[t] + rr * (cos(ps) * cc.a[t] + sin(ps) * cc.b[t]); bool g2 = true; for (int i = 0; i < 6; i++) { C3 c2 = to3(base[i]); if (fabs(dot3(c2.n, P2) - c2.h) < 1e-7) g2 = false; } if (g2) break; }
                        M.e2 = ptv(P2); M.kappa = -lip(M.e1, M.e2); } }
                auto cand = candidates(M, Gb, exA);
                if (cand.empty()) { S.noev++; if (firstfail.empty()) firstfail = "NOEVENT " + to_string(idx) + " rule " + q.rule + " c " + to_string(q.c); continue; }
                const Cand& ev = cand[0];
                LD gap = (cand.size() > 1 ? cand[1].tau : M.tend) - ev.tau; LD scale = max((LD)1, ev.tau);
                if (gap < 1e-10 * ev.tau || gap < 1e-14 || ev.tau < 1e-14) { S.simul_retry++; char b3[200]; snprintf(b3, sizeof b3, "near-simultaneous: ev %c %d %d %d tau=%.6g gap=%.3g next %c %d %d %d; minsep %.3g", ev.kind, ev.i, ev.j, ev.k, (double)ev.tau, (double)gap, cand.size() > 1 ? cand[1].kind : '-', cand.size() > 1 ? cand[1].i : -1, cand.size() > 1 ? cand[1].j : -1, cand.size() > 1 ? cand[1].k : -1, (double)G.minsep); lastnote = b3; continue; }
                LD del = min(gap, ev.tau) / 3; if (M.fam == 'e') del = min(del, (LD)1e-2);
                vector<V4> cm = M.at(ev.tau - del), cp = M.at(ev.tau + del);
                Geo Gm = build_geo(cm, 1e-12), Gq = build_geo(cp, 1e-12);
                if (!Gm.ok || !Gq.ok) { S.geofail++; lastnote = "map at the event not built: " + (Gm.ok ? Gq.why : Gm.why) + " minsep " + to_string((double)G.minsep); continue; }
                if (Gm.m.e != Gb.m.e) { S.premis++; char b2[160]; snprintf(b2, sizeof b2, " [c=%d side=%d ev %c %d %d %d tau=%.6g gap=%.3g]", q.c, q.side, ev.kind, ev.i, ev.j, ev.k, (double)ev.tau, (double)gap); if (firstfail.empty()) firstfail = "PREMAP " + to_string(idx) + " rule " + q.rule + b2; continue; }
                string e3; int Tp = geo_target(Gq, &e3);
                if (Tp == -3) { S.geofail++; lastnote = "T' not valid: " + e3; continue; }
                // special contact of the pivot: C touches A at p or B at q; if it comes first the rule is wrong
                if (q.rule == 'V' && ev.kind == 'G' && (ev.j == Xb.labelOf[q.A] || ev.j == Xb.labelOf[q.B])) {
                    S.X++; if (firstfail.empty()) firstfail = "PIVOTCONTACT " + to_string(idx); continue;
                }
                char evs[200]; snprintf(evs, sizeof evs, " [c=%d A=%d B=%d s0=%d t0=%d e1=%d e2=%d side=%d | ev %c %d %d %d v%d tau=%.6g gap=%.3g]", q.c, q.A, q.B, q.s0, q.t0, q.e1, q.e2, q.side, ev.kind, ev.i, ev.j, ev.k, ev.v, (double)ev.tau, (double)gap);
                // identification just before the event, where the triangle or digon is small
                LD did = min(del, (LD)1e-7 * ev.tau); vector<V4> ci = M.at(ev.tau - did); Geo Gi = build_geo(ci, 1e-14);
                if (!Gi.ok || Gi.m.e != Gb.m.e) { Gi = Gm; ci = cm; }
                Ident id = identify(Xb, M, ev, ci, Gi);
                if (id.kind == '?') { if (firstfail.empty()) firstfail = "IDFAIL " + to_string(idx) + " rule " + q.rule + " " + id.err + evs; S.idfail++; continue; }
                int pr = predicted(Xb, id);
                if (pr != Tp) {   // the geometric identification of the face can fail in very thin configurations: try the other faces of the same kind at the same place
                    vector<Ident> alt; const Info& I0 = Xb.I;
                    if (id.kind == 'F') { int v = -1;
                        // the vertex of the two circles other than one of the three (single circle: the fixed vertex)
                        if (ev.v >= 0) v = ev.v;
                        if (v >= 0) for (int t = 0; t < 4; t++) { int f = I0.fid[4 * v + t]; if (I0.fsize[f] == 3 && f != id.face) { set<int> cs; for (int d : I0.fd[f]) cs.insert(Xb.labelOf[I0.cid[d]]); if (cs == set<int>{ev.i, ev.j, ev.k}) { Ident a = id; a.face = f; alt.push_back(a); } } }
                    } else if (id.kind == 'C') { for (int f = 0; f < I0.F; f++) if (I0.fsize[f] == 2 && f != id.face) { set<int> cs; for (int d : I0.fd[f]) cs.insert(Xb.labelOf[I0.cid[d]]); if (cs == set<int>{ev.i, ev.j}) { Ident a = id; a.face = f; alt.push_back(a); } } }
                    else if (id.kind == 'N') { int ci = Xb.curveOf[ev.i], cj = Xb.curveOf[ev.j];
                        for (int f = 0; f < I0.F; f++) for (int x : I0.fd[f]) for (int z : I0.fd[f]) if (I0.cid[x] == ci && I0.cid[z] == cj && !(x == id.x && z == id.z)) { Ident a = id; a.face = f; a.x = x; a.z = z; alt.push_back(a); } }
                    vector<Ident> good; for (auto& a : alt) if (predicted(Xb, a) == Tp) good.push_back(a);
                    if (good.size() == 1) { id = good[0]; pr = Tp; S.byresult++; }
                }
                string why; bool pap = paper_ok(Xb, q, id, &why); bool inl = binary_search(q.t.begin(), q.t.end(), Tp);
                if (pr != Tp && getenv("DEBUGOP")) {
                    fprintf(stderr, "DEBUGOP idx %d rule %c kind %c face %d T' %d predicted %d%s\n", idx, q.rule, id.kind, id.face, Tp, pr, evs);
                    for (int t = 0; t < 4 && ev.kind == 'T' && ev.v >= 0; t++) { int f = Xb.I.fid[4 * ev.v + t]; if (Xb.I.fsize[f] == 3) fprintf(stderr, "   triangle %d at the vertex: flip -> %d\n", f, target_of(ev_flip(Xb.m, Xb.I.fd[f][0]), 6)); }
                    for (LD fr : {(LD)1e-1, (LD)1e-2, (LD)1e-3, (LD)1e-4}) { Geo Gz = build_geo(M.at(ev.tau + del * fr), 1e-14); string ez; fprintf(stderr, "   T' at tau*+%.0e*delta: %d %s\n", (double)fr, Gz.ok ? geo_target(Gz, &ez) : -9, Gz.ok ? "" : Gz.why.c_str()); }
                    for (size_t c2 = 0; c2 < cand.size() && c2 < 4; c2++) fprintf(stderr, "   cand %c %d %d %d v%d tau=%.12g\n", cand[c2].kind, cand[c2].i, cand[c2].j, cand[c2].k, cand[c2].v, (double)cand[c2].tau);
                }
                if (pr != Tp || !pap || !inl) {        // a failure: record it and try a perturbed drawing; only a failure that persists is a counterexample
                    string f = string(pr != Tp ? "OPMISMATCH " : !pap ? ("PAPER(" + why + ") ") : "LISTMISS ") + to_string(idx) + " rule " + q.rule + " kind " + id.kind + " geo " + to_string(Tp) + " op " + to_string(pr) + evs;
                    if (firstfail.empty()) firstfail = f;
                    if (pr != Tp) S.opmis++; if (!pap) S.paperfail++; if (!inl) S.listmiss++;
                    continue;
                }
                S.ev++; if (id.kind == 'F') S.F++; else if (id.kind == 'C') S.C++; else S.N++;
                if (Tp >= 0 && EXCL[Tp]) { S.excl++; anom.push_back("EXCLUDED " + to_string(idx) + " -> " + to_string(Tp)); }
                if (Tp == -2) { S.bad5++; anom.push_back("BAD5 " + to_string(idx)); }
                S.ok++; if (!firstfail.empty()) { S.resolved++; anom.push_back("RESOLVED-BY-PERTURBATION: " + firstfail); }
                done = true;
            }
            if (!done) { S.simul_left++; anom.push_back("UNRESOLVED " + to_string(idx) + " rule " + q.rule + " first failure: " + (firstfail.empty() ? string("near-simultaneous or numerical") : firstfail) + " | last: " + lastnote); }
        }
        lock_guard<mutex> lk(mu); ndraw++; arrs.insert(idx);
        for (auto& kv : st) { Stat& T = ST[kv.first]; const Stat& s = kv.second;
            T.inst += s.inst; T.ev += s.ev; T.F += s.F; T.C += s.C; T.N += s.N; T.X += s.X; T.noev += s.noev; T.simul_retry += s.simul_retry; T.simul_left += s.simul_left; T.geofail += s.geofail;
            T.premis += s.premis; T.idfail += s.idfail; T.opmis += s.opmis; T.paperfail += s.paperfail; T.listmiss += s.listmiss; T.excl += s.excl; T.bad5 += s.bad5; T.dead += s.dead; T.ok += s.ok; T.resolved += s.resolved; T.byresult += s.byresult; }
        for (auto& s : anom) anomalies.push_back(s);
        if (ndraw % 2000 == 0) fprintf(stderr, "  %ld drawings\n", ndraw);
    }
    printf("drawings used %ld (arrangements %zu), rejected %ld\n", ndraw, arrs.size(), nbad);
    if (RANDOM) { printf("random configurations: %ld not connected (or not usable), %ld realize an EXCLUDED arrangement", nrandom_disconnected, nrandom_excluded); for (auto& x : randexcl) printf(" %s", x.c_str()); printf("\n"); }
    for (auto& kv : badwhy) printf("  rejected: %s  %ld\n", kv.first.c_str(), kv.second);
    printf("rule  instances  events  flip  collapse  create  pivot-contact  no-event  simul-retry  simul-left  numfail  premap  idfail  op-mismatch  paper-fail  list-miss  T'-excluded  T'-bad5  dead-instances  ok  ok-after-perturbation  face-identified-by-result\n");
    for (char r : RULES) { Stat& s = ST[r];
        printf("%c  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld  %ld\n", r, s.inst, s.ev, s.F, s.C, s.N, s.X, s.noev, s.simul_retry, s.simul_left, s.geofail, s.premis, s.idfail, s.opmis, s.paperfail, s.listmiss, s.excl, s.bad5, s.dead, s.ok, s.resolved, s.byresult); }
    printf("anomalies %zu\n", anomalies.size());
    map<string, long> akind; for (auto& a : anomalies) akind[a.substr(0, a.find(' '))]++;
    for (auto& kv : akind) printf("  %s %ld\n", kv.first.c_str(), kv.second);
    for (size_t i = 0; i < anomalies.size() && i < 400; i++) printf("A %s\n", anomalies[i].c_str());
    return 0;
}
