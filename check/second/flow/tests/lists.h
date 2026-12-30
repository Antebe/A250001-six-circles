// lists.h -- the first-event lists of the seven motion rules exactly as computed by independent-check/flow2.cpp
// (function all_instances, and instances() of ops.h for S, O, I).  The code below is a copy of flow2.cpp's
// all_instances with ONE change: every instance also records its parameters (rule, circle C, second circle A,
// vertex positions s0,t0 on C, edges e1,e2, side / direction bit), so that a real motion can be matched with it.
// Targets: index >= 0, -1 (components, all drawable), -2 (a component is one of the four bad five-circle arrangements).
#pragma once
#include "../copy/ops.h"

extern std::unordered_map<std::string, int> H6, H5;
static const std::set<int> BAD5L = {331, 356, 487, 648};
static const int NONE_T = -9;

static int target_of(const Ev& e, int n) {                       // = target() of flow2.cpp
    if (e.connected) {
        std::string why = check_arrangement(e.m, n); if (!why.empty()) { fprintf(stderr, "invalid result (%s)\n", why.c_str()); exit(1); }
        auto it = H6.find(hexs(canon(e.m).code)); if (it == H6.end()) { fprintf(stderr, "result not in the list\n"); exit(1); }
        return it->second;
    }
    int tot = e.freec; bool bad = false;
    for (size_t i = 0; i < e.comps.size(); i++) {
        tot += e.ncv[i]; std::string why = check_arrangement(e.comps[i], e.ncv[i]); if (!why.empty()) { fprintf(stderr, "invalid component\n"); exit(1); }
        if (e.ncv[i] == 5) { auto it = H5.find(hexs(canon(e.comps[i]).code)); if (it == H5.end()) { fprintf(stderr, "component not in the list\n"); exit(1); } if (BAD5L.count(it->second)) bad = true; }
    }
    if (tot != n) { fprintf(stderr, "curves lost\n"); exit(1); }
    return bad ? -2 : -1;
}

struct InstP { char rule; int c = -1, A = -1, B = -1, s0 = -1, t0 = -1, e1 = -1, e2 = -1, side = -1; std::vector<int> t; };

static std::vector<InstP> all_instances_p(const AMap& m, const Info& I) {
    std::vector<InstP> R; int n = I.n, V = m.V;
    for (auto& in : instances(m, I)) { InstP q; q.rule = in.rule; q.c = in.curve; q.side = in.sidebit; for (auto& e : in.ev) q.t.push_back(target_of(e, n)); R.push_back(q); }
    std::vector<int> faceEv(I.F, NONE_T);
    for (int f = 0; f < I.F; f++) { if (I.fsize[f] == 3) faceEv[f] = target_of(ev_flip(m, I.fd[f][0]), n); else if (I.fsize[f] == 2) faceEv[f] = target_of(ev_collapse(m, I.fd[f][0]), n); }
    std::vector<std::vector<int>> faceCurves(I.F); for (int f = 0; f < I.F; f++) for (int x : I.fd[f]) faceCurves[f].push_back(I.cid[x]);
    auto faceHas = [&](int f, int c) { for (int k : faceCurves[f]) if (k == c) return true; return false; };
    bool digon[8][8]; memset(digon, 0, sizeof digon);
    for (int f = 0; f < I.F; f++) if (I.fsize[f] == 2) { int a = faceCurves[f][0], b = faceCurves[f][1]; digon[a][b] = digon[b][a] = true; }
    std::vector<int> vbit(V);
    for (int v = 0; v < V; v++) vbit[v] = I.side[I.fid[4 * v]];
    for (int c = 0; c < n; c++) {
        int d0 = -1; for (int d = 0; d < 4 * V; d++) if (I.cid[d] == c && I.fwd[d]) { d0 = d; break; }
        std::vector<int> xs; { int x = d0; do { xs.push_back(x); x = opp(m.e[x]); } while (x != d0); }
        int L = (int)xs.size();
        std::vector<std::array<int, 2>> fc(L); std::vector<std::array<std::vector<int>, 2>> cr(L); std::vector<std::array<int, 2>> fa(L);
        for (int k = 0; k < L; k++) for (int s = 0; s < 2; s++) {
            int x = s == 0 ? xs[k] : m.e[xs[k]]; int f = I.fid[x]; fa[k][s] = f; fc[k][s] = faceEv[f];
            for (int z : I.fd[f]) { int D = I.cid[z]; if (D != c && !I.cross[c][D]) cr[k][s].push_back(target_of(ev_create(m, x, z), n)); }
        }
        int bitL = (I.side[fa[0][0]] >> c) & 1;
        auto add = [&](InstP& q, int k, int s, bool withFC) { if (withFC && fc[k][s] != NONE_T) q.t.push_back(fc[k][s]); for (int t : cr[k][s]) q.t.push_back(t); };
        bool offV[2] = {false, false}, offC[2] = {false, false};
        for (int v = 0; v < V; v++) if (I.cid[4 * v] != c && I.cid[4 * v + 1] != c) offV[(((vbit[v] >> c) & 1) == bitL) ? 0 : 1] = true;
        std::vector<int> anyDart(n, -1); for (int d = 0; d < 4 * V; d++) if (anyDart[I.cid[d]] < 0) anyDart[I.cid[d]] = d;
        for (int D = 0; D < n; D++) if (D != c && !I.cross[c][D]) offC[((((I.side[I.fid[anyDart[D]]] >> c) & 1) == bitL) ? 0 : 1)] = true;
        // pencil
        for (int A = 0; A < n; A++) if (A != c && I.cross[c][A]) for (int dl = 0; dl < 2; dl++) {
            auto inW = [&](int bits) { return ((((bits >> c) ^ (bits >> A)) & 1) == (dl == 0 ? 1 : 0)); };
            bool trig = false;
            for (int v = 0; v < V && !trig; v++) { int a = I.cid[4 * v], b = I.cid[4 * v + 1]; if (a != c && b != c && a != A && b != A && inW(vbit[v])) trig = true; }
            for (int D = 0; D < n && !trig; D++) if (D != c && D != A && !I.cross[c][D] && !I.cross[A][D] && inW(I.side[I.fid[anyDart[D]]])) trig = true;
            if (!trig) continue;
            InstP q; q.rule = 'P'; q.c = c; q.A = A; q.side = dl;
            for (int k = 0; k < L; k++) { int s = inW(I.side[fa[k][0]]) ? 0 : 1; if (!inW(I.side[fa[k][s]])) { fprintf(stderr, "pencil: no side in W\n"); exit(1); } add(q, k, s, !faceHas(fa[k][s], A)); }
            R.push_back(q);
        }
        // pivot
        for (int s0 = 0; s0 < L; s0++) for (int t0 = s0 + 1; t0 < L; t0++) {
            int A = I.cid[rot(xs[s0], 1)], B = I.cid[rot(xs[t0], 1)];
            if (A == B || digon[c][A] || digon[c][B]) continue;
            for (int dl = 0; dl < 2; dl++) {
                InstP q; q.rule = 'V'; q.c = c; q.A = A; q.B = B; q.s0 = s0; q.t0 = t0; q.side = dl;
                for (int k = 0; k < L; k++) { bool arc1 = (k >= s0 && k < t0); int s = arc1 ? dl : 1 - dl; add(q, k, s, true); }
                R.push_back(q);
            }
        }
        // parallel motion
        for (int e1 = 0; e1 < L; e1++) for (int s = 0; s < 2; s++) {
            if (!offV[s] && !offC[s]) continue;
            InstP q; q.rule = 'L'; q.c = c; q.e1 = e1; q.side = s;
            for (int k = 0; k < L; k++) add(q, k, s, k != e1);
            R.push_back(q);
        }
        // edge pivot
        if (offV[0] || offV[1] || offC[0] || offC[1])
        for (int e1 = 0; e1 < L; e1++) for (int e2 = e1; e2 < L; e2++) for (int dl = 0; dl < 2; dl++) {
            InstP q; q.rule = 'E'; q.c = c; q.e1 = e1; q.e2 = e2; q.side = dl;
            for (int k = 0; k < L; k++) {
                if (k == e1 || k == e2) { add(q, k, 0, false); add(q, k, 1, false); continue; }
                bool arcA = (k > e1 && k < e2); add(q, k, arcA ? dl : 1 - dl, true);
            }
            R.push_back(q);
        }
    }
    for (auto& q : R) { std::sort(q.t.begin(), q.t.end()); q.t.erase(std::unique(q.t.begin(), q.t.end()), q.t.end()); }
    return R;
}
