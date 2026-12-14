// circmap.h: combinatorial map of plane circles in floating point (long double).
// Same vertex and slot conventions as exact_map in verify.cpp: for crossing circles i < j the vertex with
// s = +1 lies to the left of c_i -> c_j; slots 0/2 follow circle i (forward/backward, counter-clockwise),
// circle j runs forward through slot 1 (s = +1) or 3 (s = -1).
// circles_map returns false if the configuration is degenerate within eps (relative), or not connected.
// Reconstructed (the original header was not in the repository); expects struct Circ { double x, y, r; }.
#pragma once
static bool circles_map(const vector<Circ>& C, Map& m, double eps = 1e-12, bool need_connected = true) {
    typedef long double L;
    int n = C.size();
    struct V { int i, j, s; L x, y; };
    vector<V> verts;
    vector<int> par(n); iota(par.begin(), par.end(), 0);
    function<int(int)> fnd = [&](int x) { return par[x] == x ? x : par[x] = fnd(par[x]); };
    L scale = 0; for (auto& c : C) scale = max(scale, (L)fabs(c.r));
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        L dx = (L)C[j].x - C[i].x, dy = (L)C[j].y - C[i].y, d2 = dx * dx + dy * dy, d = sqrtl(d2);
        L ri = fabsl((L)C[i].r), rj = fabsl((L)C[j].r);
        L sp = ri + rj, sm = fabsl(ri - rj);
        if (fabsl(d - sp) <= eps * scale || fabsl(d - sm) <= eps * scale) return false;   // near tangency (or concentric equal)
        if (d > sp || d < sm) continue;
        L a = (d2 + ri * ri - rj * rj) / (2 * d), h2 = ri * ri - a * a;
        if (h2 <= 0) return false;
        L h = sqrtl(h2), ex = dx / d, ey = dy / d;
        // left of c_i -> c_j is the direction (-ey, ex)
        verts.push_back({i, j, +1, C[i].x + a * ex - h * ey, C[i].y + a * ey + h * ex});
        verts.push_back({i, j, -1, C[i].x + a * ex + h * ey, C[i].y + a * ey - h * ex});
        par[fnd(i)] = fnd(j);
    }
    if (need_connected) for (int i = 1; i < n; i++) if (fnd(i) != fnd(0)) return false;
    int NV = verts.size();
    for (int v = 0; v < NV; v++) for (int k = 0; k < n; k++) if (k != verts[v].i && k != verts[v].j) {
        L dx = verts[v].x - C[k].x, dy = verts[v].y - C[k].y, rk = fabsl((L)C[k].r);
        if (fabsl(sqrtl(dx * dx + dy * dy) - rk) <= eps * scale) return false;                // near triple point
    }
    m.V = NV; m.tw.assign(4 * NV, -1);
    for (int k = 0; k < n; k++) {
        vector<pair<L, int>> on;
        for (int v = 0; v < NV; v++) if (verts[v].i == k || verts[v].j == k)
            on.push_back({atan2l(verts[v].y - C[k].y, verts[v].x - C[k].x), v});
        sort(on.begin(), on.end());
        int s = on.size();
        for (int t = 0; t < s; t++) {
            int a = on[t].second, b = on[(t + 1) % s].second;
            L gap = on[(t + 1) % s].first - on[t].first; if (t == s - 1) gap += 2 * acosl(-1.0L);
            if (s > 1 && gap * fabsl((L)C[k].r) <= eps * scale) return false;                   // coincident points on k
            auto fslot = [&](int v) { return verts[v].i == k ? 0 : (verts[v].s > 0 ? 1 : 3); };
            auto bslot = [&](int v) { return verts[v].i == k ? 2 : (verts[v].s > 0 ? 3 : 1); };
            int da = 4 * a + fslot(a), db = 4 * b + bslot(b);
            m.tw[da] = db; m.tw[db] = da;
        }
    }
    for (int x : m.tw) if (x < 0) return false;
    return true;
}
