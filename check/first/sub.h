// sub.h: sub-arrangements.  remove_curve_x(T, c, xc, nv) deletes curve c (numbered as by curves()) from T.
// nv[v] = index of old vertex v in the result (-1 if it lay on c); xc = curves that crossed c (old numbering).
#pragma once
static Map remove_curve_x(const Map& m, int c, vector<int>& xc, vector<int>& nv) {
    vector<int> cid; curves(m, cid);
    nv.assign(m.V, -1); int V = 0; set<int> crossed;
    for (int v = 0; v < m.V; v++) {
        int a = cid[4 * v], b = cid[4 * v + 1];
        if (a == c || b == c) { crossed.insert(a == c ? b : a); continue; }
        nv[v] = V++;
    }
    xc.assign(crossed.begin(), crossed.end());
    Map o; o.V = V; o.tw.assign(4 * V, -1);
    for (int v = 0; v < m.V; v++) if (nv[v] >= 0) for (int j = 0; j < 4; j++) {
        int t = m.tw[4 * v + j];
        while (nv[t >> 2] < 0) t = m.tw[opp(t)];
        o.tw[4 * nv[v] + j] = 4 * nv[t >> 2] + (t & 3);
    }
    return o;
}
