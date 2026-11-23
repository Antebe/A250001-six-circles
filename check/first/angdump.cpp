// angdump: combinatorial data for the angle-chasing relaxation (angle_milp.py).
// Plane picture: outer face = face 0; disk of a curve = its side not containing face 0.
// face_of_dart gives the face to the LEFT of a dart (face walk x -> cwd(tw[x])).
// Output per arrangement (one block):
//   A id N V
//   C k v1 v2 ... vm        vertices of curve k in CCW order (disk on the left)
//   X v i j                 vertex v lies on curves i,j
//   S v k in                vertex v (not on k) is inside (1) / outside (0) the disk of k
//   T v i j dir             at v, curve j (CCW) enters the disk of i (dir=1) or leaves it (0)
//   P k inF                 is face 0 ... (unused)
//   E
// usage: angdump N < ids
#include "arrlib.h"
int main(int argc, char** argv) {
    int N = atoi(argv[1]); char fn[64]; sprintf(fn, "data/arr_%d.txt", N);
    vector<string> codes; { ifstream in(fn); string s; while (in >> s) codes.push_back(s); }
    int id;
    while (cin >> id) {
        Map m = from_code(str_code(codes[id]));
        vector<int> cid; int C = curves(m, cid);
        vector<int> fs; int F; vector<int> fd = face_of_dart(m, fs, F);
        // side vectors of faces by BFS from face 0; crossing the edge of dart d flips bit cid[d]
        int OUT = getenv("OUTER") ? atoi(getenv("OUTER")) % F : 0;
        vector<int> side(F, -1); side[OUT] = 0; vector<int> q = {OUT};
        vector<vector<int>> fdarts(F); for (int d = 0; d < 4 * m.V; d++) fdarts[fd[d]].push_back(d);
        for (size_t h = 0; h < q.size(); h++) { int f = q[h];
            for (int d : fdarts[f]) { int g = fd[m.tw[d]]; int sv = side[f] ^ (1 << cid[d]);
                if (side[g] < 0) { side[g] = sv; q.push_back(g); }
                else if (side[g] != sv) { fprintf(stderr, "inconsistent sides %d\n", id); } } }
        printf("A %d %d %d %d %d\n", id, C, m.V, OUT, F);
        vector<vector<int>> pos(C);
        for (int k = 0; k < C; k++) {
            int d0 = -1; for (int d = 0; d < 4 * m.V; d++) if (cid[d] == k) { d0 = d; break; }
            vector<int> vs; int d = d0;
            do { vs.push_back(d >> 2); d = opp(m.tw[d]); } while (d != d0);
            // the dart d0 leaves vertex vs[0] towards vs[1]; its left face:
            bool leftInDisk = (side[fd[d0]] >> k & 1) != 0;   // disk = side bit 1 (face 0 has bit 0)
            if (!leftInDisk) reverse(vs.begin(), vs.end());
            printf("C %d", k); for (int v : vs) printf(" %d", v); printf("\n");
            // CCW outgoing dart of curve k at each vertex; does it enter the disk of the other curve?
            d = d0;
            do { int out = leftInDisk ? d : opp(d); int v = d >> 2;
                 int a = cid[4 * v] == k ? cid[4 * v + 1] : cid[4 * v];
                 printf("T %d %d %d %d\n", v, k, a, side[fd[out]] >> a & 1);
                 d = opp(m.tw[d]); } while (d != d0);
        }
        for (int v = 0; v < m.V; v++) {
            int a = cid[4 * v], b = cid[4 * v + 1];
            printf("X %d %d %d\n", v, a, b);
            int fsv = side[fd[4 * v]];
            for (int k = 0; k < C; k++) if (k != a && k != b) printf("S %d %d %d\n", v, k, fsv >> k & 1);
        }
        // faces (left of darts): F f mask  then triples (curve, from-vertex, to-vertex) in walk order
        { vector<char> seen(4 * m.V, 0);
          for (int d = 0; d < 4 * m.V; d++) { if (seen[d]) continue; int f = fd[d];
              printf("F %d %d", f, side[f]); int x = d;
              do { seen[x] = 1; printf(" %d %d %d", cid[x], x >> 2, m.tw[x] >> 2); x = cwd(m.tw[x]); } while (x != d);
              printf("\n"); } }
        printf("E\n");
    }
}
