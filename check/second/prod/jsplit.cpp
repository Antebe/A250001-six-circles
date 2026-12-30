// jsplit: streaming splitter for certificate files (gzip JSON).  Writes
//   OUT.skel.json : the document with every array under the key "cert" or "psd" replaced by {"$E":[byte offset, count, array no]}
//                   and the array under "nums" replaced by {"$N":[byte offset, count]}
//   OUT.ent       : (mode full) the entries of these arrays, one compact JSON value per line, in document order
//   OUT.terms     : the distinct terms (first element of each entry) per array: lines "array_no<TAB>term"
// usage: jsplit full|terms IN.json.gz OUT
#include <zlib.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <unordered_set>
#include "digest.h"
using namespace std;

static gzFile gz; static char buf[1 << 20]; static int blen = 0, bpos = 0; static bool eof_ = false;
static inline int peekc() { if (bpos >= blen) { if (eof_) return -1; blen = gzread(gz, buf, sizeof buf); bpos = 0; if (blen <= 0) { eof_ = true; return -1; } } return (unsigned char)buf[bpos]; }
static inline int getc_() { int c = peekc(); if (c >= 0) bpos++; return c; }
static inline void ws() { for (;;) { int c = peekc(); if (c == ' ' || c == '\n' || c == '\r' || c == '\t') bpos++; else return; } }
static void die(const char* m) { fprintf(stderr, "jsplit: %s\n", m); exit(2); }

static FILE *fskel, *fent, *fterms, *fdig = nullptr; static bool full; static vector<string> NUMSV; static long long entoff = 0; static long long narr = 0;
struct Sink { string* s; FILE* f; void put(char c) { if (s) s->push_back(c); else fputc(c, f); } void put(const string& t) { if (s) s->append(t); else fwrite(t.data(), 1, t.size(), f); } };

static void value(Sink& o);
static void ints_of(const string& t, string& out) {           // the integers of a JSON text, in order, outside strings
    bool instr = false; size_t i = 0;
    while (i < t.size()) { char c = t[i];
        if (instr) { if (c == '\\') i++; else if (c == '"') instr = false; i++; continue; }
        if (c == '"') { instr = true; i++; continue; }
        if (c == '-' || (c >= '0' && c <= '9')) { size_t j = i + 1; while (j < t.size() && t[j] >= '0' && t[j] <= '9') j++; out += ' '; out += normint(t.substr(i, j - i)); i = j; continue; }
        i++; }
}
static string canon_entry(const string& term, const string& rest) {   // rest: the elements after the term, as text "[..],[..],c"
    char k = term.size() > 2 ? term[2] : '?'; const char* code = k == 'L' ? "0" : k == 'D' ? "1" : k == 'N' ? "2" : k == 'A' ? "3" : k == 'R' ? "4" : k == 'S' ? "5" : k == 'C' ? "C" : "H";
    string c = code; ints_of(term, c);
    // split rest at top-level commas
    vector<string> el; int depth = 0; bool instr = false; string cur;
    for (size_t i = 0; i < rest.size(); i++) { char ch = rest[i];
        if (instr) { cur += ch; if (ch == '\\') { cur += rest[++i]; } else if (ch == '"') instr = false; continue; }
        if (ch == '"') { instr = true; cur += ch; continue; }
        if (ch == '[') depth++; if (ch == ']') depth--;
        if (ch == ',' && depth == 0) { el.push_back(cur); cur.clear(); continue; }
        cur += ch; }
    el.push_back(cur);
    for (size_t e = 0; e + 1 < el.size(); e++) { c += '|'; string tmp; ints_of(el[e], tmp); c += tmp.empty() ? tmp : tmp.substr(1); }
    string v = el.back(); if (!v.empty() && v[0] == '"') v = v.substr(1, v.size() - 2);
    if (!v.empty() && v[0] == '#') { size_t j = stoul(v.substr(1)); if (j >= NUMSV.size()) { fprintf(stderr, "jsplit: bad nums ref\n"); exit(2); } v = NUMSV[j]; if (!v.empty() && v[0] == '"') v = v.substr(1, v.size() - 2); }
    size_t sl = v.find('/'); string num = sl == string::npos ? v : v.substr(0, sl), den = sl == string::npos ? "1" : v.substr(sl + 1);
    c += '|'; c += normint(num); c += '/'; c += normint(den); return c;
}
static void str(Sink& o, string* raw = nullptr) {
    if (getc_() != '"') die("string expected"); o.put('"'); if (raw) raw->clear();
    for (;;) { int c = getc_(); if (c < 0) die("eof in string"); if (c == '\\') { int d = getc_(); o.put((char)c); o.put((char)d); if (raw) { raw->push_back((char)c); raw->push_back((char)d); } continue; }
        if (c == '"') { o.put('"'); return; } o.put((char)c); if (raw) raw->push_back((char)c); }
}
static void entries(Sink& o, bool isnums) {          // the array starting at '['; o = skeleton sink
    if (getc_() != '[') die("array expected");
    long long start = entoff, cnt = 0, no = narr++; unordered_set<string> seen; Dig dg;
    ws(); if (peekc() == ']') { getc_(); }
    else for (;;) {
        string e; Sink se{&e, nullptr}; ws();
        if (!isnums && peekc() == '[') {             // an entry [term, ...]: keep the term separately
            getc_(); se.put('['); ws(); string t; Sink st{&t, nullptr}; value(st); se.put(t);
            if (fterms && !seen.count(t)) { seen.insert(t); fprintf(fterms, "%lld\t%s\n", no, t.c_str()); }
            size_t restpos = e.size() + 1; ws(); for (;;) { int c = peekc(); if (c == ']') { getc_(); se.put(']'); break; } if (c != ',') die("bad entry"); getc_(); se.put(','); ws(); value(se); ws(); }
            if (fdig) dg.add(canon_entry(t, e.substr(restpos, e.size() - restpos - 1)));
        } else value(se);
        if (isnums) NUMSV.push_back(e);
        if (full || isnums) { fwrite(e.data(), 1, e.size(), fent); fputc('\n', fent); entoff += e.size() + 1; }
        cnt++; ws(); int c = getc_(); if (c == ']') break; if (c != ',') die("bad array");
    }
    if (fdig && !isnums) fprintf(fdig, "%lld %lld %llu %llu\n", no, dg.n, (unsigned long long)dg.h1, (unsigned long long)dg.h2);
    char b[128]; snprintf(b, sizeof b, isnums ? "{\"$N\":[%lld,%lld]}" : "{\"$E\":[%lld,%lld,%lld]}", start, cnt, no); o.put(string(b));
}
static void value(Sink& o) {
    ws(); int c = peekc();
    if (c == '{') {
        getc_(); o.put('{'); ws(); if (peekc() == '}') { getc_(); o.put('}'); return; }
        for (;;) {
            ws(); string k; str(o, &k); ws(); if (getc_() != ':') die("colon expected"); o.put(':'); ws();
            if ((k == "cert" || k == "psd") && peekc() == '[') entries(o, false);
            else if (k == "nums" && peekc() == '[') entries(o, true);
            else value(o);
            ws(); int d = getc_(); if (d == '}') { o.put('}'); return; } if (d != ',') die("bad object"); o.put(',');
        }
    } else if (c == '[') {
        getc_(); o.put('['); ws(); if (peekc() == ']') { getc_(); o.put(']'); return; }
        for (;;) { value(o); ws(); int d = getc_(); if (d == ']') { o.put(']'); return; } if (d != ',') die("bad array"); o.put(','); }
    } else if (c == '"') str(o);
    else { for (;;) { int d = peekc(); if (d < 0 || d == ',' || d == ']' || d == '}' || d == ' ' || d == '\n' || d == '\r' || d == '\t') break; o.put((char)getc_()); } }
}
int main(int argc, char** argv) {
    if (argc != 4) die("usage: jsplit full|terms IN OUT");
    full = !strcmp(argv[1], "full"); bool digm = !strcmp(argv[1], "digest"); gz = gzopen(argv[2], "rb"); if (!gz) die("cannot open input"); gzbuffer(gz, 1 << 20);
    string o = argv[3]; fskel = fopen((o + ".skel.json").c_str(), "w"); fent = fopen((o + ".ent").c_str(), "w"); fterms = fopen((o + ".terms").c_str(), "w");
    if (!fskel || !fent || !fterms) die("cannot open output");
    if (digm) fdig = fopen((o + ".dig").c_str(), "w");
    Sink s{nullptr, fskel}; value(s); ws(); if (peekc() != -1) die("trailing data");
    fclose(fskel); fclose(fent); fclose(fterms); if (fdig) fclose(fdig); fprintf(stderr, "jsplit: %lld arrays, %lld bytes of entries\n", narr, entoff); return 0;
}
