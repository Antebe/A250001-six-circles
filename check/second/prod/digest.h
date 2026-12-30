// digest.h: canonical entry strings and multiset digests shared by the JSON side (jsplit digest) and the Lean side (leandig)
#pragma once
#include <string>
#include <cstdint>
static inline uint64_t fnv(const std::string& s, uint64_t h = 1469598103934665603ULL) { for (unsigned char c : s) { h ^= c; h *= 1099511628211ULL; } return h; }
static inline uint64_t mix(uint64_t x) { x += 0x9E3779B97F4A7C15ULL; x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL; x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL; return x ^ (x >> 31); }
struct Dig { long long n = 0; uint64_t h1 = 0, h2 = 0; void add(const std::string& s) { uint64_t h = fnv(s); n++; h1 += h; h2 += mix(h ^ 0x5851F42D4C957F2DULL); } };
static inline std::string normint(const std::string& t) {        // strip '+', leading zeros
    size_t i = 0; bool neg = false; if (i < t.size() && (t[i] == '+' || t[i] == '-')) { neg = t[i] == '-'; i++; }
    while (i + 1 < t.size() && t[i] == '0') i++;
    std::string r = t.substr(i); if (r == "0") neg = false; return (neg ? "-" : "") + r;
}
