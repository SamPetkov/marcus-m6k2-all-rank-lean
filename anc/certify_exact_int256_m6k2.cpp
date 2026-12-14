// 100% ZERO-FLOATING-POINT Exact Integer Cap-Cup v2 Evaluator for ALL-RANK Marcus (m = 6, k = 2)!
// Reads:
//   - Exact Z-verified primitive integer HW basis file <hw_int.bin>
//   - Exact rational certificate <anc/marcus_m6k2_q.txt> (extracting integer D*q* for the requested channel)
// Evaluates for EVERY irreducible block b (all 192 / 382 / 284 blocks, zero skipped):
//   M_b^Z = 2 * D * H_int * Q_un^Gamma * H_int^T  in EXACT 256-bit signed integer arithmetic (ZERO float, ZERO overflow!)
// Also outputs exact integer overlap Gram matrix S_gram = H_int * G_un * H_int^T so an independent audit script
// can independently verify S_gram > 0 and exact pivoted LDL^T of M_b^Z over QQ (see anc/verify_m6k2_exact.py).
// Usage: certify_exact_int256_m6k2.exe <hw_int.bin> <q_txt_file> <channel_tag> <out_txt> [n_threads=2]
#include <iostream>
#include <fstream>
#include <sstream>
#include <vector>
#include <array>
#include <unordered_map>
#include <algorithm>
#include <numeric>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cassert>
#include <thread>
#include <atomic>
#include <functional>
#include <chrono>

using namespace std;

// Exact 256-bit signed two's-complement integer (4 x uint64_t limbs, little-endian).
struct Int256 {
    uint64_t w[4] = {0, 0, 0, 0};

    static Int256 from_i128(__int128 x) {
        Int256 r;
        unsigned __int128 u = (unsigned __int128)x;
        r.w[0] = (uint64_t)u;
        r.w[1] = (uint64_t)(u >> 64);
        uint64_t ext = (x < 0) ? ~0ULL : 0ULL;
        r.w[2] = ext;
        r.w[3] = ext;
        return r;
    }
    bool is_zero() const { return (w[0] | w[1] | w[2] | w[3]) == 0; }
    bool is_neg() const { return (w[3] >> 63) != 0; }

    void add_inplace(const Int256& b) {
        unsigned __int128 carry = 0;
        for (int i = 0; i < 4; i++) {
            unsigned __int128 s = (unsigned __int128)w[i] + b.w[i] + carry;
            w[i] = (uint64_t)s;
            carry = s >> 64;
        }
    }
    Int256 negated() const {
        Int256 r;
        unsigned __int128 carry = 1;
        for (int i = 0; i < 4; i++) {
            unsigned __int128 s = (unsigned __int128)(~w[i]) + carry;
            r.w[i] = (uint64_t)s;
            carry = s >> 64;
        }
        return r;
    }
    // Exact signed multiplication of two __int128 values -> Int256 (guaranteed zero overflow up to 2^254!)
    static Int256 mul_i128(__int128 a, __int128 b) {
        bool neg = (a < 0) ^ (b < 0);
        unsigned __int128 ua = (a < 0) ? (unsigned __int128)(-(a + 1)) + 1 : (unsigned __int128)a;
        unsigned __int128 ub = (b < 0) ? (unsigned __int128)(-(b + 1)) + 1 : (unsigned __int128)b;
        uint64_t a0 = (uint64_t)ua, a1 = (uint64_t)(ua >> 64);
        uint64_t b0 = (uint64_t)ub, b1 = (uint64_t)(ub >> 64);
        unsigned __int128 p00 = (unsigned __int128)a0 * b0;
        unsigned __int128 p01 = (unsigned __int128)a0 * b1;
        unsigned __int128 p10 = (unsigned __int128)a1 * b0;
        unsigned __int128 p11 = (unsigned __int128)a1 * b1;
        Int256 r;
        r.w[0] = (uint64_t)p00;
        unsigned __int128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
        r.w[1] = (uint64_t)mid;
        unsigned __int128 hi = (mid >> 64) + (p01 >> 64) + (p10 >> 64) + (uint64_t)p11;
        r.w[2] = (uint64_t)hi;
        r.w[3] = (uint64_t)((hi >> 64) + (p11 >> 64));
        assert((r.w[3] >> 63) == 0); // positive magnitude must fit in signed Int256
        return neg ? r.negated() : r;
    }
    string to_dec() const {
        if (is_zero()) return "0";
        bool neg = is_neg();
        Int256 mag = neg ? negated() : *this;
        string s;
        while (!mag.is_zero()) {
            unsigned __int128 rem = 0;
            for (int i = 3; i >= 0; i--) {
                unsigned __int128 cur = (rem << 64) | mag.w[i];
                mag.w[i] = (uint64_t)(cur / 1000000000ULL);
                rem = cur % 1000000000ULL;
            }
            char buf[16];
            if (mag.is_zero()) snprintf(buf, sizeof(buf), "%llu", (unsigned long long)rem);
            else snprintf(buf, sizeof(buf), "%09llu", (unsigned long long)rem);
            s = string(buf) + s;
        }
        if (neg) s = "-" + s;
        return s;
    }
};

struct Mat6 {
    uint8_t a[6][6];
    bool operator==(const Mat6& o) const { return memcmp(a, o.a, 36) == 0; }
};
inline uint64_t pack_mat6(const Mat6& M) {
    uint64_t h = 0;
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) h = h * 3 + M.a[i][j];
    return h;
}
Mat6 transp(const Mat6& M) {
    Mat6 R;
    for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) R.a[i][j] = M.a[j][i];
    return R;
}

struct FlatMap {
    vector<uint64_t> keys;
    vector<int32_t> vals;
    vector<uint32_t> stamps;
    uint32_t cur_stamp = 1;
    uint64_t mask = 0;
    size_t sz = 0;
    void init(size_t cap_pow2) {
        keys.assign(cap_pow2, 0); vals.assign(cap_pow2, -1); stamps.assign(cap_pow2, 0);
        mask = cap_pow2 - 1; cur_stamp = 1; sz = 0;
    }
    void clear() {
        cur_stamp++;
        if (cur_stamp == 0) { fill(stamps.begin(), stamps.end(), 0); cur_stamp = 1; }
        sz = 0;
    }
    static inline uint64_t hash64(uint64_t x) {
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        x ^= x >> 31; return x;
    }
    void grow() {
        size_t nc = keys.size() * 2;
        vector<uint64_t> nk(nc, 0); vector<int32_t> nv(nc, -1); vector<uint32_t> ns(nc, 0);
        uint64_t nm = nc - 1;
        for (size_t i = 0; i < keys.size(); i++) {
            if (stamps[i] == cur_stamp) {
                uint64_t idx = hash64(keys[i]) & nm;
                while (ns[idx] == 1) idx = (idx + 1) & nm;
                nk[idx] = keys[i]; nv[idx] = vals[i]; ns[idx] = 1;
            }
        }
        keys.swap(nk); vals.swap(nv); stamps.swap(ns); mask = nm; cur_stamp = 1;
    }
    inline int32_t find(uint64_t k) const {
        uint64_t idx = hash64(k) & mask;
        while (stamps[idx] == cur_stamp) {
            if (keys[idx] == k) return vals[idx];
            idx = (idx + 1) & mask;
        }
        return -1;
    }
    inline int32_t find_or_insert(uint64_t k, int32_t new_val, bool& inserted) {
        if ((sz + 1) * 2 >= keys.size()) grow();
        uint64_t idx = hash64(k) & mask;
        while (stamps[idx] == cur_stamp) {
            if (keys[idx] == k) { inserted = false; return vals[idx]; }
            idx = (idx + 1) & mask;
        }
        keys[idx] = k; vals[idx] = new_val; stamps[idx] = cur_stamp; sz++; inserted = true;
        return new_val;
    }
};

struct SideSpec {
    int n_dcap, dcap_p1[6], dcap_p2[6];
    int n_scap, scap_p1[6], scap_p2[6], scap_u[6], scap_v[6];
    int n_cap_pkts, cap_pkts[6];
    int n_uncap_split_pkts, uncap_split_pkts[6];
    int n_unsplit_thr, unsplit_thr_pkt[6];
    int n_split_thr, split_thr_slot[12];
};
struct Wiring {
    SideSpec ket, bra;
    int64_t orb_w; // |O_d| * (64 >> c2)
};

Wiring build_wiring(const Mat6& M, int A, int64_t orb_w) {
    Wiring W{};
    W.orb_w = orb_w;
    auto& ks = W.ket; auto& bs = W.bra;
    int uL[6] = {0}, uR[6] = {0};
    bool ket_is_split[6] = {false}, bra_is_split[6] = {false};
    bool ket_in_scap[6] = {false}, bra_in_scap[6] = {false};
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            if (M.a[i][j] == 2) {
                if (i < A && j < A) {
                    ks.unsplit_thr_pkt[ks.n_unsplit_thr++] = i;
                    bs.unsplit_thr_pkt[bs.n_unsplit_thr++] = j;
                } else if (i >= A && j >= A) {
                    bs.unsplit_thr_pkt[bs.n_unsplit_thr++] = i;
                    ks.unsplit_thr_pkt[ks.n_unsplit_thr++] = j;
                } else if (i < A && j >= A) {
                    ks.dcap_p1[ks.n_dcap] = i; ks.dcap_p2[ks.n_dcap] = j; ks.n_dcap++;
                } else {
                    bs.dcap_p1[bs.n_dcap] = i; bs.dcap_p2[bs.n_dcap] = j; bs.n_dcap++;
                }
                uL[i] += 2; uR[j] += 2;
            } else if (M.a[i][j] == 1) {
                int sl = 2 * i + uL[i]++;
                int sr = 2 * j + uR[j]++;
                if (i < A && j < A) {
                    ket_is_split[i] = true; bra_is_split[j] = true;
                    ks.split_thr_slot[ks.n_split_thr++] = sl;
                    bs.split_thr_slot[bs.n_split_thr++] = sr;
                } else if (i >= A && j >= A) {
                    bra_is_split[i] = true; ket_is_split[j] = true;
                    bs.split_thr_slot[bs.n_split_thr++] = sl;
                    ks.split_thr_slot[ks.n_split_thr++] = sr;
                } else if (i < A && j >= A) {
                    ket_is_split[i] = true; ket_is_split[j] = true;
                    ket_in_scap[i] = true; ket_in_scap[j] = true;
                    ks.scap_p1[ks.n_scap] = i; ks.scap_p2[ks.n_scap] = j;
                    ks.scap_u[ks.n_scap] = sl; ks.scap_v[ks.n_scap] = sr;
                    ks.n_scap++;
                } else {
                    bra_is_split[i] = true; bra_is_split[j] = true;
                    bra_in_scap[i] = true; bra_in_scap[j] = true;
                    bs.scap_p1[bs.n_scap] = i; bs.scap_p2[bs.n_scap] = j;
                    bs.scap_u[bs.n_scap] = sl; bs.scap_v[bs.n_scap] = sr;
                    bs.n_scap++;
                }
            }
        }
    }
    for (int k = 0; k < 6; k++) {
        if (ket_is_split[k]) {
            if (ket_in_scap[k]) ks.cap_pkts[ks.n_cap_pkts++] = k;
            else ks.uncap_split_pkts[ks.n_uncap_split_pkts++] = k;
        }
        if (bra_is_split[k]) {
            if (bra_in_scap[k]) bs.cap_pkts[bs.n_cap_pkts++] = k;
            else bs.uncap_split_pkts[bs.n_uncap_split_pkts++] = k;
        }
    }
    return W;
}

static __int128 parse_i128(const string& s) {
    bool neg = false; size_t i = 0;
    if (s[0] == '-') { neg = true; i = 1; }
    unsigned __int128 v = 0;
    for (; i < s.size(); i++) {
        assert(s[i] >= '0' && s[i] <= '9');
        v = v * 10 + (s[i] - '0');
    }
    return neg ? -(__int128)v : (__int128)v;
}

struct HWBlock {
    vector<int32_t> wc;
    int mult, ns;
    vector<array<int32_t, 6>> states;
    vector<int64_t> H_int;
    vector<Int256> M_out;
    vector<Int256> S_gram;
};
struct RawState {
    uint8_t p[6];
    int s_idx;
};

int main(int argc, char** argv) {
    // Quick Int256 self-test!
    {
        __int128 a = -((__int128)123456789012345LL * 1000000000LL + 7);
        __int128 b = ((__int128)987654321098765LL * 1000000000LL + 3);
        Int256 p = Int256::mul_i128(a, b);
        Int256 q = Int256::mul_i128(-a, b);
        p.add_inplace(q);
        assert(p.is_zero());
    }

    auto t0 = chrono::steady_clock::now();
    string hw_path  = argv[1];
    string q_path   = argv[2];
    string ch_tag   = argv[3];
    string out_path = argv[4];
    int n_threads   = (argc > 5) ? atoi(argv[5]) : 2;
    if (n_threads > 3) n_threads = 3;

    // 1. Load exact Z-verified HW blocks
    FILE* fin = fopen(hw_path.c_str(), "rb");
    assert(fin != nullptr);
    int32_t hdr[5];
    fread(hdr, sizeof(int32_t), 5, fin);
    int A = hdr[0], B = hdr[1], dimV = hdr[2], dimS = hdr[3], nB = hdr[4];
    assert(A + B == 6);
    vector<HWBlock> blocks(nB);
    for (int b = 0; b < nB; b++) {
        blocks[b].wc.resize(dimV);
        fread(blocks[b].wc.data(), sizeof(int32_t), dimV, fin);
        int32_t meta[2];
        fread(meta, sizeof(int32_t), 2, fin);
        blocks[b].mult = meta[0];
        blocks[b].ns = meta[1];
        blocks[b].states.resize(blocks[b].ns);
        fread(blocks[b].states.data(), sizeof(int32_t), (size_t)6 * blocks[b].ns, fin);
        blocks[b].H_int.resize((size_t)blocks[b].mult * blocks[b].ns);
        fread(blocks[b].H_int.data(), sizeof(int64_t), (size_t)blocks[b].mult * blocks[b].ns, fin);
    }
    fclose(fin);

    // 2. Load exact integer q_int = D * q* from q_path for channel ch_tag!
    // Expects file format with "# LCM = <D>" and "CHANNEL <tag> <nD>" followed by "<idx> <num>/<den>"!
    ifstream fq(q_path);
    assert(fq.is_open());
    __int128 D_lcm = 0;
    vector<__int128> q_int;
    string line;
    bool in_ch = false;
    int exp_nD = -1;
    while (getline(fq, line)) {
        if (line.rfind("# LCM =", 0) == 0) {
            size_t pos = line.find('=');
            string rest = line.substr(pos + 1);
            size_t comma = rest.find(',');
            if (comma != string::npos) rest = rest.substr(0, comma);
            // trim spaces
            size_t s1 = rest.find_first_not_of(" \t\r\n");
            size_t s2 = rest.find_last_not_of(" \t\r\n");
            D_lcm = parse_i128(rest.substr(s1, s2 - s1 + 1));
        } else if (line.rfind("CHANNEL ", 0) == 0) {
            istringstream iss(line);
            string kw, tag; int cnt;
            iss >> kw >> tag >> cnt;
            if (tag == ch_tag) { in_ch = true; exp_nD = cnt; q_int.assign(cnt, 0); }
            else { in_ch = false; }
        } else if (in_ch && !line.empty() && line[0] != '#') {
            istringstream iss(line);
            int idx; string frac;
            iss >> idx >> frac;
            size_t sl = frac.find('/');
            __int128 num = (sl == string::npos) ? parse_i128(frac) : parse_i128(frac.substr(0, sl));
            __int128 den = (sl == string::npos) ? 1 : parse_i128(frac.substr(sl + 1));
            assert(D_lcm > 0 && (D_lcm % den == 0));
            q_int[idx] = num * (D_lcm / den);
        }
    }
    assert(D_lcm > 0 && exp_nD > 0);
    int n_nz_q = 0;
    for (auto v : q_int) if (v != 0) n_nz_q++;
    fprintf(stderr, "Loaded channel (%s): %d HW blocks, nD=%d (%d nonzero q_int), D_lcm=%s\n",
            ch_tag.c_str(), nB, exp_nD, n_nz_q, Int256::from_i128(D_lcm).to_dec().c_str());

    // 3. Pair lookup tables
    vector<pair<uint8_t, uint8_t>> id2pair;
    for (int i = 0; i < dimV; i++)
        for (int j = i; j < dimV; j++)
            id2pair.push_back({(uint8_t)i, (uint8_t)j});
    int nb = (int)id2pair.size();
    vector<uint8_t> p_u(nb), p_v(nb), p_eq(nb);
    vector<int64_t> p_gnorm(nb);
    vector<uint16_t> p_mask(nb);
    for (int p = 0; p < nb; p++) {
        p_u[p] = id2pair[p].first;
        p_v[p] = id2pair[p].second;
        p_eq[p] = (p_u[p] == p_v[p]) ? 1 : 0;
        p_gnorm[p] = p_eq[p] ? 1 : 2;
        p_mask[p] = (uint16_t)((1u << p_u[p]) | (1u << p_v[p]));
    }

    // 4. Build exact (A+B*) double-coset orbits & wirings (lexicographic minimal-element order matching anc/marcus_m6k2_q.txt)
    vector<array<uint8_t, 6>> ropts;
    for (int i = 0; i < 6; i++) { array<uint8_t, 6> r{}; r[i] = 2; ropts.push_back(r); }
    for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) { array<uint8_t, 6> r{}; r[i] = 1; r[j] = 1; ropts.push_back(r); }
    vector<Mat6> mats; mats.reserve(202410);
    Mat6 cur{}; array<int, 6> csum{};
    function<void(int)> gen = [&](int row) {
        if (row == 6) { for (int j = 0; j < 6; j++) if (csum[j] != 2) return; mats.push_back(cur); return; }
        int rem = 6 - row;
        for (auto& r : ropts) {
            bool ok = true;
            for (int j = 0; j < 6; j++) { int v = csum[j] + r[j]; if (v > 2 || v + 2*(rem - 1) < 2) { ok = false; break; } }
            if (!ok) continue;
            for (int j = 0; j < 6; j++) { cur.a[row][j] = r[j]; csum[j] += r[j]; }
            gen(row + 1);
            for (int j = 0; j < 6; j++) csum[j] -= r[j];
        }
    };
    gen(0);
    assert(mats.size() == 202410);
    auto swap_r = [](const Mat6& M, int p, int q) { Mat6 R = M; for (int j = 0; j < 6; j++) swap(R.a[p][j], R.a[q][j]); return R; };
    auto swap_c = [](const Mat6& M, int p, int q) { Mat6 R = M; for (int i = 0; i < 6; i++) swap(R.a[i][p], R.a[i][q]); return R; };

    vector<pair<int, int>> dc_swaps;
    for (int i = 0; i < A - 1; i++) dc_swaps.push_back({i, i + 1});
    for (int i = A; i < 5; i++) dc_swaps.push_back({i, i + 1});

    unordered_map<uint64_t, int> orbD_of;
    orbD_of.reserve(450000);
    vector<Wiring> wirings;
    for (const auto& M0 : mats) {
        uint64_t k0 = pack_mat6(M0);
        if (orbD_of.count(k0)) continue;
        int did = (int)wirings.size();
        vector<Mat6> q; q.push_back(M0); orbD_of[k0] = did;
        for (size_t h = 0; h < q.size(); h++) {
            Mat6 M = q[h];
            Mat6 Mt = transp(M); uint64_t kt = pack_mat6(Mt);
            if (!orbD_of.count(kt)) { orbD_of[kt] = did; q.push_back(Mt); }
            for (auto [p, r] : dc_swaps) {
                Mat6 Mr = swap_r(M, p, r); uint64_t kr = pack_mat6(Mr);
                if (!orbD_of.count(kr)) { orbD_of[kr] = did; q.push_back(Mr); }
                Mat6 Mc = swap_c(M, p, r); uint64_t kc = pack_mat6(Mc);
                if (!orbD_of.count(kc)) { orbD_of[kc] = did; q.push_back(Mc); }
            }
        }
        int c2 = 0;
        for (int i = 0; i < 6; i++) for (int j = 0; j < 6; j++) if (M0.a[i][j] == 2) c2++;
        assert(c2 <= 6);
        int64_t orb_w = (int64_t)q.size() * (64LL >> c2);
        wirings.push_back(build_wiring(M0, A, orb_w));
    }
    int nD = (int)wirings.size();
    assert(nD == exp_nD);

    // 5. Evaluate ALL nB blocks in exact Int256 arithmetic!
    vector<int> order(nB);
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int x, int y) { return blocks[x].ns > blocks[y].ns; });
    atomic<int> next_task(0), done_cnt(0);

    auto worker = [&]() {
        FlatMap fmap;
        fmap.init(1 << 18);
        vector<int64_t> ket_buf;
        ket_buf.reserve(1 << 20);

        while (true) {
            int tid = next_task.fetch_add(1);
            if (tid >= nB) break;
            int b = order[tid];
            auto& blk = blocks[b];
            int mult = blk.mult, ns = blk.ns;
            blk.M_out.assign((size_t)mult * mult, Int256{});
            blk.S_gram.assign((size_t)mult * mult, Int256{});

            // Build raw ordered 6-packet tuples AND exact integer overlap Gram matrix S_gram!
            vector<RawState> raws;
            raws.reserve(ns * 24);
            for (int s = 0; s < ns; s++) {
                bool nz = false;
                for (int m1 = 0; m1 < mult; m1++) if (blk.H_int[(size_t)m1 * ns + s] != 0) { nz = true; break; }
                if (!nz) continue;
                const auto& st = blk.states[s];
                vector<array<uint8_t, 6>> permsA, permsB;
                {
                    vector<uint8_t> vA(A);
                    for (int k = 0; k < A; k++) vA[k] = (uint8_t)st[k];
                    sort(vA.begin(), vA.end());
                    do {
                        array<uint8_t, 6> aa{};
                        for (int k = 0; k < A; k++) aa[k] = vA[k];
                        permsA.push_back(aa);
                    } while (next_permutation(vA.begin(), vA.end()));
                }
                {
                    vector<uint8_t> vB(B);
                    for (int k = 0; k < B; k++) vB[k] = (uint8_t)st[A + k];
                    sort(vB.begin(), vB.end());
                    do {
                        array<uint8_t, 6> bb{};
                        for (int k = 0; k < B; k++) bb[k] = vB[k];
                        permsB.push_back(bb);
                    } while (next_permutation(vB.begin(), vB.end()));
                }
                int64_t m_s = (int64_t)permsA.size() * (int64_t)permsB.size();
                int64_t g_s = 1;
                for (int k = 0; k < 6; k++) g_s *= p_gnorm[st[k]];
                __int128 w_gram = (__int128)m_s * (__int128)g_s;
                for (int m1 = 0; m1 < mult; m1++) {
                    int64_t h1 = blk.H_int[(size_t)m1 * ns + s];
                    if (h1 == 0) continue;
                    for (int m2 = m1; m2 < mult; m2++) {
                        int64_t h2 = blk.H_int[(size_t)m2 * ns + s];
                        if (h2 == 0) continue;
                        Int256 term = Int256::mul_i128((__int128)h1 * (__int128)h2, w_gram);
                        blk.S_gram[(size_t)m1 * mult + m2].add_inplace(term);
                    }
                }
                for (const auto& pA : permsA) {
                    for (const auto& pB : permsB) {
                        RawState rs;
                        for (int k = 0; k < A; k++) rs.p[k] = pA[k];
                        for (int k = 0; k < B; k++) rs.p[A + k] = pB[k];
                        rs.s_idx = s;
                        raws.push_back(rs);
                    }
                }
            }
            for (int m1 = 0; m1 < mult; m1++)
                for (int m2 = 0; m2 < m1; m2++)
                    blk.S_gram[(size_t)m1 * mult + m2] = blk.S_gram[(size_t)m2 * mult + m1];

            int n_raw = (int)raws.size();
            vector<__int128> raw_out((size_t)mult * mult, 0);

            auto process_side = [&](const SideSpec& sp, bool is_ket) {
                int ndc = sp.n_dcap, nsc = sp.n_scap;
                int ncp = sp.n_cap_pkts, nup = sp.n_uncap_split_pkts;
                int nut = sp.n_unsplit_thr, nst = sp.n_split_thr;

                for (int ri = 0; ri < n_raw; ri++) {
                    const auto& rs = raws[ri];
                    bool ok = true;
                    int64_t base_w = 1;
                    for (int c = 0; c < ndc; c++) {
                        uint8_t p1 = rs.p[sp.dcap_p1[c]];
                        if (p1 != rs.p[sp.dcap_p2[c]]) { ok = false; break; }
                        base_w *= p_gnorm[p1]; // exact <e_p, e_p>_un = 1 (diag) or 2 (off-diag)!
                    }
                    if (!ok) continue;
                    for (int c = 0; c < nsc; c++) {
                        if ((p_mask[rs.p[sp.scap_p1[c]]] & p_mask[rs.p[sp.scap_p2[c]]]) == 0) { ok = false; break; }
                    }
                    if (!ok) continue;

                    // Precompute unsplit through-key prefix; on BRA side ONLY, multiply by g_norm of unsplit through packets!
                    uint64_t prefix = 0;
                    for (int t = 0; t < nut; t++) {
                        uint8_t pk = rs.p[sp.unsplit_thr_pkt[t]];
                        prefix = (prefix << 6) | (uint64_t)pk;
                        if (!is_ket) base_w *= p_gnorm[pk];
                    }

                    uint8_t slots[12];
                    int cap_flip_pkts[6], n_cflip = 0;
                    for (int i = 0; i < ncp; i++) {
                        int k = sp.cap_pkts[i]; uint8_t pk = rs.p[k];
                        slots[2*k] = p_u[pk]; slots[2*k+1] = p_v[pk];
                        if (!p_eq[pk]) cap_flip_pkts[n_cflip++] = k;
                    }
                    int uncap_flip_pkts[6], n_uflip = 0;
                    for (int i = 0; i < nup; i++) {
                        int k = sp.uncap_split_pkts[i]; uint8_t pk = rs.p[k];
                        slots[2*k] = p_u[pk]; slots[2*k+1] = p_v[pk];
                        if (!p_eq[pk]) uncap_flip_pkts[n_uflip++] = k;
                    }

                    int s = rs.s_idx;
                    int tot_cf = 1 << n_cflip, tot_uf = 1 << n_uflip;
                    for (int cm = 0; cm < tot_cf; cm++) {
                        for (int bi = 0; bi < n_cflip; bi++) {
                            int k = cap_flip_pkts[bi]; uint8_t pk = rs.p[k];
                            if ((cm >> bi) & 1) { slots[2*k] = p_v[pk]; slots[2*k+1] = p_u[pk]; }
                            else                { slots[2*k] = p_u[pk]; slots[2*k+1] = p_v[pk]; }
                        }
                        bool cap_ok = true;
                        for (int c = 0; c < nsc; c++) {
                            if (slots[sp.scap_u[c]] != slots[sp.scap_v[c]]) { cap_ok = false; break; }
                        }
                        if (!cap_ok) continue;

                        for (int um = 0; um < tot_uf; um++) {
                            for (int bi = 0; bi < n_uflip; bi++) {
                                int k = uncap_flip_pkts[bi]; uint8_t pk = rs.p[k];
                                if ((um >> bi) & 1) { slots[2*k] = p_v[pk]; slots[2*k+1] = p_u[pk]; }
                                else                { slots[2*k] = p_u[pk]; slots[2*k+1] = p_v[pk]; }
                            }
                            uint64_t key = prefix;
                            for (int t = 0; t < nst; t++) key = (key << 4) | (uint64_t)slots[sp.split_thr_slot[t]];

                            if (is_ket) {
                                bool ins = false;
                                int32_t new_id = (int32_t)(ket_buf.size() / mult);
                                int32_t idx = fmap.find_or_insert(key, new_id, ins);
                                if (ins) ket_buf.resize(ket_buf.size() + mult, 0);
                                int64_t* dst_k = &ket_buf[(size_t)idx * mult];
                                for (int m2 = 0; m2 < mult; m2++) {
                                    int64_t delta = base_w * blk.H_int[(size_t)m2 * ns + s];
                                    // Overflow guard: keep |ket_buf| < 10^16 (int64 max = 9.2e18)
                                    dst_k[m2] += delta;
                                    assert(dst_k[m2] > -10000000000000000LL && dst_k[m2] < 10000000000000000LL);
                                }
                            } else {
                                int32_t idx = fmap.find(key);
                                if (idx < 0) continue;
                                const int64_t* src_k = &ket_buf[(size_t)idx * mult];
                                for (int m1 = 0; m1 < mult; m1++) {
                                    int64_t hb = base_w * blk.H_int[(size_t)m1 * ns + s];
                                    if (hb == 0) continue;
                                    __int128* row_out = &raw_out[(size_t)m1 * mult];
                                    for (int m2 = 0; m2 < mult; m2++) {
                                        row_out[m2] += (__int128)hb * (__int128)src_k[m2];
                                    }
                                }
                            }
                        }
                    }
                }
            };

            for (int d = 0; d < nD; d++) {
                if (q_int[d] == 0) continue;
                fmap.clear();
                ket_buf.clear();
                process_side(wirings[d].ket, true);
                if (fmap.sz == 0) continue;
                fill(raw_out.begin(), raw_out.end(), (__int128)0);
                process_side(wirings[d].bra, false);

                // Exact integer weight: q_int[d] * orb_w  (fits easily in __int128!)
                __int128 w_d = q_int[d] * (__int128)wirings[d].orb_w;
                for (int m1 = 0; m1 < mult; m1++) {
                    for (int m2 = m1; m2 < mult; m2++) {
                        __int128 sym_sum = raw_out[(size_t)m1 * mult + m2] + raw_out[(size_t)m2 * mult + m1];
                        if (sym_sum != 0) {
                            Int256 add = Int256::mul_i128(w_d, sym_sum);
                            blk.M_out[(size_t)m1 * mult + m2].add_inplace(add);
                        }
                    }
                }
            }
            for (int m1 = 0; m1 < mult; m1++)
                for (int m2 = 0; m2 < m1; m2++)
                    blk.M_out[(size_t)m1 * mult + m2] = blk.M_out[(size_t)m2 * mult + m1];

            int dc = done_cnt.fetch_add(1) + 1;
            if (dc <= 10 || dc % 25 == 0 || dc == nB)
                fprintf(stderr, "  Exact256 (%s) %3d / %d (ns=%4d, n_raw=%6d, mult=%2d, %.1fs)\n",
                        ch_tag.c_str(), dc, nB, ns, n_raw, mult,
                        chrono::duration<double>(chrono::steady_clock::now() - t0).count());
        }
    };

    vector<thread> threads;
    for (int t = 0; t < n_threads; t++) threads.emplace_back(worker);
    for (auto& th : threads) th.join();

    // Write exact decimal integer matrices (M_out and S_gram) for every block!
    ofstream fout(out_path);
    fout << "CHANNEL " << ch_tag << " " << A << " " << B << " " << dimV << " " << dimS << " " << nB << " " << Int256::from_i128(D_lcm).to_dec() << "\n";
    for (int b = 0; b < nB; b++) {
        const auto& blk = blocks[b];
        fout << "BLOCK " << b << " " << blk.mult;
        for (int k = 0; k < dimV; k++) fout << " " << blk.wc[k];
        fout << "\nM";
        for (int i = 0; i < blk.mult * blk.mult; i++) fout << " " << blk.M_out[i].to_dec();
        fout << "\nS";
        for (int i = 0; i < blk.mult * blk.mult; i++) fout << " " << blk.S_gram[i].to_dec();
        fout << "\n";
    }
    fout.close();
    fprintf(stderr, "SUCCESS! Wrote %s (%d exact Int256 matrices) in %.2fs!\n",
            out_path.c_str(), nB, chrono::duration<double>(chrono::steady_clock::now() - t0).count());
    return 0;
}
