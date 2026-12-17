// PC-90214. Transfer on diagonals 3*i-t of Chen's pinned arrays.
// Compile with a C++20 compiler and -O3. Inputs are first j, last j, then z values.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

static_assert(sizeof(size_t) >= 8);
using cell = uint8_t;
using index_t = size_t;
constexpr int mod = 181;
constexpr auto count_masks() {
    array<index_t, 36> f{1, 2, 4};
    for (size_t n = 3; n < f.size(); ++n)
        f[n] = 2 * f[n - 1] - f[n - 2] + f[n - 3];
    return f;
}
constexpr auto w = count_masks();
inline cell add(int a, int b) { return cell(a + b >= mod ? a + b - mod : a + b); }
// Tails in W_n admitting a prefixed zero. Every tail admits a prefixed one.
// W_n consists of strings avoiding 010. The compact rank skips tails starting 10.
struct Block {
    index_t start, compact, size;
};
auto ok(int n) {
    index_t first = n < 2 ? w[n] : w[n] - w[n - 1];
    index_t last = n < 2 ? 0 : w[n - 2];
    return array<Block, 2>{{{0, 0, first}, {w[n] - last, first, last}}};
}
struct Cuts {
    int lo, hi;
    int width() const { return hi - lo + 1; }
};
inline Cuts cut(int j, int L, int d) {
    return {max({0, (d + 1) / 3, (d - L + 2) / 2}), (d + j - 1) / 3};
}
// Remove the last bit by a lexicographic scan with a 3-state automaton.
// State 0 is neutral, state 1 ends in 0, state 2 ends in 01.
struct Last {
    vector<int> step[3];
    void pattern(int n, int s, vector<int> &out) {
        if (!n) {
            out.push_back(s == 2 ? 1 : 2);
            return;
        }
        if (s != 2)
            pattern(n - 1, 1, out);
        pattern(n - 1, s == 1 ? 2 : 0, out);
    }
    Last() {
        for (int s = 0; s < 3; s++)
            pattern(9, s, step[s]);
    }
    void run(int n, int s, const cell *&x, cell *&y) const {
        if (n == 9) {
            for (int k : step[s]) {
                *y++ = k == 1 ? *x : add(x[0], x[1]);
                x += k;
            }
        } else if (n == 0) {
            *y++ = s == 2 ? *x : add(x[0], x[1]);
            x += s == 2 ? 1 : 2;
        } else {
            if (s != 2)
                run(n - 1, 1, x, y);
            run(n - 1, s == 1 ? 2 : 0, x, y);
        }
    }
};
static const Last last;
struct Table {
    vector<cell> x, y;
    void space(index_t m) {
        if (y.size() < m)
            y.resize(m);
    }
    void crop_first(int n) {
        assert(n > 0);
        space(w[n - 1]);
        copy_n(x.data() + w[n] - w[n - 1], w[n - 1], y.data());
        for (auto b : ok(n - 1))
            for (index_t i = 0; i < b.size; i++)
                y[b.start + i] = add(y[b.start + i], x[b.compact + i]);
        swap(x, y);
    }
    void crop_last(int n) {
        assert(n > 0);
        space(w[n - 1]);
        const cell *xp = x.data();
        cell *yp = y.data();
        last.run(n - 1, 0, xp, yp);
        assert(xp == x.data() + w[n] && yp == y.data() + w[n - 1]);
        swap(x, y);
    }
    // X is indexed by A (reversed mask on processed cells and its newest bit)
    // and bB (old mask to consume). Each vacant site maps (A,bB) to (0A,B).
    // If b=0 we may occupy it: (hA',0B) goes to (11A',B) with factor z.
    void site(int k, int n, int pin, int z) {
        int l = n - k - 1;
        const index_t a0 = w[k + 1], a1 = w[k + 2], b0 = w[l + 1], b1 = w[l];
        space(a1 * b1);
        const cell *__restrict xp = x.data();
        cell *__restrict yp = y.data();
        // Vacant, summing over the removed bit b.
        if (pin != 1) {
            for (auto a : ok(k + 1))
                for (index_t i = 0; i < a.size; i++) {
                    auto from = xp + (a.start + i) * b0;
                    auto to = yp + (a.compact + i) * b1;
                    copy_n(from + b0 - b1, b1, to);
                    for (auto b : ok(l))
                        for (index_t r = 0; r < b.size; r++)
                            to[b.start + r] = add(from[b.compact + r], to[b.start + r]);
                }
        } else
            fill_n(yp, (a1 - a0) * b1, 0);
        // The new bit 1 always forces the next mask bit to 1 too.
        fill(yp + (a1 - a0) * b1, yp + a1 * b1, 0);
        if (pin != 0) {
            auto write = [&](index_t i, index_t j, index_t count, bool both) {
                for (index_t t = 0; t < count; t++) {
                    const cell *from = xp + (a0 - w[k] + i + t) * b0;
                    const cell *other = xp + (j + t) * b0;
                    cell *to = yp + (a1 - w[k] + i + t) * b1;
                    for (auto b : ok(l)) {
                        if (both) {
                            for (index_t r = 0; r < b.size; r++)
                                to[b.start + r] =
                                    ((int(from[b.compact + r]) + other[b.compact + r]) * z) %
                                    mod;
                        } else {
                            for (index_t r = 0; r < b.size; r++)
                                to[b.start + r] = (int(from[b.compact + r]) * z) % mod;
                        }
                    }
                }
            };
            auto [q, r] = ok(k);
            write(0, 0, q.size, true);
            write(q.size, 0, r.start - q.size, false);
            write(r.start, r.compact, r.size, true);
        }
        swap(x, y);
    }
    int array_value(int j, const string &shape, int z) {
        // Y is a pinned one in row -1 and zero in row 0. * is free in row 0.
        const int L = int(shape.size());
        space(4);
        swap(x, y);
        x[0] = 1;
        x[1] = 0;
        bool rev = false;
        for (int d = 1 - j; d <= 3 * L + 2 * j - 5; d++) {
            Cuts c = cut(j, L, d), next = cut(j, L, d + 1);
            int n = c.width();
            assert(n >= 0 && n <= 32 && next.width() >= 0);
            if (x.size() < 2 * w[n])
                x.resize(2 * w[n]);
            fill(x.begin() + w[n], x.begin() + 2 * w[n], 0);
            for (int k = 0; k < n; k++) {
                const int i = rev ? c.hi - k : c.lo + k;
                const int t = 3 * i - d;
                const int pin = t == -1  ? (shape.at(i) == 'Y' ? 1 : 0)
                                : t == 0 ? (shape.at(i) == 'Y' ? 0 : -1)
                                         : -1;
                site(k, n, pin, z);
            }
            if (d == 3 * L + 2 * j - 5) {
                int sum = 0;
                for (index_t i = 0; i < w[n + 1]; i++)
                    sum = add(sum, x[i]);
                return sum;
            }
            const bool drop_lo = next.lo > c.lo, drop_hi = next.hi == c.hi;
            rev = !rev;
            int m = n + 1;
            if (rev ? drop_hi : drop_lo)
                crop_first(m--);
            if (rev ? drop_lo : drop_hi)
                crop_last(m--);
            assert(m == next.width());
        }
        throw runtime_error("empty sweep");
    }
};
int main(int argc, char **argv) {
    if (argc < 4)
        throw invalid_argument("start end z...");
    Table tab;
    for (int j = stoi(argv[1]); j <= stoi(argv[2]); j++) {
        if (j < 3 || j > 90)
            throw invalid_argument("j");
        for (int arg = 3; arg < argc; arg++) {
            int z = stoi(argv[arg]);
            if (z < 1 || z >= mod)
                throw invalid_argument("z residue");
            int64_t a = tab.array_value(j, "Y*", z), b = tab.array_value(j, "YY*", z),
                    c = tab.array_value(j, "Y*Y*", z);
            int64_t obs =
                ((2L * z * z + 4L * z + 1) * b * b + int64_t(z) * (z + 2) * (z + 2) * c * a) %
                mod;
            cout << j << " " << z << " " << a << " " << b << " " << c << " " << obs << '\n';
        }
    }
}
