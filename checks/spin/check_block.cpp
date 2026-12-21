// Exact verifier for a pair of spin-block inequalities. See README.md.
// Compile with a C++17 compiler supporting signed __int128.
// The numerical search and linear algebra packages are unnecessary.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Z = __int128;
using Entry = std::int64_t;
using Row = std::vector<Entry>;
using Matrix = std::vector<Row>;

static void require(bool ok, const std::string& message) {
    if (!ok) throw std::runtime_error(message);
}

static std::string decimal(Z x) {
    if (x < 0) return "-" + decimal(-x);
    if (x < 10) return std::to_string(int(x));
    return decimal(x/10) + std::to_string(int(x%10));
}

static Entry next() {
    Entry x;
    require(bool(std::cin >> x), "missing entry or integer outside int64");
    require(x >= -INT64_MAX, "entry too negative to negate");
    return x;
}

static int sign(int i) { return 1 - 2 * __builtin_parity(unsigned(i)); }
static Z mag(Z x) { return x < 0 ? -x : x; }

// For 0 <= x <= 2^125.
static Entry root(Z x) {
    Entry l = 0, r = INT64_MAX;
    while (r - l > 1) {
        Entry c = l + (r - l)/2;
        if (Z(c)*c <= x) l = c;
        else r = c;
    }
    return l;
}

static Matrix symmetric(int n) {
    Matrix a(n, Row(n));
    for (int i = 0; i < n; ++i)
        for (int j = i; j < n; ++j)
            a[i][j] = a[j][i] = next();
    return a;
}

// U is symmetric and anticommutes with both parity and the first flip.
static Matrix witness(int h) {
    Matrix a(2*h, Row(2*h));
    for (int i = 0; i < h; ++i)
        for (int j = i+1; j < h; ++j) {
            int k = 2*j + (sign(i) == sign(j));
            Entry x = next();
            a[2*i][k] = a[k][2*i] = x;
            a[2*i+1][k^1] = a[k^1][2*i+1] = -x;
        }
    return a;
}

// Summing at most 2^14 positive 63-bit numbers fits comfortably in Z.
static Z norm_bound(const Matrix& a) {
    Z max_sum = 0;
    for (const auto& row : a) {
        Z s = 0;
        for (Entry x : row) s += mag(x);
        max_sum = std::max(max_sum, s);
    }
    return max_sum;
}

struct Block {
    int d, h, den, t, margin;
    const Matrix &u, &s, &b;

    // Odd extension C. Its restriction to the + eigenspace of the
    // last flip is S. The even extension of B appears in operator().
    Z total(int i, int j) const {
        return Z(u[i][j]) + (sign(i) != sign(j) ? s[i%h][j%h] : 0);
    }

    // The charge in the + eigenspace of X_m, times U+C, scaled by den.
    Z product(int i, int j) const {
        Z acc = 0;
        int previous = 0;
        for (int bit = 1; bit < d; bit *= 2) {
            int prefix = sign(i & (bit-1));
            int weight = (den-t)*prefix + t*previous;
            acc += weight * total(i^bit, j);
            previous = prefix;
        }
        return acc + ((den-t)*sign(i) + t*previous) * total(i,j);
    }

    // Twice den times the reduced local matrix minus margin times the identity
    // in the original units. Every sum starts in signed 128-bit arithmetic.
    Z operator()(int i, int j) const {
        Z z = product(i,j) + product(j,i);
        if (sign(i) == sign(j)) z += Z(2)*den*b[i%h][j%h];
        if (i%2 == j%2) {
            int a = i/2, c = j/2;
            z -= Z(2)*den*b[a][c];
            z += Z(1 - 2*(i%2))*t*(Z(s[a^1][c]) + s[a][c^1]);
        }
        if (i == j) z -= Z(2)*den*margin;
        return z;
    }
};

// Each completed row and each partial row has norm squared <= 2^125.
// Cauchy-Schwarz bounds every partial sum of this dot product by 2^125.
static Z dot(const Row& x, const Row& y, int n) {
    Z sum = 0;
    for (int k = 0; k < n; ++k) sum += Z(x[k])*y[k];
    return sum;
}

// Continue the same witness and affine boundary beyond the right endpoint.
// Scale the whole matrix (including the subtracted margin), without
// rounding a single entry of the extrapolated boundary. With the fixed
// headers below, the two 128-bit products stay below 2^110 in magnitude.
struct Extension {
    const Block &left, &right;
    int d;
    static constexpr int den = 1800 * 100000;
    static constexpr int t = 1800 * 46010 + 9;

    Z operator()(int i, int j) const {
        return 1801 * right(i,j) - left(i,j);
    }
};

template<class Test>
static void verify(const Test& a) {
    int d = a.d;
    const Z cap = Z(1) << 125;
    Z peak = 0;
    for (int i = 0; i < d; ++i) peak = std::max(peak, a(i,i));
    require(peak > 0 && peak <= cap, "invalid diagonal scale");
    const Z scale = cap / peak;
    Matrix g(d);
    std::vector<Z> slack(d);
    for (int i = 0; i < d; ++i) {
        Row& x = g[i];
        x.resize(i+1);
        Z remaining = cap;
        for (int j = 0; j < i; ++j) {
            Z hij = a(i,j);
            if (mag(hij) > peak) throw std::runtime_error("excessive off-diagonal entry");
            Z r = scale*hij - dot(x,g[j],j);
            Z pivot = g[j][j];
            Z z = (mag(r) + pivot/2)/pivot;
            if (z >= (Z(1)<<63) || z*z > remaining)
                throw std::runtime_error("excessive row norm");
            remaining -= z*z;
            x[j] = Entry(r < 0 ? -z : z);
            Z err = mag(r - pivot*x[j]);
            slack[i] -= err;
            slack[j] -= err;
        }
        Z diag = a(i,i);
        if (diag <= 0) throw std::runtime_error("insufficient diagonal");
        Z r = scale*diag - (cap - remaining);
        if (r <= 0) throw std::runtime_error("nonpositive diagonal residual");
        // Each later off-diagonal in this column costs at most half the
        // new pivot. Earlier errors are already subtracted in slack[i].
        Z y = r + slack[i] - Z(d-1-i)*(root(r)/2);
        if (y <= 0) throw std::runtime_error("nonpositive pivot at row " + std::to_string(i));
        x[i] = root(y);
        slack[i] += r - Z(x[i])*x[i];
    }
    Z least = *std::min_element(slack.begin(), slack.end());
    require(least >= 0, "residual is not diagonally dominant");
    std::cout << "  " << a.t << "/" << a.den << "  scale " << decimal(scale)
              << "  minimum row slack " << decimal(least) << std::endl;
}

int main(int argc, char** argv) try {
    require(argc <= 2, "supply a positive integer margin or --extend");
    bool extend = argc == 2 && std::string(argv[1]) == "--extend";
    int margin = extend ? 10 : 1;
    if (argc == 2 && !extend) {
        std::string arg(argv[1]);
        std::size_t count = 0;
        margin = std::stoi(arg, &count);
        require(count == arg.size() && margin > 0, "invalid margin");
    }
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int m, den, lo, hi;
    require(bool(std::cin >> m >> den >> lo >> hi), "missing header");
    require(2 <= m && m <= 14 && 1 <= den && den <= 100000000 &&
            0 <= lo && lo < hi && hi <= den/2, "invalid header");
    int d = 1<<m, h = d/2;
    Matrix a = witness(h), s = symmetric(h);
    Z bound = norm_bound(a) + norm_bound(s);
    require(bound > 0, "zero witness");
    if (extend) {
        require(m == 13 && den == 100000 && lo == 46001 && hi == 46010,
                "extension requires the fifteen-site certificate");
        Matrix bl = symmetric(h), br = symmetric(h);
        std::cin >> std::ws;
        require(std::cin.eof() && !std::cin.bad(), "unexpected trailing data or read error");
        const Block l{d,h,den,lo,margin,a,s,bl}, r{d,h,den,hi,margin,a,s,br};
        std::cout << "Witness norm at most " << decimal(bound) << "\n";
        std::cout << "15 sites, reduced dimension " << d << ", local margin " << margin << std::endl;
        verify(l);
        verify(Extension{l,r,d});
        std::cout << "Verified [46001/100000, 82818009/180000000]" << std::endl;
        return 0;
    }
    std::cout << "Witness norm at most " << decimal(bound) << "\n";
    std::cout << m+2 << " sites, reduced dimension " << d << ", local margin " << margin << std::endl;
    for (int t : {lo,hi}) {
        Matrix b = symmetric(h);
        verify(Block{d,h,den,t,margin,a,s,b});
    }
    std::cin >> std::ws;
    require(std::cin.eof() && !std::cin.bad(), "unexpected trailing data or read error");
    std::cout << "Verified [" << lo << "/" << den << ", " << hi << "/" << den << "]\n";
    return 0;
} catch (const std::exception& e) {
    std::cerr << "Rejected: " << e.what() << "\n";
    return 1;
}
