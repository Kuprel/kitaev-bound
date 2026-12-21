"""Compare the reduced formula with the spin inequality before reduction."""

import gzip
import random
from argparse import ArgumentParser
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import block
import verify
from block import charged, extend, parity, reduced, require, symmetric, witness


def direct(u, s, b, den, t):
    d = len(u)
    c, v = extend(s, 1), extend(b, 0)

    def left(w, i, j):
        k = len(w)
        return w[i % k][j % k] if i // k == j // k else 0

    def entry(i, j):
        return left(u, i, j) + (parity(i % 2) * left(c, i // 2, j // 2) if i % 2 == j % 2 else 0)

    # Build the complete n-site witness and the (n-1)-site boundary.
    a = [[entry(i, j) for j in range(4 * d)] for i in range(4 * d)]
    x = [[left(c, i, j) for j in range(2 * d)] for i in range(2 * d)]
    y = charged(x, den, t, pin=False)
    boundary = [
        [y[i][j] + y[j][i] + 2 * den * left(v, i, j) for j in range(2 * d)] for i in range(2 * d)
    ]
    z = charged(a, den, t, pin=False)
    result = [
        [
            z[i][j]
            + z[j][i]
            + left(boundary, i, j)
            - (boundary[i // 2][j // 2] if i % 2 == j % 2 else 0)
            for j in range(4 * d)
        ]
        for i in range(4 * d)
    ]
    base = reduced(u, s, b, den, t)
    full = extend(base, 0)
    for i, row in enumerate(a):
        for j, value in enumerate(row):
            require(a[j][i] == value and a[i ^ 1][j ^ 1] == -value, "symmetry or left flip")
            if value:
                require(parity(i ^ j) == -1 and (i ^ j) < 2 * d, "parity or last site")
            require(result[i][j] == left(full, i, j), "full matrix disagrees with reduction")


def compare():
    rng = random.Random(459)
    values = iter(lambda: rng.randint(-10000, 10000), None)
    for m in range(2, 6):
        h = 1 << (m - 1)
        u, s, b = witness(h, values), symmetric(h, values), symmetric(h, values)
        for t in [0, 45900, 46001, 50000]:
            direct(u, s, b, 100000, t)
    print("All 16 full spin matrices agree with their reductions.")


def check_ring():
    """Compare 2*den^2*H with the square of the periodic spin charge."""
    den = 100000
    for n in range(3, 8):
        d = 1 << n
        identity = [[int(i == j) for j in range(d)] for i in range(d)]
        for t in (0, 44000, 46001, 46010, 50000):
            q = charged(identity, den, t, pin=False)
            poly = block.zero(d)
            for i, row in enumerate(poly):
                q[i][i ^ 1] += t * parity(i & (1 << (n - 1)))
                row[i] = n * ((den - t) ** 2 + t**2)
                for j in range(n):
                    z = parity(i & (1 << j))
                    k = (j + 1) % n
                    u = -1 if k < n - 1 else parity(i)
                    col = i ^ (1 << k) ^ (1 << ((k + 1) % n))
                    row[i] += 2 * t * (den - t) * z
                    row[col] -= 2 * t * (den - t + t * z) * u
            for i in range(d):
                squared = [0] * d
                for k, val in enumerate(q[i]):
                    if val:
                        for j, w in enumerate(q[k]):
                            squared[j] += val * w
                require(squared == poly[i], f"spin polynomial disagrees at {(n, t, i)}")
    print("Pauli Hamiltonian equals the squared periodic charge divided by two on all 25 rings.")


def regression(binary):
    """Exercise both verifiers and the gzip reader on tiny, known examples."""
    # On two unpinned sites U = 30 Z_0 X_1, S = b = 0 gives a minimum
    # eigenvalue 30 (1 - 3 alpha) before subtracting the unit margin.
    good = b"2 100 0 25\n30 " + b"0 " * 9 + b"\n"
    cases = [
        ("bad interval", good.replace(b"0 25", b"25 25")),
        ("bad upper endpoint", good.replace(b"0 25", b"0 40")),
        ("wrong sign", good.replace(b"30 ", b"-30 ")),
        ("zero witness", good.replace(b"30 ", b"0 ")),
        ("missing coefficient", good[:-3]),
        ("extra coefficient", good + b"1\n"),
        ("corrupt last boundary", good[:-3] + b"999999\n"),
    ]
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "block.txt.gz"

        def reference(data):
            path.write_bytes(gzip.compress(data))
            with redirect_stdout(StringIO()):
                try:
                    block.verify(path)
                except (ValueError, StopIteration):
                    return False
                return True

        def fast(data):
            result = run([str(binary)], check=False, input=data, capture_output=True)
            require(result.returncode in (0, 1), f"checker crashed on {data!r}")
            return result.returncode == 0

        require(reference(good) and fast(good), "known positive file rejected")
        for margin in ("0", "-1", "1000", "xyz", "1junk", str(1 << 31), "--extend"):
            result = run([str(binary), margin], check=False, input=good, capture_output=True)
            require(result.returncode == 1, f"bad or excessive margin {margin} was accepted")
        for label, data in cases:
            require(not reference(data) and not fast(data), label + " was accepted")
        for val in [-(1 << 63), 1 << 63, -(1 << 90)]:
            require(not fast(good.replace(b"30 ", f"{val} ".encode())), "unsafe input accepted")
        # The cut crosses the compressed data, without a second gzip header.
        raw = gzip.compress(good)
        path.unlink()
        first, last = (Path(str(path) + ext) for ext in (".001", ".002"))
        first.write_bytes(raw[:15])
        last.write_bytes(raw[15:])
        with block.stream(path) as f:
            require(f.read() == good, "pieces changed the data")
        last.rename(Path(str(path) + ".003"))
        try:
            block.pieces(path)
        except ValueError:
            pass
        else:
            raise ValueError("missing part was accepted")
    print("Both checkers accepted the positive control and rejected all invalid examples.")
    print("Signed input limits and split gzip checks passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, help="use a separately compiled checker")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        if args.binary:
            binary = args.binary.resolve()
        else:
            binary = Path(tmp) / "verify"
            verify.build(binary)
        regression(binary)
    compare()
    check_ring()
