"""Check the tensor products, bit conventions and nine Lean Gram factors."""

from fractions import Fraction
import json
from pathlib import Path
import re
import unittest
from unittest.mock import patch

import make_pin
import pin


def tensor(*factors):
    # In chronological order the oldest factor acts on the low bit.
    out = [[1]]
    for matrix in reversed(factors):
        out = [[x * y for x in row for y in line] for row in out for line in matrix]
    return out


def combine(*terms):
    return [[sum(c * matrix[i][j] for c, matrix in terms)
             for j in range(len(row))] for i, row in enumerate(terms[0][1])]


def unpack(rows):
    """Decode a Lean bitmap and its little-endian signed digits."""
    out = []
    for z in rows:
        digits, mask = divmod(z, 2**len(rows))
        row = [0] * len(rows)
        for j in range(len(rows)):
            if mask & (1 << j):
                digits, digit = divmod(digits, 2**52)
                row[j] = digit - 2**51
        if digits:
            raise ValueError("Unused digits")
        out.append(row)
    return out


class PinTests(unittest.TestCase):
    def setUp(self):
        self.b = json.loads(Path(__file__).with_name("pin7.json").read_text())

    def test_tensor_products(self):
        for width, g, name in [(5, 12_000_000, "pin.json"), (7, 12_387_500, "pin7.json")]:
            with self.subTest(width=width):
                self.check_tensor_products(width, g, json.loads(Path(__file__).with_name(name).read_text()))

    def check_tensor_products(self, width, g, credit):
        identity, x = [[1, 0], [0, 1]], [[0, 1], [1, 0]]
        q, f = [[1, 0], [0, 0]], [[0, 0], [0, 1]]
        ident, vac = tensor(*[identity]*width), tensor(*[q]*width)
        h = [(2, tensor(f, *[identity]*(width-1)))]
        for j in range(width-1):
            factors = [identity]*width
            factors[j+1] = f
            h.append((1, tensor(*factors)))
            factors[j] = x
            if j:
                factors[j-1] = x
            h.append((-1, tensor(*factors)))
        jj = tensor(*[identity]*(width-2), x, x)
        base = combine((50_000_000, combine(*h)), (-g, ident),
                       (g, vac), (-1, credit))
        update = combine((50_000_000, ident), (-50_000_000, jj), (-g, vac))
        step = combine((1, tensor(credit, identity)), (1, tensor(update, f)),
                       (-1, tensor(q, credit)))
        with patch.object(pin, "semidefinite") as check:
            pin.verify(credit)
        self.assertEqual([c.args[0] for c in check.call_args_list], [credit, base, step])

    def test_lean_grams(self):
        src = make_pin.MODULE.read_text()
        self.assertIn(make_pin.generate(self.b), src)
        tables = {name: unpack(list(map(int, body.split(","))))
                  for name, body in re.findall(
                      r"def (\w+) : Rows :=\s+by_elab\s+return Data.rows #\[([\d,\s]+)\]", src)}
        # Use pin.py's independent, oldest-bit-first construction for the
        # target matrices. Restrict the base to passing later bonds.
        with patch.object(pin, "semidefinite") as check:
            pin.verify(self.b)
        credit, base, step = [c.args[0] for c in check.call_args_list]
        full = combine((1, base), (1, credit))
        targets = {"creditGram": credit, "base7Gram": base, "stepGram": step}
        for w in range(1, 7):
            targets[f"base{w}Gram"] = [row[:2**w] for row in full[:2**w]]
        self.assertEqual(set(tables), set(targets) | {"certificate"})
        for name, target in targets.items():
            n, factor = len(target), tables[name]
            width = n.bit_length() - 1
            order = [sum(((i >> k) & 1) << (width-1-k) for k in range(width))
                     for i in range(n)]
            self.assertEqual(len(factor), n)
            if name == "creditGram":
                self.assertEqual(tables["certificate"],
                                 [[credit[i][j] for j in order] for i in order])
            for i, a in enumerate(order):
                for j, b in enumerate(order):
                    dot = sum(x*y for x, y in zip(factor[i], factor[j]))
                    t = target[a][b] + (64 if a == b == 0 else 0)
                    error = 4*(10**16*t - dot) - (n*10**16 if i == j else 0)
                    self.assertLessEqual(abs(error), 10**16, (name, i, j))

    def test_integer_rounding_and_encoding(self):
        for k in (0, 1, 10**30):
            midpoint = Fraction((2*k+1)**2, 4)
            self.assertEqual(make_pin.rounded_root(midpoint - Fraction(1, 10**60)), k)
            self.assertEqual(make_pin.rounded_root(midpoint), k+1)
        row = [-2**51, 0, 2**51 - 1, 0]
        self.assertEqual(unpack([make_pin.encode(row)]*4), [row]*4)
        for x in (-2**51-1, 2**51):
            with self.assertRaises(ValueError):
                make_pin.encode([x])
        with self.assertRaises(ValueError):
            make_pin.gram([[0, 0], [0, -1]])

    def test_negative_controls(self):
        for i, j, value in [(0, 0, 1), (6, 4, -10**8), (3, 3, -1), (7, 7, 10**9)]:
            bad = [row[:] for row in self.b]
            bad[i][j] = value
            with self.subTest(i=i, j=j), patch("builtins.print"), self.assertRaises(ArithmeticError):
                pin.verify(bad)


if __name__ == "__main__":
    unittest.main()
