# Certificates for zero energy density

These files prove that the energy density vanishes on $[500/1031,1/2]$. This gives $p\le500/1031<0.485$, the upper half of [Theorem 1](../Theorem1.lean). Section 4 of [the paper](../../output/pdf/kitaev-bound.pdf) explains the argument. Appendices A and B state every inequality that the certificates satisfy.

Write $\varepsilon=1/\alpha-2$, so that the interval is $0\le\varepsilon\le0.062$. The certificates give a lower bound of $1/1000$ on the square of a signed charge, for open chains of every length.

| Files | Contents |
| --- | --- |
| `W062`, `W058`, `W047`, `W032`, `W016`, `W000` | Energy of a filled block at $\varepsilon=0.062$, $0.058$, $0.047$, $0.0325$, $0.0165$ and $0$ |
| `N062`, `N043`, `N000` | Cost of a localization at $\varepsilon=0.062$, $0.043$ and $0$ |
| `tables` | The tables $V_0,\dots,V_8$, an auxiliary table for each doubling and their constants |

Each is a compressed JSON file of integers. A symmetric matrix is stored by the rows of its upper triangle. Two neighboring certificates give one at every coupling between them, and the tables apply to all couplings. A floating-point search produced the numbers. The proof does not depend on it.

## Checking the certificates

With the toolchain and cache described in the [project instructions](../../README.md#verify-the-proofs), run the following commands at the project root.

```sh
export LEAN_NUM_THREADS=1
lake build
lake env python3 -B checks/theorem1.py --only upper --jobs 3
```

The [driver](../theorem1.py) writes 210 Lean files to `.lake/theorem1/` and checks them. This takes about two hours of processor time. The largest process needs about 18 GiB of RAM. Without `--only upper` the driver also checks the [lower bound](../spin/README.md) and the [gap](../gap/README.md) and proves Theorem 1.

* [certificates.py](certificates.py) turns the matrices into Lean sources with one kernel computation for each of the 2,208 matrix inequalities. [tables.py](tables.py) does the same for the tables. Neither script has to be trusted, because Lean checks every statement they write.
* [Cert](../../Kitaev/Cut/Cert.lean) proves that the integer test implies positivity. [RawW](../../Kitaev/Cut/RawW.lean) and [RawN](../../Kitaev/Cut/RawN.lean) derive the inequalities of Appendix A from the tests. [RampSum](../../Kitaev/Cut/RampSum.lean) and [Noise](../../Kitaev/Cut/Noise.lean) add them up along the chain.
* [Range](../../Kitaev/Cut/Range.lean) gives a certificate at every coupling between two stored ones.
* [Pack](../../Kitaev/Cut/Pack.lean) and [Level](../../Kitaev/Cut/Level.lean) justify the table tests. Rows of 200 cells are compared at once by a single subtraction. [Top](../../Kitaev/Cut/Top.lean) treats all scales above the last table.
* [Zero](lean/Zero.lean) joins everything. It proves `square_lower`, which is Theorem B, and `density_zero_range`.
* [RejectCut](lean/RejectCut.lean) changes couplings, constants, matrix entries and table entries and confirms that the tests fail.

## Checking without Lean

[verify.py](verify.py) tests the certificates with exact integers and fractions. It needs only Python 3.10 or newer.

```sh
python3 -B checks/cut/verify.py
```

The program builds the 2,208 matrix inequalities of Appendix A and all inequalities between the tables of Appendix B from their formulas in the paper. It also checks that neighboring certificates cover the couplings between them. It shares only the certificates with the scripts above. This takes about two minutes of processor time. The matrix test is the one described at the end of Appendix A. [test_verify.py](../test_verify.py) changes one number at a time and confirms that the program rejects the result. Why the inequalities imply the bound is explained in the paper and proved in Lean.
