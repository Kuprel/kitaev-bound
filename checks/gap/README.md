# Certificates for the uniform gap

These files prove that one positive constant bounds the gap above the two ground states from below, for all couplings in $[500/1031,1/2]$ and all ring sizes $N\ge3$. For $N\ge10^9$ the gap is at least $6\cdot10^{-4}$. This is the last part of [Theorem 1](../Theorem1.lean). Section 5 of [the paper](../../output/pdf/kitaev-bound.pdf) explains the argument. Appendix C states every inequality that the certificates satisfy.

Write $\varepsilon=1/\alpha-2$, so that the interval is $0\le\varepsilon\le0.062$. The number in a file name is $10^4\varepsilon$.

| Files | Contents |
| --- | --- |
| `W0000`, `W0165`, `W0245`, `W0325`, `W0400`, `W0470`, `W0525`, `W0580`, `W0620` | Energy of a filled block in a chain with a domain wall |
| `N0000`, `N0200`, `N0430`, `N0530`, `N0620` | Cost of a localization in such a chain |
| `R0000`, `R0220`, `R0400`, `R0525`, `R0620` | Cost of a localization on a ring |
| `I0000`, `I0350`, `I0620` | A state of low energy has many runs of empty sites or many runs of bonds with $J=1$ |
| `tables` | The tables $V_0,\dots,V_{12}$, an auxiliary table for each doubling and their constants |

Each is a compressed JSON file of integers. A symmetric matrix is stored by the rows of its upper triangle. Two neighboring certificates of one kind give one at every coupling between them, and the tables apply to all couplings. A floating-point search produced the numbers. The proof does not depend on it.

## Checking the certificates

With the toolchain and cache described in the [project instructions](../../README.md#verify-the-proofs), run the following commands at the project root.

```sh
export LEAN_NUM_THREADS=1
lake build
lake env python3 -B checks/theorem1.py --only gap --jobs 3
```

The [driver](../theorem1.py) writes 402 Lean files to `.lake/theorem1/` and checks them. This takes about five hours of processor time. The largest process needs about 12 GiB of RAM.

* [chains.py](chains.py) turns the certificates `W` and `N` into Lean sources, [rings.py](rings.py) does the same for `R` and `I`, and [doubling.py](doubling.py) for the tables. There is one kernel computation for each of the 5,195 matrix inequalities. None of the scripts has to be trusted, because Lean checks every statement they write.
* [LRawW](../../Kitaev/Gap/LRawW.lean), [LRawN](../../Kitaev/Gap/LRawN.lean), [RawR](../../Kitaev/Gap/RawR.lean) and [RawI](../../Kitaev/Gap/RawI.lean) list the tests. The inequalities of Appendix C follow from them.
* [RampSum](../../Kitaev/Gap/RampSum.lean) and [Noise](../../Kitaev/Gap/Noise.lean) add up the inequalities along a chain, and [RingF](../../Kitaev/Gap/RingF.lean) and [RingB](../../Kitaev/Gap/RingB.lean) along a ring.
* [Nodes](../../Kitaev/Gap/Nodes.lean) and [RingMix](../../Kitaev/Gap/RingMix.lean) give a certificate at every coupling between two stored ones.
* [Final](../../Kitaev/Gap/Final.lean) combines the tables with the closed form above them. [ChainRange](lean/ChainRange.lean) applies it to the stored data and proves `chain_all`, which is Theorem C.
* [RingRange](lean/RingRange.lean) proves the two bounds for whole rings and derives the gap of large rings from them and a bound for chains. [UniformGap](lean/UniformGap.lean) joins everything. It proves `uniform_gap_range` and `gap_large`, which are Theorem 5, and `energy_range` and `energy_large`, which are Theorem 8 on this interval.
* [RejectGap](lean/RejectGap.lean) changes couplings, constants, matrix entries and table entries and confirms that the tests fail.

## Checking without Lean

[verify.py](verify.py) tests the certificates with exact integers and fractions. It needs only Python 3.10 or newer.

```sh
python3 -B checks/gap/verify.py
```

The program builds the 5,195 matrix inequalities of Appendix C and all inequalities between the tables from their formulas in the paper. It also checks that neighboring certificates cover the couplings between them and that the constants exclude eigenvalues between $2\cdot10^{-5}$ and $6.2\cdot10^{-4}$ for $N\ge10^9$. It shares only the certificates with the scripts above. This takes about four minutes of processor time. [test_verify.py](../test_verify.py) changes one number at a time and confirms that the program rejects the result. Why the inequalities imply a gap is explained in the paper and proved in Lean.
