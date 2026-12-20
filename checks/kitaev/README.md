# Checking the finite inequalities

The two text files contain integer coefficients for the block test in Eq. (11) of the [paper](https://github.com/Kuprel/kitaev-bound/blob/v1.1.1/output/pdf/kitaev-bound.pdf). The same witness $A$ works at both ends of each interval. The correction $B$ is allowed to differ and is interpolated linearly.

| Coefficients | Interval | Block size | Independent margin $m$ |
| --- | --- | --- | --- |
| [kitaev_45500.txt](kitaev_45500.txt) | $[0.439,0.455]$ | 6 | 24,725,088 |
| [kitaev_45700.txt](kitaev_45700.txt) | $[0.455,0.457]$ | 7 | 65,199 |

From the project root, use Python 3.10 or later. The verification scripts use only the standard library.

```sh
python3 -B checks/kitaev/check_kitaev.py
python3 -B checks/kitaev/make_lean.py --check
```

The first command checks the matrices with integer elimination. The second includes this check and also regenerates both Lean data modules in memory. It should report `Verified Six.lean` and `Verified Seven.lean`. Omitting `--check` writes the generated modules to disk.

## Format

The header records the number of sites $n$, the two coupling numerators with denominator $100000$, the rounding scale, and the margin $m$. Use the coefficients and margin as stored, without dividing by the scale.

Each `A` row gives a hexadecimal word mask and a signed decimal coefficient. Each `B` row gives a mask and two coefficients in increasing order of the coupling. Bit $2j$ selects $b_j$ and bit $2j+1$ selects $i c_j$. Multiply the selected generators in ascending order of bit index. In the computational basis, site zero is the least significant bit. The $B$ words use only the first $n-1$ sites.

## Two checks

With $R_n$ as in Eq. (9), the tested expression is

$$
\tfrac12(R_n A + A R_n) + B\otimes\mathbf{1} - \mathbf{1}\otimes B.
$$

1. [Lean](../../Kitaev/Verify.lean) checks a lower bound of one on this expression. It verifies the charge, matrix symmetries and boundary anticommutation conditions. It uses an integer Gram factor and a proved bound on the rounding error. All four endpoint checks use `decide +kernel`. The generator and solver are outside this proof.
2. [Python](check_kitaev.py) reconstructs the matrices from the words, subtracts $m$ times the identity and clears denominators. It verifies the parity decomposition and uses fraction-free symmetric elimination to check that every leading principal minor in each sector is positive.

The second check prints the rational estimate $m^2/(2(2n-1)U^2)$ for the limiting energy density, where $U$ sums the absolute values of all the coefficients of $A$. Section 5 derives this estimate from the local inequality. These larger margins and rational estimates are separate from the strict positivity result proved in Lean.

## Optional search

[search.py](search.py) uses semidefinite optimization to look for witnesses. One tested environment used Python 3.12, Clarabel 0.11.1, NumPy 2.5.5 and SciPy 1.18.1. In an environment with these packages, the following commands write new candidates and check them. Use fresh output filenames.

```sh
python3 -B checks/kitaev/search.py 6 43900 45500 /tmp/kitaev-six.txt
python3 -B checks/kitaev/search.py 7 45500 45700 /tmp/kitaev-seven.txt
```

The search fixes the $b_1$ coefficient in $A$ and first solves at the upper endpoint. It then fixes all of $A$ and searches for the lower correction. It rounds the scaled coefficients and checks the resulting integers before writing them. Floating-point solver output may differ across systems. Only the two committed coefficient files are used for regeneration.
