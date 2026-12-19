# A rigorous lower bound for supersymmetry restoration in the interacting Kitaev chain

**Brett Kuprel** · Preprint · 19 December 2026

[Read the paper (PDF)](output/pdf/kitaev-bound.pdf) · [Main theorems](Kitaev/Result.lean) · [Model](Kitaev/Model.lean) · [Integer certificates](checks/kitaev/)

For the periodic supersymmetric Kitaev chain of [Miura, Shimomura and Totsuka](https://doi.org/10.1103/PhysRevB.109.085141), the limiting ground energy per site is **strictly positive at every coupling from 0 through 0.457**, including the endpoint. In the energy-density criterion for this model, supersymmetry is spontaneously broken throughout that interval.

Let $E_L(\alpha)$ be the minimum eigenvalue on a ring of $L$ sites and let $e(\alpha)=\lim_{L\to\infty} E_L(\alpha)/L$. The limit is continuous on $[0,1/2]$ and its first zero satisfies

$$
\frac{457}{1000}<\alpha_*=\min\{\alpha\in[0,1/2]\mid e(\alpha)=0\}\le\frac12.
$$

[Miura and Totsuka](https://arxiv.org/abs/2410.13354v2) give the earlier lower bound $\pi/8$ and estimate the transition numerically near $0.463$. The proof uses no simulation data. Determining whether $0.46<\alpha_*<0.47$ and whether the density vanishes on all of $[\alpha_*,1/2]$ remains open here. The label **U6** in the source is the originating project's name for that stronger conjecture.

## Verify the result

Install [Elan](https://github.com/leanprover/elan) and Git. This is a standalone Lean project. The toolchain and dependency manifest pin Lean 4.33.0, Mathlib v4.33.0 and its dependencies. No other research repository is needed.

```sh
git clone --branch v1.0.0 https://github.com/Kuprel/kitaev-bound.git
cd kitaev-bound
lake exe cache get
lake build
lake env lean checks/Audit.lean
lake env lean checks/Negative.lean
```

The first build downloads several gigabytes of dependencies. The 128-dimensional integer checks in `Kitaev.Seven` are the most expensive part. If memory is limited, set `LEAN_NUM_THREADS=1` before building.

If Mathlib reports “No file descriptors available” while unpacking the cache, check your shell’s soft and hard limits with `ulimit -Sn` and `ulimit -Hn`. On a Linux host with 128 logical CPUs and a soft limit of 1024, the following worked in the build shell. Use the first line only if the hard limit allows it, then continue with `lake build`.

```sh
ulimit -Sn 32768
RAYON_NUM_THREADS=4 lake exe cache get
```

The [audit](checks/Audit.lean) checks the endpoint for any sequence of ring ground energies. It prints the axiom dependencies of four main results and audits all 12 project modules. For this version, expect 794 declarations and only `propext`, `Classical.choice` and `Quot.sound`. The [negative tests](checks/Negative.lean) check that a changed witness entry, a changed coupling and a zeroed Gram factor are rejected. Success is silent.

To replay the compiled declarations with Lean's checker, run `lake env leanchecker -v Kitaev`. The formal proof checks its integer arithmetic by kernel reduction. It has no dependency on Python, numerical optimization or an external arithmetic oracle.

### Check the matrices separately

```sh
python3 -B checks/kitaev/make_lean.py --check
```

With Python 3.10 or later, this uses only the standard library. It checks all four endpoints by integer elimination, then verifies that both generated Lean files agree byte for byte with the committed versions. The [certificate guide](checks/kitaev/README.md) explains the format and the optional search.

## How the proof works

The model uses periodic **fermionic** indexing, with $b_L=b_0$ and Majorana operators $b_j,c_j$ in the Jordan–Wigner representation. Its normalization is

$$
Q_L=\sum_{j=0}^{L-1}\left((1-\alpha)b_j+i\alpha b_j b_{j+1}c_j\right),
\qquad H_L=\tfrac12 Q_L^2.
$$

Removing a charge summand changes the minimum energy by a bounded amount. Cutting and joining chains gives a uniform estimate $|E_L/L-e|\le 9/L$. This step makes the passage to infinitely many sites explicit.

On the first interval a square completion and a Fourier estimate suffice. Above it, an odd operator on a short block pairs with the charge. A difference of two translates of a boundary operator improves the local inequality and cancels in the sum over blocks. Holding the odd operator fixed makes endpoint checks sufficient for the entire interval.

| Couplings covered | Argument | Lean sources |
| --- | --- | --- |
| $[0,0.439]$ | Analytic bound, positive below $\pi/(\pi+4)$ | [Analytic](Kitaev/Analytic.lean), [Limit](Kitaev/Limit.lean) |
| $[0.439,0.455]$ | Six sites, dimension 64 | [Six](Kitaev/Six.lean) |
| $[0.455,0.457]$ | Seven sites, dimension 128 | [Seven](Kitaev/Seven.lean) |

[Block](Kitaev/Block.lean) and [Witness](Kitaev/Witness.lean) turn the local inequality into positive bulk energy. [Packing](Kitaev/Packing.lean), [Check](Kitaev/Check.lean) and [Verify](Kitaev/Verify.lean) justify the finite tests. [Result](Kitaev/Result.lean) combines the three intervals.

The main declarations are in `Theory.Kitaev457`.

| Declaration | What it proves |
| --- | --- |
| [`positive`](Kitaev/Result.lean#L48) | Existence and positivity of the limiting energy per site through $457/1000$ |
| [`first_zero_gt_457`](Kitaev/Result.lean#L55) | Existence and strict lower bound for the first zero of $e$ |
| [`first_zero_ring`](Kitaev/Result.lean#L64) | The same first-zero statement using finite rings of lengths $k+3$ |
| [`critical_window`](Kitaev/Result.lean#L78) | If there is a single transition with the stated phases, its coupling obeys the bound |

The first three results require no assumption of a single transition. The [stronger conjecture](Kitaev/Model.lean#L148) is included as a definition.

## Paper and attribution

To typeset the paper with [Tectonic](https://tectonic-typesetting.github.io/), run the following from the project root. The two vector figures are included. To regenerate them, run `python3 paper/figures.py` with ReportLab 4.4.4.

```sh
cd paper
tectonic --outdir ../output/pdf kitaev-bound.tex
```

Brett Kuprel directed the project. Anthropic Claude assisted with the initial analytic estimate and its Lean formalization. OpenAI Codex developed the thermodynamic-limit and local-witness arguments, wrote Lean and Python code, searched for certificates, checked references and drafted the paper. The manuscript describes which quantitative estimates are checked separately from the Lean proof.

To cite this version, use the metadata in [CITATION.cff](CITATION.cff) and the [v1.0.0 source tree](https://github.com/Kuprel/kitaev-bound/tree/v1.0.0).
