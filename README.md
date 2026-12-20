# Bounds on supersymmetry restoration in the interacting Kitaev chain

**Brett Kuprel** · Stanford University · Working papers and Lean 4 proofs · Version 1.1.1

[Upper-bound paper (PDF)](output/pdf/upper-bound.pdf) · [Lower-bound paper (PDF)](output/pdf/kitaev-bound.pdf) · [Combined theorem](Kitaev/Upper/Result.lean#L17) · [Verification logs](verification/)

For the periodic supersymmetric Kitaev chain of [Miura, Shimomura and Totsuka](https://doi.org/10.1103/PhysRevB.109.085141), let $E_N(\alpha)$ be the least energy on a ring of $N$ sites and $e(\alpha)=\lim_{N\to\infty}E_N(\alpha)/N$. The limit exists and is continuous on $[0,1/2]$. Its first zero satisfies

$$
0.457 < \alpha_{\ast} < \frac12-\varepsilon,\qquad \varepsilon=10^{-6}.
$$

**Why a positive width matters.** Knowing that $e(1/2)=0$ would still allow $1/2$ to be an isolated zero. The proof gives $e(\alpha)=0$ on the entire interval $[\tfrac12-\varepsilon,1/2]$, with a width independent of the ring size. Under the energy-density criterion, supersymmetry remains unbroken as the coupling moves left from the solvable point by more than $\varepsilon$. How far this interval extends to the left remains open.

**Why the upper bound is strict.** Section 20 of the upper-bound paper proves that the density vanishes down to $\alpha_-=\tfrac12-\varepsilon/(1-\varepsilon)$. Since $0<\varepsilon<1$, this gives a zero strictly below $\tfrac12-\varepsilon$.

For every coupling in $[\alpha_-,1/2]$, the **total** ground energy obeys

$$
0\le E_N(\alpha)\le\frac{2^{-49}}{N^2}\qquad (N\ge 2^{30}).
$$

The size threshold is sufficient for this finite-ring estimate. The [lower bound](Kitaev/Result.lean) gives strict positivity of the limiting density on all of $[0,0.457]$, including the endpoint.

In [Eq. (10) and Fig. 3](https://arxiv.org/pdf/2410.13354v2#page=4), Miura and Totsuka report $\pi/8\le\alpha_c<1/2$ and estimate the transition numerically near $0.463$. The explicit width and the finite-ring estimate use no simulation data and require no assumption of a single transition. The [original conjecture](Kitaev/Model.lean#L148) asks for a single transition in $(0.46,0.47)$. Both that sharper window and the absence of a return to positive density above the first zero remain open here.

## Main Lean statements

The [model](Kitaev/Model.lean) defines the Majorana matrices, periodic supercharge, Hamiltonian and finite-ring ground-state predicate. These results are in `Theory.KitaevStrict`.

| Declaration | What it proves |
| --- | --- |
| [`first_zero_strict`](Kitaev/Upper/Result.lean#L17) | The first zero exists and satisfies both strict bounds, without any single-transition hypothesis. |
| [`first_zero_target`](Kitaev/Upper/Result.lean#L27) | The same conclusion in terms of finite-ring ground energies and limits. |
| [`critical_strict`](Kitaev/Upper/Result.lean#L41) | Any coupling satisfying the proposed single-transition property obeys both bounds. |
| [`ring_rate`](Kitaev/Upper/Restoration.lean#L138) | The finite-ring estimate on the total energy. |
| [`restoration`](Kitaev/Upper/Restoration.lean#L146) | Every sequence of ground energies, divided by ring size, converges to zero throughout the interval. |
| [`path_rate`](Kitaev/Upper/Restoration.lean#L96) | The same finite-size estimate down to the extended endpoint $\alpha_-$. |
| [`zero_before_upper`](Kitaev/Upper/Restoration.lean#L152) | A zero strictly below $\tfrac12-\varepsilon$. |
| [`upper_exact`](Kitaev/Upper/Restoration.lean#L66) | The endpoint is exactly $\tfrac12-\varepsilon$. |

## Verify the proofs

Install [Elan](https://github.com/leanprover/elan) and Git. This standalone project pins Lean 4.33.0 and [Mathlib v4.33.0](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d) with its dependencies. The initial download takes several gigabytes. A single thread helps limit memory use.

```sh
git clone --branch v1.1.1 https://github.com/Kuprel/kitaev-bound.git
cd kitaev-bound
shasum -a 256 -c verification/sources.sha256
lake exe cache get
export LEAN_NUM_THREADS=1
lake build
lake env lean checks/Audit.lean
lake env lean checks/Negative.lean
lake env lean --run checks/Replay.lean
```

The [audit](checks/Audit.lean) checks explicitly stated bounds using the original ground predicate. It inspects every declaration in all **72** project modules and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The [audit log](verification/Audit.log) records **2,993** declarations. The [negative tests](checks/Negative.lean) reject a changed witness entry, a changed coupling and a zeroed Gram factor. Success is silent.

[Replay](checks/Replay.lean) loads the compiled project declarations into a fresh Mathlib environment using Lean’s kernel replay API. The [second pass](verification/Replay.log) checked **2,983** safe, nonpartial declarations and confirmed the seven named theorems. It uses the same Lean kernel. The log lists the 10 compiler-generated `._unsafe_rec` helpers outside kernel replay. The axiom audit covers all entries.

Local verification compiled the project modules with the pinned Lean toolchain and dependency cache. It reused previously checked modules whose sources and dependencies matched. The [SHA-256 file](verification/sources.sha256) records the Lean sources, check programs, toolchain file, Lake configuration and dependency manifest. The repository includes no compiled objects.

If Mathlib reports “No file descriptors available” while unpacking the cache, check your shell’s soft and hard limits with `ulimit -Sn` and `ulimit -Hn`. On a Linux host with 128 logical CPUs and a soft limit of 1024, the following worked in the build shell. Use the first line only if the hard limit allows it, then continue with `lake build`.

```sh
ulimit -Sn 32768
RAYON_NUM_THREADS=4 lake exe cache get
```

### Check the matrices separately

```sh
python3 -B checks/kitaev/make_lean.py --check
```

With Python 3.10 or later, this uses only the standard library. It checks all four endpoints by integer elimination, then verifies that both generated Lean files agree byte for byte with the committed versions. See the [integer check log](verification/Integer.log). The [certificate guide](checks/kitaev/README.md) explains the format and the optional search.

## How the proofs work

The model uses periodic **fermionic** indexing, with $b_N=b_0$ and Majorana operators $b_j,c_j$ in the Jordan–Wigner representation. Its normalization is

$$
Q_N=\sum_{j=0}^{N-1}\left((1-\alpha)b_j+i\alpha b_j b_{j+1}c_j\right),
\qquad H_N=\tfrac12 Q_N^2.
$$

### Upper bound

At $\alpha=1/2$ two vacua of opposite fermion parity span the ground space on large rings. [LongArc](Kitaev/Upper/LongArc.lean#L220) gives a gap of at least $1/30$ there for $N\ge65{,}536$. A unitary evolution transports this subspace. A [weighted square of local supercharges](Kitaev/Upper/Taper.lean#L125), its [local lower bound](Kitaev/Upper/LocalSquare.lean#L84) and a [relative bound](Kitaev/Upper/Pointwise.lean#L78) control how much the separation can decrease.

[Parity](Kitaev/Upper/Doublet.lean) expresses the common energy of the rescaled Hamiltonian as half the squared modulus of one off-diagonal matrix element. [Locality](Kitaev/Upper/MatrixElement.lean) bounds that matrix element as the ring grows. [Continuation](Kitaev/Upper/Continuation.lean) then proves that the separation persists along the full path. [Restoration](Kitaev/Upper/Restoration.lean) returns to the original Hamiltonian and takes the limit. The [upper-bound paper](output/pdf/upper-bound.pdf) gives the constants and a guide to the Lean declarations.

### Lower bound

Removing a charge summand changes the minimum energy by a bounded amount. Cutting and joining chains gives a uniform estimate $|E_N/N-e|\le 9/N$. This step makes the passage to infinitely many sites explicit.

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
| [`positive`](Kitaev/Result.lean#L48) | Existence and positivity of the limiting energy per site through $0.457$ |
| [`first_zero_gt_457`](Kitaev/Result.lean#L55) | Existence and strict lower bound for the first zero of $e$ |
| [`first_zero_ring`](Kitaev/Result.lean#L64) | The same first-zero statement using finite rings of lengths $k+3$ |
| [`critical_window`](Kitaev/Result.lean#L78) | If there is a single transition with the stated phases, its coupling obeys the bound |

The first three results require no assumption of a single transition. The [stronger conjecture](Kitaev/Model.lean#L148) is included as a definition.

## Papers and attribution

To build both papers with [Tectonic](https://tectonic-typesetting.github.io/), run

```sh
cd paper
tectonic --outdir ../output/pdf upper-bound.tex
tectonic --outdir ../output/pdf kitaev-bound.tex
```

The lower-bound paper includes two vector figures. To regenerate them from the project root, run `python3 paper/figures.py` with ReportLab 4.4.4. The [eleven lower-bound modules](https://github.com/Kuprel/kitaev-bound/tree/v1.0.1/Kitaev) are unchanged from version 1.0.1. Both papers now name the three standard Lean axioms used in the proofs.

Brett Kuprel directed the project. Anthropic Claude Fable 5.2 assisted with the initial analytic lower bound and its Lean formalization. OpenAI Codex Astra 6.3 developed the thermodynamic-limit and local-witness arguments, searched for certificates, developed the upper-bound proof, wrote Lean and Python code, checked references and drafted the papers. The Lean checks apply to the formal statements. The working papers have not been peer reviewed.

See [CITATION.cff](CITATION.cff) for the upper-bound paper and [version 1.0.1](https://github.com/Kuprel/kitaev-bound/tree/v1.0.1) for the lower-bound paper. When citing the combined formalization, include [version 1.1.1](https://github.com/Kuprel/kitaev-bound/tree/v1.1.1).
