# Bounds on supersymmetry restoration in the interacting Kitaev chain

**Brett Kuprel** · Stanford University · Preprint, spin certificates and Lean 4 proofs

[Paper (PDF)](output/pdf/kitaev-bound.pdf) · [LaTeX source](paper/kitaev-bound.tex) · [Lean theorem](checks/spin/Paper.lean) · [Certificates](checks/spin/) · [Verification logs](verification/)

For the periodic supersymmetric Kitaev chain of [Miura, Shimomura and Totsuka](https://doi.org/10.1103/PhysRevB.109.085141), let $E_N(\alpha)$ be the ground energy on $N$ sites and $e(\alpha)=\lim_{N\to\infty}E_N(\alpha)/N$. The limit exists and is continuous on $[0,1/2]$. Its first zero satisfies

$$
0.46 < \alpha_{\ast} < \tfrac12-\varepsilon, \qquad \varepsilon=10^{-6}.
$$

**Lower bound.** The spin proof in Sections 3–7 improves the bound of $0.457$ in [version 1.1.1](https://github.com/Kuprel/kitaev-bound/tree/v1.1.1). A boundary correction and a symmetry reduce the largest test for Theorem 1 from order 16,384 to 4,096. Blocks of at most fourteen sites suffice. On each interval we keep the witness fixed and interpolate the two boundary corrections. This proves positivity all the way through $0.46$, including the endpoint.

The [Lean theorem](verification/Paper.log) gives $e(\alpha)>10^{-55}$ on $[0,0.46]$ using only the allowed coefficient ranges. A separate [integer check](verification/PaperInteger.log) uses the actual row sums and larger local margins to give $e(\alpha)>10^{-33}$ on the same interval. To run the integer check with Python 3.10 or later and a C++17 compiler supporting signed 128-bit integers, use

```sh
python3 -B checks/spin/verify.py --paper
```

Add `--python` for the slower calculation with unbounded integers. Neither verification needs an optimizer or a GPU.

**Upper bound.** Section 26 proves that $e(\alpha)=0$ on the entire interval $[\alpha_-,1/2]$, where $\alpha_-=\tfrac12-\varepsilon/(1-\varepsilon)$. Since $0<\varepsilon<1$, this gives a zero strictly below $\tfrac12-\varepsilon$. The width is independent of the ring size. Throughout this interval the **total** ground energy obeys

$$
0\le E_N(\alpha)\le\frac{2^{-49}}{N^2}\qquad (N\ge 2^{30}).
$$

In [Eq. (10) and Fig. 3](https://arxiv.org/pdf/2410.13354v2#page=4), Miura and Totsuka report $\pi/8\le\alpha_c<1/2$ and estimate the transition numerically near $0.463$. The explicit width and the finite-ring estimate use no simulation data and require no assumption of a single transition. The [original conjecture](Kitaev/Model.lean#L148) asks for a single transition in $(0.46,0.47)$. The lower side of this proposed window now follows. Whether the first zero is below $0.47$, and whether the density ever becomes positive again, remain open.

## The paper and the Lean proof

[`Theory.KitaevPaper.paper`](checks/spin/Paper.lean#L57) checks Theorem 1 and Proposition 2 together. The [printed statement](verification/Paper.log) uses `n + 3` to cover all ring lengths from three onward.

| Paper | Lean |
| --- | --- |
| Eqs. (1)–(3), periodic spin Hamiltonian | [`periodic_eq`](Kitaev/SpinModel.lean#L62), [`spinH_pauli`](Kitaev/SpinTests.lean#L184) and [`sumGround_iff`](Kitaev/SpinTests.lean#L196) |
| Eq. (4), strict bounds and least zero | [`first_zero_pauli`](checks/spin/Paper.lean#L43) and [`epsilon_value`](checks/spin/Paper.lean#L23) |
| Theorem 1, positive density on the closed interval | [`uniform`](checks/spin/Paper.lean#L36) and [`pauli_zero_gt_46`](checks/spin/Paper.lean#L40) |
| Eq. (5), total energy on the interval of vanishing density | [`path_rate`](Kitaev/Upper/Restoration.lean#L96), [`path_zero`](Kitaev/Upper/Restoration.lean#L107) and [`path_exact`](Kitaev/Upper/Restoration.lean#L72) |
| Eq. (6), uniform finite-size error | [`spin_error`](Kitaev/SpinEstimate.lean#L564) |
| Footnote in Section 27, larger block | [`first_zero_pauli` for fifteen sites](checks/spin/lean/Bound46010.lean#L15) and [audit](verification/SpinAudit46010.log) |

## Main Lean statements

[SpinModel](Kitaev/SpinModel.lean) expresses the charge, Hamiltonian and ground-state predicate using only Pauli spin matrices. It proves equivalence with the [original periodic model](Kitaev/Model.lean) at each finite length. [SpinTests](Kitaev/SpinTests.lean) identifies the explicit Pauli Hamiltonian, including the parity sign on the closing bond. [SpinEstimate](Kitaev/SpinEstimate.lean) proves the uniform error bound $\sqrt{2}\alpha/N$ per site. [Reduced](Kitaev/Reduced.lean) and [Sound](checks/spin/lean/Sound.lean) prove that the reduced integer tests imply positivity throughout a closed interval.

Each finite test gives the same [lower bound on a closed interval](Kitaev/SpinInterval.lean#L19). In [SpinBase](Kitaev/SpinBase.lean#L40), `start` joins the first four intervals. [Paper](checks/spin/Paper.lean#L27) joins four more, restricts the result to $[0,0.46]$ and applies the upper bound. The [driver](checks/spin/kernel.py) builds the finite inequalities and runs the [axiom audit](verification/Paper.log). The following declarations are in `Theory.KitaevPaper`.

| Declaration | What it proves |
| --- | --- |
| `paper` | Both strict bounds, the least zero, continuity, the uniform density bound, the two finite-size estimates and the whole interval of zero density. |
| `first_zero_pauli` | The first zero $p$ for the Pauli Hamiltonian exists and satisfies $0.46 < p < \tfrac12-\varepsilon$. |
| `pauli_zero_gt_46` | Every nonnegative $p$ at which the limiting energy per site vanishes satisfies $p > 0.46$. |
| `uniform` | The density exceeds $10^{-55}$ on $[0,0.46]$. |
| `pauli` | Every sequence of Pauli ground energies on rings of lengths $3,4,\ldots$ gives the same density bound on that interval. |
| `toCertificateEndpoint` | The eight intervals cover the full range up to the right endpoint of the first fourteen-site certificate. |
| `epsilon_value` | The width parameter is $\varepsilon=10^{-6}$. |

The following declarations in `Theory.KitaevStrict` are the earlier results, with lower endpoint $0.457$.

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

Install [Elan](https://github.com/leanprover/elan) and Git. The project pins Lean 4.33.0 and [Mathlib v4.33.0](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d). The full verification also uses Python 3.10 or newer and, by default, a C++17 compiler with 128-bit integer support. The initial Mathlib download takes several gigabytes.

### Full Lean proof of both strict bounds

Run these commands from the project root. The first command checks the [source manifest](verification/sources.sha256) and can also be run as `sha256sum -c verification/sources.sha256` on Linux.

```sh
shasum -a 256 -c verification/sources.sha256
lake exe cache get
export LEAN_NUM_THREADS=1
lake build
lake env python3 -B checks/spin/kernel.py --paper --jobs 4
```

The last command generates and checks the finite proofs in `.lake/spin/` and audits the final theorems. The paper's theorem and its printed type appear in `.lake/spin/Paper.log`. Allow several hours. Each worker runs a single Lean thread. Reduce `--jobs` to 1 on a machine with limited memory. The root spin calculation alone can use about 10 GiB. For a single worker we recommend 24 GiB of RAM or more. Add `--resume` to reuse unchanged results from your own local run.

The [certificate guide](checks/spin/README.md#checking-the-full-result-with-lean) explains the inputs, reduction, optional larger calculations and pure Python factor generator. The supplementary proofs include a second fourteen-site interval and a fifteen-site test. The main theorem uses the shorter calculation above.

### Root library and replay

The ordinary root build checks the spin identities, thermodynamic arguments, [quantitative local estimate](Kitaev/Quantitative.lean), reduction, upper bound and smaller witnesses through $0.4584$. [SpinResult](Kitaev/SpinResult.lean) assembles these results. The paper proof continues from nine to eleven sites and then to larger blocks. The large generated modules have their own audit.

```sh
lake build
lake env lean checks/Audit.lean
lake env lean checks/Negative.lean
lake env lean --run checks/Replay.lean
```

The [root audit](checks/Audit.lean) checks the statements against the ground-state predicates and examines every declaration in the project modules for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The [negative tests](checks/Negative.lean) reject a changed witness entry, a changed coupling and a zeroed Gram factor. Success is silent. [Replay](checks/Replay.lean) loads the root declarations into a fresh Mathlib environment for a second pass through the same Lean kernel.

If the Mathlib cache reports “No file descriptors available,” inspect `ulimit -Sn` and `ulimit -Hn`. If the hard limit permits, try `ulimit -Sn 32768` and `RAYON_NUM_THREADS=4 lake exe cache get`.

### Independent checks of the matrices

```sh
python3 -B checks/spin/verify.py --paper
python3 -B checks/spin/test_block.py
python3 -B checks/spin/make_lean.py --check
python3 -B checks/kitaev/make_lean.py --check
```

The first two programs check the intervals and run regression tests. The last two regenerate the smaller Lean data modules in memory and compare them byte for byte with the committed sources. The fourth command also checks the six- and seven-site inequalities by integer elimination in the original encoding. See the [spin certificates](checks/spin/README.md), the [original certificates](checks/kitaev/README.md) and the [verification logs](verification/).

## How the proofs work

Let $P_j$ denote a product of Pauli $Z$ operators on sites strictly before $j$. Number the sites from zero. In the [spin formulation](Kitaev/SpinModel.lean) the periodic charge and Hamiltonian are

$$
Q_N=(1-\alpha)\sum_{j=0}^{N-1} P_jX_j+
\alpha\sum_{j=1}^{N-1} P_{j-1}X_j+\alpha X_0Z_{N-1},
\qquad H_N=Q_N^2/2.
$$

The last term implements the periodic fermionic boundary condition. Deleting just this link retains both end linear terms. The earlier auxiliary open charge retained only the left one. The different cut conventions have the same limiting energy per site.

Equivalently put $J_j=-X_jX_{j+1}$ for $j<N-1$ and $J_{N-1}=P_NX_{N-1}X_0$. With $j+1$ read modulo $N$, [the Pauli Hamiltonian](Kitaev/SpinTests.lean) for $N\ge3$ is

$$
H_N=\sum_{j=0}^{N-1}\left[\frac{(1-\alpha)^2+\alpha^2}{2}I+
\alpha(1-\alpha)(Z_j-J_{j+1})-\alpha^2 Z_j J_{j+1}\right].
$$

### Upper bound

At $\alpha=1/2$ two vacua of opposite fermion parity span the ground space on large rings. [LongArc](Kitaev/Upper/LongArc.lean#L220) gives a gap of at least $1/30$ there for $N\ge65{,}536$. A unitary evolution transports this subspace. A [weighted square of local supercharges](Kitaev/Upper/Taper.lean#L125), its [local lower bound](Kitaev/Upper/LocalSquare.lean#L84) and a [relative bound](Kitaev/Upper/Pointwise.lean#L78) control how much the separation can decrease.

[Parity](Kitaev/Upper/Doublet.lean) expresses the common energy of the rescaled Hamiltonian as half the squared modulus of one off-diagonal matrix element. [Locality](Kitaev/Upper/MatrixElement.lean) bounds that matrix element as the ring grows. [Continuation](Kitaev/Upper/Continuation.lean) then proves that the separation persists along the full path. [Restoration](Kitaev/Upper/Restoration.lean) returns to the original Hamiltonian and takes the limit. Section 28 gives a guide to the Lean declarations.

### Lower bound

A four-site spin test proves positivity on $[0,0.44]$. Larger blocks extend the interval by pairing the charge with an odd operator. A difference of two translates of a boundary operator improves the local inequality and cancels in the sum over blocks. For the longest blocks this correction removes a site from the test. The remaining operator commutes with the last spin flip and parity. These symmetries exchange the two sectors of the last flip, halving the matrix order once more. The [certificate guide](checks/spin/README.md) gives the complete list of intervals.

The earlier proof through $0.457$ used the following three steps. Its analytic estimate remains an independent check on the beginning of the interval.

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

## Paper and attribution

To build the paper with [Tectonic](https://tectonic-typesetting.github.io/), run

```sh
cd paper
tectonic --outdir ../output/pdf kitaev-bound.tex
```

To regenerate both figures, run `python3 paper/spin_figure.py` from the project root with ReportLab 4.4.4.

Brett Kuprel directed the project. Anthropic Claude Fable 5.2 assisted with the initial analytic lower bound and its Lean formalization. OpenAI Codex Astra 6.3 developed the thermodynamic-limit and local-witness arguments, searched for certificates, developed the upper-bound proof and drafted the initial text. OpenAI Codex (GPT-6) assisted with the spin formulation, the search, verification and writing. The paper includes a disclosure of these contributions. It has not been peer reviewed.

See [CITATION.cff](CITATION.cff) for citation details.
