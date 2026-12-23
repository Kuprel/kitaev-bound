# Bounds on supersymmetry restoration in the interacting Kitaev chain

**Brett Kuprel** · Stanford University · Preprint, certificates and Lean 4 proofs

[Paper (36 pages)](output/pdf/kitaev-bound.pdf) · [Open Quantum Problems B28](https://openquantumproblems.com/p/B28) · [LaTeX source](paper/kitaev-bound.tex) · [Lean theorem](checks/Theorem1.lean) · [Certificates for the lower bound](checks/spin/) · [Certificates for the upper bound](checks/cut/) · [Verification logs](verification/)

Pages 1–10 present both bounds and the argument for a uniform gap. Pages 11–36 give the detailed proofs. Appendix Q connects the estimates to Lean and explains how to verify them.

For the periodic supersymmetric Kitaev chain of [Miura, Shimomura and Totsuka](https://doi.org/10.1103/PhysRevB.109.085141), let $E_N(\alpha)$ be the ground energy on $N$ sites. The density $e(\alpha)=\lim_{N\to\infty}E_N(\alpha)/N$ exists and is continuous on $[0,1/2]$. Theorem 1 proves that it is positive on $[0,0.4601]$ and zero on $[500/1031,1/2]$. Its first zero $p$ satisfies

$$
0.4601 < p \le \tfrac{500}{1031} < 0.485.
$$

We do not assume a unique transition. Only couplings in $(0.4601,500/1031)$ remain undecided. [Open Quantum Problems B28](https://openquantumproblems.com/p/B28) asks whether the zeros form an interval and sets the quantitative target $p<0.47$. Both questions remain open.

**The gap.** On $[1/2-1/9999,1/2]$ the excitation gap has a positive lower bound uniform in $\alpha$ and in ring size $N\ge3$. For $N\ge2^{30}$ the gap exceeds $0.051$, the ground space has dimension two and $0\le E_N\le 2^{-49}/N^2$. Theorem 8 improves the energy bound to $E_N\le2^{-N/300}$. The proof of zero density on the longer interval gives no gap. We also write $\alpha_*=p$.

**The gap and the density.** For $N\ge3$ and $0<\alpha\le1/2$, the ground space has dimension two (Theorem 6). Its energy vanishes at $\alpha=1/2$. In the interior it is strictly positive and both ground states have the same fermionic momentum. For $0<\alpha<1/2$, $N\ge4$ and $Ne(\alpha)\ge2$, Theorem 7 gives

$$
0<\Delta_N<\frac{8\pi}{N\sqrt{e(\alpha)}} .
$$

Thus the gap closes at every interior coupling with $e(\alpha)>0$. Even a subsequence on which $N\Delta_N$ is unbounded would prove $e(\alpha)=0$. A gap lower bound uniform in $N$ at every fixed $\alpha>\alpha_*$ would settle both questions.

**Scope of verification.** Lean proves every theorem and proposition in the paper. The proofs use only its three standard axioms, `propext`, `Classical.choice` and `Quot.sound`. [Theorem 1](checks/Theorem1.lean) combines the fifteen-site certificate, the certificates for zero density and the gap proof in the root library. The [root audit](verification/Audit.log) covers 7,158 declarations in 162 modules.

**Earlier versions.** Version 1.4.1 proved $p<0.4992$ with a certificate of 4,073 steps that also gives a gap above $0.00656$ on $[0.4992,1/2]$. The new proof replaces it. The old one remains available at [v1.4.1](https://github.com/Kuprel/oqm-b28/tree/v1.4.1).

## Formalized bounds in Theorem 1

**Lower bound.** A boundary correction leaves the last spin idle. Parity identifies the two sectors of the opposite end spin flip. This reduces the fifteen-site matrix from order 32,768 to 8,192. Lean proves $e(\alpha)>10^{-55}$ throughout $[0,0.4601]$.

**Upper bound.** Put $\varepsilon=1/\alpha-2$. A signed charge on open chains has a square whose off-diagonal entries are nonpositive. Theorem A shows that $e(\alpha)=0$ if this square is at least $\kappa>\varepsilon^2/4$ at every length. Theorem B proves the bound $1/1000$ for $0<\varepsilon\le0.062$, which covers $[500/1031,1/2)$. The proof cuts the chain at runs of twelve empty sites and combines blocks of 847 sites on doubling scales. It uses nine sets of integer matrices and nine tables. See the [guide to these certificates](checks/cut/README.md).

**Gap.** The argument in Appendices C–M follows the two ground states from $\alpha=1/2$ and gives $\Delta_N>0.051$ for $N\ge 2^{30}$ throughout $[1/2-1/9999,1/2]$. See the [gap notes](checks/gap/README.md).

In [Eq. (10) and Fig. 3](https://arxiv.org/pdf/2410.13354v2#page=4), Miura and Totsuka report $\pi/8\le\alpha_c<1/2$ and estimate the transition numerically near $0.463$. Our proofs use no simulation data and require no assumption of a single transition. The [original conjecture](Kitaev/Model.lean#L148) asks for a single transition in $(0.46,0.47)$. The lower side of this proposed window now follows. Whether the first zero is below $0.47$, and whether the density ever becomes positive again before $500/1031$, remain open.

## The paper and the Lean proof

[`Theory.KitaevPaper.theorem1`](checks/Theorem1.lean) states all of Theorem 1 for the explicit Pauli Hamiltonian. It uses `n + 3` to cover all ring lengths from three onward. The [log](verification/Theorem1.log) prints the statement and its axioms.

| Paper | Lean |
| --- | --- |
| Eqs. (1)–(3), periodic spin Hamiltonian | [`periodic_eq`](Kitaev/SpinModel.lean), [`spinH_pauli` and `sumGround_iff`](Kitaev/SpinTests.lean) |
| Theorem 1 | [`theorem1`](checks/Theorem1.lean) |
| Positive density through $0.4601$ | [`KitaevSpin46010.covered`](checks/spin/lean/Bound46010.lean) |
| Theorem A | [`KitaevCut.density_zero`](Kitaev/Cut/Link.lean) |
| Theorem B | [`KitaevCut.square_lower`](checks/cut/lean/Zero.lean), from [`chain_lower`](Kitaev/Cut/Final.lean) |
| Zero density on $[500/1031,1/2]$ | [`KitaevCut.density_zero_range`](checks/cut/lean/Zero.lean) |
| Proposition 2, limit and finite-size error | [`pauli_estimates`](Kitaev/SpinBase.lean) |
| Proposition 3, analytic lower bound | [`density_ge_pi`](Kitaev/Analytic.lean) |
| Proposition 4, density from a local inequality | [`density_margin`](Kitaev/Quantitative.lean) |
| Theorem 5, total energy, multiplicity and gap | [`restored_and_gapped` and `all_sizes_gap`](Kitaev/SpinGap.lean) |
| Theorem 6, finite energy, multiplicity and momentum | [`finite_doublet`](Kitaev/PeriodicDoublet.lean), [`endpoint_doublet`](Kitaev/Endpoint.lean) and [`rotation_ground`](Kitaev/GroundMomentum.lean) |
| Removing the ring size cutoff | [`doublet_all` and `remove_cutoff`](Kitaev/CompactGap.lean) |
| Theorem 7, excitation energy and density | [`periodic_gap_bound`, `excitation_below`, `scaled_gapless`, `gapless`, `restored_of_scaled_gap` and `restored_of_gap`](Kitaev/Gapless.lean) |
| Theorem 8, exponentially small energy | [`energy_of_gap` and `exponential_energy`](Kitaev/Exponential.lean) |
| v1.4.0, Appendix N, criterion for vanishing density | [`Response.interval_iff`](Kitaev/Response.lean) |

## Main Lean statements

[SpinModel](Kitaev/SpinModel.lean) expresses the charge, Hamiltonian and ground-state predicate using only Pauli spin matrices. It proves equivalence with the [original periodic model](Kitaev/Model.lean) at each finite length. [SpinTests](Kitaev/SpinTests.lean) identifies the explicit Pauli Hamiltonian, including the parity sign on the closing bond. [SpinEstimate](Kitaev/SpinEstimate.lean) proves the uniform error bound $\sqrt{2}\alpha/N$ per site. [Reduced](Kitaev/Reduced.lean) and [Sound](checks/spin/lean/Sound.lean) prove that the reduced integer tests imply positivity throughout a closed interval.

For the lower bound, [SpinBase](Kitaev/SpinBase.lean) joins four overlapping intervals. [Bound46001](checks/spin/lean/Bound46001.lean) joins four more through $0.46001$. [Bound46010](checks/spin/lean/Bound46010.lean) adds the fifteen-site witness on $[0.46001,0.4601]$. Its `pauli` theorem applies the bound to any sequence of finite-ring ground energies. The optional [Bound46004](checks/spin/lean/Bound46004.lean) checks a second fourteen-site witness on the overlap.

For the upper bound, [Link](Kitaev/Cut/Link.lean) proves Theorem A. [Range](Kitaev/Cut/Range.lean) interpolates between certificates at two couplings. [Pairs](Kitaev/Cut/Pairs.lean), [Level](Kitaev/Cut/Level.lean) and [Top](Kitaev/Cut/Top.lean) treat neighboring blocks, one doubling and all larger scales. [Final](Kitaev/Cut/Final.lean) puts them together. [Zero](checks/cut/lean/Zero.lean) applies the result to the stored certificates. No assumption of a single transition is needed.

## Verify the proofs

Install [Elan](https://github.com/leanprover/elan) and Git. The project pins Lean 4.33.0 and [Mathlib v4.33.0](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d). The full verification also uses Python 3.10 or newer and, by default, a C++17 compiler with 128-bit integer support. The initial Mathlib download takes several gigabytes.

### Full Lean proof of Theorem 1

Run these commands from the project root. The first command checks the [source manifest](verification/sources.sha256) and can also be run as `sha256sum -c verification/sources.sha256` on Linux.

```sh
shasum -a 256 -c verification/sources.sha256
lake exe cache get
export LEAN_NUM_THREADS=1
lake build
lake env lean -j1 checks/Audit.lean
lake env lean -j1 checks/Negative.lean
lake env python3 -B checks/theorem1.py --jobs 3
```

The last command writes the finite proofs to `.lake/theorem1/`, checks them and audits the final theorem. The statement appears in `.lake/theorem1/Theorem1.log`. Each worker runs a single Lean thread. The whole run takes about 14 hours of processor time, or five hours with three workers. The largest process needs about 18 GiB of RAM. The folder grows to about 10 GiB. Reduce `--jobs` to 1 on a machine with limited memory. Add `--resume` to reuse unchanged results from your own local run.

The two bounds can be checked separately with `--only lower` and `--only upper`. The guides to the [lower](checks/spin/README.md#checking-the-bound-with-lean) and [upper](checks/cut/README.md) bound describe the inputs.

### Root library and replay

The ordinary root build checks the spin identities, thermodynamic arguments, [quantitative local estimate](Kitaev/Quantitative.lean), reduction, the gap near $1/2$, the general part of the upper bound and smaller witnesses through $0.4584$. [SpinResult](Kitaev/SpinResult.lean) assembles the lower bound up to there. The large generated modules have their own audit.

```sh
lake build
lake env lean checks/Audit.lean
lake env lean checks/Negative.lean
lake env lean --run checks/Replay.lean
```

The [root audit](checks/Audit.lean) checks the statements against the ground-state predicates and examines every declaration in the project modules for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The [negative tests](checks/Negative.lean) reject a changed witness entry, a changed coupling, a zeroed Gram factor and a corrupted pinning matrix. Success is silent. The full proof runs similar tests for the [lower](checks/spin/lean/Reject.lean) and the [upper bound](checks/cut/lean/RejectCut.lean). [Replay](checks/Replay.lean) loads the root declarations into a fresh Mathlib environment for a second pass through the same Lean kernel.

If the Mathlib cache reports “No file descriptors available,” inspect `ulimit -Sn` and `ulimit -Hn`. If the hard limit permits, try `ulimit -Sn 32768` and `RAYON_NUM_THREADS=4 lake exe cache get`.

### Independent checks of the matrices

```sh
python3 -B checks/spin/verify.py --through 46010
python3 -B checks/spin/test_block.py
python3 -B checks/spin/make_lean.py --check
python3 -B checks/kitaev/make_lean.py --check
python3 -B checks/gap/pin.py
python3 -B checks/gap/make_pin.py --check
python3 -B checks/gap/constants.py
python3 -B checks/gap/test_pin.py
```

These programs repeat some of the finite tests with integer and rational arithmetic, independently of Lean. The first two check the intervals of the lower bound and run regression tests. The next two regenerate the smaller Lean data modules in memory and compare them byte for byte with the committed sources. The fourth command also checks the six- and seven-site inequalities by integer elimination in the original encoding. See the [spin certificates](checks/spin/README.md), the [original certificates](checks/kitaev/README.md) and the [verification logs](verification/). The last four commands check the [arithmetic of the gap proof](checks/gap/README.md). The certificates for the upper bound are checked by Lean only.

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

Write $g=(1-\alpha)/\alpha=1+\varepsilon$. Fix the last spin of an open chain in an eigenstate of $X$. In a suitable basis the charge on the remaining $n$ sites is then $\pm\alpha(D_n+T_n+\prod_iL_i)$. Here $T_n$ flips the first bit, $L_i=1-2x_i$ and $D_n$ is a [signed charge](Kitaev/Cut/Cube.lean) with

$$
D_n^2=1+\sum_{k=0}^{n}\big[(g-L_{k-1})^2-2(g-L_{k-1})J_k\big].
$$

Here $L_{-1}=1$, and $J_k$ flips the bits $k$ and $k+1$ as far as they exist. All entries off the diagonal are nonpositive. If $D_n^2\ge\kappa>\varepsilon^2/4$ for every $n$, the positive ground vector of $D_n^2$ is a trial state whose total energy stays bounded as the chain grows. So the energy per site tends to zero. [Link](Kitaev/Cut/Link.lean) proves this step.

It remains to bound a matrix with nonpositive off-diagonal entries from below, uniformly in $n$. At a run of twelve empty sites the chain [falls apart](Kitaev/Cut/Cut.lean) into two chains. Local matrix inequalities show that a block with few empty runs costs energy and that it is cheap to localize on one run. Tables then combine neighboring blocks, and eight doublings lead to a [closed form](Kitaev/Cut/Tail.lean) that survives all further doublings.

### Gap near one half

At $\alpha=1/2$ two vacua of opposite parity span the ground space. [PinLift](Kitaev/Upper/PinLift.lean) uses a seven-bond inequality to give a pinned gap of $991/8000$. For $N\ge 2^{30}$ the periodic reference gap is at least $0.123874$. A unitary evolution transports the two-dimensional subspace. A [weighted square of local supercharges](Kitaev/Upper/Taper.lean), a [local lower bound](Kitaev/Upper/LocalSquare.lean) and a [relative bound](Kitaev/Upper/Pointwise.lean) control how much the separation can decrease.

[Parity](Kitaev/Upper/Doublet.lean) expresses the common energy of the rescaled Hamiltonian as half the squared modulus of one off-diagonal matrix element. [Locality](Kitaev/Upper/MatrixElement.lean) bounds that matrix element as the ring grows. [Continuation](Kitaev/Upper/Continuation.lean) then proves that the separation persists along the full path. [Restoration](Kitaev/Upper/Restoration.lean) returns to the original Hamiltonian and takes the limit. The [gap notes](checks/gap/README.md) describe the time cutoff and the two separate propagation estimates in the formal proof.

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

To reproduce the PDF with TeX Live, run these commands from the project root. The figures are already included.

~~~sh
mkdir -p output/pdf
cd paper
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=../output/pdf kitaev-bound.tex || exit 1
done
cd ..
~~~

To build the paper with [Tectonic](https://tectonic-typesetting.github.io/), run

```sh
cd paper
tectonic --outdir ../output/pdf kitaev-bound.tex
```

To regenerate both figures, run `python3 paper/spin_figure.py` from the project root with ReportLab 4.4.4.

Brett Kuprel directed the project. Anthropic Claude Fable 5.2 assisted with the initial analytic lower bound and its Lean formalization. OpenAI Codex Astra 6.3 developed the thermodynamic-limit and local-witness arguments, searched for certificates, developed the first upper-bound proof and drafted the initial text. OpenAI Codex (GPT-6) assisted with the spin formulation, the search, verification and writing. Anthropic Claude Opus 5.6 developed the proof of zero density on $[500/1031,1/2]$ and its Lean formalization. The paper includes a disclosure of these contributions. It has not been peer reviewed.

See [CITATION.cff](CITATION.cff) for citation details.
