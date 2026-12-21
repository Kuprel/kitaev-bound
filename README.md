# Bounds on supersymmetry restoration in the interacting Kitaev chain

**Brett Kuprel** · Stanford University · Preprint, spin certificates and Lean 4 proofs

[Paper (PDF)](output/pdf/kitaev-bound.pdf) · [LaTeX source](paper/kitaev-bound.tex) · [Lean theorem](checks/spin/lean/Bound46010.lean) · [Certificates](checks/spin/) · [Verification logs](verification/)

For the periodic supersymmetric Kitaev chain of [Miura, Shimomura and Totsuka](https://doi.org/10.1103/PhysRevB.109.085141), let $E_N(\alpha)$ be the ground energy on $N$ sites. The density $e(\alpha)=\lim_{N\to\infty}E_N(\alpha)/N$ exists and is continuous on $[0,1/2]$. Theorem 1 gives the following bounds on its first zero $p$.

$$
0.4601 < p < 0.4992.
$$

The [Lean theorem with the exact endpoint](checks/spin/lean/Bound46010.lean) gives $p\le2500000/5008013<0.4992$. We do not assume a unique transition. [Open Quantum Problems B28](https://openquantumproblems.com/p/B28) asks whether the zeros form an interval and sets the quantitative target $p<0.47$. Both questions remain open.

**The restored interval.** For every $\alpha\in[0.4992,1/2]$ the density vanishes and the excitation gap has a positive lower bound uniform in $\alpha$ and in ring size $N\ge3$. For $N\ge2^{30}$ the gap exceeds $0.00656$, the ground space has dimension two and $0\le E_N\le 2^{-49}/N^2$. [Lean verifies these results](verification/SpinAudit46010.log). The [proof of Theorem 9](paper/extensions.tex) also gives $E_N\le2^{-N/2504}$ analytically. Whether the gap and vanishing density persist for every $\alpha>p$ up to $1/2$ remains open. We also write $\alpha_*=p$.

[Theorem 6](checks/majorana/) applies the method to the [Sannomiya–Katsura Majorana chain](https://arxiv.org/abs/1712.01148), with $H=Q^2$. It proves positive energy density for $|g|\ge1.225$ and gives $e_{\rm M}(1.5)>0.0514$.

**The gap and the density.** For $N\ge3$ and $0<\alpha\le1/2$, the ground space has dimension two (Theorem 7). Its energy vanishes at $\alpha=1/2$. In the interior it is strictly positive and both ground states have the same fermionic momentum. For $0<\alpha<1/2$, $N\ge4$ and $Ne(\alpha)\ge2$, Theorem 8 gives

$$
0<\Delta_N<\frac{8\pi}{N\sqrt{e(\alpha)}} .
$$

Thus the gap closes at every interior coupling with $e(\alpha)>0$. Even a subsequence on which $N\Delta_N$ is unbounded would prove $e(\alpha)=0$. A gap lower bound uniform in $N$ at every fixed $\alpha>\alpha_*$ would settle both questions.

Theorems 10–12 give three ways to study the remaining interval. A formula for the finite energy uses the amplitudes of the one-spin configurations. At fixed coupling a uniform physical gap is equivalent to a uniform gap for single-site resampling on a twofold cover, including on odd rings. A persistent difference in the two ground states’ local measurement averages forces zero density. Conversely, if the gap stays open, a measurement on a bounded interval distinguishes the states uniformly in the ring size.

The [local criterion in Appendix N](Kitaev/Response.lean) asks for an upper bound on the mean of $J_{j+1}-Z_j$ on arbitrarily large rings at a dense set of couplings. Lean checks that this test is equivalent to vanishing on the full interval. Establishing the required bound remains open.

Appendix N also gives a test on the cut chain. Normalize the positive ground vector in the sector with last spin $X_{N-1}=+1$ to have vacuum amplitude one. Zero density at a fixed interior coupling is equivalent to a uniform bound on the sum of its one-spin amplitudes.

**Behavior at the first zero.** Theorem 13 shows that if $\Delta_N(\alpha)\ge\delta>0$ on a subsequence at a fixed interior coupling, with $\delta\le1$, then $e(\alpha)=0$ and

$$
e(\beta)\le C\exp\!\left(-\frac{c\delta^2}{|\beta-\alpha|^2}\right)
\qquad (\beta\ne\alpha).
$$

In particular any power-law lower estimate for the density approaching the first zero from the left would imply $\Delta_N(\alpha_*)\to0$. That lower estimate remains open.

Theorem 14 gives a second gap test for zero density on the remaining interval. Change only $m$ consecutive couplings in an otherwise uniform ring, starting at $0.4992$ and ending at $\alpha_*$. If the minimum separation between the lowest two states and the rest along the path, multiplied by $N/\log N$, is unbounded as $N$ grows for arbitrarily large fixed $m$, the density vanishes throughout. Theorem 15 gives a test at a single coupling. Keep $m$ consecutive charge terms at the chosen coupling $t$, and take $L$ terms at $1/2$ multiplied by $2t$. The smaller of the total energy and the gap is bounded by $C/L$, uniformly in both lengths. If $L$ times this gap grows without bound on any sequence with both lengths tending to infinity, then $e(t)=0$. Both tests remain open on the intervening interval.

**An exact test for the zero set.** In Appendix Z, subtract $T_0+T_{m-1}$ from the cut charge divided by $\alpha$ to obtain a matrix $D_m(g)$, with $g=(1-\alpha)/\alpha$. Let $a_m,b_m$ be the smallest and largest real roots above one of $\det D_m(g)$. Theorem 16 proves that both decrease strictly, that $b_m$ converges to $(1-\alpha_*)/\alpha_*$, and that the density stays zero on $[\alpha_*,1/2]$ exactly when $b_m-a_m\to0$. These roots are exactly the zero energies of the [original open chain, Eq. (5)](https://arxiv.org/pdf/2310.19493#page=2) on $m+2$ sites, expressed as couplings. At fixed $0<\alpha<1/2$, zero bulk density is equivalent to strictly decreasing ground energies on that open chain from five sites onward. The proof compares consecutive lengths by retaining the sign of the ground eigenvalue of $D_m$. The cut used in Proposition 2 retains both outer linear terms. [Integer tests](checks/gap/test_roots.py) give a single root above one for $3\le m\le8$. The limit question remains open.

**A sufficient test for both properties.** At fixed $0<\alpha<1/2$, take two copies of the lifted positive ground vector of Theorem 11. Exchange the spins in a segment between two configurations. If the product of their amplitudes can increase by at most a constant independent of the segment, configurations and ring size, [Theorem 17](paper/extensions.tex) gives a uniform positive gap and zero density. The condition includes configurations of very small probability. Whether it holds throughout the remaining interval is unknown.

**Scope of verification.** [Theorem 1](checks/spin/lean/Bound46010.lean) combines the fifteen-site certificate with [nine successive intervals](Kitaev/Stages/Milestones.lean). The [root audit](verification/Audit.log) covers 11,369 declarations in 287 modules. The [combined theorem audit](verification/SpinAudit46010.log) lists only `propext`, `Classical.choice` and `Quot.sound`. Lean also checks Proposition 2, the fixed-cutoff gap estimate, Theorems 7 and 8 and the local criterion in Appendix N. The extension to $0.46010005$ in Theorem 5 and the Majorana result in Theorem 6 combine integer checks with analytic arguments. Theorems 9–17 are analytic.

These commands reproduce the separate finite checks.

~~~sh
python3 -B checks/spin/verify.py --extend
python3 -B checks/gap/pin.py
python3 -B checks/gap/make_pin.py --check
python3 -B checks/gap/constants.py
python3 -B checks/gap/check_stages.py
python3 -B checks/gap/test_pin.py
python3 -B checks/gap/test_duality.py
python3 -B checks/gap/test_exterior.py
python3 -B checks/gap/test_roots.py
python3 -B checks/gap/test_exchange.py
python3 -B checks/majorana/verify.py
python3 -B checks/majorana/test_certificate.py -v
~~~

These commands use Python 3.10 or later. The first also needs a C++17 compiler supporting signed 128-bit integers. See the [spin](checks/spin/README.md), [gap](checks/gap/README.md) and [Majorana](checks/majorana/README.md) instructions for the inputs, conventions and regression tests.

## Formalized bounds in Theorem 1

**Lower bound.** A boundary correction leaves the last spin idle. Parity identifies the two sectors of the opposite end spin flip. This reduces the fifteen-site matrix from order 32,768 to 8,192. Lean proves $e(\alpha)>10^{-55}$ throughout $[0,0.4601]$. The [integer calculation](verification/SpinChain.log) uses the actual row sums and larger margins to give $e(\alpha)>10^{-36}$ there.

**Upper bound.** The fixed cutoff in Appendices A–G gives $e(\alpha)=0$ and, for $N\ge 2^{30}$, $\Delta_N>0.051$ throughout $[1/2-1/9999,1/2]$. Appendices AF–AM vary the cutoff in 4,073 steps. Each step retains a lower bound on the gap and covers every intermediate coupling. The last three rows of [Table 1](paper/stages.tex) show how the guaranteed gap changes as the interval widens.

| Left endpoint | Rounded interval ending at $1/2$ | Gap for $N\ge2^{30}$ |
| --- | --- | --- |
| $10000000/20030047$ | $[0.49925,1/2]$ | $>0.01887$ |
| $10000000/20030167$ | $[0.499247,1/2]$ | $>0.01822$ |
| $2500000/5008013$ | $[0.4992,1/2]$ | $>0.00656$ |

Each exact endpoint lies strictly below the displayed decimal. Here $\varepsilon=1/1250$ is the width of $[1/2-\varepsilon,1/2]$. The [proof of `staged_width_4992`](Kitaev/Stages/Result.lean) uses this width directly. The two four-site operators in Appendix AG control the energy inequality and the propagation estimate separately. Their [exact recombination](Kitaev/Stages/CorrectedDrive.lean) leaves the evolution unchanged.

In [Eq. (10) and Fig. 3](https://arxiv.org/pdf/2410.13354v2#page=4), Miura and Totsuka report $\pi/8\le\alpha_c<1/2$ and estimate the transition numerically near $0.463$. The explicit width and the finite-ring estimate use no simulation data and require no assumption of a single transition. The [original conjecture](Kitaev/Model.lean#L148) asks for a single transition in $(0.46,0.47)$. The lower side of this proposed window now follows. Whether the first zero is below $0.47$, and whether the density ever becomes positive again, remain open.

## The paper and the Lean proof

[`Theory.KitaevSpin46010.paper`](checks/spin/lean/Bound46010.lean) proves [`Theory.KitaevPaper.Bounds 0.4601`](checks/spin/Paper.lean). The [printed definition](verification/Paper.log) uses `n + 3` to cover all ring lengths from three onward. The [fifteen-site log](verification/SpinAudit46010.log) prints the strict inequalities and the final application of this definition.

| Paper | Lean |
| --- | --- |
| Eqs. (1)–(3), periodic spin Hamiltonian | [`periodic_eq`](Kitaev/SpinModel.lean), [`spinH_pauli` and `sumGround_iff`](Kitaev/SpinTests.lean) |
| Eq. (4), strict bounds and least zero | [`first_zero`, `first_zero_rational` and `first_zero_pauli`](checks/spin/lean/Bound46010.lean) |
| Theorem 1, positive density through $0.4601$ | [`covered` and `uniform`](checks/spin/lean/Bound46010.lean) |
| Eq. (5), total energy, multiplicity and gap | [`restored_and_gapped_4992` and `all_sizes_gap_4992`](Kitaev/Stages/Result.lean) |
| Eq. (6), uniform finite-size error | [`pauli_estimates`](Kitaev/SpinBase.lean) |
| Appendices AF–AM, nine intervals | [`Step.covers`](Kitaev/Stages/Continue.lean), [`span_4992` and the eight shorter intervals](Kitaev/Stages/Milestones.lean) |
| Physical gap on the full interval in Theorem 5 | [`restored_and_gapped` and `all_sizes_gap`](Kitaev/SpinGap.lean) |
| Theorem 7, finite energy, multiplicity and momentum | [`finite_doublet`](Kitaev/PeriodicDoublet.lean), [`endpoint_doublet`](Kitaev/Endpoint.lean) and [`rotation_ground`](Kitaev/GroundMomentum.lean) |
| Removing the ring size cutoff | [`doublet_all` and `remove_cutoff`](Kitaev/CompactGap.lean) |
| Theorem 8, excitation energy and density | [`periodic_gap_bound`, `excitation_below`, `scaled_gapless`, `gapless`, `restored_of_scaled_gap` and `restored_of_gap`](Kitaev/Gapless.lean) |
| Appendix N, criterion for vanishing density | [`Response.interval_iff`](Kitaev/Response.lean) |

## Main Lean statements

[SpinModel](Kitaev/SpinModel.lean) expresses the charge, Hamiltonian and ground-state predicate using only Pauli spin matrices. It proves equivalence with the [original periodic model](Kitaev/Model.lean) at each finite length. [SpinTests](Kitaev/SpinTests.lean) identifies the explicit Pauli Hamiltonian, including the parity sign on the closing bond. [SpinEstimate](Kitaev/SpinEstimate.lean) proves the uniform error bound $\sqrt{2}\alpha/N$ per site. [Reduced](Kitaev/Reduced.lean) and [Sound](checks/spin/lean/Sound.lean) prove that the reduced integer tests imply positivity throughout a closed interval.

[SpinBase](Kitaev/SpinBase.lean) joins four overlapping intervals. [Paper](checks/spin/Paper.lean) joins four more through $0.46001$. [Bound46010](checks/spin/lean/Bound46010.lean) adds the fifteen-site witness on $[0.46001,0.4601]$. Its `pauli` theorem applies the bound to any sequence of finite-ring ground energies. The optional [Bound46004](checks/spin/lean/Bound46004.lean) checks a second fourteen-site witness on the overlap.

For the upper bound alone, the root build suffices. [ProofData](Kitaev/Stages/ProofData.lean) stores five inputs per step. [Schedule](Kitaev/Stages/Schedule.lean) reconstructs each intermediate state. [Check](Kitaev/Stages/Check.lean) proves that the exact integer tests imply the required inequalities. In [Result](Kitaev/Stages/Result.lean), `least_zero_le_staged_4992` gives the exact upper endpoint and `least_zero_lt_4992` gives the rounded strict bound. No assumption of a single transition is needed.

## Verify the proofs

Install [Elan](https://github.com/leanprover/elan) and Git. The project pins Lean 4.33.0 and [Mathlib v4.33.0](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d). The full verification also uses Python 3.10 or newer and, by default, a C++17 compiler with 128-bit integer support. The initial Mathlib download takes several gigabytes.

### Full Lean proof of both strict bounds

Run these commands from the project root. The first command checks the [source manifest](verification/sources.sha256) and can also be run as `sha256sum -c verification/sources.sha256` on Linux.

```sh
shasum -a 256 -c verification/sources.sha256
lake exe cache get
export LEAN_NUM_THREADS=1
lake build
lake env lean -j1 checks/Audit.lean
lake env lean -j1 checks/Negative.lean
lake env python3 -B checks/spin/kernel.py --through 46010 --jobs 3
```

The last command generates and checks the finite proofs in `.lake/spin/` and audits the final theorems. The final theorem appears in `.lake/spin/Bound46010.log`. The definition of `Bounds` appears in `.lake/spin/Paper.log`. Allow several hours. Each worker runs a single Lean thread. Reduce `--jobs` to 1 on a machine with limited memory. The root spin calculation alone can use about 10 GiB. For a single worker we recommend 24 GiB of RAM or more. Add `--resume` to reuse unchanged results from your own local run.

The [certificate guide](checks/spin/README.md#checking-the-full-result-with-lean) describes the inputs, the optional fourteen-site overlap, and the pure Python factor generator.

### Root library and replay

The ordinary root build checks the spin identities, thermodynamic arguments, [quantitative local estimate](Kitaev/Quantitative.lean), reduction, upper bound and smaller witnesses through $0.4584$. [SpinResult](Kitaev/SpinResult.lean) assembles these results. The paper proof continues from nine to eleven sites and then to larger blocks. The large generated modules have their own audit.

```sh
lake build
lake env lean checks/Audit.lean
lake env lean checks/Negative.lean
lake env lean --run checks/Replay.lean
```

The [root audit](checks/Audit.lean) checks the statements against the ground-state predicates and examines every declaration in the project modules for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The [negative tests](checks/Negative.lean) reject a changed witness entry, a changed coupling, a zeroed Gram factor and corrupted inputs to the pinning and continuation checks. Success is silent. [Replay](checks/Replay.lean) loads the root declarations into a fresh Mathlib environment for a second pass through the same Lean kernel.

If the Mathlib cache reports “No file descriptors available,” inspect `ulimit -Sn` and `ulimit -Hn`. If the hard limit permits, try `ulimit -Sn 32768` and `RAYON_NUM_THREADS=4 lake exe cache get`.

### Independent checks of the matrices

```sh
python3 -B checks/spin/verify.py --through 46010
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

At $\alpha=1/2$ two vacua of opposite parity span the ground space. [PinLift](Kitaev/Upper/PinLift.lean) uses a seven-bond inequality to give a pinned gap of $991/8000$. For $N\ge 2^{30}$ the periodic reference gap is at least $0.123874$. A unitary evolution transports the two-dimensional subspace. A [weighted square of local supercharges](Kitaev/Upper/Taper.lean), a [local lower bound](Kitaev/Upper/LocalSquare.lean) and a [relative bound](Kitaev/Upper/Pointwise.lean) control how much the separation can decrease.

[Parity](Kitaev/Upper/Doublet.lean) expresses the common energy of the rescaled Hamiltonian as half the squared modulus of one off-diagonal matrix element. [Locality](Kitaev/Upper/MatrixElement.lean) bounds that matrix element as the ring grows. [Continuation](Kitaev/Upper/Continuation.lean) then proves that the separation persists along the full path. [Restoration](Kitaev/Upper/Restoration.lean) returns to the original Hamiltonian and takes the limit. Section 28 gives a guide to the Lean declarations. The [gap notes](checks/gap/README.md) describe the time cutoff and the two separate propagation estimates in the formal proof.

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

The canonical PDF uses three runs of pdfLaTeX on `kitaev-bound.tex` from `paper/`. To build the paper with [Tectonic](https://tectonic-typesetting.github.io/), run

```sh
cd paper
tectonic --outdir ../output/pdf kitaev-bound.tex
```

To regenerate both figures, run `python3 paper/spin_figure.py` from the project root with ReportLab 4.4.4.

Brett Kuprel directed the project. Anthropic Claude Fable 5.2 assisted with the initial analytic lower bound and its Lean formalization. OpenAI Codex Astra 6.3 developed the thermodynamic-limit and local-witness arguments, searched for certificates, developed the upper-bound proof and drafted the initial text. OpenAI Codex (GPT-6) assisted with the spin formulation, the search, verification and writing. The paper includes a disclosure of these contributions. It has not been peer reviewed.

See [CITATION.cff](CITATION.cff) for citation details.
