# Periodic excitation gap

Let $P$ project onto the two lowest states. For $0<\alpha\le1/2$ the physical gap is the difference between their common energy $E_N$ and the next distinct eigenvalue of $H_N=Q_N^2/2$, with $N\ge3$. The bounds apply to the periodic chain.

## Theorem 1 interval in Lean

[Stages/Result](../../Kitaev/Stages/Result.lean) gives zero density on $[0.4992,1/2]$. For $N\ge2^{30}$, `restored_and_gapped_4992` gives a two-dimensional ground space, $0\le E_N\le2^{-49}/N^2$ and $\Delta_N>0.00656$. The theorem `all_sizes_gap_4992` gives a uniform positive gap for every $N\ge3$ on the longer interval $[2500000/5008013,1/2]$. The exact endpoint falls below $0.4992$ by $56/3130008125$.

The [nine intervals](../../Kitaev/Stages/Milestones.lean) use a seven-bond reference estimate and 4,073 changes of the transported frame. [ProofData](../../Kitaev/Stages/ProofData.lean) specifies the controls. [Schedule](../../Kitaev/Stages/Schedule.lean) computes the intermediate states and [Check](../../Kitaev/Stages/Check.lean) verifies each step. Check all the endpoints, including the exact fractions and the gap bounds, with `python3 -B checks/gap/check_stages.py`. See [Appendices Q–X](../../paper/stages.tex).

The four-site [rotation](../../Kitaev/Stages/Rotation.lean) gives the local energy estimate using two nine-site endpoint certificates in [ProvedEnds](../../Kitaev/Stages/ProvedEnds.lean). A second four-site operator changes the local terms used to estimate propagation. [CorrectedDrive](../../Kitaev/Stages/CorrectedDrive.lean) and [Gauge](../../Kitaev/Stages/Gauge.lean) prove the identity for the generator. [GroupBound](../../Kitaev/Stages/GroupBound.lean) and [SpinAngle](../../Kitaev/Stages/SpinAngle.lean) use two more nine-site tests and a six-site square. Lean checks all matrix comparisons in the kernel. On the shorter interval $[0.49925,1/2]$ the new [seventh endpoint](../../Kitaev/Stages/Milestones.lean) gives $\Delta_N>0.01887$ for $N\ge2^{30}$.

## Fixed cutoff in Theorem 5

[Restoration](../../Kitaev/Upper/Restoration.lean) transports the two-dimensional projection back to $H_N$. [GroundSpace](../../Kitaev/Upper/GroundSpace.lean) identifies its range with the full eigenspace at $E_N$ and bounds every other eigenvalue. [Excitation](../../Kitaev/Upper/Excitation.lean) gives the physical lower bound $(2\alpha)^2\,41/800$ on the complement.

In [SpinGap](../../Kitaev/SpinGap.lean), `Theory.KitaevPauli.restored_and_gapped` gives $e(\alpha)=0$, $0\le E_N\le 2^{-49}/N^2$, ground multiplicity two and $\Delta_N>0.051$ on $[1/2-1/9999,1/2]$ for $N\ge2^{30}$. Its statement uses only Pauli matrices for the ring.

The theorem `all_sizes_gap` gives a positive gap uniform in $\alpha$ on the same interval for **all** $N\ge3$. The proof in [CompactGap](../../Kitaev/CompactGap.lean) uses the constant multiplicity in Theorem 7 and compactness to include the remaining finitely many sizes. It gives no numerical lower bound at those sizes.

The main build, [axiom audit](../Audit.lean) and [kernel replay](../Replay.lean) include the gap proof. The [negative tests](../Negative.lean) check that invalid inputs are rejected. From the project root with the pinned Lean and Mathlib dependencies installed, run

```sh
lake build
lake env lean -j1 checks/Audit.lean
lake env lean -j1 checks/Negative.lean
lake env lean -j1 --run checks/Replay.lean
```

See the [incremental verification record](../../verification/GapLean.log) and [root audit](../../verification/Audit.log). The [sparse sums](../../Kitaev/Stages/QuoteSeries.lean) can also be [compared directly with the v1.4.0 tables](../../verification/README.md#comparing-the-sparse-sums). The optional replay is a separate check.

### Proof with a fixed cutoff

1. [PinData](../../Kitaev/Upper/PinData.lean) checks nine exact Gram inequalities by kernel reduction. [PinLift](../../Kitaev/Upper/PinLift.lean) proves a pinned gap of $991/8000$, hence also $3/25$, for every length by induction. This yields a periodic reference gap of $119/1000$ at $\alpha=1/2$ for $N\ge2^{30}$. The relative estimate in [Pointwise](../../Kitaev/Upper/Pointwise.lean) then uses $37rb$.
2. [Moment](../../Kitaev/Upper/Moment.lean) controls the mass of $\operatorname{sinc}^4(3t)\operatorname{sinc}^{16}(t/2)$. [Excess](../../Kitaev/Upper/Excess.lean) bounds an integral by a rational upper sum on 2,560 bins. Both finite sums use kernel reduction.
3. Write $q=\sqrt{m/140000}\ge1$. [Shells](../../Kitaev/Upper/Shells.lean) restricts the outer integration to $|t|\le10q$, keeping all spatial translates. The retained generator has rate at most $280000$. The commutator for the omitted windows costs at most $2.3\cdot10^{-8}\Vert x\Vert q^{-16}$ per unit path length. [Leakage](../../Kitaev/Upper/Leakage.lean) compares the two evolutions up to $s_*=2/9997$. The errors add to at most $10^{-11}\Vert x\Vert q^{-16}$.
4. [BlendWeight](../../Kitaev/Upper/BlendWeight.lean) centers the square on 24,000 sites. [Stability](../../Kitaev/Upper/Stability.lean) and [Continuation](../../Kitaev/Upper/Continuation.lean) keep a gap of at least $41/800$ in the rescaled Hamiltonian. Multiplication by $(2\alpha)^2$ gives the stated physical lower bound. The endpoint is $1/(2(1+s_*))=9997/19998$.

## Independent arithmetic for Theorem 5

Appendices E–K in [the paper](../../paper/extensions.tex) give an independent analytic argument with two finite checks. The interval is $[1/2-1/9999,1/2]$. For $N\ge2^{30}$ the same energy bound holds and the physical gap exceeds $0.051$. The size-independent existence result applies here too. Run with a standard Python 3.10 or later from the repository root.

```sh
python3 -B checks/gap/pin.py
python3 -B checks/gap/make_pin.py --check
python3 -B checks/gap/constants.py
python3 -B checks/gap/test_pin.py
```

* [pin.json](pin.json) contains $10^8 B$ as 32 rows of 32 integers. Index zero denotes all passes, the oldest bond is bit zero and a set bit denotes a failed bond. A semidefinite search maximized the minimum eigenvalue on the complement of the all-pass vector subject to the three matrix inequalities of Appendix F. The search imposed parity symmetry on $B$. Rounding took place before verification.
* [pin.py](pin.py) checks the five-bond matrix at $3/25$ and the seven-bond matrix in [pin7.json](pin7.json) at $991/8000$ by integer elimination. [test_pin.py](test_pin.py) tests both encodings.
* [make_pin.py](make_pin.py) reverses the seven bit positions for the Lean convention and reproduces the integer credit table and all nine Gram factors. The generator uses exact rational elimination and integer square roots. The proof checks the rows independently of this generator.
* [constants.py](constants.py) uses rational arithmetic to check the reference gap, both propagation estimates, filter mass and tail, the upper sum with 2304 bins, and the final separation and rescaling. It rounds upward where indicated in Appendix I. The logarithmic speed condition follows by comparing an exponential with 2. The script uses the elementary bounds $3.14159<\pi<3.14160$ and $e>2.7$.
* [GapArithmetic.log](../../verification/GapArithmetic.log) records these checks. They certify the finite inequalities in the analytic argument. The Lean proof checks its own integral estimates and continues the gap on the same interval.

## Multiplicity and gap closure

For $N\ge3$, [PeriodicDoublet](../../Kitaev/PeriodicDoublet.lean) proves strict positivity and multiplicity two in Theorem 7. [PairFlips](../../Kitaev/PairFlips.lean), [PeriodicRows](../../Kitaev/PeriodicRows.lean) and [SignRule](../../Kitaev/SignRule.lean) prove connectivity and simplicity in a parity sector. [FiniteEnergy](../../Kitaev/FiniteEnergy.lean) uses the vacuum row of the supercharge to rule out zero eigenvalues. [GroundMomentum](../../Kitaev/GroundMomentum.lean) shows translation acts by a single scalar on the doublet. These two energy and momentum results apply for $0<\alpha<1/2$. At $\alpha=1/2$ [Endpoint](../../Kitaev/Endpoint.lean) proves that zero is an eigenvalue of multiplicity two.

For $0<\alpha<1/2$ and $N\ge4$, the [momentum trial estimate](../../Kitaev/Goldstone/Bound.lean) and [Gapless](../../Kitaev/Gapless.lean) give Theorem 8. The proof uses a [diagonal matrix inequality](../../Kitaev/Goldstone/Diagonal.lean), a [current bound](../../Kitaev/Goldstone/CurrentBound.lean) and a [variational estimate](../../Kitaev/Goldstone/Variational.lean). In particular, $N e(\alpha)\ge2$ implies an excited eigenvalue strictly below $E_N+8\pi/(N\sqrt{e(\alpha)})$. If $N\Delta_N$ is unbounded along any subsequence, then $e(\alpha)=0$. These Lean proofs are part of the main build and replay above.

Theorem 9 is analytic. Gaussian filtering, the common momentum and finite propagation speed give $E_N\le2^{-N/2504}$ on $[0.4992,1/2]$ and $E_N\le2^{-N/325}$ on $[1/2-1/9999,1/2]$ for $N\ge2^{30}$. [constants.py](constants.py) checks the final scalar inequalities for both exponents.

## Tests for the remaining interval

The remaining sections follow the numbering of the [78-page paper at v1.4.0](https://github.com/Kuprel/kitaev-bound/blob/v1.4.0/output/pdf/kitaev-bound.pdf), pages 41–67. The shorter paper retains Theorems 1–9 and uses different appendix letters.

For $g=(1-\alpha)/\alpha$, let $m_N(g)$ be the ground-state mean per site of $\sum_j (J_{j+1}-Z_j)$ in the original Pauli convention. The theorem [`Response.interval_iff`](../../Kitaev/Response.lean) proves the local criterion of Appendix N. Given zero density at $1/(1+G)$ with $G\ge1$, the density vanishes on $[1/(1+G),1/2]$ exactly when, on a dense subset of $[1,G]$, for every $\eta>0$ arbitrarily large rings admit a ground vector with $m_N(g)\le g+\eta$. Proving this inequality up to $G=(1-\alpha_*)/\alpha_*$ remains open.

[Appendices M–R](https://github.com/Kuprel/kitaev-bound/blob/v1.4.0/paper/extensions.tex) work in a basis with nonpositive off-diagonal entries on odd configurations. Theorem 10 uses the **amplitudes** of its positive ground vector $u$, normalized to sum to one. Theorem 11 uses the **squared** amplitudes to define a probability law on a twofold cover. At every fixed $0<\alpha<1/2$ its heat-bath gap on functions invariant under complementation is comparable to the physical gap, with constants independent of system size. Appendix Q uses the transformation of the signed sector on odd rings and [Levin’s order and disorder theorems](https://doi.org/10.1007/s00220-020-03802-4) to remove the symmetry restriction when asking whether a positive lower bound exists. On even rings the proof uses translation alone.

Theorem 12 uses differences of measurements between the two parity sectors to test for zero density. Its corollary proves that, along any sequence with gap bounded below, a string of occupation signs on an interval of bounded length distinguishes these states with contrast bounded below.

~~~sh
python3 -B checks/gap/test_duality.py -v
~~~

The [integer tests](test_duality.py) compare the Jordan–Wigner charge square with both boundary signs and verify the orthogonality and intertwining identities through eight sites. They also check the twofold cover, the change of sign for the complementary sector on odd rings, interval flips, edge weights and the Dirichlet form through nine sites. The tests with spatially varying couplings square the charge through nine sites and check the norm estimate of Appendix S. The tests check finite identities and inequalities only.

In Appendices S–U, Theorem 13 bounds the energy density at nearby couplings from a gap on a subsequence at just one coupling. The bound is $C\exp(-c\delta^2/|\beta-\alpha|^2)$ for a gap at least $\delta\in(0,1]$ at $\alpha$ and a different coupling $\beta$. The trial state uses two layers of unitaries, each changing a finite interval. Theorem 14 in Appendix V gives a separate sufficient test even if the gap for this local change shrinks as the ring grows.

In Appendices W–Y, Theorem 15 uses another ring, with a common factor on the solvable part chosen to preserve the reflected duality. The smaller of the total energy and the gap is at most $C/L$ where $L$ is the length of that part. The [exterior tests](test_exterior.py) check the charge square and duality at all splits with at least three terms in each part through eight sites. They also check the parity correction and energy comparison for an explicit state on 22 sites.

~~~sh
python3 -B checks/gap/test_exterior.py -v
~~~

Whether the gap stays open and the density vanishes at every coupling strictly between the first zero and $2500000/5008013$ remains open.

Appendix Z gives an equivalent question about the real roots above one of a determinant. This test uses the charge $D_m(g)$ with the two end terms subtracted. For the open charge in [Miura, Shimomura and Totsuka, Eq. (5)](https://arxiv.org/pdf/2310.19493#page=2) on $m+2$ sites, the minimum energy is exactly $\alpha^2 s_m(g)^2/2$. The signed ground eigenvalue $s_m$ of $D_m$ is evaluated on the positive ground vector of $D_m^2$. Nonnegative $s_m$ at any size proves positive density, even if $s_m=0$. At fixed $g>1$, $s_m$ increases strictly with $m$. Thus zero density, negativity of every $s_m$ and strict decrease of the original open-chain ground energies from five sites onward are equivalent. At positive density these energies eventually increase strictly.

~~~sh
python3 -B checks/gap/test_roots.py -v
~~~

[The tests](test_roots.py) check the square, reflected duality, the one-site recursion for $3\le m\le9$, all eight sectors of the original open charge on five to eight sites, the embedding of the local operator and both boundary terms in the anticommutator. They compute the coefficients of $\det(yI+(\sum_i T_i)D_m(1))$ with integer arithmetic for $3\le m\le8$. Since $(\sum_i T_i)^2=mI$, take $y=m(g-1)$. Descartes' rule of signs gives exactly one real root above one in each of these sizes. This finite calculation leaves the asymptotic equality of the extreme roots open.

The final corollary of Appendix Z also uses Theorem 13 to relate the rate of convergence of the largest root $b_m$ to gap closing at $\alpha_*$. It would suffice that $\liminf_m\sqrt m\,(b_m-g_*)=0$ with $g_*=(1-\alpha_*)/\alpha_*$. The rate is unknown. This test concerns the first zero itself. Miura's gap question is for couplings strictly above it.

## Exchanging a segment between two copies

Appendices AA–AE give a sufficient condition for both a positive gap and zero density. Take two strings on the lift, with amplitudes $h(v),h(w)$ as in Theorem 11. If exchanging any contiguous segment increases the product $h(v)h(w)$ by at most a fixed factor independent of the strings, segment and size, then Theorem 17 proves a uniform positive gap. Its proof first obtains variance and entropy bounds with cost sublinear in the number of sites. It then averages the exchanges over time to obtain a constant lower bound on the gap. We have no proof that the hypothesis holds on the intervening interval.

~~~sh
python3 -B checks/gap/test_exchange.py -v
~~~

[The tests](test_exchange.py) check which terms change under exchange in the doubled periodic model through six sites, including the twisted bond. On finite examples with rational arithmetic they check the covariance estimate for a split, the action of the averaged exchange on the ground vector and the cancellations used at the leaves of the interval subdivision. These are tests of the proof identities. They do not establish the size-independent hypothesis.
