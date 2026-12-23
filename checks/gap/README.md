# Periodic excitation gap

Let $P$ project onto the two lowest states. For $0<\alpha\le1/2$ the physical gap is the difference between their common energy $E_N$ and the next distinct eigenvalue of $H_N=Q_N^2/2$, with $N\ge3$. The bounds apply to the periodic chain.

Theorems 1 and 5 state a gap on $[1/2-1/9999,1/2]$. It exceeds $0.051$ for $N\ge2^{30}$ and has a positive lower bound uniform in all $N\ge3$. The zero density on the longer interval $[500/1031,1/2]$ has a [separate proof](../cut/README.md), which gives no gap. [Version 1.4.1](https://github.com/Kuprel/oqm-b28/tree/v1.4.1) proves a gap above $0.00656$ on $[0.4992,1/2]$ by changing the cutoff in 4,073 steps.

## The gap in Lean

[Restoration](../../Kitaev/Upper/Restoration.lean) transports the two-dimensional projection back to $H_N$. [GroundSpace](../../Kitaev/Upper/GroundSpace.lean) identifies its range with the full eigenspace at $E_N$ and bounds every other eigenvalue. [Excitation](../../Kitaev/Upper/Excitation.lean) gives the physical lower bound $(2\alpha)^2\,41/800$ on the complement.

In [SpinGap](../../Kitaev/SpinGap.lean), `Theory.KitaevPauli.restored_and_gapped` gives $e(\alpha)=0$, $0\le E_N\le 2^{-49}/N^2$, ground multiplicity two and $\Delta_N>0.051$ on $[1/2-1/9999,1/2]$ for $N\ge2^{30}$. Its statement uses only Pauli matrices for the ring.

The theorem `all_sizes_gap` gives a positive gap uniform in $\alpha$ on the same interval for **all** $N\ge3$. The proof in [CompactGap](../../Kitaev/CompactGap.lean) uses the constant multiplicity in Theorem 6 and compactness to include the remaining finitely many sizes. It gives no numerical lower bound at those sizes.

The main build, [axiom audit](../Audit.lean) and [kernel replay](../Replay.lean) include the gap proof. The [negative tests](../Negative.lean) check that invalid inputs are rejected. From the project root with the pinned Lean and Mathlib dependencies installed, run

```sh
lake build
lake env lean -j1 checks/Audit.lean
lake env lean -j1 checks/Negative.lean
lake env lean -j1 --run checks/Replay.lean
```

See the [root audit](../../verification/Audit.log). The optional replay is a separate check.

### Steps of the proof

1. [PinData](../../Kitaev/Upper/PinData.lean) checks nine exact Gram inequalities by kernel reduction. [PinLift](../../Kitaev/Upper/PinLift.lean) proves a pinned gap of $991/8000$, hence also $3/25$, for every length by induction. This yields a periodic reference gap of $119/1000$ at $\alpha=1/2$ for $N\ge2^{30}$. The relative estimate in [Pointwise](../../Kitaev/Upper/Pointwise.lean) then uses $37rb$.
2. [Moment](../../Kitaev/Upper/Moment.lean) controls the mass of $\operatorname{sinc}^4(3t)\operatorname{sinc}^{16}(t/2)$. [Excess](../../Kitaev/Upper/Excess.lean) bounds an integral by a rational upper sum on 2,560 bins. Both finite sums use kernel reduction.
3. Write $q=\sqrt{m/140000}\ge1$. [Shells](../../Kitaev/Upper/Shells.lean) restricts the outer integration to $|t|\le10q$, keeping all spatial translates. The retained generator has rate at most $280000$. The commutator for the omitted windows costs at most $2.3\cdot10^{-8}\Vert x\Vert q^{-16}$ per unit path length. [Leakage](../../Kitaev/Upper/Leakage.lean) compares the two evolutions up to $s_*=2/9997$. The errors add to at most $10^{-11}\Vert x\Vert q^{-16}$.
4. [BlendWeight](../../Kitaev/Upper/BlendWeight.lean) centers the square on 24,000 sites. [Stability](../../Kitaev/Upper/Stability.lean) and [Continuation](../../Kitaev/Upper/Continuation.lean) keep a gap of at least $41/800$ in the rescaled Hamiltonian. Multiplication by $(2\alpha)^2$ gives the stated physical lower bound. The endpoint is $1/(2(1+s_*))=9997/19998$.

## Independent arithmetic for Theorem 5

Appendices G–M in [the paper](../../paper/extensions.tex) give an independent analytic argument with two finite checks. The interval is $[1/2-1/9999,1/2]$. For $N\ge2^{30}$ the same energy bound holds and the physical gap exceeds $0.051$. The size-independent existence result applies here too. Run with a standard Python 3.10 or later from the repository root.

```sh
python3 -B checks/gap/pin.py
python3 -B checks/gap/make_pin.py --check
python3 -B checks/gap/constants.py
python3 -B checks/gap/test_pin.py
```

* [pin.json](pin.json) contains $10^8 B$ as 32 rows of 32 integers. Index zero denotes all passes, the oldest bond is bit zero and a set bit denotes a failed bond. A semidefinite search maximized the minimum eigenvalue on the complement of the all-pass vector subject to the three matrix inequalities of Appendix H. The search imposed parity symmetry on $B$. Rounding took place before verification.
* [pin.py](pin.py) checks the five-bond matrix at $3/25$ and the seven-bond matrix in [pin7.json](pin7.json) at $991/8000$ by integer elimination. [test_pin.py](test_pin.py) tests both encodings.
* [make_pin.py](make_pin.py) reverses the seven bit positions for the Lean convention and reproduces the integer credit table and all nine Gram factors. The generator uses exact rational elimination and integer square roots. The proof checks the rows independently of this generator.
* [constants.py](constants.py) uses rational arithmetic to check the reference gap, both propagation estimates, filter mass and tail, the upper sum with 2304 bins, and the final separation and rescaling. It rounds upward where indicated in Appendix K. The logarithmic speed condition follows by comparing an exponential with 2. The script uses the elementary bounds $3.14159<\pi<3.14160$ and $e>2.7$.
* [GapArithmetic.log](../../verification/GapArithmetic.log) records these checks. They certify the finite inequalities in the analytic argument. The Lean proof checks its own integral estimates and continues the gap on the same interval.

## Multiplicity and gap closure

For $N\ge3$, [PeriodicDoublet](../../Kitaev/PeriodicDoublet.lean) proves strict positivity and multiplicity two in Theorem 6. [PairFlips](../../Kitaev/PairFlips.lean), [PeriodicRows](../../Kitaev/PeriodicRows.lean) and [SignRule](../../Kitaev/SignRule.lean) prove connectivity and simplicity in a parity sector. [FiniteEnergy](../../Kitaev/FiniteEnergy.lean) uses the vacuum row of the supercharge to rule out zero eigenvalues. [GroundMomentum](../../Kitaev/GroundMomentum.lean) shows translation acts by a single scalar on the doublet. These two energy and momentum results apply for $0<\alpha<1/2$. At $\alpha=1/2$ [Endpoint](../../Kitaev/Endpoint.lean) proves that zero is an eigenvalue of multiplicity two.

For $0<\alpha<1/2$ and $N\ge4$, the [momentum trial estimate](../../Kitaev/Goldstone/Bound.lean) and [Gapless](../../Kitaev/Gapless.lean) give Theorem 7. The proof uses a [diagonal matrix inequality](../../Kitaev/Goldstone/Diagonal.lean), a [current bound](../../Kitaev/Goldstone/CurrentBound.lean) and a [variational estimate](../../Kitaev/Goldstone/Variational.lean). In particular, $N e(\alpha)\ge2$ implies an excited eigenvalue strictly below $E_N+8\pi/(N\sqrt{e(\alpha)})$. If $N\Delta_N$ is unbounded along any subsequence, then $e(\alpha)=0$. These Lean proofs are part of the main build and replay above.

Theorem 8 bounds the total energy by a quantity that is exponentially small in the ring size wherever there is a gap. In [Exponential](../../Kitaev/Exponential.lean) `energy_of_gap` proves $E_N\le130N^2\,2^{-m\delta/(7.2+\delta)}$ with $m=\lfloor(N-3)/2\rfloor$ for $N\ge15$ and any lower bound $\delta>0$ on the gap. `exponential_energy` deduces $E_N\le2^{-N/300}$ on $[1/2-1/9999,1/2]$ for $N\ge2^{30}$. The proof compares two charge densities on opposite sides of the ring. It uses a [Gaussian average](../../Kitaev/Upper/Average.lean) over time, the common momentum of the two ground states and the [propagation bound](../../Kitaev/Upper/Front.lean).

## A criterion on the remaining interval

For $g=(1-\alpha)/\alpha$, let $m_N(g)$ be the ground-state mean per site of $\sum_j (J_{j+1}-Z_j)$ in the original Pauli convention. The theorem [`Response.interval_iff`](../../Kitaev/Response.lean) proves the following. Given zero density at $1/(1+G)$ with $G\ge1$, the density vanishes on $[1/(1+G),1/2]$ exactly when, on a dense subset of $[1,G]$, for every $\eta>0$ arbitrarily large rings admit a ground vector with $m_N(g)\le g+\eta$. Theorem 1 gives this up to $G=531/500$, which is $\alpha=500/1031$. The inequality up to $G=(1-\alpha_*)/\alpha_*$ remains open.

Whether the density vanishes at every coupling between the first zero and $500/1031$ is open. The gap is open at every coupling between the first zero and $1/2-1/9999$, except on the part of $[0.4992,1/2]$ covered by version 1.4.1.
