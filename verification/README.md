# Verification records

The [full proof instructions](../README.md#verify-the-proofs) start from a clean checkout. The original spin filenames use denominator 100,000. The [source manifest](sources.sha256) covers the Lean and Python files, C++ checkers, certificate data, search example and pinned build inputs. From the repository root, run `shasum -a 256 -c verification/sources.sha256` or `sha256sum -c verification/sources.sha256`.

## Version 1.4.1

| Record | Scope | Where to reproduce |
| --- | --- | --- |
| [SpinExtended](SpinExtended.log) | Exact spin inequalities and overlaps through $0.46010005$, with $e>10^{-38}$. | [Spin verifier](../checks/spin/README.md), `--extend` |
| [GapLean](GapLean.log) | Incremental root and theorem checks, axiom audit and negative tests. | [Gap proof](../checks/gap/README.md) |
| [CompareSeries](CompareSeries.log) | Lean proves all 40 reconstructed sums equal to the v1.4.0 literals without axioms. | [Comparison instructions](#comparing-the-sparse-sums) |
| [GapArithmetic](GapArithmetic.log) | Five- and seven-bond tests, nine Gram factors, 4,073 continuation steps, both exponential bounds and 25 regression tests. | [Gap checks](../checks/gap/README.md) |
| [Majorana](Majorana.log) | All four interval certificates, the table bounds and periodic Pauli tests. | [Appendices L–M](../checks/majorana/README.md) |

Lean verifies the upper bound and the physical gap in [Theorem 1](../Kitaev/Stages/Result.lean) and the fixed-cutoff estimates of [Theorem 5](../Kitaev/SpinGap.lean). The stronger lower bound in Theorem 5, the Majorana result and the analytic Theorem 9 have a different scope. The integer and small-size tests verify finite calculations associated with those arguments.

## Lean 4

The [root audit](Audit.log) checked 11,381 declarations in 288 modules. The root library and the generated spin modules have separate audits.

Version 1.4.1 uses the same numerical certificates as [v1.4.0](https://github.com/Kuprel/kitaev-bound/tree/v1.4.0/verification). We compiled the new generator and the seven modules that use it. The [incremental check](GapLean.log) reused the unchanged compiled dependencies, including the fifteen-site calculation. We checked the source files against the audited inputs, recompiled the root import and the two conclusion files, and ran the root audit and negative tests. Both theorem audit logs match v1.4.0 byte for byte. The optional second kernel replay and a fresh rebuild of the full spin proof are separate from this run. Earlier records cover the unchanged certificate calculations and optional overlaps.

The [definition of Bounds](Paper.log) covers both strict bounds, the density, the limit and finite-size error, the numerical gap and multiplicity for large rings and a positive gap uniform in all sizes from three onward. [SpinAudit46010](SpinAudit46010.log) applies this definition with lower endpoint $0.4601$.

The theorem [first_zero_rational](SpinAudit46010.log) gives $0.4601<p\le2500000/5008013<0.4992$. The gap exceeds $0.00656$ throughout the stated interval for $N\ge2^{30}$. A separate compactness argument gives a positive uniform gap for every $N\ge3$.

The [spin audit](../checks/spin/lean/ProofAudit.lean) checks that the named declarations are theorems. It rejects dependencies on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The statements printed below the audit are the types reported by Lean.

| Record | Result | How to reproduce |
| --- | --- | --- |
| [Paper](Paper.log) | [Bounds and the fourteen-site corollary](../checks/spin/Paper.lean). | `lake env python3 -B checks/spin/kernel.py --through 46001 --jobs 3` |
| [SpinAudit46004](SpinAudit46004.log) | A second fourteen-site certificate extends the result to $p>0.46004$. | Use `--through 46004`. |
| [SpinAudit46010](SpinAudit46010.log) | [Theorem 1](../checks/spin/lean/Bound46010.lean) proves $0.4601<p<0.4992$. | `lake env python3 -B checks/spin/kernel.py --through 46010 --jobs 3` |
| [Ten](Ten.log) | The optional ten-site witness extends positivity through $0.4586$. | Run the [separate ten-site test](../checks/spin/README.md#supplementary-intervals). |
| [Audit](Audit.log) | The root library includes the upper bound, spin identities and smaller lower-bound certificates through $0.4584$. | `lake env lean checks/Audit.lean` after `lake build`. |
| [Replay script](../checks/Replay.lean) | This optional command starts with Mathlib and rechecks the declarations of the root library in a separate kernel pass. | `lake env lean --run checks/Replay.lean` after `lake build`. |
| [Negative](Negative.log) | Lean rejects altered witnesses, pinning data and invalid continuation steps. | `lake env lean -j1 checks/Negative.lean` |

The fifteen-site calculation goes from $0.4584$ directly to $0.459$ and from $0.46001$ directly to $0.4601$. The ten-site interval through $0.4586$ and the fourteen-site interval through $0.46004$ overlap these steps. The generated modules in `.lake/spin/` have their own audits and are outside the root replay.

## Comparing the sparse sums

[QuoteSeries](../Kitaev/Stages/QuoteSeries.lean) builds a balanced tree of coefficients from each local formula during elaboration. The kernel checks the resulting terms with the existing proofs. The seven affected files and their helper now contain 692 lines, down from 21,791.

The optional [comparison script](../checks/gap/compare_series.py) reads the old literals from the Git commit tagged v1.4.0 and the current expressions from the working tree. It emits 40 equalities, each proved by `rfl`. Run the following after `lake build` in a checkout that includes the v1.4.0 commit. The main proof needs no Git history.

```sh
python3 -B checks/gap/compare_series.py > .lake/Compare.lean
lake env lean -j1 .lake/Compare.lean
```

The [recorded output](CompareSeries.log) lists all 40 theorems and their axiom dependencies.

## Integer checks

| Record | Inputs and calculation |
| --- | --- |
| [PaperInteger](PaperInteger.log) | `python3 -B checks/spin/verify.py --paper` gives $e(\alpha)>10^{-33}$ throughout $[0,0.46]$. The last certificate extends slightly past the endpoint. |
| [SpinChain](SpinChain.log) | `python3 -B checks/spin/verify.py --through 46010` covers $[0,0.4601]$. It uses the maximum absolute row sums on the reduced blocks and proves $e(\alpha)>10^{-36}$. |
| [ReducedReference](ReducedReference.log) | Reduced matrices from `python3 -B checks/spin/verify.py --python --paper`. Unbounded integer arithmetic gives the same energy bounds with a different Gram scale and row slacks. |
| [SpinRegression](SpinRegression.log) | `python3 -B checks/spin/test_block.py` tests corrupted inputs, compares reduced and full matrices and checks the sign of the periodic bond. |
| [SpinInteger](SpinInteger.log) | `python3 -B checks/spin/check.py` checks the full spin-word files, including the alternative eleven-site file. Then `python3 -B checks/spin/make_lean.py --check` compares the four-, six-, seven-, nine- and ten-site Lean sources byte for byte. |
| [Integer](Integer.log) | `python3 -B checks/kitaev/make_lean.py --check` checks the two original certificates and regenerates their Lean files in memory. |

The integer checks and the Lean proof use different Gram constructions. A proof of strict positivity uses the matrix inequalities, independently of the optimizer or the arithmetic used to propose a factor.
