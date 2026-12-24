# Verification records

The [full proof instructions](../README.md#verify-the-proofs) start from a clean checkout. The original spin filenames use denominator 100,000. The [source manifest](sources.sha256) covers the Lean and Python files, C++ checkers, certificate data, search example and pinned build inputs. From the repository root, run `shasum -a 256 -c verification/sources.sha256` or `sha256sum -c verification/sources.sha256`.

## Lean 4, after version 1.6.0

The root library, the [lower bound](../checks/spin/README.md), the [upper bound](../checks/cut/README.md) and the [gap](../checks/gap/README.md) were compiled from the sources of this version. Each audit allows only `propext`, `Classical.choice` and `Quot.sound`. The statements printed below an audit are the types reported by Lean.

| Record | Result | How to reproduce |
| --- | --- | --- |
| [Theorem1](Theorem1.log) | [Theorem 1](../checks/Theorem1.lean) with all its parts. | `lake env python3 -B checks/theorem1.py --jobs 3` after `lake build` |
| [Lower](Lower.log) | Positive density on $[0,0.4601]$, and on $[0,0.46001]$ and $[0,0.46004]$ with fourteen sites. | Add `--only lower`. |
| [Upper](Upper.log) | Theorem B and zero density on $[500/1031,1/2]$. | Add `--only upper`. |
| [Gap](Gap.log) | Theorem C, the bounds on the number of runs for rings, Theorem 5, and Theorem 8 on $[500/1031,1/2)$. | Add `--only gap`. |
| [Audit](Audit.log) | The root library: 8,264 declarations in 159 modules. It includes the general parts of the upper bound and of the gap, the spin identities and the smaller lower-bound certificates through $0.4584$. | `lake env lean -j1 checks/Audit.lean` after `lake build` |
| [Negative](Negative.log) | Lean rejects altered witnesses. The three parts run their own tests of this kind. | `lake env lean -j1 checks/Negative.lean` |
| [Replay](Replay.log) | A second pass of the kernel over the root library, starting with Mathlib, over all generated modules of the upper bound and of the gap and over the files that join the results. | `lake env lean --run checks/Replay.lean`, then `leanchecker` for each module |
| [Ten](Ten.log) | The optional ten-site witness extends positivity through $0.4586$. | Run the [separate ten-site test](../checks/spin/README.md#supplementary-intervals). |

The fifteen-site calculation goes from $0.4584$ directly to $0.459$ and from $0.46001$ directly to $0.4601$. The ten-site interval through $0.4586$ and the fourteen-site interval through $0.46004$ overlap these steps.

## Integer checks

| Record | Inputs and calculation |
| --- | --- |
| [PaperInteger](PaperInteger.log) | `python3 -B checks/spin/verify.py --paper` repeats the matrix tests on $[0,0.46]$. The last certificate extends slightly past the endpoint. |
| [SpinChain](SpinChain.log) | `python3 -B checks/spin/verify.py --through 46010` repeats the matrix tests on $[0,0.4601]$. |
| [ReducedReference](ReducedReference.log) | Reduced matrices from `python3 -B checks/spin/verify.py --python --paper`. Unbounded integer arithmetic confirms the same inequalities with a different Gram scale and row slacks. This record is from version 1.2.0. The certificates have not changed since. |
| [SpinRegression](SpinRegression.log) | `python3 -B checks/spin/test_block.py` tests corrupted inputs, compares reduced and full matrices and checks the sign of the periodic bond. |
| [SpinInteger](SpinInteger.log) | `python3 -B checks/spin/check.py` checks the full spin-word files, including the alternative eleven-site file. Then `python3 -B checks/spin/make_lean.py --check` compares the four-, six-, seven-, nine- and ten-site Lean sources byte for byte. |
| [Integer](Integer.log) | `python3 -B checks/kitaev/make_lean.py --check` checks the two original certificates and regenerates their Lean files in memory. |
| [CutInteger](CutInteger.log) | `python3 -B checks/cut/verify.py` checks all certificates and tables of the upper bound. |
| [GapInteger](GapInteger.log) | `python3 -B checks/gap/verify.py` checks all certificates and tables of the gap. |
| [CutGapRegression](CutGapRegression.log) | `python3 -B checks/test_verify.py` changes one number at a time and confirms that both programs reject the result. |

The integer checks and the Lean proof use different Gram constructions. A proof of strict positivity uses the matrix inequalities, independently of the optimizer or the arithmetic used to propose a factor.
