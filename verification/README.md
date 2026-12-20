# Verification records

The [full proof instructions](../README.md#verify-the-proofs) start from a clean checkout. All endpoint numerators below have denominator 100,000. The [source manifest](sources.sha256) covers the Lean and Python files, C++ checkers, certificate data, search example and pinned build inputs. From the repository root, run `shasum -a 256 -c verification/sources.sha256` or `sha256sum -c verification/sources.sha256`.

## Lean 4

The [spin audit](../checks/spin/lean/ProofAudit.lean) checks that the named declarations are theorems. It rejects dependencies on any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The statements printed below the audit are the types reported by Lean.

| Record | Result | How to reproduce |
| --- | --- | --- |
| [Paper](Paper.log) | [`Theory.KitaevPaper.paper`](../checks/spin/Paper.lean) proves $0.46<p<\tfrac12-\varepsilon$ with $\varepsilon=10^{-6}$, positivity through $0.46$, the least zero, continuity, the zero interval and both finite-size estimates. | Use `--paper` in the [kernel command](../checks/spin/README.md#checking-the-full-result-with-lean). |
| [SpinAudit46004](SpinAudit46004.log) | A second fourteen-site certificate extends the result to $p>0.46004$. | Replace `--paper` by `--through 46004`. |
| [SpinAudit46010](SpinAudit46010.log) | The [fifteen-site calculation](../checks/spin/lean/Bound46010.lean) proves $0.4601<p<\tfrac12-\varepsilon$, the zero interval and $e(\alpha)>10^{-55}$ through $0.4601$. | Replace `--paper` by `--through 46010`. |
| [Ten](Ten.log) | The optional ten-site witness extends positivity through $0.4586$. | Run the [separate ten-site test](../checks/spin/README.md#supplementary-intervals). |
| [Audit](Audit.log) | The root library includes the upper bound, spin identities and smaller lower-bound certificates through $0.4584$. | `lake env lean checks/Audit.lean` after `lake build`. |
| [Replay script](../checks/Replay.lean) | This optional command starts with Mathlib and rechecks the declarations of the root library in a separate kernel pass. | `lake env lean --run checks/Replay.lean` after `lake build`. |
| [Negative](Negative.log) | Lean rejects a changed entry, a changed coupling and a zero Gram factor. Only timing is printed on success. | `time lake env lean checks/Negative.lean` after `lake build`. |

The fifteen-site calculation goes from $0.4584$ directly to $0.459$ and from $0.46001$ directly to $0.4601$. The ten-site interval through $0.4586$ and the fourteen-site interval through $0.46004$ overlap these steps. The generated modules in `.lake/spin/` have their own audits and are outside the root replay.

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
