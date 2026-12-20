"""Write finite proofs of the hypotheses of KitaevBatch.certificate.

Numerical inputs are expanded to literal naturals at elaboration. Small proofs
are joined by a balanced tree. The final theorem contains no file parameters.
"""

from pathlib import Path


def data_modules(out, m, hi):
    ns = f"Theory.Batched{hi}"
    base = f"BatchW{hi}"
    pre = f"""
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

namespace {ns}
open KitaevBatch

"""
    d = 1 << m
    body = "import BatchData\n" + pre

    def read(s, k, cols=False):
        ret = "Columns" if cols else "KitaevBatch.Code"
        return f'private def input{s} : {ret} := by_elab\n  Data.read "data{hi}/{s}.bin" {k} {str(cols).lower()}\n'

    body += f"def p : Layout := by_elab return Data.layout {m}\n"
    body += read("d", d) + read("s", d // 2)
    body += f"def w : Witness := ⟨inputd, inputs⟩\n\nend {ns}\n"
    (out / (base + ".lean")).write_text(body)
    if m >= 10:
        return
    for side in ("lo", "hi"):
        module = f"Batch{side.capitalize()}{hi}"
        body = f"import {base}\n" + pre + read(side + "B", d // 2) + read(side + "G", d, True)
        body += f"def {side} : Endpoint := ⟨input{side}B, input{side}G⟩\n\nend {ns}\n"
        (out / (module + ".lean")).write_text(body)


def combine(names):
    if len(names) == 1:
        return names[0]
    k = len(names) // 2
    return f"(join {combine(names[:k])} {combine(names[k:])})"


def begin(mod, hi):
    return f"""import {mod}
import Pack

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

namespace Theory.Batched{hi}
open KitaevBatch KitaevBatch.Pack
"""


def groups(f, pred, base, length, step, offset=0, whole=True):
    pre = "constructor\n  unfold groupTest"
    names = []
    assert length % step == 0
    for i in range(offset, length + offset, step):
        name = base + "_" + str(i)
        names.append(name)
        f.write(
            f"\nprivate theorem {name} : group ({pred}) {i} {step} := by\n  {pre}\n  decide +kernel\n"
        )
    if whole:
        f.write(f"\ntheorem {base} : every ({pred}) {length} = true :=\n  whole {combine(names)}\n")
    else:
        f.write(f"\ntheorem {base} : group ({pred}) {offset} {length} :=\n  {combine(names)}\n")


def layout(out, m, hi):
    d = 1 << m
    with (out / f"Layout{hi}.lean").open("w") as f:
        f.write(begin(f"BatchW{hi}", hi))
        for k in range(m + 1):
            groups(f, f"fun j => (p.par {k}).ok j (phase {k} j == 1)", f"par{k}", d, min(256, d))
        for k in range(m):
            groups(
                f,
                f"fun j => (p.toggles {k}).ok {d} j && ((p.toggles {k}).src j == turn {k} j)",
                f"tog{k}",
                d,
                min(128, d),
            )
        groups(f, f"fun j => routeOK {d} p.rotate j (j/2+j%2*{d // 2})", "routing", d, min(16, d))
        f.write(
            f"\ntheorem layout_ok : layoutTest {m} p = true := by\n  unfold layoutTest\n  rw [Bool.and_eq_true, Bool.and_eq_true]\n  refine ⟨⟨?_,?_⟩,routing⟩\n"
        )
        for base, n in [("par", m + 1), ("tog", m)]:
            for i in reversed(range(n)):
                mark = "· " if i == n - 1 else "  "
                f.write(f"  {mark}refine bump (d := {i}) ?_ {base}{i}\n")
            f.write("    rfl\n")
        f.write(f"\nend Theory.Batched{hi}\n")
    with (out / f"Witness{hi}.lean").open("w") as f:
        f.write(begin(f"BatchW{hi}", hi))
        groups(f, f"witnessRow {m} p w", "witness_ok", d, 16)
        f.write(f"\nend Theory.Batched{hi}\n")


def certify(out, m, lo, hi):
    def decimal(t):
        return f"{t / 1e5:.5f}".rstrip("0")

    (out / f"Interval{hi}.lean").write_text(f"""import Sound
import Layout{hi}
import Witness{hi}
import TestLo{hi}
import TestHi{hi}

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Theory.Batched{hi}
open KitaevSpin

theorem bound : DensityBound {decimal(lo)} {decimal(hi)} :=
  KitaevBatch.certificate (n := {m - 2}) (p := p) (w := w) (lo := lo) (hi := hi)
    (r := {lo}) (s := {hi}) (x := {decimal(lo)}) (y := {decimal(hi)})
    (by decide) (by decide) (by decide) layout_ok witness_ok validLo lo_ok validHi hi_ok
    (by norm_num) (by norm_num) (by norm_num)

#print axioms bound

end Theory.Batched{hi}
""")


def endpoints(out, m, lo, hi):
    d = 1 << m
    rows = 256
    step = 4 if m <= 10 else (2 if m <= 12 else 1)
    fast = m >= 10
    assert d % rows == 0
    for side, t in [("lo", lo), ("hi", hi)]:
        kind = side.capitalize()
        src = f"Batch{kind}{hi}"
        if fast:
            # Use 32 groups of triangular columns. Tails.trim_ok proves
            # that restoring the omitted zero prefixes gives the same product.
            body = begin("Tails\nimport BatchW" + str(hi), hi)
            body += f"""
private def pair{kind} : Sections × Cache := by_elab Tails.read "data{hi}/{side}G.bin" {d} 5
private def bd{kind} : KitaevBatch.Code := by_elab Data.read "data{hi}/{side}B.bin" {d // 2} false

noncomputable def {side} : Endpoint := ⟨bd{kind},Tails.joined pair{kind}.1⟩
def fast{kind} : Cache := pair{kind}.2
private def mask{kind} : Nat := by_elab return Lean.mkRawNatLit ((2*bias-1)*ones {d})

theorem cache{kind} : fast{kind} = {side}.g.cache :=
  Tails.trim_ok (x := pair{kind}.1) (by decide +kernel) (by rfl)

theorem valid{kind} : {side}.g.valid {d} = true :=
  valid_of_quick (mask := mask{kind}) (by rfl) (by decide +kernel)

end Theory.Batched{hi}
"""
            (out / f"{src}.lean").write_text(body)

        check = f"endpointRow {m} p w {side} {t}"
        pred = f"quickRow {m} p w {side} {t} fast{kind}" if fast else check
        mods = []
        for j in range(d // rows):
            mod = f"Test{kind}{hi}Part{j}"
            mods.append(mod)
            with (out / f"{mod}.lean").open("w") as f:
                f.write(begin(src, hi))
                if j == 0 and not fast:
                    f.write(
                        f"\ntheorem valid{kind} : {side}.g.valid {d} = true := by decide +kernel\n"
                    )
                groups(f, pred, f"{side}Part{j}", rows, step, j * rows, False)
                f.write(f"\nend Theory.Batched{hi}\n")
        with (out / f"Test{kind}{hi}.lean").open("w") as f:
            f.write(begin("\nimport ".join(mods), hi))
            chain = combine([f"{side}Part{j}" for j in range(d // rows)])
            proof = f"whole {chain}"
            if fast:
                proof = f"rows_of_quick cache{kind} (whole (d := {d}) {chain})"
            f.write(
                f"\ntheorem {side}_ok : every ({check}) {d} = true :=\n  {proof}\n\nend Theory.Batched{hi}\n"
            )


def write_modules(out: Path, m: int, lo: int, hi: int):
    data_modules(out, m, hi)
    layout(out, m, hi)
    endpoints(out, m, lo, hi)
    certify(out, m, lo, hi)
