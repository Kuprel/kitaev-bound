import Cache
import Column

/-!
# Products with triangular Gram factors

Group columns by a common zero prefix. In the biased representation each
omitted entry is `bias`. The low 320 bits of each tagged column store a one.
In a weighted sum they record the total multiplier for the omitted prefix,
and the high bits give the sum of the shorter products. The bounds below
exclude any carry from one part to the other.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512
namespace Theory.KitaevBatch

inductive Sections where
  | make : Nat → Columns → Sections
  | pair : Sections → Sections → Sections

namespace Tails
open Lean Finset

private theorem firstField {x n i : Nat}
    (h : Nat.land x (powR n - 1) = bias * ones n) (hi : i < n) :
    field x i = bias := by
  change x &&& (powR n - 1) = _ at h
  rw [show powR n - 1 = mask * ones n by
        have hm : mask * ones n + 1 = powR n := by
          rw [powR_eq, ones_eq, Nat.mul_comm]
          have hh : (∑ j ∈ Finset.range n, (radix : ℤ)^j) * (mask : ℤ) = (radix : ℤ)^n - 1 := by
            rw [show (mask : ℤ) = (radix : ℤ) - 1 by decide]
            exact geom_sum_mul _ _
          have hh' : ((∑ j ∈ Finset.range n, (radix : Nat)^j) * mask : Nat) + 1 = radix^n := by
            zify
            simpa using (sub_eq_iff_eq_add.mp hh.symm).symm
          exact hh'
        omega] at h
  have hz := congrArg (fun v => field v i) h
  simp only [field_and, field_const (show mask < radix by decide) hi, field_full,
    field_const (show bias < radix by decide) hi] at hz
  exact hz

/-- Prepend n zero entries in biased representation. -/
def pad (n y : ℕ) : ℕ := (y <<< (160*n)) + bias * ones n

theorem head {i n y : ℕ} (h : i < n) : field (pad n y) i = bias := by
  refine firstField ?_ h
  have hb := const_lt n (show bias < radix by decide)
  change (pad n y &&& ((1 <<< (160*n)) - 1)) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, pad, Nat.shiftLeft_eq,
    Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by simpa [powR, Nat.one_shiftLeft] using hb)

theorem tail {i n y : ℕ} (h : n ≤ i) : field (pad n y) i = field y (i-n) := by
  have hh : pad n y >>> (160*n) = y := by
    have hb := const_lt n (show bias < radix by decide)
    rw [Nat.shiftRight_eq_div_pow, pad, Nat.shiftLeft_eq, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by simpa [powR, Nat.one_shiftLeft] using hb), zero_add]
  calc
    field (pad n y) i = field (pad n y >>> (160*n)) (i-n) := by
      rw [field_right, Nat.sub_add_cancel h]
    _ = field y (i-n) := by rw [hh]

noncomputable def inflate (n : ℕ) (a : Columns) : Columns :=
  @Columns.rec (fun _ => Columns) (fun y => .one (pad n y)) (fun _ _ x y => .pair x y) a

theorem fold_pad (n : ℕ) (a : Columns) (f : ℕ → ℕ) :
    (inflate n a).fold f = a.fold (fun y => f (pad n y)) := by
  induction a with
  | one x => rfl
  | pair l r hl hr =>
    change (inflate n l).fold f + (inflate n r).fold f = _
    rw [hl, hr]
    rfl

def tag (y : ℕ) := (y <<< 320) + 1

theorem tag_field (y i : ℕ) : field (tag y) (i+2) = field y i := by
  have he : tag y >>> (160*2) = y := by
    change tag y >>> 320 = y
    rw [tag, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by decide), zero_add]
  rw [← field_right, he]

def unpack (n s : ℕ) :=
  Nat.add (Nat.shiftLeft (Nat.shiftRight s 320) (160*n))
    (Nat.mul (Nat.land s ((1 <<< 320)-1)) (bias * ones n))

noncomputable def dot (n : ℕ) (a : Columns) (i : ℕ) :=
  cond (Nat.blt i n) (Nat.mul bias ((inflate n a).fold id))
    (unpack n (a.fold (fun y => Nat.mul (field (tag y) (i-n+2)) (tag y))))

theorem dot_eq {n i : ℕ} {a : Columns} (h : a.width ≤ 8192) :
    dot n a i = (inflate n a).fold (fun y => Nat.mul (field y i) y) := by
  unfold dot
  by_cases hi : i < n
  · rw [Nat.blt_eq.mpr hi, cond_true, fold_pad, fold_pad, Columns.fold_sum, Columns.fold_sum]
    simp only [id, Nat.mul_eq, head hi, Finset.mul_sum]
  have hn := Nat.le_of_not_lt hi
  have hb : Nat.blt i n = false := Bool.eq_false_iff.mpr (fun he => hi (Nat.blt_eq.mp he))
  rw [hb, cond_false, fold_pad, Columns.fold_sum, Columns.fold_sum]
  simp only [Nat.mul_eq, tail hn, tag_field]
  let u := ∑ k ∈ Finset.range a.width, field (a.col k) (i-n)
  let v := ∑ k ∈ Finset.range a.width, field (a.col k) (i-n) * a.col k
  have hu : u < 2^320 := by
    apply lt_of_le_of_lt (sum_bound (c := radix) fun k _ => (field_lt (a.col k) (i-n)).le)
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (by decide)
  have he : (∑ k ∈ Finset.range a.width, field (a.col k) (i-n) * tag (a.col k)) =
      u + v * 2^320 := by
    simp only [tag, Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc,
      Finset.sum_add_distrib, ← Finset.sum_mul]
    exact Nat.add_comm _ _
  rw [he, unpack]
  change ((u + v * 2^320) >>> 320 <<< (160*n)) +
    ((u + v * 2^320) &&& ((1 <<< 320)-1)) * (bias * ones n) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hu, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hu, zero_add]
  simp only [pad, Nat.shiftLeft_eq, Nat.mul_add, ← Nat.mul_assoc, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  rfl

noncomputable def joined (x : Sections) : Columns :=
  @Sections.rec (fun _ => Columns) inflate (fun _ _ l r => Columns.pair l r) x

noncomputable def check (x : Sections) : ℕ :=
  @Sections.rec (fun _ => ℕ) (fun _ a => if a.width ≤ 8192 then 0 else 1)
    (fun _ _ l r => Nat.add l r) x

noncomputable def dots (x : Sections) (i : ℕ) : ℕ :=
  @Sections.rec (fun _ => ℕ) (fun n a => dot n a i) (fun _ _ l r => Nat.add l r) x

noncomputable def cache (x : Sections) : Cache := ⟨(joined x).fold id, dots x⟩

theorem dots_eq {x : Sections} (h : check x = 0) (i : ℕ) :
    dots x i = (joined x).fold (fun y => Nat.mul (field y i) y) := by
  induction x with
  | make n a =>
    change (if a.width ≤ 8192 then 0 else 1 : ℕ) = 0 at h
    exact dot_eq (n := n) (i := i) (a := a) (by split at h <;> omega)
  | pair a b ha hb =>
    change check a + check b = 0 at h
    change dots a i + dots b i = _
    rw [ha (by omega), hb (by omega)]
    rfl

theorem trim_ok {x : Sections} {c : Cache}
    (h : check x = 0) (hc : c = cache x) : c = (joined x).cache := by
  rw [hc, cache, Columns.cache, funext (dots_eq h)]

/-- Elaboration only. The kernel checks the resulting expressions in
`trim_ok` and checks the reconstructed columns with `valid_of_quick`. -/
def segment (n : ℕ) (v : Expr) : ℕ → ℕ × Expr × Expr
  | 0 =>
    let y := v.appArg!.rawNatLit?.get! >>> (160*n)
    let t := mkRawNatLit (tag y)
    let yy := mkApp2 (mkConst ``Nat.shiftRight) t (mkRawNatLit 320)
    let i := mkApp2 (mkConst ``Nat.add)
      (mkApp2 (mkConst ``Nat.sub) (mkBVar 0) (mkRawNatLit n)) (mkRawNatLit 2)
    let j := mkApp2 (mkConst ``Nat.mul) (mkRawNatLit 160) i
    let u := mkApp2 (mkConst ``Nat.shiftRight) t j
    let w := mkApp2 (mkConst ``Nat.land) u (mkRawNatLit mask)
    (pad n y, mkApp (mkConst ``Columns.one) yy, mkApp2 (mkConst ``Nat.mul) w t)
  | k+1 =>
    let (s, l, a) := segment n v.appFn!.appArg! k
    let (t, r, b) := segment n v.appArg! k
    (s+t, mkApp2 (mkConst ``Columns.pair) l r, mkApp2 (mkConst ``Nat.add) a b)

def piece (v : Expr) (base depth : ℕ) : ℕ → ℕ × Expr × Expr
  | 0 =>
    let (s, x, u) := segment base v depth
    let n := mkRawNatLit base
    let below := mkApp2 (mkConst ``Nat.blt) (mkBVar 0) n
    let body := mkApp2 (mkConst ``unpack) n u
    (s, mkApp2 (mkConst ``Sections.make) n x,
      mkApp4 (mkConst ``cond [.succ .zero]) (mkConst ``Nat) below (mkRawNatLit (bias*s)) body)
  | k+1 =>
    let (s, u, a) := piece v.appFn!.appArg! base (depth-1) k
    let (t, v, b) := piece v.appArg! (base+2^(depth-1)) (depth-1) k
    (s+t, mkApp2 (mkConst ``Sections.pair) u v, mkApp2 (mkConst ``Nat.add) a b)

def read (path : String) (d k : ℕ) : IO Expr := do
  let a ← Data.read path d true
  let (total, x, y) := piece a 0 d.log2 k
  let z := mkApp2 (mkConst ``Cache.mk) (mkRawNatLit total) (mkLambda `i .default (mkConst ``Nat) y)
  return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Sections) (mkConst ``Cache) x z

end Tails
end Theory.KitaevBatch
