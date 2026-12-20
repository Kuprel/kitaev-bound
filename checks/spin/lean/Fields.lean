import Batch
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Ring.GeomSum

/-! Polynomial encoding of signed vectors. -/

set_option autoImplicit false
namespace Theory.KitaevBatch
open Finset

variable {d x y i j b : ℕ}

theorem every_spec {p : ℕ → Bool} : every p d = true ↔ ∀ i < d, p i = true := by
  induction d with
  | zero => simp [every]
  | succ d ih =>
    rw [every, Bool.and_eq_true, ih]
    exact ⟨fun h j hj => if e : j = d then e ▸ h.1 else h.2 j (by omega),
      fun h => ⟨h d d.lt_succ_self, fun j hj => h j (by omega)⟩⟩

theorem sumI_eq (d : ℕ) (f : ℕ → ℤ) : sumI f d = ∑ i ∈ range d, f i := by
  induction d with
  | zero => simp [sumI]
  | succ n ih => rw [sumI, ih, sum_range_succ]

theorem radix_pos : 0 < radix := by decide

theorem powR_eq (d : ℕ) : powR d = radix^d := by
  rw [powR, Nat.shiftLeft_eq, one_mul, pow_mul, show 2^160 = radix by decide]

theorem field_eq (x i : ℕ) : field x i = x / radix^i % radix := by
  change (x >>> (160*i)) &&& mask = _
  rw [show mask = 2^160-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, pow_mul, show 2^160 = radix by decide]

theorem field_lt (x i : ℕ) : field x i < radix := by
  rw [field_eq]
  exact Nat.mod_lt _ radix_pos

theorem field_and (x y i : ℕ) : field (x &&& y) i = field x i &&& field y i := by
  change ((x &&& y) >>> (160*i)) &&& mask = ((x >>> (160*i)) &&& mask) &&& ((y >>> (160*i)) &&& mask)
  rw [Nat.shiftRight_and_distrib, Nat.and_assoc, Nat.and_assoc,
    ← Nat.and_assoc mask, Nat.and_comm mask _, Nat.and_assoc, Nat.and_self]

theorem field_or (x y i : ℕ) : field (x ||| y) i = field x i ||| field y i := by
  change ((x ||| y) >>> (160*i)) &&& mask = ((x >>> (160*i)) &&& mask) ||| ((y >>> (160*i)) &&& mask)
  rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]

theorem field_full (x i : ℕ) : field x i &&& mask = field x i := by
  change ((x >>> (160*i)) &&& mask) &&& mask = _
  rw [Nat.and_assoc, Nat.and_self]
  rfl

theorem field_right (x i n : ℕ) : field (x >>> (160*n)) i = field x (i+n) := by
  change ((x >>> (160*n)) >>> (160*i)) &&& mask = (x >>> (160*(i+n))) &&& mask
  rw [Nat.mul_add, Nat.add_comm (160*i), Nat.shiftRight_add]

theorem field_left (x : ℕ) {i n : ℕ} (h : n ≤ i) :
    field (x <<< (160*n)) i = field x (i-n) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.add_sub_cancel_left]
  change ((x <<< (160*n)) >>> (160*(n+a))) &&& mask = (x >>> (160*a)) &&& mask
  rw [Nat.mul_add, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]

/-- Signed polynomial evaluation at radix, with the first field at the low end. -/
def enc (d : ℕ) (f : ℕ → ℤ) : ℤ := ∑ j ∈ range d, f j * (radix : ℤ)^j

theorem enc_zero {f : ℕ → ℤ} (hf : ∀ j < d, (f j).natAbs < radix)
    (he : enc d f = 0) : ∀ j < d, f j = 0 := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    have h : enc d (fun j => f (j+1)) * (radix : ℤ) + f 0 = 0 := by
      unfold enc at he ⊢
      rw [sum_range_succ'] at he
      simpa only [pow_zero, mul_one, pow_succ, ← mul_assoc, sum_mul] using he
    have hz : f 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        (show (radix : ℤ) ∣ f 0 from ⟨-enc d (fun j => f (j+1)), by linarith⟩)
      simpa using hf 0 (by omega)
    rw [hz, add_zero] at h
    have h' := ih (f := fun j => f (j+1)) (fun j hj => hf _ (by omega))
      ((mul_eq_zero.mp h).resolve_right (by norm_num [radix]))
    rintro (_|j) hj
    · exact hz
    · exact h' j (by omega)

theorem enc_congr {f g : ℕ → ℤ} (h : ∀ j < d, f j = g j) :
    enc d f = enc d g :=
  sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]

theorem enc_add (d : ℕ) (f g : ℕ → ℤ) :
    enc d (fun j => f j + g j) = enc d f + enc d g := by
  simp only [enc, add_mul, sum_add_distrib]

theorem enc_sub (d : ℕ) (f g : ℕ → ℤ) :
    enc d (fun j => f j - g j) = enc d f - enc d g := by
  simp only [enc, sub_mul, sum_sub_distrib]

theorem enc_mul (d : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    enc d (fun j => c * f j) = c * enc d f := by
  simp only [enc, mul_sum, mul_assoc]

theorem enc_vec (d x : ℕ) : enc d (fun j => field x j) = (↑(x % radix^d) : ℤ) := by
  induction d with
  | zero => simp [enc]
  | succ d ih =>
    unfold enc at ih ⊢
    rw [sum_range_succ, ih]
    dsimp only
    rw [field_eq]
    have h := Nat.mod_add_div (x % (radix^d * radix)) (radix^d)
    rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd x (dvd_mul_right _ _), ← pow_succ] at h
    rw [← h, mul_comm ((x / radix^d % radix : ℕ) : ℤ)]
    push_cast
    rfl

theorem enc_fields (h : x < powR d) : enc d (fun j => field x j) = x := by
  rw [enc_vec, Nat.mod_eq_of_lt (powR_eq d ▸ h)]

theorem ones_eq (d : ℕ) : ones d = ∑ i ∈ range d, radix^i := by
  have hm : (∑ i ∈ range d, radix^i)*mask + 1 = radix^d := by
    have h : (∑ i ∈ range d, (radix : ℤ)^i)*(mask : ℤ) + 1 = (radix : ℤ)^d := by
      rw [show (mask : ℤ) = (radix : ℤ) - 1 by decide, geom_sum_mul]
      omega
    exact_mod_cast h
  rw [ones, powR_eq, ← hm, Nat.add_sub_cancel, Nat.mul_div_cancel _ (show 0 < mask by decide)]

theorem enc_const (d : ℕ) (c : ℤ) : enc d (fun _ => c) = c * ones d := by
  rw [enc, ← mul_sum, ones_eq]
  push_cast
  rfl

theorem decode_eq (h : x < powR d) : decode d x = enc d (val x) := by
  unfold val decode
  rw [enc_sub, enc_const, enc_fields h]
  push_cast
  rfl

theorem const_lt (d : ℕ) {c : ℕ} (hc : c < radix) : c * ones d < powR d := by
  have hh : (mask : ℤ) * (ones d : ℤ) = (radix : ℤ)^d - 1 := by
    rw [ones_eq, mul_comm, show (mask : ℤ) = (radix : ℤ) - 1 by decide]
    push_cast
    exact geom_sum_mul _ _
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (show c ≤ mask by unfold mask; unfold radix at hc; omega))
  rw [powR_eq]
  have hh' : ((mask*ones d : ℕ) : ℤ) = ((radix^d : ℕ) : ℤ) - 1 := by push_cast; exact hh
  omega

theorem field_const {c : ℕ} (hc : c < radix) (h : i < d) :
    field (c * ones d) i = c := by
  have he : enc d (fun j => (field (c * ones d) j : ℤ) - (c : ℤ)) = 0 := by
    rw [enc_sub, enc_const, enc_fields (const_lt d hc)]
    push_cast
    ring
  have hb : ∀ j < d, ((field (c * ones d) j : ℤ) - (c : ℤ)).natAbs < radix := by
    intro j _
    have := field_lt (c*ones d) j
    omega
  have := enc_zero hb he i h
  omega

theorem fits_spec (h : fits d b x = true) (hb : 0 < b) (hbr : 2*b < radix) :
    x < powR d ∧ ∀ i < d, field x i < 2*b := by
  have he := beq_iff_eq.mp h
  refine ⟨lt_of_le_of_lt (show x ≤ (2*b-1)*ones d from he ▸ Nat.and_le_right)
    (const_lt d (by omega)), ?_⟩
  intro i hi
  have hc := congrArg (fun z => field z i) he
  rw [field_and, field_const (by omega) hi] at hc
  have hx : field x i ≤ 2*b-1 := hc ▸ Nat.and_le_right
  omega

def Good (d x : ℕ) : Prop := x < powR d ∧ ∀ i < d, field x i < 2*bias

theorem good (h : fits d bias x = true) : Good d x :=
  fits_spec h (by decide) (by decide)

theorem Good.bound (h : Good d x) (hi : i < d) : (val x i).natAbs ≤ bias := by
  have := h.2 i hi
  unfold val
  omega

theorem near_spec {f : ℕ → ℤ} (h : near d (enc d f) = true)
    (hb : ∀ i < d, (f i).natAbs + tol < radix) :
    ∀ i < d, (f i).natAbs ≤ tol := by
  let y := enc d f + ((tol * ones d : ℕ) : ℤ)
  have hg : 0 ≤ y ∧ fits d tol y.toNat = true := by
    simpa only [near, Bool.and_eq_true, decide_eq_true_eq, y] using h
  have hl := fits_spec hg.2 (by decide) (by decide)
  let z (j : ℕ) := (field y.toNat j : ℤ) - (tol : ℤ)
  have hz : ∀ j < d, (z j).natAbs ≤ tol := by
    intro j hj
    have := hl.2 _ hj
    unfold z
    omega
  have he : enc d (fun j => f j - z j) = 0 := by
    rw [enc_sub]
    unfold z
    rw [enc_sub, enc_fields hl.1, enc_const, Int.toNat_of_nonneg hg.1]
    unfold y
    push_cast
    ring
  have hb' : ∀ j < d, (f j - z j).natAbs < radix := by
    intro j hj
    have := hb j hj
    have := hz j hj
    omega
  intro j hj
  have hh := enc_zero hb' he j hj
  exact (sub_eq_zero.mp hh).symm ▸ hz j hj

end Theory.KitaevBatch
