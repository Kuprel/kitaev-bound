import Kitaev.Gap.LTen
import Kitaev.Gap.LSmall
import Kitaev.Cut.RawW

/-! The kernel terms of the base windows. The word of the index `α` is `s + 2 α + 2^(l+2) t`. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.LCert
open Finset KitaevCut KitaevCut.Cert KitaevGap.Window
open KitaevCut.Block (Code)
open KitaevCut.Window (Mat Psd one lft rgt xor_mid)

/-- A matrix on words of `l+2` spins that keeps the first and the last one. Row `(2s+t) 2^l + p`. -/
def bl (l : ℕ) (M : Mat) :
    Mat := fun x y => if x%2 = y%2 ∧ x/2^(l+1) = y/2^(l+1) then M
    ((2*(x%2)+x/2^(l+1))*2^l + x/2%2^l) (y/2%2^l) else 0

def wd (l s t α : ℕ) : ℕ := s+2*α+2^(l+2)*t

section words
variable {l s t α : ℕ}
theorem wd_low (hs : s < 2) : wd l s t α % 2 = s := by
  rw [wd, show 2^(l+2) = 2*2^(l+1) by rw [pow_succ']]
  rw [show s+2*α+2*2^(l+1)*t = s+2*(α+2^(l+1)*t) by ring]; omega
theorem wd_half (hs : s < 2) : wd l s t α / 2 = α+2^(l+1)*t := by
  rw [wd, show s+2*α+2^(l+2)*t = s+2*(α+2^(l+1)*t) by rw [pow_succ' 2 (l+1)]; ring]; omega
theorem wd_lt' (hs : s < 2) (hα : α < 2^(l+1)) : s+2*α < 2^(l+2) := by rw [pow_succ' 2 (l+1)]; omega
theorem wd_high (hs : s < 2) (hα : α < 2^(l+1)) : wd l s t α / 2^(l+2) = t := by
  rw [wd, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (wd_lt' hs hα), zero_add]
theorem wd_mod (hs : s < 2) (hα : α < 2^(l+1)) : wd l s t α % 2^(l+2) = s+2*α := by
  rw [wd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (wd_lt' hs hα)]
theorem wd_inj {β : ℕ} : wd l s t α = wd l s t β ↔ α = β := by rw [wd, wd]; omega
theorem wd_flip {i : ℕ} (hs : s < 2) (hα : α < 2^(l+1)) (hi : i < l+1) :
    wd l s t α ^^^ ((2:ℕ) <<< i) = wd l s t (α ^^^ 2^i) := by
  have := xor_mid (lo := 1) (w := l+1) (u := s) (x := α) (v := t) (t := 1 <<< i) (by simpa using hs)
      hα (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) hi)
  have e : ∀ z, s+2^1*(z+2^(l+1)*t) = wd l s t z := fun z => by rw [wd, pow_succ' 2 (l+1)]; ring
  rw [e, e, Nat.one_shiftLeft] at this
  rw [← this, two_shl, Nat.shiftLeft_eq, ← pow_succ]
theorem lo_low (hs : s < 2) : (s+2*α)%2 = s := by omega
theorem lo_half (hs : s < 2) : (s+2*α)/2 = α := by omega
theorem lo_high (hs : s < 2) : (s+2*α)/2^(l+1) = α/2^l := by
  rw [pow_succ', ← Nat.div_div_eq_div_mul, lo_half hs]
theorem hi_high (hα : α < 2^(l+1)) : (α+2^(l+1)*t)/2^(l+1) = t := by
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hα, zero_add]
theorem hi_low : (α+2^(l+1)*t)%2 = α%2 := by rw [pow_succ', mul_assoc]; omega
theorem hi_half (hα : α < 2^(l+1)) : (α+2^(l+1)*t)/2%2^l = α/2 := by
  rw [show α+2^(l+1)*t = α+2*(2^l*t) by rw [pow_succ']; ring,
      Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  rw [pow_succ] at hα; omega
end words

/-! ### Stored matrices -/
/-- On all spins but the first one, last spin `t`. -/
def tSl (c : ℤ) (l u a : ℕ) (A : Code) (t : ℕ) :
    Tm := .pl (fun _ => c) (Int.natAbs c) (Nat.pow 2 l) u a A
  (fun α => Nat.add (Nat.mul (Nat.add (Nat.mul 2 (Nat.mod α 2)) t) (Nat.pow 2 l)) (Nat.div α 2)) 2
      (fun α => Nat.mod α 2)
/-- On all spins but the last one, first spin `s`. -/
def tSr (c : ℤ) (l u a : ℕ) (A : Code) (s : ℕ) :
    Tm := .pl (fun _ => c) (Int.natAbs c) (Nat.pow 2 l) u a A
  (fun α => Nat.add (Nat.mul (Nat.add (Nat.mul 2 s) (Nat.div α (Nat.pow 2 l))) (Nat.pow 2 l))
      (Nat.mod α (Nat.pow 2 l))) 1 (fun α => Nat.mul (Nat.pow 2 l) (Nat.div α (Nat.pow 2 l)))
/-- `Λ` times the flip, first spin `s`. -/
def tLJ (c : ℤ) (l u a : ℕ) (A : Code) (s : ℕ) :
    Tm := .pl (fun _ => c) (Int.natAbs c) (Nat.pow 2 l) u a A
  (fun α => Nat.add (Nat.mul (Nat.add (Nat.mul 2 s) (Nat.mod (Nat.div α (Nat.pow 2 l)) 2))
      (Nat.pow 2 l)) (Nat.mod α (Nat.pow 2 l))) 1
  (fun α => Nat.mul (Nat.pow 2 l) (Nat.xor (Nat.div α (Nat.pow 2 l)) 2))
/-- `Λ²`, first spin `s`. -/
def tLL (c : ℤ) (l u a : ℕ) (A : Code) (s : ℕ) :
    Tm := .pl (fun _ => c) (Int.natAbs c) (Nat.pow 2 l) u a A
  (fun α => Nat.add (Nat.mul (Nat.add (Nat.mul 2 s) (Nat.mod (Nat.div α (Nat.pow 2 l)) 2))
      (Nat.pow 2 l)) (Nat.mod α (Nat.pow 2 l))) 1
  (fun α => Nat.mul (Nat.pow 2 l) (Nat.div α (Nat.pow 2 l)))

section
variable {l s t α β w : ℕ} (u a B : ℕ) (A : Code)

theorem pos_iff {n β q o : ℕ} (hq : q < 2^n) : β = 2^n*o + 1*q ↔ o = β/2^n ∧ q = β%2^n := by
  have p : 0 < 2^n := by positivity
  rw [one_mul]
  constructor
  · intro e
    exact ⟨by rw [e, Nat.mul_add_div p, Nat.div_eq_of_lt hq, add_zero],
        by rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]⟩
  · rintro ⟨h, rfl⟩; rw [h]; exact (Nat.div_add_mod β (2^n)).symm

theorem tSl_sem' (hα : α < 2^(l+1)) (hβ : β < 2^(l+1)) (c : ℤ) :
    ((tSl c l u a A t).sem w α β : ℝ) = c * 2^B * bl l (mk u a B A) (α+2^(l+1)*t) (β+2^(l+1)*t) :=
  by
  have := pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := 2^l)
      (A := A) (f := fun α => (2*(α%2)+t)*2^l+α/2)
    (s := 2) (o := fun α => α%2) (P := α%2 = β%2) (r := β/2)
        (fun _ => by rw [pow_succ] at hβ; omega) fun q _ => by omega
  refine this.trans ?_
  rw [bl, hi_low, hi_low, hi_high hα, hi_high hβ, hi_half hα, hi_half hβ,
      if_congr (show (α%2 = β%2 ∧ t = t) ↔ α%2 = β%2 by simp) rfl rfl]
theorem tSl_sem (hs : s < 2) (hα : α < 2^(l+1)) (hβ : β < 2^(l+1)) (c : ℤ) :
    ((tSl c l u a A t).sem w α β : ℝ) = c * 2^B * lft (bl l (mk u a B A)) (wd l s t α) (wd l s t β)
    := by
  rw [lft, wd_low hs, wd_low hs, if_pos rfl, wd_half hs, wd_half hs]; exact tSl_sem' u a B A hα hβ c

theorem tSr_sem' (hs : s < 2) (c : ℤ) :
    ((tSr c l u a A s).sem w α β : ℝ) = c * 2^B * bl l (mk u a B A) (s+2*α) (s+2*β) := by
  have := pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := 2^l)
      (A := A) (f := fun α => (2*s+α/2^l)*2^l+α%2^l)
    (s := 1) (o := fun α => 2^l*(α/2^l)) (P := α/2^l = β/2^l) (r := β%2^l)
        (fun _ => Nat.mod_lt _ (by positivity)) fun q hq => pos_iff hq
  refine this.trans ?_
  rw [bl, lo_low hs, lo_low hs, lo_high hs, lo_high hs, lo_half hs, lo_half hs,
      if_congr (show (s = s ∧ α/2^l = β/2^l) ↔ α/2^l = β/2^l by simp) rfl rfl]
theorem tSr_sem (hs : s < 2) (hα : α < 2^(l+1)) (hβ : β < 2^(l+1)) (c : ℤ) :
    ((tSr c l u a A s).sem w α β : ℝ) = c * 2^B * rgt (l+2) (bl l (mk u a B A)) (wd l s t α)
    (wd l s t β) := by
  rw [rgt, wd_high hs hα, wd_high hs hβ, if_pos rfl, wd_mod hs hα, wd_mod hs hβ]
  exact tSr_sem' u a B A hs c

/-- The word on the spins of `Λ`. -/
theorem wd_Λ (hs : s < 2) :
    wd (l+1) s t α % 2^(l+2) = s+2*(α%2^(l+1)) ∧ wd (l+1) s t α / 2^(l+2) = α/2^(l+1)+2*t := by
  have e : wd (l+1) s t α = s+2*(α%2^(l+1)) + 2^(l+2)*(α/2^(l+1)+2*t) := by
    have := Nat.mod_add_div α (2^(l+1))
    rw [wd, show 2^(l+1+2) = 2*2^(l+2) by rw [← pow_succ'], show 2^(l+2)
        = 2*2^(l+1) by rw [pow_succ' 2 (l+1)]]
    conv_lhs => rw [← this]
    ring
  have b : s+2*(α%2^(l+1)) < 2^(l+2) := wd_lt' hs (Nat.mod_lt _ (by positivity))
  exact ⟨by rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b],
      by rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt b, zero_add]⟩

theorem mod_bits (α : ℕ) : α%2^(l+1)/2^l = α/2^l%2 ∧ α%2^(l+1)%2^l = α%2^l := by
  constructor
  · rw [pow_succ, Nat.mod_mul_right_div_self]
  · exact Nat.mod_mod_of_dvd _ ⟨2, by rw [pow_succ]⟩

theorem lam_ix (hs : s < 2) (M : Mat) : rgt (l+2) (bl l M) (wd (l+1) s t α) (wd (l+1) s t β) =
    if α/2^l = β/2^l then M ((2*s+α/2^l%2)*2^l+α%2^l) (β%2^l) else 0 := by
  obtain ⟨a1, a2⟩ := wd_Λ (l := l) (t := t) (α := α) hs
  obtain ⟨b1, b2⟩ := wd_Λ (l := l) (t := t) (α := β) hs
  rw [rgt, a1, a2, b1, b2, bl, lo_low hs, lo_low hs, lo_high hs, lo_high hs, lo_half hs, lo_half hs,
      (mod_bits α).1, (mod_bits α).2, (mod_bits β).1, (mod_bits β).2]
  have h : ∀ x : ℕ, x/2^(l+1) = x/2^l/2 := fun x => by rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [h, h]
  by_cases c : α/2^l = β/2^l
  · rw [c, if_pos rfl, if_pos ⟨rfl, rfl⟩, if_pos rfl]
  · rw [if_neg c]
    split_ifs with c1 c2
    · omega
    · rfl
    · rfl

theorem tLJ_sem (hs : s < 2) (hα : α < 2^(l+2)) (c : ℤ) :
    ((tLJ c l u a A s).sem w α β : ℝ) = c * 2^B * LJ (l+2) (bl l (mk u a B A)) (wd (l+1) s t α)
    (wd (l+1) s t β) := by
  have := pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := 2^l)
      (A := A) (f := fun α => (2*s+α/2^l%2)*2^l+α%2^l)
    (s := 1) (o := fun α => 2^l*((α/2^l) ^^^ 2)) (P := (α/2^l) ^^^ 2 = β/2^l) (r := β%2^l)
        (fun _ => Nat.mod_lt _ (by positivity)) fun q hq => pos_iff hq
  refine this.trans ?_
  rw [LJ, show l+2-1 = l+1 by omega, wd_flip hs hα (by omega), lam_ix hs]
  have h4 : α/2^l < 4 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_add] at hα; omega
  have e1 : (α ^^^ 2^(l+1))/2^l = (α/2^l) ^^^ 2 := by
    rw [Nat.xor_div_two_pow, pow_succ, Nat.mul_div_cancel_left _ (by positivity)]
  have e2 : (α ^^^ 2^(l+1))%2^l = α%2^l := by
    rw [Nat.xor_mod_two_pow, pow_succ, Nat.mul_mod_right, Nat.xor_zero]
  have e3 : ((α/2^l) ^^^ 2)%2 = α/2^l%2 := by interval_cases α/2^l <;> rfl
  rw [e1, e2, e3]

theorem tLL_ix (hs : s < 2) (c : ℤ) (t : ℕ) :
    ((tLL c l u a A s).sem w α β : ℝ) = c * 2^B * rgt (l+2) (bl l (mk u a B A)) (wd (l+1) s t α)
    (wd (l+1) s t β) := by
  have := pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := 2^l)
      (A := A) (f := fun α => (2*s+α/2^l%2)*2^l+α%2^l)
    (s := 1) (o := fun α => 2^l*(α/2^l)) (P := α/2^l = β/2^l) (r := β%2^l)
        (fun _ => Nat.mod_lt _ (by positivity)) fun q hq => pos_iff hq
  exact this.trans (by rw [lam_ix hs])

/-- Blocks multiply. -/
theorem bl_sq {M M2 : Mat} (h : ∀ r < 4, ∀ i < 2^l, ∀ j < 2^l, M2 (r*2^l+i) j = ∑ z ∈ range (2^l),
    M (r*2^l+z) i * M (r*2^l+z) j)
    {x y : ℕ} (hx : x < 2^(l+2)) (hy : y < 2^(l+2)) :
    ∑ z ∈ range (2^(l+2)), bl l M z x * bl l M z y = bl l M2 x y := by
  have tw : ∀ x < 2^(l+2), x/2^(l+1) < 2 := fun x hx => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hx
  have ty := tw y hy
  have sy : y%2 < 2 := Nat.mod_lt _ (by norm_num)
  have q2 : x/2%2^l < 2^l := Nat.mod_lt _ (by positivity)
  -- the words with the end spins of y
  have e : ∑ z ∈ range (2^(l+2)), bl l M z x * bl l M z y = ∑ p ∈ range (2^l),
      bl l M (y%2+2*(p+2^l*(y/2^(l+1)))) x * bl l M (y%2+2*(p+2^l*(y/2^(l+1)))) y := by
    symm
    refine sum_bij_ne_zero (fun p _ _ => y%2+2*(p+2^l*(y/2^(l+1)))) (fun p hp _ => ?_)
        (fun p hp _ p' hp' _ e => by omega) (fun z hz nz => ?_) (fun p hp _ => rfl)
    · have hp := mem_range.1 hp
      rw [mem_range, show 2^(l+2) = 2*(2^l*2) by rw [pow_succ, pow_succ]; ring]
      have : p+2^l*(y/2^(l+1)) < 2^l*2 := by nlinarith
      omega
    · have hz := mem_range.1 hz
      have c : z%2 = y%2 ∧ z/2^(l+1) = y/2^(l+1) := by
        by_contra c
        exact nz (by rw [show bl l M z y = 0 from if_neg c, mul_zero])
      refine ⟨z/2%2^l, mem_range.2 (Nat.mod_lt _ (by positivity)), ?_, ?_⟩
      · have r : y%2+2*(z/2%2^l+2^l*(y/2^(l+1))) = z := by
          have := Nat.mod_add_div (z/2) (2^l)
          rw [Nat.div_div_eq_div_mul, ← pow_succ'] at this
          rw [← c.1, ← c.2, this]; omega
        rw [r]; exact nz
      · have := Nat.mod_add_div (z/2) (2^l)
        rw [Nat.div_div_eq_div_mul, ← pow_succ'] at this
        rw [← c.1, ← c.2, this]; omega
  have w1 : ∀ p < 2^l, (y%2+2*(p+2^l*(y/2^(l+1))))%2 = y%2 ∧
      (y%2+2*(p+2^l*(y/2^(l+1))))/2^(l+1) = y/2^(l+1) ∧ (y%2+2*(p+2^l*(y/2^(l+1))))/2%2^l = p :=
    fun p hp => by
    refine ⟨by omega, ?_, ?_⟩
    · rw [lo_high sy, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp, zero_add]
    · rw [lo_half sy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  rw [e, bl]
  by_cases c : x%2 = y%2 ∧ x/2^(l+1) = y/2^(l+1)
  · rw [if_pos c, h (2*(x%2)+x/2^(l+1)) (by rw [c.1, c.2]; omega) _ q2 _
        (Nat.mod_lt _ (by positivity))]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨a1, a2, a3⟩ := w1 p (mem_range.1 hp)
    rw [bl, bl, a1, a2, a3, if_pos ⟨c.1.symm, c.2.symm⟩, if_pos ⟨rfl, rfl⟩, c.1, c.2]
  · rw [if_neg c]
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨a1, a2, a3⟩ := w1 p (mem_range.1 hp)
    rw [show bl l M (y%2+2*(p+2^l*(y/2^(l+1)))) x = 0 from if_neg
        (by rw [a1, a2]; intro h; exact c ⟨h.1.symm, h.2.symm⟩), zero_mul]

theorem tLL_sem {uy ay : ℕ} {Y : Code} (hY : ∀ r < 4, ∀ i < 2^l, ∀ j < 2^l, iM uy ay Y (r*2^l+i) j
    = ∑ z ∈ range (2^l), iM u a A (r*2^l+z) i * iM u a A (r*2^l+z) j)
    (hs : s < 2) (ht : t < 2) (hα : α < 2^(l+2)) (hβ : β < 2^(l+2)) (c : ℤ) :
    ((tLL c l uy ay Y s).sem w α β : ℝ) = c * (2^B*2^B) * L2 (l+2) 2 (bl l (mk u a B A))
    (wd (l+1) s t α) (wd (l+1) s t β) := by
  have lw : ∀ α < 2^(l+2), wd (l+1) s t α < 2^(l+2+2) := fun α hα => by
    have := wd_lt' (l := l+1) hs hα
    rw [wd, show 2^(l+2+2) = 2^(l+1+2)*2 by rw [← pow_succ]]
    have : 2^(l+1+2)*t ≤ 2^(l+1+2)*1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have e : L2 (l+2) 2 (bl l (mk u a B A)) (wd (l+1) s t α) (wd (l+1) s t β) = _ :=
    L2_eq (l+2) (bl l (mk u a B A)) (lw α hα) (lw β hβ)
  have sq : ∀ x < 2^(l+2), ∀ y < 2^(l+2), ∑ z ∈ range (2^(l+2)),
      bl l (mk u a B A) z x * bl l (mk u a B A) z y = bl l (mk uy ay (2*B) Y) x y :=
    fun x hx y hy => by
    refine bl_sq (fun r hr i hi j hj => ?_) hx hy
    have := congrArg (Int.cast : ℤ → ℝ) (hY r hr i hi j hj)
    push_cast at this
    show (iM uy ay Y (r*2^l+i) j : ℝ)/2^(2*B) = _
    rw [this, sum_div]
    refine sum_congr rfl fun z _ => ?_
    simp only [KitaevCut.Cert.mk]; rw [two_mul, pow_add]; field_simp
  rw [e, tLL_ix uy ay (2*B) Y hs c t, rgt, rgt]
  have m : ∀ x, x%2^(l+2) < 2^(l+2) := fun x => Nat.mod_lt _ (by positivity)
  rw [sq _ (m _) _ (m _), two_mul, pow_add]
end

/-! ### Bonds -/
/-- `gn - gd L` with `L` the product of the spins `i-1`, `i`. -/
def gq (gn gd : ℤ) (x i : ℕ) : ℤ := Int.sub gn (Int.mul gd (Int.mul (sg x (Nat.pred i)) (sg x i)))
def bnD (c gn gd : ℤ) (m i : ℕ) (W : ℕ → ℕ) : Tm :=
  .dg (fun α => Int.mul c (Int.mul (gq gn gd (W α) i) (gq gn gd (W α) i)))
      (Nat.mul (Int.natAbs c) (Nat.mul m m)) (fun α => α)
def bnF (c gn gd : ℤ) (m i : ℕ) (W : ℕ → ℕ) : Tm :=
  .dg (fun α => Int.neg (Int.mul c (Int.mul (Int.mul 2 gd) (gq gn gd (W α) i))))
      (Nat.mul (Int.natAbs c) (Nat.mul (Nat.mul 2 m) m)) (fun α => Nat.xor α (Nat.pow 2 i))
/-- The last two diagonal terms of a hard end. -/
def laS (c gn gd : ℤ) (m h : ℕ) (W : ℕ → ℕ) : Tm :=
  .dg (fun α => Int.mul c (Int.add (Int.mul (gq gn gd (W α) h) (gq gn gd (W α) h))
      (Int.mul (gq gn gd (W α) (Nat.succ h)) (gq gn gd (W α) (Nat.succ h)))))
    (Nat.mul (Int.natAbs c) (Nat.mul 2 (Nat.mul m m))) (fun α => α)

theorem gq_eq {gn gd : ℤ} {g : ℝ} (hg : (gn:ℝ) = g*gd) (x i : ℕ) :
    (gq gn gd x i : ℝ) = gd * (g - ss x i) := by
  show ((gn - gd * (sg x (i-1) * sg x i) : ℤ):ℝ) = _
  push_cast; rw [sg_eq, sg_eq, hg, ss]; ring

section
variable {w m i α β : ℕ} {gn gd : ℤ} {g : ℝ} {W : ℕ → ℕ}

theorem bn_sem (hg : (gn:ℝ) = g*gd) (hW : W α = W β ↔ α = β)
    (hF : W β = W α ^^^ ((2:ℕ) <<< i) ↔ β = α ^^^ 2^i) (c : ℤ) :
    ((bnD c gn gd m i W).sem w α β : ℝ) + ((bnF c gn gd m i W).sem w α β : ℝ)
    = c * gd^2 * bond g i (W α) (W β) := by
  have e1 : ((bnD c gn gd m i W).sem w α β : ℝ) = c * (gd * (g - ss (W α) i))^2 * if β
      = α then 1 else 0 := by
    show ((c * (gq gn gd (W α) i * gq gn gd (W α) i) * (if β = α then 1 else 0) : ℤ):ℝ) = _
    push_cast; rw [gq_eq hg]; ring
  have e2 : ((bnF c gn gd m i W).sem w α β : ℝ) = -(c * (2 * gd * (gd * (g - ss (W α) i)))) * if β
      = α ^^^ 2^i then 1 else 0 := by
    show ((-(c * (2 * gd * gq gn gd (W α) i)) * (if β = α ^^^ 2^i then 1 else 0) : ℤ):ℝ) = _
    push_cast; rw [gq_eq hg]
  rw [e1, e2, bond, if_congr hW rfl rfl, if_congr hF rfl rfl]
  by_cases h : α = β
  · rw [if_pos h, if_pos h.symm]; split_ifs <;> ring
  · rw [if_neg h, if_neg (Ne.symm h)]; split_ifs <;> ring

theorem la_sem' {h : ℕ} (hg : (gn:ℝ) = g*gd) (hW : W α = W β ↔ α = β) (c : ℤ) :
    ((laS c gn gd m h W).sem w α β : ℝ) = c * gd^2 * KitaevGap.Window.last g h (W α) (W β) := by
  have e1 : ((laS c gn gd m h W).sem w α β : ℝ) = c * ((gd * (g - ss (W α) h))^2
      + (gd * (g - ss (W α) (h+1)))^2) * if β = α then 1 else 0 := by
    show ((c * (gq gn gd (W α) h * gq gn gd (W α) h + gq gn gd (W α) (h+1) * gq gn gd (W α) (h+1))
        * (if β = α then 1 else 0) : ℤ):ℝ) = _
    push_cast; rw [gq_eq hg, gq_eq hg]; ring
  rw [e1, KitaevGap.Window.last, if_congr hW rfl rfl]
  by_cases h' : α = β
  · rw [if_pos h', if_pos h'.symm]; ring
  · rw [if_neg h', if_neg (Ne.symm h')]; ring

/-- Bonds `i, …, i+n-1`. -/
def bns (c gn gd : ℤ) (m i : ℕ) (W : ℕ → ℕ) : ℕ → List Tm
  | 0 => []
  | n+1 => bnD c gn gd m (Nat.add i n) W :: bnF c gn gd m (Nat.add i n) W :: bns c gn gd m i W n

theorem bns_sem (hg : (gn:ℝ) = g*gd) (hW : W α = W β ↔ α = β) (c : ℤ) :
    ∀ n, (∀ j, i ≤ j → j < i+n → (W β = W α ^^^ ((2:ℕ) <<< j) ↔ β = α ^^^ 2^j)) →
    (semT w α β (bns c gn gd m i W n) : ℝ) = c * gd^2 * ∑ l ∈ range n, bond g (i+l) (W α) (W β)
  | 0, _ => by simp [bns, semT]
  | n+1, hF => by
    rw [sum_range_succ, mul_add, ← bns_sem hg hW c n fun j h1 h2 => hF j h1 (by omega),
        ← bn_sem (m := m) (w := w) hg hW (hF (i+n) (by omega) (by omega))]
    show ((_ + (_ + _) : ℤ):ℝ) = _
    push_cast
    show ((bnD c gn gd m (i+n) W).sem w α β : ℝ) + (((bnF c gn gd m (i+n) W).sem w α β : ℝ) + _) = _
    ring
end

/-! ### The end spins are kept -/
/-- Zero unless the first and the last of `w+1` spins agree. -/
def KE (w : ℕ) (M : Mat) :
    Prop := ∀ x < 2^(w+1), ∀ y < 2^(w+1), ¬(x%2 = y%2 ∧ x/2^w = y/2^w) → M x y = 0

theorem KE_one (w : ℕ) : KE w one :=
  fun x _ y _ h => if_neg fun e => h (by rw [e]; exact ⟨rfl, rfl⟩)
theorem flip_ends {w i x : ℕ} (hi : i+1 < w) :
    (x ^^^ ((2:ℕ) <<< i))%2 = x%2 ∧ (x ^^^ ((2:ℕ) <<< i))/2^w = x/2^w := by
  rw [two_shl]
  constructor
  · have := Nat.xor_mod_two_pow (a := x) (b := 2^(i+1)) (n := 1)
    rw [pow_one] at this
    rw [this, pow_succ, Nat.mul_mod_left, Nat.xor_zero]
  · rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hi), Nat.xor_zero]
theorem KE_bond {w i : ℕ} (g : ℝ) (hi : i+1 < w) : KE w (bond g i) := fun x _ y _ h => by
  rw [bond, if_neg fun e => h (by rw [e]; exact ⟨rfl, rfl⟩), if_neg, sub_zero]
  intro e; rw [e] at h
  exact h ⟨(flip_ends hi).1.symm, (flip_ends hi).2.symm⟩
theorem KE_bl (l : ℕ) (M : Mat) : KE (l+1) (bl l M) := fun x _ y _ h => if_neg h
theorem KE_lft {w : ℕ} {M : Mat} (k : KE w M) : KE (w+1) (lft M) := fun x hx y hy h => by
  rw [lft]
  split_ifs with c
  · refine k _ (by rw [pow_succ] at hx; omega) _ (by rw [pow_succ] at hy; omega) fun e => h ⟨c, ?_⟩
    have := e.2
    rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ'] at this
  · rfl
theorem KE_rgt {w v : ℕ} {M : Mat} (hv : v < w) (k : KE v M) :
    KE w (rgt (v+1) M) := fun x hx y hy h => by
  rw [rgt]
  split_ifs with c
  · refine k _ (Nat.mod_lt _ (by positivity)) _ (Nat.mod_lt _ (by positivity)) fun e => h ⟨?_, ?_⟩
    · have := e.1
      have d : 2 ∣ 2^(v+1) := ⟨2^v, by rw [pow_succ']⟩
      rwa [Nat.mod_mod_of_dvd _ d, Nat.mod_mod_of_dvd _ d] at this
    · have p : 2^w = 2^(v+1)*2^(w-(v+1)) := by rw [← pow_add]; congr 1; omega
      rw [p, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, c]
  · rfl
theorem KE_LJ {l : ℕ} (M : Mat) : KE (l+3) (LJ (l+2) (bl l M)) := fun x hx y hy h => by
  rw [LJ, show l+2-1 = l+1 by omega]
  have fl := flip_ends (w := l+3) (i := l+1) (x := x) (by omega)
  refine KE_rgt (w := l+3) (by omega) (KE_bl l M) _ (Nat.xor_lt_two_pow hx
      (by rw [two_shl]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))) y hy ?_
  rw [fl.1, fl.2]; exact h
theorem KE_L2 {l : ℕ} (M : Mat) : KE (l+3) (L2 (l+2) 2 (bl l M)) := fun x hx y hy h => by
  rw [L2]
  refine sum_eq_zero fun z hz => ?_
  have hz := mem_range.1 hz
  by_cases c : z%2 = x%2 ∧ z/2^(l+3) = x/2^(l+3)
  · rw [KE_rgt (w := l+3) (by omega) (KE_bl l M) z hz y hy (by rw [c.1, c.2]; exact h), mul_zero]
  · rw [KE_rgt (w := l+3) (by omega) (KE_bl l M) z hz x hx c, zero_mul]
theorem KE_P {d nb : ℕ} {I : Lab d} (F : LFam d nb I) (A : Blk) :
    KE nb (F.P A 0) := fun x _ y _ h => if_neg h
theorem KE_Q {d nb : ℕ} {I : Lab d} (F : LFam d nb I) (A : Blk) :
    KE nb (F.Q A 0) := fun x _ y _ h => if_neg h

/-- A window from its four classes. -/
theorem Psd_wd {l : ℕ} {M : Mat} (k : KE (l+2) M) (h : ∀ s < 2, ∀ t < 2,
    KitaevCut.Window.Pos (2^(l+1)) fun p q => M (wd l s t p) (wd l s t q)) : Psd (l+3) M :=
  Psd_ends (m := l+1) k h
theorem one_wd (l s t α β : ℕ) : one (wd l s t α) (wd l s t β) = one α β := if_congr wd_inj rfl rfl

/-! ### Compressed matrices on the words -/
section
variable {d0 d l wt s' wu su T : ℕ} {Rc Lc Uc : Code} {RR LL RL : ℕ → Code} {LX : Code}
    {E1 E2 : ℕ → Code}
variable (h0 : d0 ≤ d) (h1 : 1 ≤ l+2) (t : Ten (2*d) (l+2) wt s' wu su T Rc Lc Uc)
    (e : Ends d0 d (l+2) wt s' wu su Rc Uc)
  (r : RowsL d0 d (l+2) wt s' wu su Rc Lc Uc RR LL RL LX E1 E2) (u a B : ℕ) (A : Code)
  {w α β s v : ℕ}

include r in
theorem bP_sem (hs : s < 2) (hv : v < 2) (hα : α < 2^(l+1)) (hβ : β < 2^(l+1)) (c : ℤ) :
    ((Tm.cj c d u a (rowsAt A d (2*s+v)) su (E1 v)).sem wu α β : ℝ)
    = c * (2^B*(2^(T*(l+2))*2^(T*(l+2)))) *
      (lfam h0 h1 t e).P (bk d u a B A) 0 (wd l s v α) (wd l s v β) := by
  refine (cj_real u a B (rowsAt A d (2*s+v)) (S := 2^(T*(l+2)))
      (G := fun p x => (iM wu su Uc (Pl d0 d v p) (x+2^(l+1)*v) : ℝ)/2^(T*(l+2)))
      (M := bk d u a B A s v) (by positivity)
    (fun p _ q _ => mk_en u a B A _ _) (fun p hp => ⟨by rw [r.e1 v hv p hp α hα]; field_simp; rfl,
        by rw [r.e1 v hv p hp β hβ]; field_simp; rfl⟩) c).trans ?_
  rw [LFam.P, wd_low hs, wd_low hs, add_zero, wd_high hs hα, wd_high hs hβ, if_pos ⟨rfl, rfl⟩,
      wd_half hs, wd_half hs]
  rfl

include r in
theorem bQ_sem (hs : s < 2) (hv : v < 2) (hα : α < 2^(l+1)) (hβ : β < 2^(l+1)) (c : ℤ) :
    ((Tm.cj c d u a (rowsAt A d (2*s+v)) su (E2 s)).sem wu α β : ℝ)
    = c * (2^B*(2^(T*(l+2))*2^(T*(l+2)))) *
      (lfam h0 h1 t e).Q (bk d u a B A) 0 (wd l s v α) (wd l s v β) := by
  refine (cj_real u a B (rowsAt A d (2*s+v)) (S := 2^(T*(l+2)))
      (G := fun p x => (iM wu su Uc (s*d+p) (s+2*x) : ℝ)/2^(T*(l+2))) (M := bk d u a B A s v)
      (by positivity)
    (fun p _ q _ => mk_en u a B A _ _) (fun p hp => ⟨by rw [r.e2 s hs p hp α hα]; field_simp,
        by rw [r.e2 s hs p hp β hβ]; field_simp⟩) c).trans ?_
  rw [LFam.Q, wd_low hs, wd_low hs, add_zero, wd_high hs hα, wd_high hs hβ, if_pos ⟨rfl, rfl⟩,
      wd_mod hs hα, wd_mod hs hβ]
  rfl

include r in
theorem bC_sem (hs : s < 2) (hα : α < 2^(l+1)) (hβ : β < 2^(l+1)) (c : ℤ) :
    ((Tm.cj c d u a (rowsAt A d s) su (E2 s)).sem wu α β : ℝ)
    = c * (2^B*(2^(T*(l+2))*2^(T*(l+2)))) *
      (lfam h0 h1 t e).Cf (fun s => ck d u a B A s 0) 0 (s+2*α) (s+2*β) := by
  refine (cj_real u a B (rowsAt A d s) (S := 2^(T*(l+2)))
      (G := fun p x => (iM wu su Uc (s*d+p) (s+2*x) : ℝ)/2^(T*(l+2))) (M := ck d u a B A s 0)
      (by positivity)
    (fun p _ q _ => mk_en u a B A _ _) (fun p hp => ⟨by rw [r.e2 s hs p hp α hα]; field_simp,
        by rw [r.e2 s hs p hp β hβ]; field_simp⟩) c).trans ?_
  rw [LFam.Cf, lo_low hs, lo_low hs, if_pos rfl]; rfl

include r in
theorem bX_sem (hα : α < 2^(l+1)) (hβ : β < 2^(l+1)) (c : ℤ) :
    ((Tm.cj c d u a (rowsAt A d 0) su (E1 1)).sem wu α β : ℝ)
    = c * (2^B*(2^(T*(l+2))*2^(T*(l+2)))) *
      (lfam h0 h1 t e).C1 (ck d u a B A 0 0) 0 (α+2^(l+1)*1) (β+2^(l+1)*1) := by
  refine (cj_real u a B (rowsAt A d 0) (S := 2^(T*(l+2)))
      (G := fun p x => (iM wu su Uc (Pl d0 d 1 p) (x+2^(l+1)*1) : ℝ)/2^(T*(l+2)))
      (M := ck d u a B A 0 0) (by positivity)
    (fun p _ q _ => mk_en u a B A _ _)
        (fun p hp => ⟨by rw [r.e1 1 (by norm_num) p hp α hα]; field_simp; rfl,
        by rw [r.e1 1 (by norm_num) p hp β hβ]; field_simp; rfl⟩) c).trans ?_
  rfl
end

end Theory.KitaevGap.LCert
