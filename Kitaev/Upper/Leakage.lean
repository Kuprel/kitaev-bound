import Kitaev.Upper.Transport

/-!
# Propagation up to the wider endpoint

At each requested distance the full evolution is compared with its
short-window counterpart. Unitarity of the full evolution makes the
error from the omitted times additive. Only the short evolution uses
an exponential propagation estimate.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
set_option autoImplicit false
noncomputable section

section Compare
variable {A : Type*} [CStarAlgebra A] {G U K V : ℝ → A} {s d : ℝ}

theorem compare_evolutions (e : Evolution G U) (f : Evolution K V) (x : A)
    (ht : 0 ≤ s) (b : ∀ t ∈ Icc 0 s, ‖br (G t-K t) (adj (star (V t)) x)‖ ≤ d) :
    ‖adj (star (U s)) x - adj (star (V s)) x‖ ≤ d*s := by
  let Y t := adj (star (V t)) x
  let F t := adj (U t) (Y t)
  let D t := adj (U t) (Complex.I • br (K t-G t) (Y t))
  have a (t : ℝ) : HasDerivAt F (D t) t := by
    have u := e.derivative (f.forward_deriv x t)
    rw [br_rev (G t),← smul_add,← sub_eq_add_neg,← br_sub'] at u
    exact u
  have c (t : ℝ) (h : t ∈ Icc 0 s) : ‖D t‖ ≤ d := by
    unfold D
    rw [adj_norm (e.unit _),norm_smul,Complex.norm_I,one_mul,br_sub',norm_sub_rev,← br_sub']
    exact b t h
  have z := deriv_norm_bound a c ht
  unfold F Y at z
  rw [sub_zero,e.init,f.init,star_one,adj_id,adj_id,norm_sub_rev] at z
  rw [← adj_norm (e.unit s),adj_sub,adj_cancel (e.unit s)]
  exact z

end Compare

namespace JW
open Real

/-- The endpoint corresponding to ε = 10⁻⁴, including the strict extension. -/
def stepSize : ℝ := 2/9997
def radius : ℕ := 140000

theorem radius_big : 65536 ≤ radius := by decide
theorem step_pos : 0 < stepSize := by norm_num [stepSize]
theorem step_le : stepSize ≤ 1 := by norm_num [stepSize]

variable {N : ℕ} [NeZero N] {s q D : ℝ} {m h : ℕ} {x : Register N}

theorem short (hs : s ∈ Icc 0 stepSize) : s ∈ Icc 0 1 := ⟨hs.1,hs.2.trans step_le⟩
theorem narrow (hs : s ∈ Icc 0 stepSize) : s ∈ Icc 0 (1/96) :=
  ⟨hs.1,hs.2.trans (by norm_num [stepSize])⟩

theorem radius_scale (hm : radius ≤ m) :
    ∃ q : ℝ, 1 ≤ q ∧ (m:ℝ) = 140000*q^2 := by
  have h : (140000:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨√((m:ℝ)/140000),Real.one_le_sqrt.mpr (by linarith),?_⟩
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem time_loss (hq : 1 ≤ q) (hm : (m:ℝ) = 140000*q^2) (hh : (h:ℝ) ≤ 33000*q)
    (hs : s ≤ stepSize) :
    (h:ℝ)/(1300*q)+280000*s-m/(1300*q) ≤ -26-16*(q-1) := by
  have hp : 0 < q := one_pos.trans_le hq
  rw [hm]
  have a := div_le_div_of_nonneg_right hh (by positivity : 0 ≤ 1300*q)
  have b : 33000*q/(1300*q) = 33000/1300 := by field_simp
  have c : 140000*q^2/(1300*q) = 140000/1300*q := by field_simp
  rw [b] at a
  rw [c]
  unfold stepSize at hs
  linarith

theorem exp_loss (hq : 1 ≤ q) :
    exp (-26-16*(q-1)) ≤ 52/10^13/q^16 := by
  have hp : 0 < q := one_pos.trans_le hq
  have e : exp (-26) ≤ 52/10^13 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),
      show (26:ℝ)=↑(26:ℕ)*1 by norm_num,exp_nat_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 26) (by norm_num))
    norm_num
  rw [exp_sub,show (16:ℝ)=↑(16:ℕ) by norm_num,exp_nat_mul]
  apply div_le_div₀ (by norm_num) e (by positivity)
  exact pow_le_pow_left₀ hp.le (by linarith [add_one_le_exp (q-1)]) _

theorem short_has (hN : 2 < N) (hs : s ∈ Icc 0 stepSize) (hq : 1 ≤ q)
    (hx : Off 0 h x) (dx : ‖x‖ ≤ D) {t : ℝ} (ht : t ∈ Icc 0 s) :
    (expWeight (fixedScale hq)).Has (adj (star (shortU N q (s-t) * star (shortU N q s))) x)
      (D*exp ((h:ℝ)/(1300*q)+280000*t)) := by
  rw [exp_add,← mul_assoc]
  apply propagate (by norm_num : (0:ℝ) ≤ 280000) ((short_path hN q).reverse s)
    _ (Weight.of_off (expWeight (fixedScale hq)) hx dx) ht.1
  intro u hu
  exact (quick_rate hN hq (narrow (s:=s-u)
    ⟨by linarith [hu.2,ht.2],by linarith [hu.1,hs.2]⟩)).neg

theorem short_tail (hN : 2 < N) (hs : s ∈ Icc 0 stepSize) (hq : 1 ≤ q)
    (hm : (m:ℝ) = 140000*q^2) (hh : (h:ℝ) ≤ 33000*q)
    (hx : Off 0 h x) (dx : ‖x‖ ≤ D) :
    tail (m-1) (adj (shortU N q s) x) ≤ D*(52/10^13/q^16) := by
  have hd := (norm_nonneg _).trans dx
  have mp : 1 ≤ m := by
    have hm' : (1:ℝ) ≤ m := by nlinarith [one_le_pow₀ hq (n:=2)]
    exact_mod_cast hm'
  have a := (short_has hN hs hq hx dx (right_mem_Icc.mpr hs.1)).2 (m-1)
  rw [sub_self,(short_path hN q).init,one_mul,star_star,Nat.sub_add_cancel mp] at a
  apply ((le_div_iff₀ ((expWeight (fixedScale hq)).pos _)).mpr a).trans
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  change exp _ / exp _ ≤ _
  rw [← exp_sub]
  exact (exp_le_exp.mpr (time_loss hq hm hh hs.2)).trans (exp_loss hq)

theorem compare_path (hN : 2 < N) (hs : s ∈ Icc 0 stepSize) (hq : 1 ≤ q)
    (hm : (m:ℝ) = 140000*q^2) (hh : (h:ℝ) ≤ 33000*q)
    (hx : Off 0 h x) (dx : ‖x‖ ≤ D) :
    ‖adj (U N s) x - adj (shortU N q s) x‖ ≤ 23/10^9*D/q^16*s := by
  have hd := (norm_nonneg _).trans dx
  have a := (path hN).reverse s
  have b := (short_path hN q).reverse s
  have z (t : ℝ) (ht : t ∈ Icc 0 s) :
      ‖br (-generator N (s-t) - -quick N q (s-t))
        (adj (star (shortU N q (s-t) * star (shortU N q s))) x)‖ ≤ 23/10^9*D/q^16 := by
    rw [neg_sub_neg,br_sub',norm_sub_rev,← br_sub']
    apply quick_error hN hq (narrow ⟨sub_nonneg.mpr ht.2,
      (sub_le_self _ ht.1).trans hs.2⟩) hm
    · rw [adj_norm (adj_star_mem (b.unit t))]
      exact dx
    · apply (short_has hN hs hq hx dx ht).mono
      apply mul_le_mul_of_nonneg_left _ hd
      change exp _ ≤ exp _
      rw [exp_le_exp]
      linarith [time_loss hq hm hh (ht.2.trans hs.2)]
  simpa only [sub_self,(path hN).init,(short_path hN q).init,one_mul,star_star] using
    compare_evolutions a b x hs.1 z

/-- Spatial decay of the full, untruncated transport. -/
theorem moved_tail (hN : 2 < N) (hs : s ∈ Icc 0 stepSize) (hq : 1 ≤ q)
    (hm : (m:ℝ) = 140000*q^2) (hh : (h:ℝ) ≤ 33000*q)
    (hx : Off 0 h x) (dx : ‖x‖ ≤ D) :
    tail (m-1) (adj (U N s) x) ≤ D/10^11/q^16 := by
  have hd := (norm_nonneg _).trans dx
  have hp : 0 < q := one_pos.trans_le hq
  have u := (tail_compare (m-1) _ _).trans (compare_path hN hs hq hm hh hx dx)
  apply (sub_le_iff_le_add.mp u).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hs.2 (by positivity))
    (short_tail hN hs hq hm hh hx dx)).trans
  unfold stepSize
  field_simp
  linarith

theorem path_power (hm : (m:ℝ) = 140000*q^2) (D : ℝ) :
    D/q^16 = D*(radius:ℝ)^8/(m:ℝ)^8 := by
  rw [hm,mul_pow,← pow_mul]
  norm_num [radius]
  ring

end JW
end
end Theory.KitaevStrict
