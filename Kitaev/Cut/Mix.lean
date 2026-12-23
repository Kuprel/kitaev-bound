import Kitaev.Cut.Hard

/-! Averaging two certificates. The bond term is convex in the coupling, with an exactly known loss, and the
squared soft term has the good sign. So certificates at `e₁` and `e₂` give one at every coupling between them. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

theorem rgt3 (w : ℕ) (A B : Mat) (s t m : ℝ) (x y : ℕ) :
    rgt w (fun x y => s * A x y + t * B x y + m * one x y) x y = s * rgt w A x y + t * rgt w B x y + m * one x y := by
  have h : (x = y) ↔ (x/2^w = y/2^w ∧ x%2^w = y%2^w) :=
    ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => by rw [← Nat.div_add_mod x (2^w), ← Nat.div_add_mod y (2^w), h.1, h.2]⟩
  simp only [rgt, one]
  by_cases h1 : x/2^w = y/2^w
  · by_cases h2 : x%2^w = y%2^w
    · rw [if_pos h1, if_pos h1, if_pos h1, if_pos h2, if_pos (h.2 ⟨h1, h2⟩)]
    · rw [if_pos h1, if_pos h1, if_pos h1, if_neg h2, if_neg fun c => h2 (h.1 c).2]
  · rw [if_neg h1, if_neg h1, if_neg h1, if_neg fun c => h1 (h.1 c).1]; ring

theorem lft3 (A B : Mat) (s t m : ℝ) (x y : ℕ) :
    lft (fun x y => s * A x y + t * B x y + m * one x y) x y = s * lft A x y + t * lft B x y + m * one x y := by
  simp only [lft, one]
  by_cases h1 : x%2 = y%2
  · by_cases h2 : x/2 = y/2
    · rw [if_pos h1, if_pos h1, if_pos h1, if_pos h2, if_pos (by omega)]
    · rw [if_pos h1, if_pos h1, if_pos h1, if_neg h2, if_neg (by omega)]
  · rw [if_neg h1, if_neg h1, if_neg h1, if_neg (by omega)]; ring

/-- The bond term is convex in the coupling. -/
theorem bond_mix (a b t : ℝ) (i x y : ℕ) : bond (1+((1-t)*a+t*b)) i x y =
    (1-t) * bond (1+a) i x y + t * bond (1+b) i x y - t*(1-t)*(b-a)^2 * one x y := by
  simp only [bond, one]
  split_ifs <;> ring

theorem last_mix (a b t : ℝ) (h x y : ℕ) : last (1+((1-t)*a+t*b)) h x y =
    (1-t) * last (1+a) h x y + t * last (1+b) h x y - 2*(t*(1-t)*(b-a)^2) * one x y := by
  simp only [last, one]
  split_ifs <;> ring

theorem Psd_one (w : ℕ) : Psd w one := fun f => by
  refine sum_nonneg fun x hx => ?_
  simp only [one, ite_mul, one_mul, zero_mul, sum_ite_eq, if_pos hx]
  exact mul_self_nonneg _

theorem Psd_L2 (h : ℕ) (Λ : Mat) : Psd (h+2) (L2 h Λ) := fun f => by
  have e : ∑ x ∈ range (2^(h+2)), ∑ y ∈ range (2^(h+2)), L2 h Λ x y * (f x * f y) =
      ∑ z ∈ range (2^(h+2)), (∑ x ∈ range (2^(h+2)), rgt h Λ z x * f x)^2 := by
    simp only [pow_two, sum_mul_sum]
    simp only [L2, sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]; exact sum_nonneg fun _ _ => sq_nonneg _

/-- Two positive matrices, a multiple of the identity and a multiple of a square. -/
theorem Psd_mix4 {w : ℕ} {A B G M : Mat} {s t m r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hm : 0 ≤ m) (hr : 0 ≤ r) (hA : Psd w A) (hB : Psd w B) (hG : Psd w G)
    (h : ∀ x y, M x y = s * A x y + t * B x y + m * one x y + r * G x y) : Psd w M := fun f => by
  have e : ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), M x y * (f x * f y) =
      s * ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), A x y * (f x * f y) + t * ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), B x y * (f x * f y) +
      m * ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), one x y * (f x * f y) + r * ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), G x y * (f x * f y) := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [h]; ring
  rw [e]
  have := mul_nonneg hs (hA f); have := mul_nonneg ht (hB f); have := mul_nonneg hm (Psd_one w f); have := mul_nonneg hr (hG f)
  linarith

/-- The squared soft term is convex. -/
theorem L2_mix (h : ℕ) (A B : Mat) (t : ℝ) (x y : ℕ) : L2 h (fun x y => (1-t) * A x y + t * B x y) x y =
    (1-t) * L2 h A x y + t * L2 h B x y - t*(1-t) * L2 h (fun x y => 1 * A x y + (-1) * B x y) x y := by
  simp only [L2, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by simp only [rgt_mix]; ring

variable {h K kc a b : ℕ} {e₁ e₂ E₁ E₂ d₁ d₂ c₁ c₂ : ℝ} {r₁ r₂ : ℕ → ℝ}

/-- **Averaging two cut certificates.** The price is `D` per site, of order `(e₂-e₁)²/4`. -/
def RampCert.mix (A : RampCert h K kc a b e₁ E₁ d₁ c₁ r₁) (B : RampCert h K kc a b e₂ E₂ d₂ c₂ r₂) (h1 : 1 ≤ h) (ha : 0 < a) (hb : 0 < b)
    {t D : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hD : t*(1-t)*(e₂-e₁)^2*(1+1/((a:ℝ)+b)) ≤ D) :
    RampCert h K kc a b ((1-t)*e₁+t*e₂) ((1-t)*E₁+t*E₂) ((1-t)*d₁+t*d₂+D) ((1-t)*c₁+t*c₂+h*D) (fun s => (1-t)*r₁ s+t*r₂ s+D) where
  S q x y := (1-t) * A.S q x y + t * B.S q x y + h*D * one x y
  Λ q x y := (1-t) * A.Λ q x y + t * B.Λ q x y
  P q k x y := (1-t) * A.P q k x y + t * B.P q k x y
  R q k x y := (1-t) * A.R q k x y + t * B.R q k x y
  CL k x y := (1-t) * A.CL k x y + t * B.CL k x y
  CR k x y := (1-t) * A.CR k x y + t * B.CR k x y
  sΛ q u hu w hw := by rw [A.sΛ q u hu w hw, B.sΛ q u hu w hw]
  P0 q := by simp only [A.P0, B.P0]; funext x y; ring
  R0 q := by simp only [A.R0, B.R0]; funext x y; ring
  L0 := by simp only [A.L0, B.L0]; funext x y; ring
  C0 := by simp only [A.C0, B.C0]; funext x y; ring
  flatB := by
    have ab : (0:ℝ) < (a:ℝ)+b := by positivity
    have d0 : 0 ≤ t*(1-t)*(e₂-e₁)^2 := mul_nonneg (mul_nonneg t0 (by linarith)) (sq_nonneg _)
    have : 0 ≤ t*(1-t)*(e₂-e₁)^2 * (1/((a:ℝ)+b)) := by positivity
    refine Psd_mix4 (s := 1-t) (t := t) (m := D - t*(1-t)*(e₂-e₁)^2) (r := 0) (by linarith) t0 (by linarith) le_rfl A.flatB B.flatB (Psd_one _) fun x y => ?_
    rw [bond_mix, lft3, rgt3]; ring
  flatL k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.flatL k hk) (B.flatL k hk) fun x y => ?_
    rw [rgt_mix, lft_mix]; ring
  segB s hs σ hσ := by
    have ab : (0:ℝ) < (a:ℝ)+b := by positivity
    have δ0 : 0 ≤ t*(1-t)*(e₂-e₁)^2 := mul_nonneg (mul_nonneg t0 (by linarith)) (sq_nonneg _)
    set co : ℝ := 1 - ((s+σ:ℕ) * a - (if s+σ = 2 then (a:ℝ)-b else 0))/((a:ℝ)+b) + 1/((a:ℝ)+b) with hco
    have cb : co ≤ 1+1/((a:ℝ)+b) := by
      have : 0 ≤ ((s+σ:ℕ) * a - (if s+σ = 2 then (a:ℝ)-b else 0))/((a:ℝ)+b) := by
        refine div_nonneg ?_ ab.le
        split_ifs with q
        · rw [q]; push_cast; linarith
        · rw [sub_zero]; positivity
      rw [hco]; linarith
    have hm : 0 ≤ D - co*(t*(1-t)*(e₂-e₁)^2) := by
      have := mul_le_mul_of_nonneg_left cb δ0
      linarith
    refine Psd_mix4 (s := 1-t) (t := t) (m := D - co*(t*(1-t)*(e₂-e₁)^2)) (r := 1/((a:ℝ)+b)*(t*(1-t))) (by linarith) t0 hm
      (mul_nonneg (by positivity) (mul_nonneg t0 (by linarith))) (A.segB s hs σ hσ) (B.segB s hs σ hσ) (Psd_L2 h fun x y => 1 * A.Λ (s+σ) x y + (-1) * B.Λ (s+σ) x y) fun x y => ?_
    rw [bond_mix, L2_mix, lft3, rgt3, rgt3, rgt3]
    simp only [LJ, rgt_mix, ← hco]
    split_ifs <;> ring
  segL s hs σ hσ k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.segL s hs σ hσ k hk) (B.segL s hs σ hσ k hk) fun x y => ?_
    rw [rgt_mix, rgt_mix, rgt_mix, lft_mix]; split_ifs <;> ring
  left := by
    have δ0 : 0 ≤ t*(1-t)*(e₂-e₁)^2 := mul_nonneg (mul_nonneg t0 (by linarith)) (sq_nonneg _)
    have ab : (0:ℝ) < (a:ℝ)+b := by positivity
    have : 0 ≤ t*(1-t)*(e₂-e₁)^2 * (1/((a:ℝ)+b)) := by positivity
    refine Psd_mix4 (s := 1-t) (t := t) (m := h*(D - t*(1-t)*(e₂-e₁)^2)) (r := 0) (by linarith) t0 (mul_nonneg (by positivity) (by linarith)) le_rfl
      A.left B.left (Psd_one _) fun x y => ?_
    have s : ∑ i ∈ Icc 1 (h-1), bond (1+((1-t)*e₁+t*e₂)) i x y = (1-t) * ∑ i ∈ Icc 1 (h-1), bond (1+e₁) i x y +
        t * ∑ i ∈ Icc 1 (h-1), bond (1+e₂) i x y - (h-1)*(t*(1-t)*(e₂-e₁)^2 * one x y) := by
      simp only [bond_mix, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]
      rw [show h-1+1-1 = h-1 by omega, Nat.cast_sub h1]; push_cast; ring
    rw [s]; ring
  levL k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levL k hk) (B.levL k hk) fun x y => ?_
    rw [rgt_mix]; ring
  right := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 A.right B.right fun x y => ?_
    ring
  levR k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levR k hk) (B.levR k hk) fun x y => ?_
    rw [lft_mix]; ring

/-- The same for the hard right end. -/
def HardCert.mix {A : RampCert h K kc a b e₁ E₁ d₁ c₁ r₁} {B : RampCert h K kc a b e₂ E₂ d₂ c₂ r₂} {q₁ q₂ : ℝ} (X : HardCert A q₁) (Y : HardCert B q₂)
    (h1 : 1 ≤ h) (ha : 0 < a) (hb : 0 < b) {t D : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hD : t*(1-t)*(e₂-e₁)^2*(1+1/((a:ℝ)+b)) ≤ D) :
    HardCert (A.mix B h1 ha hb t0 t1 hD) ((1-t)*q₁+t*q₂+(h+2)*D) where
  X k x y := (1-t) * X.X k x y + t * Y.X k x y
  X0 := by simp only [X.X0, Y.X0]; funext x y; ring
  right := by
    have δ0 : 0 ≤ t*(1-t)*(e₂-e₁)^2 := mul_nonneg (mul_nonneg t0 (by linarith)) (sq_nonneg _)
    have ab : (0:ℝ) < (a:ℝ)+b := by positivity
    have : 0 ≤ t*(1-t)*(e₂-e₁)^2 * (1/((a:ℝ)+b)) := by positivity
    refine Psd_mix4 (s := 1-t) (t := t) (m := 2*(D - t*(1-t)*(e₂-e₁)^2)) (r := 0) (by linarith) t0 (by linarith) le_rfl X.right Y.right (Psd_one _) fun x y => ?_
    show _ + last _ h x y - ((1-t) * A.S 0 x y + t * B.S 0 x y + h*D * one x y) - _ = _
    rw [last_mix]; ring
  lev k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (X.lev k hk) (Y.lev k hk) fun x y => ?_
    show lft _ x y + ((1-t) * A.P 0 k x y + t * B.P 0 k x y) - _ = _
    rw [lft_mix]; ring
  short k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (X.short k hk) (Y.short k hk) fun x y => ?_
    show ((1-t) * A.CL k x y + t * B.CL k x y) + _ = _
    ring

end
end Theory.KitaevCut.Window

