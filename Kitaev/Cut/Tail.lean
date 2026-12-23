import Mathlib

/-! The refinement step above the last table and its two constants. -/

namespace Theory.KitaevCut.Tail
open Real
noncomputable section

/-- One-sided square. -/
def φ (x : ℝ) : ℝ := max x 0 ^ 2

theorem φ_pos {x : ℝ} (h : 0 ≤ x) : φ x = x ^ 2 := by rw [φ, max_eq_left h]
theorem φ_neg {x : ℝ} (h : x ≤ 0) : φ x = 0 := by rw [φ, max_eq_right h]; norm_num
theorem φ_nonneg (x : ℝ) : 0 ≤ φ x := sq_nonneg _

/-- One refinement for `z = x₂ - max X 0 ≥ 0`: the weight of the new pair is `q ≤ 1/2`. -/
theorem refine_pos {a b q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1/2) (h : max ((a+b)/2) 0 ≤ b) :
    (1-q) * (φ a + φ (-b)) + q * φ b ≤ φ ((a+b)/2) + 2*q*(b - max ((a+b)/2) 0)^2 := by
  have hb : 0 ≤ b := le_trans (le_max_right _ _) h
  rw [φ_neg (by linarith : -b ≤ 0), φ_pos hb, add_zero]
  rcases le_total 0 ((a+b)/2) with hX | hX
  · rw [max_eq_left hX] at h ⊢
    rw [φ_pos hX]
    rcases le_total 0 a with ha | ha
    · rw [φ_pos ha]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1-2*q) (mul_nonneg ha (by linarith : (0:ℝ) ≤ b-a))]
    · rw [φ_neg ha]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1-2*q) (sq_nonneg ((a+b)/2)), mul_nonneg q0 (sq_nonneg a)]
  · rw [max_eq_right hX, φ_neg hX, φ_neg (by linarith : a ≤ 0), sub_zero]
    nlinarith [mul_nonneg q0 (sq_nonneg b)]

/-- One refinement for `z ≤ 0`. -/
theorem refine_neg {a b q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1/2) (h : b ≤ max ((a+b)/2) 0) :
    q * (φ a + φ (-b)) + (1-q) * φ b ≤ φ ((a+b)/2) + 2*q*(b - max ((a+b)/2) 0)^2 := by
  rcases le_total 0 ((a+b)/2) with hX | hX
  · rw [max_eq_left hX] at h ⊢
    have ha : 0 ≤ a := by linarith
    rw [φ_pos hX, φ_pos ha]
    rcases le_total 0 b with hb | hb
    · rw [φ_pos hb, φ_neg (by linarith : -b ≤ 0)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1-2*q) (mul_nonneg hb (by linarith : (0:ℝ) ≤ a-b))]
    · rw [φ_neg hb, φ_pos (by linarith : 0 ≤ -b)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1-2*q) (sq_nonneg ((a+b)/2))]
  · rw [max_eq_right hX] at h ⊢
    rw [φ_neg hX, φ_neg h, φ_pos (by linarith : 0 ≤ -b), sub_zero]
    have : φ a ≤ b^2 := by
      rcases le_total 0 a with ha | ha
      · rw [φ_pos ha]; nlinarith
      · rw [φ_neg ha]; positivity
    nlinarith [mul_le_mul_of_nonneg_left this q0]

/-- The angle of the decision. -/
def θ (w z : ℝ) : ℝ := π/4 * (1 + max (-1) (min 1 (z/w)))

theorem θ_lip {w : ℝ} (hw : 0 < w) (x y : ℝ) : |θ w x - θ w y| ≤ π/(4*w) * |x - y| := by
  have h : |max (-1) (min 1 (x/w)) - max (-1) (min 1 (y/w))| ≤ |x/w - y/w| :=
    by
      rw [max_comm (-1), max_comm (-1)]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have := abs_min_sub_min_le_max 1 (x/w) 1 (y/w)
      simpa using this
  have e : θ w x - θ w y = π/4 * (max (-1) (min 1 (x/w)) - max (-1) (min 1 (y/w))) := by rw [θ, θ]; ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < π/4)]
  calc _ ≤ π/4 * |x/w - y/w| := by gcongr
    _ = _ := by rw [← sub_div, abs_div, abs_of_pos hw]; field_simp

/-- The change of the pair of weights is at most the change of the angle. -/
theorem chord_le (s t : ℝ) : (sin s - sin t)^2 + (cos s - cos t)^2 ≤ (s-t)^2 := by
  have h := one_sub_sq_div_two_le_cos (x := s-t)
  rw [cos_sub] at h
  nlinarith [sin_sq_add_cos_sq s, sin_sq_add_cos_sq t]

theorem defect {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : u^2 * (1 - sin (π/2*u)) ≤ π^2/128 := by
  have a : 1 - sin (π/2*u) ≤ (π/2*(1-u))^2/2 := by
    have h := one_sub_sq_div_two_le_cos (x := π/2*(1-u))
    rw [show π/2*(1-u) = π/2 - π/2*u by ring, cos_pi_div_two_sub] at h
    rw [show π/2*(1-u) = π/2 - π/2*u by ring]; linarith
  have b : (u*(1-u))^2 ≤ (1/4)^2 := by
    apply pow_le_pow_left₀ (mul_nonneg h0 (by linarith)); nlinarith [sq_nonneg (u-1/2)]
  calc u^2 * (1 - sin (π/2*u)) ≤ u^2 * ((π/2*(1-u))^2/2) := by gcongr
    _ = π^2/8 * (u*(1-u))^2 := by ring
    _ ≤ π^2/8 * (1/4)^2 := by gcongr
    _ = _ := by ring

/-- **The refinement step**: with weight `sin² θ` on the outer pairs and `cos² θ` on the new pair,
the one-sided squares grow by at most `π²/128 w²`. -/
theorem step {w : ℝ} (hw : 0 < w) (a b : ℝ) :
    sin (θ w (b - max ((a+b)/2) 0))^2 * (φ a + φ (-b)) + cos (θ w (b - max ((a+b)/2) 0))^2 * φ b ≤
      φ ((a+b)/2) + π^2/128 * w^2 := by
  set z := b - max ((a+b)/2) 0 with hz
  have dbl : ∀ t : ℝ, sin (π/4*(1+t))^2 = (1 + sin (π/2*t))/2 := fun t => by
    rw [sin_sq, cos_sq, show 2*(π/4*(1+t)) = π/2*t + π/2 by ring, cos_add_pi_div_two]; ring
  have cs := cos_sq' (θ w z)
  rcases le_total 0 z with h | h
  · set u := min 1 (z/w) with hu
    have u0 : 0 ≤ u := le_min zero_le_one (by positivity)
    have u1 : u ≤ 1 := min_le_left _ _
    have s0 : 0 ≤ sin (π/2*u) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
    have e : sin (θ w z)^2 = 1 - (1 - sin (π/2*u))/2 := by
      rw [θ, ← hu, max_eq_right (by linarith), dbl]; ring
    have key := refine_pos (a := a) (b := b) (q := (1 - sin (π/2*u))/2) (by linarith [sin_le_one (π/2*u)])
      (by linarith) (by linarith)
    have d : (1 - sin (π/2*u)) * z^2 ≤ π^2/128*w^2 := by
      rcases le_total (z/w) 1 with k | k
      · have : z = u*w := by rw [hu, min_eq_right k]; field_simp
        calc _ = (u^2*(1 - sin (π/2*u)))*w^2 := by rw [this]; ring
          _ ≤ _ := by gcongr; exact defect u0 u1
      · rw [hu, min_eq_left k, mul_one, sin_pi_div_two]; simp; positivity
    rw [cs, e]; rw [← hz] at key; linarith
  · set u := min 1 (-z/w) with hu
    have u0 : 0 ≤ u := le_min zero_le_one (div_nonneg (by linarith) hw.le)
    have u1 : u ≤ 1 := min_le_left _ _
    have s0 : 0 ≤ sin (π/2*u) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
    have c : max (-1) (min 1 (z/w)) = -u := by
      rw [min_eq_right ((div_nonpos_of_nonpos_of_nonneg h hw.le).trans zero_le_one), hu, neg_div,
        ← max_neg_neg, neg_neg]
    have e : sin (θ w z)^2 = (1 - sin (π/2*u))/2 := by rw [θ, c, dbl, mul_neg, sin_neg]; ring
    have key := refine_neg (a := a) (b := b) (q := (1 - sin (π/2*u))/2) (by linarith [sin_le_one (π/2*u)])
      (by linarith) (by linarith)
    have d : (1 - sin (π/2*u)) * z^2 ≤ π^2/128*w^2 := by
      rcases le_total (-z/w) 1 with k | k
      · have : z = -(u*w) := by rw [hu, min_eq_right k]; field_simp
        calc _ = (u^2*(1 - sin (π/2*u)))*w^2 := by rw [this]; ring
          _ ≤ _ := by gcongr; exact defect u0 u1
      · rw [hu, min_eq_left k, mul_one, sin_pi_div_two]; simp; positivity
    rw [cs, e]; rw [← hz] at key; linarith

end
end Theory.KitaevCut.Tail
