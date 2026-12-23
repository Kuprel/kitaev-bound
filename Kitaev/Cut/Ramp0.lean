import Kitaev.Cut.Base

/-! The decision of the base step: twice an arctangent, written with rational functions.
`X = l (y' - a₀)`, `y'` is `y` moved into `[a₁, a₂]`; the decision is the point at twice the angle between `X` and `x₁`. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Ramp0
open Finset
noncomputable section

/-- Sine and cosine of `2 (arctan X - arctan x)`. -/
def sn (x X : ℝ) : ℝ := 2*(X-x)*(1+X*x)/((1+X^2)*(1+x^2))
def cs (x X : ℝ) : ℝ := ((1+X*x)^2-(X-x)^2)/((1+X^2)*(1+x^2))

theorem circ (x X : ℝ) : sn x X^2 + cs x X^2 = 1 := by
  have h1 : (0:ℝ) < 1+X^2 := by positivity
  have h2 : (0:ℝ) < 1+x^2 := by positivity
  rw [sn, cs, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]; ring

theorem chord (x X Y : ℝ) : (sn x X - sn x Y)^2 + (cs x X - cs x Y)^2 = 4*(X-Y)^2/((1+X^2)*(1+Y^2)) := by
  have h1 : (0:ℝ) < 1+X^2 := by positivity
  have h2 : (0:ℝ) < 1+x^2 := by positivity
  have h3 : (0:ℝ) < 1+Y^2 := by positivity
  rw [sn, sn, cs, cs]
  field_simp
  ring

/-- Monotone up to the top of the ramp. -/
theorem sn_mono {x X Y : ℝ} (hx : 0 ≤ x) (h1 : x ≤ X) (h : X ≤ Y) (hc : 0 ≤ cs x Y) : sn x X ≤ sn x Y := by
  have h1' : (0:ℝ) < 1+X^2 := by positivity
  have h2 : (0:ℝ) < 1+x^2 := by positivity
  have h3 : (0:ℝ) < 1+Y^2 := by positivity
  have c : (Y-x)^2 ≤ (1+Y*x)^2 := by
    rw [cs, le_div_iff₀ (by positivity), zero_mul] at hc; linarith
  have X0 : 0 ≤ X := hx.trans h1
  have Y0 : 0 ≤ Y := X0.trans h
  have c' : Y-x ≤ 1+Y*x := (pow_le_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero).1 c
  have d : X-x ≤ 1+X*x := by nlinarith
  rw [sn, sn, div_le_div_iff₀ (by positivity) (by positivity)]
  have e : 2*(Y-x)*(1+Y*x)*((1+X^2)*(1+x^2)) - 2*(X-x)*(1+X*x)*((1+Y^2)*(1+x^2)) =
      2*(1+x^2)*(Y-X)*((1+X*x)*(1+Y*x) - (X-x)*(Y-x)) := by ring
  have f : (X-x)*(Y-x) ≤ (1+X*x)*(1+Y*x) := mul_le_mul d c' (by linarith) (by positivity)
  have : 0 ≤ 2*(1+x^2)*(Y-X)*((1+X*x)*(1+Y*x) - (X-x)*(Y-x)) := mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  linarith

/-- The data: `a₀ ≤ a₁ ≤ a₂`, slope `l`; the second envelope starts at `tu` with slope `lu`. -/
structure Par where
  (a₀ a₁ a₂ l tu lu mu : ℝ)
  h01 : a₀ ≤ a₁
  h0 : 0 ≤ a₁
  h12 : a₁ ≤ a₂
  hl : 0 ≤ l
  hu : 0 ≤ lu
  hm : 0 ≤ mu
  /-- The decision ends at the top. -/
  top : 0 ≤ cs (l*(a₁-a₀)) (l*(a₂-a₀))

namespace Par
variable (P : Par)
def x₁ : ℝ := P.l*(P.a₁-P.a₀)
def cl (y : ℝ) : ℝ := max P.a₁ (min P.a₂ y)
def X (y : ℝ) : ℝ := P.l*(P.cl y-P.a₀)
def U (y : ℝ) : ℝ := P.lu*max (y-P.tu) 0
def s (y : ℝ) : ℝ := sn P.x₁ (P.X y)
def c (y : ℝ) : ℝ := cs P.x₁ (P.X y)

theorem cl_mem (y : ℝ) : P.a₁ ≤ P.cl y ∧ P.cl y ≤ P.a₂ := ⟨le_max_left _ _, max_le P.h12 (min_le_left _ _)⟩
theorem cl_mono {y z : ℝ} (h : y ≤ z) : P.cl y ≤ P.cl z := max_le_max_left _ (min_le_min_left _ h)
theorem cl_lip (y z : ℝ) : (P.cl y - P.cl z)^2 ≤ (y-z)^2 := by
  apply sq_le_sq.2
  rw [cl, cl, max_comm P.a₁, max_comm P.a₁]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have := abs_min_sub_min_le_max P.a₂ y P.a₂ z
  simpa using this
theorem x0 : 0 ≤ P.x₁ := mul_nonneg P.hl (by linarith [P.h01])
theorem X_mono {y z : ℝ} (h : y ≤ z) : P.X y ≤ P.X z := mul_le_mul_of_nonneg_left (by linarith [P.cl_mono h]) P.hl
theorem X_ge (y : ℝ) : P.x₁ ≤ P.X y := mul_le_mul_of_nonneg_left (by linarith [(P.cl_mem y).1]) P.hl
theorem U_mono {y z : ℝ} (h : y ≤ z) : P.U y ≤ P.U z := mul_le_mul_of_nonneg_left (max_le_max_right _ (by linarith)) P.hu
theorem U0 (y : ℝ) : 0 ≤ P.U y := mul_nonneg P.hu (le_max_right _ _)

theorem c0 (y : ℝ) : 0 ≤ P.c y := by
  -- the cosine decreases, at the end it is nonnegative
  have a := P.X_ge y
  have b : P.X y ≤ P.l*(P.a₂-P.a₀) := mul_le_mul_of_nonneg_left (by linarith [(P.cl_mem y).2]) P.hl
  have t := P.top
  have x0 := P.x0
  change 0 ≤ cs P.x₁ (P.l*(P.a₂-P.a₀)) at t
  generalize P.l*(P.a₂-P.a₀) = Y at *
  rw [cs, le_div_iff₀ (by positivity), zero_mul] at t
  have X0 : 0 ≤ P.X y := x0.trans a
  have Y0 : 0 ≤ Y := X0.trans b
  have t' : Y-P.x₁ ≤ 1+Y*P.x₁ := (pow_le_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero).1 (by linarith)
  have d : P.X y-P.x₁ ≤ 1+P.X y*P.x₁ := by nlinarith
  rw [c, cs]
  refine div_nonneg ?_ (by positivity)
  have := pow_le_pow_left₀ (by linarith) d 2
  linarith

theorem s_mono {y z : ℝ} (h : y ≤ z) : P.s y ≤ P.s z := sn_mono P.x0 (P.X_ge y) (P.X_mono h) (P.c0 z)
theorem s0 (y : ℝ) : 0 ≤ P.s y := by
  have a := P.X_ge y
  have x0 := P.x0
  have X0 : 0 ≤ P.X y := x0.trans a
  exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)
theorem s00 : P.s 0 = 0 := by
  have : P.X 0 = P.x₁ := by
    rw [X, cl, max_eq_left (min_le_of_right_le P.h0)]; rfl
  rw [s, this, sn]; simp

/-- First family: the squares are `cos⁴, 2 sin² cos², sin⁴`. -/
def f (i : Fin 3) (y : ℝ) : ℝ := (![1, √2 * P.X y, P.X y^2] i) / (1+P.X y^2)
/-- Second family: cosine and sine. -/
def g (i : Fin 2) (y : ℝ) : ℝ := (![1, P.U y] i) / √(1+P.U y^2)

theorem f1 (y : ℝ) : ∑ i, P.f i y^2 = 1 := by
  have h : (0:ℝ) < 1+P.X y^2 := by positivity
  simp only [f, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]; ring

theorem f2 (y z : ℝ) : ∑ i, (P.f i y - P.f i z)^2 ≤ 2*P.l^2 * (y-z)^2 := by
  have h1 : (0:ℝ) < 1+P.X y^2 := by positivity
  have h2 : (0:ℝ) < 1+P.X z^2 := by positivity
  have r := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have e : ∑ i, (P.f i y - P.f i z)^2 = 2*(P.X y-P.X z)^2/((1+P.X y^2)*(1+P.X z^2)) := by
    simp only [f, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    generalize P.X y = A at *
    generalize P.X z = B at *
    have : (√2*A/(1+A^2) - √2*B/(1+B^2))^2 = √2^2*(A/(1+A^2) - B/(1+B^2))^2 := by ring
    rw [this, r]
    field_simp
    ring
  have l : (P.X y - P.X z)^2 ≤ P.l^2 * (y-z)^2 := by
    rw [X, X, show P.l*(P.cl y-P.a₀) - P.l*(P.cl z-P.a₀) = P.l*(P.cl y - P.cl z) by ring, mul_pow]
    exact mul_le_mul_of_nonneg_left (P.cl_lip y z) (sq_nonneg _)
  rw [e, div_le_iff₀ (by positivity)]
  have q : 1 ≤ (1+P.X y^2)*(1+P.X z^2) := by nlinarith [mul_nonneg (sq_nonneg (P.X y)) (sq_nonneg (P.X z)), sq_nonneg (P.X y), sq_nonneg (P.X z)]
  have q' : 0 ≤ 2*P.l^2*(y-z)^2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left q q']

theorem g1 (y : ℝ) : ∑ i, P.g i y^2 = 1 := by
  have h : (0:ℝ) < 1+P.U y^2 := by positivity
  simp only [g, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt h.le, div_eq_one_iff_eq h.ne']; ring

theorem g2 (y z : ℝ) : ∑ i, (P.g i y - P.g i z)^2 ≤ 2*P.lu^2 * (y-z)^2 := by
  have h1 : (0:ℝ) < 1+P.U y^2 := by positivity
  have h2 : (0:ℝ) < 1+P.U z^2 := by positivity
  have r1 := Real.sq_sqrt h1.le
  have r2 := Real.sq_sqrt h2.le
  have p1 := Real.sqrt_pos.2 h1
  have p2 := Real.sqrt_pos.2 h2
  have l : (P.U y - P.U z)^2 ≤ P.lu^2 * (y-z)^2 := by
    rw [U, U, ← mul_sub, mul_pow]
    refine mul_le_mul_of_nonneg_left (sq_le_sq.2 ?_) (sq_nonneg _)
    refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
    congr 1; ring
  have e : ∑ i, (P.g i y - P.g i z)^2 = 2 - 2*(1+P.U y*P.U z)/(√(1+P.U y^2)*√(1+P.U z^2)) := by
    simp only [g, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have q : ∀ a b : ℝ, (1/a - 1/b)^2 + (P.U y/a - P.U z/b)^2 = (1+P.U y^2)/a^2 + (1+P.U z^2)/b^2 - 2*(1+P.U y*P.U z)/(a*b) := fun a b => by
      ring
    rw [q, r1, r2, div_self h1.ne', div_self h2.ne']; ring
  -- `1 - cos ≤ tan²`-type bound
  have U1 := P.U0 y
  have U2 := P.U0 z
  set A := P.U y
  set B := P.U z
  have k : 1 - (1+A*B)/(√(1+A^2)*√(1+B^2)) ≤ (A-B)^2 := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    have w : √(1+A^2)*√(1+B^2) ≤ 1 + (A^2+B^2)/2 := by nlinarith [sq_nonneg (√(1+A^2)-√(1+B^2))]
    have w1 : 1 ≤ √(1+A^2)*√(1+B^2) := by
      have a1 : 1 ≤ √(1+A^2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg A])
      have a2 : 1 ≤ √(1+B^2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg B])
      exact one_le_mul_of_one_le_of_one_le a1 a2
    nlinarith [mul_nonneg (sq_nonneg (A-B)) (by linarith : 0 ≤ √(1+A^2)*√(1+B^2) - 1), sq_nonneg (A-B)]
  rw [e]
  have : 2*(1+A*B)/(√(1+A^2)*√(1+B^2)) = 2*((1+A*B)/(√(1+A^2)*√(1+B^2))) := by ring
  rw [this]
  linarith

theorem f_nn (y : ℝ) : 0 ≤ P.f 0 y := div_nonneg (by simp) (by positivity)
theorem g_nn (y : ℝ) : 0 ≤ P.g 0 y := div_nonneg (by simp) (Real.sqrt_nonneg _)

theorem e1 (y z : ℝ) : (P.s y - P.s z)^2 + (P.c y - P.c z)^2 ≤ (2*P.l * P.f 0 y) * (2*P.l * P.f 0 z) * (y-z)^2 := by
  have h1 : (0:ℝ) < 1+P.X y^2 := by positivity
  have h2 : (0:ℝ) < 1+P.X z^2 := by positivity
  rw [s, s, c, c, chord]
  have : (2*P.l * P.f 0 y) * (2*P.l * P.f 0 z) * (y-z)^2 = 4*(P.l^2*(y-z)^2)/((1+P.X y^2)*(1+P.X z^2)) := by
    simp only [f, Matrix.cons_val_zero]; field_simp; ring
  rw [this]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
  rw [X, X, show P.l*(P.cl y-P.a₀) - P.l*(P.cl z-P.a₀) = P.l*(P.cl y - P.cl z) by ring, mul_pow]
  exact mul_le_mul_of_nonneg_left (P.cl_lip y z) (sq_nonneg _)

theorem g_sq (y : ℝ) : (√P.mu * P.g 0 y)^2 = P.mu/(1+P.U y^2) := by
  have h : (0:ℝ) < 1+P.U y^2 := by positivity
  simp only [g, Matrix.cons_val_zero]
  rw [mul_pow, div_pow, Real.sq_sqrt P.hm, Real.sq_sqrt h.le]; ring
theorem f_sq (y : ℝ) : (2*P.l * P.f 0 y)^2 = 4*P.l^2/(1+P.X y^2)^2 := by
  simp only [f, Matrix.cons_val_zero]; rw [mul_one_div, div_pow]; ring
end Par

end
end Theory.KitaevCut.Ramp0
