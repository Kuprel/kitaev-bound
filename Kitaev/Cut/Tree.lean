import Kitaev.Cut.Local
import Kitaev.Cut.Tail

/-! One step of the tree: two adjacent pairs and the pair between them give the pair of double blocks. -/

namespace Theory.KitaevCut
open Finset Real
noncomputable section
namespace Form
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

/-- Squared change of one function. -/
def var (y : X → ℝ) (k : K) (x : X) : ℝ := (y x - y (F.σ k x)) ^ 2

/-- The three weights of two decisions `a`, `b`. -/
def wt (a b : X → ℝ) : Fin 3 → X → ℝ := ![fun x => sin (a x), fun x => cos (a x) * sin (b x), fun x => cos (a x) * cos (b x)]

omit [Fintype X] in
theorem wt_sq (a b : X → ℝ) (x : X) : ∑ c, wt a b c x ^ 2 = 1 := by
  simp only [wt, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have := sin_sq_add_cos_sq (a x)
  have := sin_sq_add_cos_sq (b x)
  nlinarith

theorem wt_dist {a b : X → ℝ} (ha : ∀ x, 0 ≤ a x ∧ a x ≤ π/2) (k : K) (x : X) :
    F.dist (wt a b) k x ≤ F.var a k x + F.var b k x := by
  simp only [dist, var, wt, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set a' := a (F.σ k x)
  set b' := b (F.σ k x)
  have h1 := Tail.chord_le (a x) a'
  have h2 := Tail.chord_le (b x) b'
  have c0 : 0 ≤ cos (a x) := cos_nonneg_of_mem_Icc ⟨by linarith [(ha x).1, pi_pos], (ha x).2⟩
  have c1 : 0 ≤ cos a' := cos_nonneg_of_mem_Icc ⟨by linarith [(ha (F.σ k x)).1, pi_pos], (ha _).2⟩
  have cc : cos (a x) * cos a' ≤ 1 := mul_le_one₀ (cos_le_one _) c1 (cos_le_one _)
  have e : (sin (a x) - sin a')^2 + (cos (a x) * sin (b x) - cos a' * sin b')^2 +
      (cos (a x) * cos (b x) - cos a' * cos b')^2 = (sin (a x) - sin a')^2 + (cos (a x) - cos a')^2 +
        cos (a x) * cos a' * ((sin (b x) - sin b')^2 + (cos (b x) - cos b')^2) := by
    have p := sin_sq_add_cos_sq (b x)
    have q := sin_sq_add_cos_sq b'
    linear_combination (cos (a x)^2 - cos (a x) * cos a') * p + (cos a'^2 - cos (a x) * cos a') * q
  rw [e]
  have : cos (a x) * cos a' * ((sin (b x) - sin b')^2 + (cos (b x) - cos b')^2) ≤ 1 * (b x - b')^2 :=
    mul_le_mul cc h2 (by positivity) zero_le_one
  linarith

/-- Two decisions with noise bounds: local lower bounds of the three pairs give one for `ψ`. -/
theorem tree {a b : X → ℝ} (ha : ∀ x, 0 ≤ a x ∧ a x ≤ π/2) (hb : ∀ x, 0 ≤ b x ∧ b x ≤ π/2)
    {V₀ V₁ V₂ : X → ℝ} (h₀ : ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) → ∑ x, V₀ x * ψ x ^ 2 ≤ F.E ψ)
    (h₁ : ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) → ∑ x, V₁ x * ψ x ^ 2 ≤ F.E ψ)
    (h₂ : ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) → ∑ x, V₂ x * ψ x ^ 2 ≤ F.E ψ) {ψ : X → ℝ} (hψ : ∀ x, 0 ≤ ψ x) :
    ∑ x, (sin (a x)^2 * V₀ x + cos (a x)^2 * (sin (b x)^2 * V₁ x + cos (b x)^2 * V₂ x)) * ψ x ^ 2 ≤
      F.E ψ + F.N (F.var a) ψ + F.N (F.var b) ψ := by
  have sa : ∀ x, 0 ≤ sin (a x) := fun x => sin_nonneg_of_nonneg_of_le_pi (ha x).1 (by linarith [(ha x).2, pi_pos])
  have sb : ∀ x, 0 ≤ sin (b x) := fun x => sin_nonneg_of_nonneg_of_le_pi (hb x).1 (by linarith [(hb x).2, pi_pos])
  have ca : ∀ x, 0 ≤ cos (a x) := fun x => cos_nonneg_of_mem_Icc ⟨by linarith [(ha x).1, pi_pos], (ha x).2⟩
  have cb : ∀ x, 0 ≤ cos (b x) := fun x => cos_nonneg_of_mem_Icc ⟨by linarith [(hb x).1, pi_pos], (hb x).2⟩
  have g := F.glue (wt a b) (wt_sq a b) ![V₀, V₁, V₂] ψ (by
    intro c
    fin_cases c
    · exact h₀ _ fun x => mul_nonneg (sa x) (hψ x)
    · exact h₁ _ fun x => mul_nonneg (mul_nonneg (ca x) (sb x)) (hψ x)
    · exact h₂ _ fun x => mul_nonneg (mul_nonneg (ca x) (cb x)) (hψ x))
  have n := F.N_mono (fun k x => F.wt_dist (b := b) ha k x) hψ
  rw [N_add] at n
  refine le_trans (le_of_eq ?_) (g.trans (by linarith))
  refine sum_congr rfl fun x _ => ?_
  simp only [wt, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end Form

namespace Tail

/-- The coordinate of a decision: the inner content against the mean of both. -/
def crd (o i : ℝ) : ℝ := i - max ((o+i)/2) 0

theorem crd_change {o i o' i' : ℝ} (h : o = o' ∨ i = i') :
    (crd o i - crd o' i')^2 ≤ (i-i')^2 + (o-o')^2/4 := by
  have key : ∀ u v : ℝ, |max u 0 - max v 0| ≤ |u - v| := fun u v => abs_max_sub_max_le_abs _ _ _
  have mono : ∀ u v : ℝ, u ≤ v → max u 0 ≤ max v 0 := fun u v h => max_le_max_right 0 h
  rcases h with rfl | rfl
  · have k := key ((o+i)/2) ((o+i')/2)
    rw [show (o+i)/2 - (o+i')/2 = (i-i')/2 by ring, abs_div, abs_two] at k
    have : |crd o i - crd o i'| ≤ |i - i'| := by
      rw [crd, crd]
      rcases le_total i i' with h | h
      · have m := mono ((o+i)/2) ((o+i')/2) (by linarith)
        rw [abs_of_nonpos (by linarith : i-i' ≤ 0)] at k ⊢
        rw [abs_of_nonpos (by linarith)] at k
        rw [abs_le]; constructor <;> linarith
      · have m := mono ((o+i')/2) ((o+i)/2) (by linarith)
        rw [abs_of_nonneg (by linarith : 0 ≤ i-i')] at k ⊢
        rw [abs_of_nonneg (by linarith)] at k
        rw [abs_le]; constructor <;> linarith
    have := sq_le_sq' (by linarith [abs_nonneg (crd o i - crd o i'), abs_nonneg (i-i')]) this
    rw [sq_abs, sq_abs] at this; simpa using this
  · have k := key ((o+i)/2) ((o'+i)/2)
    rw [show (o+i)/2 - (o'+i)/2 = (o-o')/2 by ring] at k
    have e : crd o i - crd o' i = -(max ((o+i)/2) 0 - max ((o'+i)/2) 0) := by rw [crd, crd]; ring
    have := sq_le_sq' (by linarith [abs_nonneg (max ((o+i)/2) 0 - max ((o'+i)/2) 0), abs_nonneg ((o-o')/2)]) k
    rw [sq_abs, sq_abs] at this
    rw [e, neg_sq]; linarith [this, show ((o-o')/2)^2 = (o-o')^2/4 by ring]

theorem θ_mem (w z : ℝ) : 0 ≤ θ w z ∧ θ w z ≤ π/2 := by
  have h1 : -1 ≤ max (-1) (min 1 (z/w)) := le_max_left _ _
  have h2 : max (-1) (min 1 (z/w)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  constructor <;> rw [θ] <;> nlinarith [pi_pos]

variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

/-- Noise of one decision. -/
theorem noise {o i : X → ℝ} (hd : ∀ k x, o x = o (F.σ k x) ∨ i x = i (F.σ k x)) {w κ γ : ℝ} (hw : 0 < w)
    {ψ : X → ℝ} (hψ : ∀ x, 0 ≤ ψ x) (ho : F.N (F.var o) ψ ≤ κ * ∑ x, ψ x ^ 2 + γ * F.E ψ)
    (hi : F.N (F.var i) ψ ≤ κ * ∑ x, ψ x ^ 2 + γ * F.E ψ) :
    F.N (F.var fun x => θ w (crd (o x) (i x))) ψ ≤ (π/(4*w))^2 * (5/4) * (κ * ∑ x, ψ x ^ 2 + γ * F.E ψ) := by
  have m := F.N_mono (m := F.var fun x => θ w (crd (o x) (i x)))
    (m' := fun k x => (π/(4*w))^2 * (F.var i k x + 1/4 * F.var o k x)) (by
      intro k x
      have l := θ_lip hw (crd (o x) (i x)) (crd (o (F.σ k x)) (i (F.σ k x)))
      have c := crd_change (hd k x)
      have := pow_le_pow_left₀ (abs_nonneg _) l 2
      rw [sq_abs, mul_pow, sq_abs] at this
      refine this.trans ?_
      have := mul_le_mul_of_nonneg_left c (sq_nonneg (π/(4*w)))
      simp only [Form.var]; linarith) hψ
  rw [F.N_smul, F.N_add, F.N_smul] at m
  have := mul_le_mul_of_nonneg_left (by linarith : F.N (F.var i) ψ + 1/4 * F.N (F.var o) ψ ≤
    5/4 * (κ * ∑ x, ψ x ^ 2 + γ * F.E ψ)) (sq_nonneg (π/(4*w)))
  linarith

/-- **One level of the tail.** -/
theorem level {l₁ l₂ r₁ r₂ : X → ℝ} (dl : ∀ k x, l₁ x = l₁ (F.σ k x) ∨ l₂ x = l₂ (F.σ k x))
    (dr : ∀ k x, r₂ x = r₂ (F.σ k x) ∨ r₁ x = r₁ (F.σ k x)) {c μ t w κ γ : ℝ} (hw : 0 < w) (hμ : 0 ≤ μ)
    (hA : ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) → ∑ x, (c - μ * (φ (t - l₁ x) + φ (l₂ x - t))) * ψ x ^ 2 ≤ F.E ψ)
    (hC : ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) → ∑ x, (c - μ * (φ (t - r₁ x) + φ (r₂ x - t))) * ψ x ^ 2 ≤ F.E ψ)
    (hB : ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) → ∑ x, (c - μ * (φ (t - l₂ x) + φ (r₁ x - t))) * ψ x ^ 2 ≤ F.E ψ)
    (hn : ∀ y ∈ [l₁, l₂, r₁, r₂], ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) →
      F.N (F.var y) ψ ≤ κ * ∑ x, ψ x ^ 2 + γ * F.E ψ) {ψ : X → ℝ} (hψ : ∀ x, 0 ≤ ψ x) :
    ∑ x, (c - μ * (π^2/64 * w^2) - 5/2 * (π/(4*w))^2 * κ -
      μ * (φ (t - (l₁ x + l₂ x)/2) + φ ((r₁ x + r₂ x)/2 - t))) * ψ x ^ 2 ≤
        (1 + 5/2 * (π/(4*w))^2 * γ) * F.E ψ := by
  have dl' : ∀ k x, t - l₁ x = t - l₁ (F.σ k x) ∨ t - l₂ x = t - l₂ (F.σ k x) := fun k x => by
    rcases dl k x with h | h
    · exact Or.inl (by rw [← h])
    · exact Or.inr (by rw [← h])
  have dr' : ∀ k x, r₂ x - t = r₂ (F.σ k x) - t ∨ r₁ x - t = r₁ (F.σ k x) - t := fun k x => by
    rcases dr k x with h | h
    · exact Or.inl (by rw [← h])
    · exact Or.inr (by rw [← h])
  have v1 : ∀ y : X → ℝ, F.var (fun x => t - y x) = F.var y := fun y => by
    ext k x; simp only [Form.var]; ring
  have v2 : ∀ y : X → ℝ, F.var (fun x => y x - t) = F.var y := fun y => by
    ext k x; simp only [Form.var]; ring
  have nl := noise F dl' hw hψ (by rw [v1]; exact hn _ (by simp) ψ hψ) (by rw [v1]; exact hn _ (by simp) ψ hψ)
  have nr := noise F dr' hw hψ (by rw [v2]; exact hn _ (by simp) ψ hψ) (by rw [v2]; exact hn _ (by simp) ψ hψ)
  have tr := F.tree (a := fun x => θ w (crd (t - l₁ x) (t - l₂ x))) (b := fun x => θ w (crd (r₂ x - t) (r₁ x - t)))
    (fun x => θ_mem _ _) (fun x => θ_mem _ _) hA hC hB hψ
  have pt : ∀ x, c - μ * (π^2/64 * w^2) - μ * (φ (t - (l₁ x + l₂ x)/2) + φ ((r₁ x + r₂ x)/2 - t)) ≤
      sin (θ w (crd (t - l₁ x) (t - l₂ x)))^2 * (c - μ * (φ (t - l₁ x) + φ (l₂ x - t))) +
      cos (θ w (crd (t - l₁ x) (t - l₂ x)))^2 * (sin (θ w (crd (r₂ x - t) (r₁ x - t)))^2 *
        (c - μ * (φ (t - r₁ x) + φ (r₂ x - t))) +
        cos (θ w (crd (r₂ x - t) (r₁ x - t)))^2 * (c - μ * (φ (t - l₂ x) + φ (r₁ x - t)))) := by
    intro x
    have s1 := step hw (t - l₁ x) (t - l₂ x)
    have s2 := step hw (r₂ x - t) (r₁ x - t)
    rw [show (t - l₁ x + (t - l₂ x))/2 = t - (l₁ x + l₂ x)/2 by ring] at s1
    rw [show (r₂ x - t + (r₁ x - t))/2 = (r₁ x + r₂ x)/2 - t by ring] at s2
    simp only [crd, show (t - l₁ x + (t - l₂ x))/2 = t - (l₁ x + l₂ x)/2 by ring,
      show (r₂ x - t + (r₁ x - t))/2 = (r₁ x + r₂ x)/2 - t by ring]
    rw [show -(t - l₂ x) = l₂ x - t by ring] at s1
    rw [show -(r₁ x - t) = t - r₁ x by ring] at s2
    set A := θ w (t - l₂ x - max (t - (l₁ x + l₂ x)/2) 0)
    set B := θ w (r₁ x - t - max ((r₁ x + r₂ x)/2 - t) 0)
    have pa := sin_sq_add_cos_sq A
    have pb := sin_sq_add_cos_sq B
    have c1 : cos A^2 ≤ 1 := cos_sq_le_one A
    have q : cos A^2 * (sin B^2 * (φ (r₂ x - t) + φ (t - r₁ x)) + cos B^2 * φ (r₁ x - t)) ≤
        φ ((r₁ x + r₂ x)/2 - t) + π^2/128*w^2 := by
      refine le_trans ?_ s2
      have : 0 ≤ sin B^2 * (φ (r₂ x - t) + φ (t - r₁ x)) + cos B^2 * φ (r₁ x - t) := by
        have := φ_nonneg (r₂ x - t); have := φ_nonneg (t - r₁ x); have := φ_nonneg (r₁ x - t); positivity
      nlinarith
    have e : sin A^2 * (c - μ * (φ (t - l₁ x) + φ (l₂ x - t))) + cos A^2 * (sin B^2 *
        (c - μ * (φ (t - r₁ x) + φ (r₂ x - t))) + cos B^2 * (c - μ * (φ (t - l₂ x) + φ (r₁ x - t)))) =
        c - μ * ((sin A^2 * (φ (t - l₁ x) + φ (l₂ x - t)) + cos A^2 * φ (t - l₂ x)) +
          cos A^2 * (sin B^2 * (φ (r₂ x - t) + φ (t - r₁ x)) + cos B^2 * φ (r₁ x - t))) +
        μ * (cos A^2 * sin B^2 * φ (t - l₂ x)) := by
      linear_combination c * pa + (c * cos A^2 - μ * cos A^2 * φ (t - l₂ x)) * pb
    rw [e]
    have := mul_le_mul_of_nonneg_left (add_le_add s1 q) hμ
    have : 0 ≤ μ * (cos A^2 * sin B^2 * φ (t - l₂ x)) := by
      have := φ_nonneg (t - l₂ x); positivity
    linarith
  have sm := sum_le_sum fun x (_ : x ∈ univ) => mul_le_mul_of_nonneg_right (pt x) (sq_nonneg (ψ x))
  have ex : ∑ x, (c - μ * (π^2/64 * w^2) - 5/2 * (π/(4*w))^2 * κ -
      μ * (φ (t - (l₁ x + l₂ x)/2) + φ ((r₁ x + r₂ x)/2 - t))) * ψ x ^ 2 =
      ∑ x, (c - μ * (π^2/64 * w^2) - μ * (φ (t - (l₁ x + l₂ x)/2) + φ ((r₁ x + r₂ x)/2 - t))) * ψ x ^ 2 -
        5/2 * (π/(4*w))^2 * κ * ∑ x, ψ x ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [ex]
  linarith

end Tail
end
end Theory.KitaevCut
