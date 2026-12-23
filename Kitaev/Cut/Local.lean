import Mathlib

/-! Localization of a quadratic form whose off-diagonal part is a sum of flips.
`E φ = ∑ d φ² - ∑_k ∑_x w_k(x) φ(x) φ(σ_k x)`, `σ_k` involutions, `w_k ≥ 0` invariant under `σ_k`.
Nothing here depends on the chain. -/

namespace Theory.KitaevCut
open Finset
noncomputable section

structure Form (X K : Type) [Fintype X] [Fintype K] where
  d : X → ℝ
  σ : K → X → X
  w : K → X → ℝ
  inv : ∀ k x, σ k (σ k x) = x
  w_nonneg : ∀ k x, 0 ≤ w k x
  w_inv : ∀ k x, w k (σ k x) = w k x

namespace Form
variable {X K C : Type} [Fintype X] [Fintype K] [Fintype C] (F : Form X K)

def E (φ : X → ℝ) : ℝ := ∑ x, F.d x * φ x ^ 2 - ∑ k, ∑ x, F.w k x * (φ x * φ (F.σ k x))

/-- The flip term with a kernel `m k x`, usually a squared difference between `x` and `σ k x`. -/
def N (m : K → X → ℝ) (φ : X → ℝ) : ℝ := ∑ k, ∑ x, F.w k x * m k x * (φ x * φ (F.σ k x)) / 2

/-- Squared change of a family of weights. -/
def dist (s : C → X → ℝ) (k : K) (x : X) : ℝ := ∑ c, (s c x - s c (F.σ k x)) ^ 2

theorem N_mono {m m' : K → X → ℝ} (h : ∀ k x, m k x ≤ m' k x) {φ : X → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    F.N m φ ≤ F.N m' φ := by
  refine sum_le_sum fun k _ => sum_le_sum fun x _ => ?_
  have := mul_nonneg (hφ x) (hφ (F.σ k x))
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h k x) (F.w_nonneg k x)) this
  linarith

theorem N_add (m m' : K → X → ℝ) (φ : X → ℝ) :
    F.N (fun k x => m k x + m' k x) φ = F.N m φ + F.N m' φ := by
  simp only [N, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => by ring

theorem N_smul (c : ℝ) (m : K → X → ℝ) (φ : X → ℝ) :
    F.N (fun k x => c * m k x) φ = c * F.N m φ := by
  simp only [N, mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => by ring

/-- A factor `f x * f (σ x)` of the kernel moves into the vector. -/
theorem N_move (f : X → ℝ) (m : K → X → ℝ) (φ : X → ℝ) :
    F.N (fun k x => f x * f (F.σ k x) * m k x) φ = F.N m (fun x => f x * φ x) := by
  simp only [N]
  exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => by ring

/-- **Localization** with weights whose squares add up to `W²`. -/
theorem split (s : C → X → ℝ) (W : ℝ) (hs : ∀ x, ∑ c, s c x ^ 2 = W ^ 2) (φ : X → ℝ) :
    ∑ c, F.E (fun x => s c x * φ x) = W ^ 2 * F.E φ + F.N (F.dist s) φ := by
  have key : ∀ x y, ∑ c, s c x * s c y = W ^ 2 - (∑ c, (s c x - s c y) ^ 2) / 2 := by
    intro x y
    have : ∑ c, (s c x - s c y) ^ 2 = ∑ c, s c x ^ 2 + ∑ c, s c y ^ 2 - 2 * ∑ c, s c x * s c y := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun c _ => by ring
    rw [this, hs, hs]; ring
  simp only [E, N, dist, sum_sub_distrib]
  rw [sum_comm, sum_comm (s := univ (α := C)) (t := univ (α := K))]
  have a : ∑ x, ∑ c, F.d x * (s c x * φ x) ^ 2 = W ^ 2 * ∑ x, F.d x * φ x ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    calc ∑ c, F.d x * (s c x * φ x) ^ 2 = (∑ c, s c x ^ 2) * (F.d x * φ x ^ 2) := by
          rw [sum_mul]; exact sum_congr rfl fun c _ => by ring
      _ = _ := by rw [hs]
  have b : ∑ k, ∑ c, ∑ x, F.w k x * (s c x * φ x * (s c (F.σ k x) * φ (F.σ k x))) =
      W ^ 2 * ∑ k, ∑ x, F.w k x * (φ x * φ (F.σ k x)) -
        ∑ k, ∑ x, F.w k x * (∑ c, (s c x - s c (F.σ k x)) ^ 2) * (φ x * φ (F.σ k x)) / 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    calc ∑ c, F.w k x * (s c x * φ x * (s c (F.σ k x) * φ (F.σ k x)))
        = (∑ c, s c x * s c (F.σ k x)) * (F.w k x * (φ x * φ (F.σ k x))) := by
          rw [sum_mul]; exact sum_congr rfl fun c _ => by ring
      _ = _ := by rw [key]; ring
  rw [a, b]; ring

/-- One weight of a family costs at most the whole family, when `E` is nonnegative. -/
theorem one_le (s : C → X → ℝ) (W : ℝ) (hs : ∀ x, ∑ c, s c x ^ 2 = W ^ 2)
    (pos : ∀ ψ, 0 ≤ F.E ψ) (c : C) (φ : X → ℝ) :
    F.E (fun x => s c x * φ x) ≤ W ^ 2 * F.E φ + F.N (F.dist s) φ := by
  rw [← F.split s W hs φ]
  exact single_le_sum (f := fun c => F.E (fun x => s c x * φ x)) (fun c _ => pos _) (mem_univ c)

/-- Local lower bounds for the pieces give a local lower bound for `φ`. -/
theorem glue (s : C → X → ℝ) (hs : ∀ x, ∑ c, s c x ^ 2 = 1) (V : C → X → ℝ) (φ : X → ℝ)
    (h : ∀ c, ∑ x, V c x * (s c x * φ x) ^ 2 ≤ F.E (fun x => s c x * φ x)) :
    ∑ x, (∑ c, s c x ^ 2 * V c x) * φ x ^ 2 ≤ F.E φ + F.N (F.dist s) φ := by
  have := F.split s 1 (by simpa using hs) φ
  rw [one_pow, one_mul] at this
  rw [← this]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun c _ => h c)
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun c _ => by ring

end Form

/-- `a`, `b` are 0 or 1, with sums `A`, `B ≥ 1`:
the normalized weights `a/√A` change by at most the number of changes over `√(A B)`. -/
theorem cut_dist {I : Type} [Fintype I] {a b : I → ℝ} (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hb : ∀ i, b i = 0 ∨ b i = 1) (hA : 0 < ∑ i, a i) (hB : 0 < ∑ i, b i) :
    ∑ i, (a i / √(∑ i, a i) - b i / √(∑ i, b i)) ^ 2 ≤
      (∑ i, |a i - b i|) / (√(∑ i, a i) * √(∑ i, b i)) := by
  set A := ∑ i, a i with hAd
  set B := ∑ i, b i with hBd
  have pA := Real.sqrt_pos.2 hA
  have pB := Real.sqrt_pos.2 hB
  have sA := Real.sq_sqrt hA.le
  have sB := Real.sq_sqrt hB.le
  have a2 : ∀ i, a i ^ 2 = a i := fun i => by rcases ha i with h | h <;> simp [h]
  have b2 : ∀ i, b i ^ 2 = b i := fun i => by rcases hb i with h | h <;> simp [h]
  have ab : ∀ i, |a i - b i| = a i + b i - 2 * (a i * b i) := fun i => by
    rcases ha i with h | h <;> rcases hb i with h' | h' <;> norm_num [h, h']
  have e1 : ∑ i, |a i - b i| = A + B - 2 * ∑ i, a i * b i := by
    rw [mul_sum, hAd, hBd, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => ab i
  have e2 : ∑ i, (a i / √A - b i / √B) ^ 2 = 2 - 2 * (∑ i, a i * b i) / (√A * √B) := by
    have : ∀ i, (a i / √A - b i / √B) ^ 2 = a i / A + b i / B - 2 * (a i * b i) / (√A * √B) := fun i => by
      rw [sub_sq, div_pow, div_pow, a2, b2, sA, sB]; field_simp; ring
    rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div,
      ← mul_sum, ← hAd, ← hBd, div_self hA.ne', div_self hB.ne']
    ring
  rw [e1, e2, le_div_iff₀ (mul_pos pA pB), sub_mul, div_mul_cancel₀ _ (mul_pos pA pB).ne']
  nlinarith [sq_nonneg (√A - √B)]

end
end Theory.KitaevCut
