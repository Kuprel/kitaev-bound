import Kitaev.Stages.HardCore

/-!
# A rational norm estimate for seventeen translates

Six signed samples extract the first coefficient of the degree-six
transfer sum. Their norms need only three scalar recurrences.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace HardCore

open Finset

def profile : ℕ → ℝ
  | 0 => 1
  | 1 => 3
  | 2 => 7
  | 3 => 12
  | 4 => 19
  | 5 => 27
  | 6 => 34
  | 7 => 39
  | 8 => 40
  | 9 => 39
  | 10 => 34
  | 11 => 27
  | 12 => 19
  | 13 => 12
  | 14 => 7
  | 15 => 3
  | _ => 1

def point : ℕ → ℝ
  | 0 => 1/93
  | 1 => -(1/93)
  | 2 => 1/13
  | 3 => -(1/13)
  | 4 => 1
  | _ => -(1)

def gain : ℕ → ℝ
  | 0 => 6956883693/146670080
  | 1 => -(6956883693/146670080)
  | 2 => -371293/2849280
  | 3 => -(-371293/2849280)
  | 4 => 1/2905728
  | _ => -(1/2905728)

def ceiling : ℕ → ℝ
  | 0 => 154371/100000
  | 1 => 154371/100000
  | 2 => 3036307/50000
  | 3 => 3036307/50000
  | 4 => 313290895401/100000
  | _ => 313290895401/100000


theorem mass : (∑ j ∈ range 17, profile j) = 324 := by
  norm_num [sum_range_succ,profile]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem moments (j : ℕ) (h : j ≤ 6) :
    ∑ i ∈ range 6, gain i * point i ^ j = if j = 1 then (1:ℝ) else 0 := by
  interval_cases j <;> norm_num [sum_range_succ,point,gain]

set_option maxHeartbeats 1500000 in
theorem sample₁ : |volumeSq profile (1/93) 17| ≤ (154371/100000:ℝ)^2 := by
  norm_num [volumeSq,profile]


set_option maxHeartbeats 1500000 in
theorem sample₂ : |volumeSq profile (1/13) 17| ≤ (3036307/50000:ℝ)^2 := by
  norm_num [volumeSq,profile]

set_option maxHeartbeats 1500000 in
theorem sample₃ : |volumeSq profile 1 17| ≤ (313290895401/100000:ℝ)^2 := by
  norm_num [volumeSq,profile]

theorem volume_neg (w : ℕ → ℝ) (r : ℝ) (n : ℕ) : volumeSq w (-r) n = volumeSq w r n := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  cases n with
  | zero => simp [volumeSq]
  | succ n => rw [volumeSq,volumeSq,ih n (by omega),ih (n-2) (by omega),neg_mul,neg_sq]

theorem sample_ok (i : ℕ) (h : i < 6) :
    0 ≤ ceiling i ∧ |volumeSq profile (point i) 17| ≤ (ceiling i)^2 := by
  interval_cases i <;> simp only [point,ceiling,volume_neg] <;> constructor <;>
    first | exact sample₁ | exact sample₂ | exact sample₃ | norm_num

theorem profile_bound {A : Type*} [CStarAlgebra A] [Nontrivial A] {x : ℕ → A}
    (c : Chain x profile 17) : ‖∑ j ∈ range 17, x j‖ ≤ 648*(203/800:ℝ) := by
  apply (bound (k:=6) (d:=6) (a:=gain) (r:=point) (y:=ceiling) c moments
    (by decide) sample_ok).trans
  norm_num [Finset.sum_range_succ,gain,ceiling]

end HardCore

end
end Theory.KitaevStrict.JW.Stages
