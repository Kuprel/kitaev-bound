import Kitaev.Stages.Sandwich

/-!
Three choices for balancing the square errors against the retained coefficients.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
/-- The radii increase by two and then three decay lengths. -/
def coreTier : Tier := ⟨7,1/100,8352/10^6,by norm_num,by norm_num,by norm_num⟩
def midTier : Tier := ⟨70,1537/10^6,1981/10^6,by norm_num,by norm_num,by norm_num⟩
def rimTier : Tier := ⟨720,272/10^6,720/10^6,by norm_num,by norm_num,by norm_num⟩

theorem mid_delta : midTier.δ = 1537/10^6 := by norm_num [midTier]
theorem rim_delta : rimTier.δ = 272/10^6 := by norm_num [rimTier]

def mid (r : ℕ) (a : ℝ) := r+⌈1170*a⌉₊
def rim (r : ℕ) (a : ℝ) := r+⌈2925*a⌉₊

theorem radii {a : ℝ} (h : 411/1000 ≤ a) (k : a ≤ 10) (r : ℕ) :
    r+66 ≤ mid r a ∧ mid r a+66 ≤ rim r a ∧ rim r a ≤ r+30000 ∧
    (mid r a:ℝ) ≤ r+1170*a+1 ∧ (rim r a:ℝ) ≤ r+2925*a+1 := by
  have pos : 0 ≤ a := by linarith
  have p := Nat.le_ceil (1170*a)
  have q := Nat.le_ceil (2925*a)
  have l := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1170*a)
  have m := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2925*a)
  unfold mid rim
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact Nat.add_le_add_left (by exact_mod_cast (show (66:ℝ) ≤ ↑⌈1170*a⌉₊ by linarith)) _
  · rw [add_assoc]
    apply Nat.add_le_add_left
    exact_mod_cast (show (↑⌈1170*a⌉₊:ℝ)+66 ≤ ↑⌈2925*a⌉₊ by linarith)
  · apply Nat.add_le_add_left
    exact Nat.ceil_le.mpr (by push_cast;linarith)
  · push_cast;linarith
  · push_cast;linarith

end
end Theory.KitaevStrict.JW.Stages
