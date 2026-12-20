import Kitaev.Quantitative

/-!
# A uniform energy bound from local certificates

Both integer encodings give the same conclusion, `DensityBound x y`.
Its endpoints belong to the interval. The proof uses the packed
coefficient ranges and a unit local margin.
-/

set_option autoImplicit false
namespace Theory.KitaevSpin
open Matrix Set ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
  KitaevBound KitaevLimit KitaevBlock
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

/-- A lower bound for the limiting energy per site on a closed interval. -/
def DensityBound (x y : ℝ) : Prop :=
  ∀ ⦃α : ℝ⦄, α ∈ Icc x y → 1 / 10^55 < densityE α

/-- Overlapping intervals may use different witnesses. -/
theorem DensityBound.join {a b c d : ℝ} (left : DensityBound a b) (right : DensityBound c d)
    (overlap : c ≤ b := by norm_num) : DensityBound a d := by
  intro α h
  rcases le_total α b with h₁ | h₁
  · exact left ⟨h.1, h₁⟩
  · exact right ⟨overlap.trans h₁, h.2⟩

theorem DensityBound.restrict {a b c : ℝ} (h : DensityBound a b) (hcb : c ≤ b) :
    DensityBound a c := by
  intro α hα
  exact h ⟨hα.1, hα.2.trans hcb⟩

theorem DensityBound.positive {x y α : ℝ} (h : DensityBound x y) (hα : α ∈ Icc x y) :
    0 < densityE α :=
  lt_trans (by norm_num) (h hα)

variable {n : ℕ}

private theorem matrix_norm {A : Register n} (ha : Aᴴ = A)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ ((2^n : ℕ) : ℝ) * c := by
  have hh : IsSelfAdjoint A := ha
  have lo := KitaevCheck.entry_lower ha hc hb
  have hi := KitaevCheck.entry_lower (H := -A) (by rw [conjTranspose_neg, ha]) hc
    (fun i j => by rw [Matrix.neg_apply, norm_neg]; exact hb i j)
  rw [neg_smul, neg_le_neg_iff] at hi
  rw [← Algebra.algebraMap_eq_smul_one] at lo hi
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum hh with h|h
  · exact (le_algebraMap_iff_spectrum_le (ha := hh)).mp hi _ h
  · exact neg_le_neg_iff.mp ((algebraMap_le_iff_le_spectrum (ha := hh)).mp lo _ h)

def entryCap : ℝ := 3 * 2^71

theorem of_tests {x y : ℝ} {W : Register (n+1)} {X Y : Register n}
    (hd : n ≤ 14) (hw : Admissible W) (hb : ∀ i j, ‖W i j‖ ≤ entryCap)
    (hX : Xᴴ = X) (hY : Yᴴ = Y) (hx : Test x W X) (hy : Test y W Y)
    (hxy : x < y) (hx₀ : 0 ≤ x) (hy₀ : y ≤ 1/2) : DensityBound x y := by
  intro α h
  have hα : α ∈ Icc 0 (1/2 : ℝ) := ⟨hx₀.trans h.1, h.2.trans hy₀⟩
  obtain ⟨_, hB, ht⟩ := KitaevCheck.interval_test hX hY hx hy hxy h
  have hc : 0 < entryCap := by norm_num [entryCap]
  have hv' : ‖W‖ ≤ 32768 * entryCap := by
    refine (matrix_norm hw.herm hc.le hb).trans (mul_le_mul_of_nonneg_right ?_ hc.le)
    exact_mod_cast (show 2^(n+1) ≤ 32768 from Nat.pow_le_pow_right (by decide) (show n+1 ≤ 15 by omega))
  refine lt_of_lt_of_le ?_ (KitaevPauli.density_unit hw hB ht hα hv' (by positivity))
  apply one_div_lt_one_div_of_lt (by positivity)
  have he' : ((2*n+1 : ℕ) : ℝ) ≤ 29 := by exact_mod_cast (show 2*n+1 ≤ 29 by omega)
  calc
    _ ≤ 2 * 29 * (32768 * entryCap)^2 := by gcongr
    _ < _ := by norm_num [entryCap]

section Small
open KitaevCheck KitaevPacking

/-- The full spin-word tests use the original, narrower integer packing. -/
theorem small {k : ℕ} {A : Rows} {lo hi : Endpoint} {p q : ℤ} {x y : ℝ}
    (hn : k ≤ 14) (hd : dim k ≤ 2048) (ha : testA k A = true)
    (hl : testData k p lo = true) (hl' : testGram k A lo = true)
    (hh : testData k q hi = true) (hh' : testGram k A hi = true)
    (hx : 100000 * x = p) (hy : 100000 * y = q) (hxy : x < y)
    (hx₀ : 0 ≤ x := by norm_num) (hy₀ : y ≤ 1/2 := by norm_num) : DensityBound x y := by
  refine of_tests hn (a_admissible ha) ?_ (data_spec hl).1 (data_spec hh).1
    (endpoint_test hd ha hl hl' hx) (endpoint_test hd ha hh hh' hy) hxy hx₀ hy₀
  intro i j
  have hi := (valid_a ha _ (idx_lt i) _ (idx_lt j)).1
  have hb : (value (A.fwd (idx i)) (idx j)).natAbs ≤ bias := by unfold value; omega
  rw [matrix_apply, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact (Nat.cast_le.mpr hb).trans (by norm_num [entryCap, bias])

end Small

end
end Theory.KitaevSpin
