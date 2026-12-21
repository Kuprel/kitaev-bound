import Kitaev.Goldstone.Current

/-!
# The current has a squared norm of order N times the squared phase step

An anticommutator is supported on seven offsets, even on a short ring
where some of the offsets coincide. Bounding the two products together
avoids a quadratic loss in the size of the ring.
-/

set_option autoImplicit false

namespace Theory.Goldstone
open scoped Fin.CommRing
noncomputable section

variable {N : ℕ} [NeZero N] {A : Type*} [CStarAlgebra A]

private theorem diff_odd {x y v : A} (c : Commute x v) (h : y*v + v*y = 0) :
    diff x y * v + v * diff x y = 0 := by
  unfold diff
  rw [sub_mul, mul_sub, mul_assoc, eq_neg_of_add_eq_zero_left h, mul_assoc y,
    c.eq, ← mul_assoc y v, eq_neg_of_add_eq_zero_left h]
  rw [mul_neg, ← mul_assoc x v, c.eq]
  noncomm_ring

private theorem triple_odd (a : Fin N → A) (f : Fin N → ℂ) (i : Fin N) (v : A)
    (h : ∀ k : ℤ, 0 ≤ k → k ≤ 2 → a (i+k) * v + v * a (i+k) = 0) :
    current a f i * v + v * current a f i = 0 := by
  have h₀ : a i * v + v * a i = 0 := by simpa using h 0 le_rfl (by decide)
  have h₁ : a (i+1) * v + v * a (i+1) = 0 := by simpa using h 1 (by decide) (by decide)
  have h₂ : a (i+1+1) * v + v * a (i+1+1) = 0 := by
    simpa only [Int.cast_ofNat, add_assoc, one_add_one_eq_two] using h 2 (by decide) le_rfl
  have u : first a i * v + v * first a i = 0 := diff_odd (twice_odd h₁ h₁) h₀
  have w : second a i * v + v * second a i = 0 :=
    diff_odd ((twice_odd h₁ h₂).add_left (twice_odd h₂ h₁)) h₀
  unfold current
  rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    add_add_add_comm, ← smul_add, ← smul_add, u, w, smul_zero, smul_zero, add_zero]

private def neighborhood (i : Fin N) :=
  (Finset.Icc (-3:ℤ) 3).image fun k : ℤ => i + (k : Fin N)

private theorem card (i : Fin N) : (neighborhood i).card ≤ 7 :=
  Finset.card_image_le.trans (by decide)

variable {a : Fin N → A}

private theorem LocalCharge.current_far (q : LocalCharge a) (f : Fin N → ℂ)
    (i j : Fin N) (h : j ∉ neighborhood i) :
    current a f i * star (current a f j) + star (current a f j) * current a f i = 0 := by
  have apart' (k l : ℤ) (hk : k ∈ Set.Icc 0 3) (hl : l ∈ Set.Icc 0 3) :
      i+(k:Fin N) ≠ j+(l:Fin N) := by
    intro e
    apply h
    refine Finset.mem_image.mpr ⟨k-l, Finset.mem_Icc.mpr
      ⟨by linarith [hk.1, hl.2], by linarith [hk.2, hl.1]⟩, ?_⟩
    rw [Int.cast_sub, ← add_sub_assoc, e, add_sub_cancel_right]
  apply triple_odd
  intro k h₁ h₂
  have c : current a f j * a (i+k) + a (i+k) * current a f j = 0 := by
    apply triple_odd
    intro l h₃ h₄
    apply q.far
    · exact apart' k l ⟨h₁, by omega⟩ ⟨h₃, by omega⟩
    · simpa only [Int.cast_add, Int.cast_one, add_assoc] using
        apart' k (l+1) ⟨h₁, by omega⟩ ⟨by omega, by omega⟩
    · simpa only [Int.cast_add, Int.cast_one, add_assoc] using
        apart' (k+1) l ⟨by omega, by omega⟩ ⟨h₃, by omega⟩
  simpa only [star_zero, star_add, star_mul, q.self] using congrArg star c

theorem LocalCharge.estimate (q : LocalCharge a) (f : Fin N → ℂ) {b : ℝ}
    (h : ∀ i, ‖current a f i‖ ≤ b) :
    let C := ∑ i, current a f i
    ‖C * star C + star C * C‖ ≤ N * (14 * b^2) := by
  let c := current a f
  let B (i j : Fin N) := c i * star (c j) + star (c j) * c i
  have bound (i j : Fin N) : ‖B i j‖ ≤ 2*b^2 := by
    have hb : 0 ≤ b := (norm_nonneg _).trans (h i)
    apply (norm_add_le ..).trans
    apply (add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans
    rw [norm_star, mul_comm ‖c j‖, ← two_mul, pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h i) (h j) (norm_nonneg _) hb) (by norm_num)
  have row (i : Fin N) : ‖∑ j, B i j‖ ≤ 14*b^2 := by
    have e : ∑ j, B i j = ∑ j ∈ neighborhood i, B i j := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => q.current_far f i j hj
    rw [e]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => bound i j)).trans
    rw [nsmul_eq_mul]
    have hc : ((neighborhood i).card : ℝ) ≤ 7 := by exact_mod_cast card i
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg b)]
  have sum : (∑ i, c i) * star (∑ i, c i) + star (∑ i, c i) * (∑ i, c i) =
      ∑ i, ∑ j, B i j := by
    simp only [B, star_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  dsimp only
  rw [sum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ _ (fun i _ => row i)).trans
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end
end Theory.Goldstone
