import Kitaev.CompactGap
import Kitaev.GroundSpace

/-! An eigenvalue that is never in a fixed interval stays on its side of the interval when the
coupling moves.
So the number of low levels at `α = 1/2` is the number of low levels everywhere. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Theory.KitaevGap.Ring
open Matrix Theory.ManyBitPauli KitaevPauli KitaevLimit KitaevBound KitaevStrict UnsolvedTargets
    UnsolvedTargets.Kitaev Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem self_dot (u : ι → ℂ) : star u ⬝ᵥ u = ((∑ x, ‖u x‖^2 : ℝ) : ℂ) := by
  push_cast
  exact Finset.sum_congr rfl fun x _ => by rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul']

theorem pos_sum {u : ι → ℂ} (h : u ≠ 0) : 0 < ∑ x, ‖u x‖^2 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ _,
      by have := norm_pos_iff.2 hx; positivity⟩

/-- If `A` has only two levels below `c` and `B` is close to `A`, then `B` cannot have three levels
below `κ`. -/
theorem no_third {A B : Mat ι} {E E' L κ c : ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (dA : Module.finrank ℂ (Module.End.eigenspace A.toLin' (E:ℂ)) = 2)
    (dB : Module.finrank ℂ (Module.End.eigenspace B.toLin' (E':ℂ)) = 2)
    (hEc : E < c) (sep : ∀ M : ℝ, M ≠ E → Module.End.HasEigenvalue A.toLin' (M:ℂ) → c ≤ M)
    (hE' : E' ≤ κ) (hL : L ≤ κ) (ne : L ≠ E') (ev : Module.End.HasEigenvalue B.toLin' (L:ℂ))
    (close : ‖A - B‖ < c - κ) : False := by
  obtain ⟨D, G⟩ := GroundDoublet.of_eigenvalues hA (δ := c-E) (by linarith) dA
      (fun M ne h => by have := sep M ne h; linarith)
  obtain ⟨w, hw⟩ := ev.exists_hasEigenvector
  have hw1 : B *ᵥ w = (L:ℂ) • w := by have := hw.apply_eq_smul; rwa [toLin'_apply] at this
  set V := Module.End.eigenspace B.toLin' (E':ℂ) with hV
  -- a vector of the three dimensional space that the projection kills
  let T : (V × ℂ) →ₗ[ℂ] LinearMap.range D.toLin' :=
    D.toLin'.rangeRestrict ∘ₗ (V.subtype.coprod (LinearMap.toSpanSingleton ℂ _ w))
  have rk : Module.finrank ℂ (LinearMap.range D.toLin') = 2 := by
    rw [GroundDoublet.projection_range G.proj G.energy G.gap (by linarith)]; exact dA
  have kr : LinearMap.ker T ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt
      (by rw [rk, Module.finrank_prod, dB, Module.finrank_self]; norm_num)
  obtain ⟨⟨a, y⟩, hk, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kr
  have ha : B *ᵥ a.val = (E':ℂ) • a.val := by
    have := Module.End.mem_eigenspace_iff.1 a.2; rwa [toLin'_apply] at this
  set u : ι → ℂ := a.val + y • w with hu
  have Du : D *ᵥ u = 0 := by
    have := congrArg Subtype.val (LinearMap.mem_ker.1 hk)
    simpa [T, hu, toLin'_apply] using this
  have Bu : B *ᵥ u = (E':ℂ) • a.val + (y*L) • w := by
    rw [hu, mulVec_add, ha, mulVec_smul, hw1, smul_smul]
  have u0 : u ≠ 0 := by
    intro h
    have e1 : a.val = -(y • w) := eq_neg_of_add_eq_zero_left h
    have e2 : (y*(L-E')) • w = 0 := by
      have := Bu
      rw [h, mulVec_zero, e1] at this
      rw [show y*((L:ℂ)-E') = y*L - E'*y by ring, sub_smul, mul_smul (E':ℂ) y]
      rw [this]; simp only [smul_neg]; abel
    have y0 : y = 0 := by
      rcases smul_eq_zero.1 e2 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd (by exact_mod_cast sub_eq_zero.1 h) ne
      · exact absurd h hw.2
    rw [y0, zero_smul, neg_zero] at e1
    exact hne (Prod.ext (Subtype.ext e1) y0)
  -- eigenvectors of different levels are orthogonal
  have orth : star a.val ⬝ᵥ w = 0 := by
    have h1 : star (B *ᵥ a.val) ⬝ᵥ w = star a.val ⬝ᵥ (B *ᵥ w) := by
      rw [star_mulVec, hB.eq, ← dotProduct_mulVec]
    rw [ha, hw1, star_smul, smul_dotProduct, dotProduct_smul, RCLike.star_def, Complex.conj_ofReal,
        smul_eq_mul, smul_eq_mul] at h1
    have : ((L:ℂ)-E') * (star a.val ⬝ᵥ w) = 0 := by rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by exact_mod_cast sub_eq_zero.1 h) ne
    · exact h
  have orth' : star w ⬝ᵥ a.val = 0 := by rw [star_dotProduct, orth, star_zero]
  set p := ∑ x, ‖a.val x‖^2 with hp
  set q := ∑ x, ‖w x‖^2 with hq
  have p0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have q0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have da : star a.val ⬝ᵥ a.val = (p:ℂ) := self_dot _
  have dw : star w ⬝ᵥ w = (q:ℂ) := self_dot _
  have yy : star y * y = ((‖y‖^2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.conj_mul']; push_cast; rfl
  have nu : ∑ x, ‖u x‖^2 = p + ‖y‖^2*q := by
    have := self_dot u
    rw [hu, star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul,
      orth, orth', self_dot, self_dot, smul_zero, smul_zero, add_zero, zero_add, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, yy] at this
    exact_mod_cast this.symm
  have qB : star u ⬝ᵥ (B *ᵥ u) = ((E'*p + L*(‖y‖^2*q) : ℝ) : ℂ) := by
    rw [Bu, hu, star_add, star_smul]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, orth, orth', da,
        dw, smul_eq_mul, mul_zero, add_zero, zero_add]
    have := yy
    push_cast at this ⊢
    linear_combination (L:ℂ) * (q:ℂ) * this
  have psdR : ∀ {M : Mat ι}, 0 ≤ M → 0 ≤ (star u ⬝ᵥ (M *ᵥ u)).re := fun {M} h =>
    (Complex.le_def.1 ((nonneg_iff_posSemidef.1 h).dotProduct_mulVec_nonneg u)).1
  -- lower bound from `A`
  have lo := psdR (sub_nonneg.2 G.gap)
  have up :=
    psdR (sub_nonneg.2 (show A - B ≤ algebraMap ℝ (Mat ι) ‖A
      - B‖ from IsSelfAdjoint.le_algebraMap_norm_self (hA.sub hB)))
  have su := pos_sum u0
  have e1 : (star u ⬝ᵥ ((A - E • (1:Mat ι) - (c-E) • (1-D)) *ᵥ u)).re
      = (star u ⬝ᵥ (A *ᵥ u)).re - c * ∑ x, ‖u x‖^2 := by
    rw [sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, Du, sub_zero,
        dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, self_dot]
    simp only [Complex.sub_re, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have e2 : (star u ⬝ᵥ ((algebraMap ℝ (Mat ι) ‖A - B‖ - (A - B)) *ᵥ u)).re = ‖A - B‖ * ∑ x,
      ‖u x‖^2 - ((star u ⬝ᵥ (A *ᵥ u)).re - (E'*p + L*(‖y‖^2*q))) := by
    rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
        dotProduct_sub, dotProduct_sub, dotProduct_smul, self_dot, qB]
    simp only [Complex.sub_re, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [e1] at lo
  rw [e2] at up
  have b1 : E'*p ≤ κ*p := mul_le_mul_of_nonneg_right hE' p0
  have b2 : L*(‖y‖^2*q) ≤ κ*(‖y‖^2*q) := mul_le_mul_of_nonneg_right hL (by positivity)
  have b3 : ‖A - B‖ * ∑ x, ‖u x‖^2 < (c-κ) * ∑ x, ‖u x‖^2 := mul_lt_mul_of_pos_right close su
  rw [nu] at lo up b3
  linarith

variable {N : ℕ} [NeZero N]

theorem spinSum_continuous (N : ℕ) [NeZero N] : Continuous fun a : ℝ => spinSum N a := by
  unfold spinSum spinTerm
  refine continuous_finsetSum _ fun i _ => ?_
  fun_prop

theorem spinSum_herm (hN : 2 < N) (a : ℝ) : (spinSum N a).IsHermitian := by
  rw [spinSum_eq hN]; exact (KitaevPauli.Ring.psd hN a).isHermitian

/-- **Counting by continuity.** No level in `(κ, c]` for any coupling between `a₀` and `1/2`, and
only the zero level below `κ` at `1/2`:
then the gap is at least `c - κ` on the whole range. -/
theorem separated_of_window (hN : 2 < N) {a₀ κ c : ℝ} (ha₀ : 0 < a₀) (ha : a₀ ≤ 1/2) (hκ : 0 ≤ κ)
    (hc : κ < c)
    (window : ∀ a ∈ Icc a₀ (1/2), ∀ L : ℝ, Module.End.HasEigenvalue (spinSum N a).toLin' (L:ℂ) →
    L ≤ κ ∨ c < L)
    (top : ∀ L : ℝ, L ≠ 0 → Module.End.HasEigenvalue (spinSum N (1/2)).toLin' (L:ℂ) → κ < L) :
    ∀ a ∈ Icc a₀ (1/2), Separated N a (c-κ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ N by omega)
  have ins : ∀ a ∈ Icc a₀ (1/2), a ∈ Ioc (0:ℝ) (1/2) := fun a h => ⟨ha₀.trans_le h.1, h.2⟩
  have g : ∀ a, sumGround (n+3) a (ringE a n) := fun a => (sumGround_iff hN _ _).2 (ring_ground a n)
  have half : ringE (1/2) n = 0 := ground_unique (ring_ground (1/2) n) (ground_half (by omega))
  have memH : (1/2:ℝ) ∈ Icc a₀ (1/2) := ⟨ha, le_rfl⟩
  have eig : ∀ a, Module.End.HasEigenvalue (spinSum (n+3) a).toLin' ((ringE a n : ℝ):ℂ) :=
    fun a => by
    obtain ⟨ψ, h0, h⟩ := (g a).2
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := ψ)
        ⟨Module.End.mem_eigenspace_iff.2 (by rw [toLin'_apply, h]), h0⟩
  -- the ground energy stays below
  have low : ∀ a ∈ Icc a₀ (1/2), ringE a n ≤ κ := by
    intro a h
    by_contra f
    have f := (window a h _ (eig a)).resolve_left f
    have iv := isPreconnected_Icc.intermediate_value memH h (ring_continuous n).continuousOn
        (f := fun a => ringE a n)
    obtain ⟨b, hb, eb⟩ := iv (show c ∈ Icc (ringE (1/2) n) (ringE a n) from
        ⟨by rw [half]; linarith, f.le⟩)
    rcases window b hb _ (eig b) with h | h
    · exact absurd (eb ▸ h : c ≤ κ) (by linarith)
    · exact absurd (eb ▸ h : c < c) (lt_irrefl _)
  let Good (a : ℝ) : Prop :=
    ∀ L : ℝ, L ≠ ringE a n → Module.End.HasEigenvalue (spinSum (n+3) a).toLin' (L:ℂ) → c < L
  have step : ∀ a ∈ Icc a₀ (1/2), ∀ b ∈ Icc a₀ (1/2), ‖spinSum (n+3) a - spinSum (n+3) b‖ < c-κ →
      Good a → Good b := by
    intro a hA b hB close ga L ne ev
    refine (window b hB L ev).resolve_left fun hL => ?_
    exact no_third (spinSum_herm hN a) (spinSum_herm hN b) (doublet_all hN (ins a hA) (g a))
        (doublet_all hN (ins b hB) (g b))
      ((low a hA).trans_lt hc) (fun M ne h => (ga M ne h).le) (low b hB) hL ne ev close
  have conn : ∀ a ∈ Icc a₀ (1/2), (Good (1/2) ↔ Good a) := fun a h =>
    isPreconnected_Icc.induction₂ (fun x y => Good x ↔ Good y) (fun x hx => by
      have ct := ((spinSum_continuous (n+3)).continuousAt (x := x)).eventually
          (Metric.ball_mem_nhds _ (show 0 < c-κ by linarith))
      filter_upwards [ct.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
      have d : ‖spinSum (n+3) y - spinSum (n+3) x‖ < c-κ := by rw [← dist_eq_norm]; exact hy
      exact ⟨step x hx y hy' (by rwa [norm_sub_rev]), step y hy' x hx d⟩)
      (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h => h.symm) memH h
  have g1 : Good (1/2) := fun L ne ev => by
    rw [half] at ne
    exact (window _ memH L ev).resolve_left (not_le.2 (top L ne ev))
  intro a h E hE L ne ev
  have e : E = ringE a n := ground_unique ((sumGround_iff hN _ _).1 hE) (ring_ground a n)
  subst e
  have := (conn a h).1 g1 L ne ev
  have := low a h
  linarith

end
end Theory.KitaevGap.Ring
