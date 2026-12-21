import Kitaev.SpinTests

/-!
# A local test for vanishing density on an interval

At g = (1-α)/α, subtracting g²/2 from the scaled energy per site
gives an infimum of affine functions. Test the coefficient in a finite
ground vector on a dense set of couplings. No differentiability of the
limiting density or choice of ground eigenbasis is needed.
-/

set_option autoImplicit false
namespace Theory.KitaevPauli.Response
open Matrix ManyBitPauli KitaevBound KitaevLimit Filter Set
open Qubit (σz)
open scoped Fin.CommRing ComplexOrder Topology
noncomputable section

def coupling (g : ℝ) := 1 / (1+g)
def density (g : ℝ) := (1+g)^2 * densityE (coupling g)
def energy (g : ℝ) (n : ℕ) := (1+g)^2 * (ringE (coupling g) n / ((n+3 : ℕ) : ℝ))

private theorem range {g : ℝ} (h : 1 ≤ g) : coupling g ∈ Icc (0:ℝ) (1/2) :=
  ⟨by unfold coupling; apply one_div_nonneg.mpr; linarith,
   one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem limit {g : ℝ} (h : 1 ≤ g) : Tendsto (energy g) atTop (𝓝 (density g)) :=
  (ring_limit (range h)).const_mul _

section Rings
variable {N : ℕ} [NeZero N]

/-- The coefficient of -g. The last bond includes fermion parity. -/
def field (N : ℕ) [NeZero N] : Register N :=
  ∑ j : Fin N, (bondReflection (j+1) - onSite j σz)

omit [NeZero N] in
private def mean (v : Bits N → ℂ) : Register N →ₗ[ℝ] ℝ where
  toFun A := (star v ⬝ᵥ (A *ᵥ v)).re / (star v ⬝ᵥ v).re
  map_add' A B := by rw [add_mulVec, dotProduct_add, Complex.add_re, add_div]
  map_smul' c A := by
    simp only [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul,
      mul_div_assoc]

def response (v : Bits N → ℂ) : ℝ := mean v (field N) / N

omit [NeZero N] in
private theorem norm_pos {v : Bits N → ℂ} (hv : v ≠ 0) : 0 < (star v ⬝ᵥ v).re :=
  (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1

omit [NeZero N] in
private theorem mean_one {v : Bits N → ℂ} (hv : v ≠ 0) : mean v 1 = 1 := by
  change (star v ⬝ᵥ ((1 : Register N) *ᵥ v)).re / _ = _
  rw [one_mulVec, div_self (norm_pos hv).ne']

omit [NeZero N] in
private theorem mean_le {A : Register N} {E : ℝ} {v : Bits N → ℂ} (hv : v ≠ 0)
    (h : (A - (E : ℂ) • 1).PosSemidef) : E ≤ mean v A := by
  have e := h.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at e
  apply (le_div_iff₀ (norm_pos hv)).mpr
  simpa using (sub_nonneg.mp e).1

omit [NeZero N] in
private theorem mean_eq {A : Register N} {E : ℝ} {v : Bits N → ℂ} (hv : v ≠ 0)
    (he : A *ᵥ v = (E : ℂ) • v) : mean v A = E := by
  change (star v ⬝ᵥ (A *ᵥ v)).re / _ = _
  rw [he, dotProduct_smul, smul_eq_mul]
  simp [mul_div_cancel_right₀ _ (norm_pos hv).ne']

private theorem scale_term (j : Fin N) {g : ℝ} (h : 1 ≤ g) :
    (1+g)^2 • spinTerm j (coupling g) =
      ((g^2+1)/2) • (1 : Register N) - g • (bondReflection (j+1) - onSite j σz) -
        (onSite j σz * bondReflection (j+1)) := by
  have hn : 1+g ≠ 0 := by linarith
  simp only [spinTerm, smul_sub, smul_add, smul_smul]
  have a : (1+g)^2 * (((1-coupling g)^2+coupling g^2)/2) = (g^2+1)/2 := by
    unfold coupling; field_simp; ring
  have b : (1+g)^2 * (coupling g*(1-coupling g)) = g := by
    unfold coupling; field_simp; ring
  have c : (1+g)^2 * coupling g^2 = 1 := by unfold coupling; field_simp
  rw [a,b,c,one_smul]
  abel

private theorem change_field {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (1+x)^2 • spinSum N (coupling x) - (1+y)^2 • spinSum N (coupling y) =
      ((N:ℝ) * ((x^2-y^2)/2)) • (1 : Register N) - (x-y) • field N := by
  have sum (M : Register N) : N • M = ∑ _j : Fin N, M := by simp
  rw [spinSum, spinSum, field, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib, Finset.smul_sum, mul_smul, Nat.cast_smul_eq_nsmul,
    sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [scale_term j hx, scale_term j hy]
  module

end Rings

/-- The vector in a response test is an arbitrary nonzero ground vector. -/
def GroundVector (n : ℕ) (g : ℝ) (v : Bits (n+3) → ℂ) : Prop :=
  v ≠ 0 ∧ spinSum (n+3) (coupling g) *ᵥ v = (ringE (coupling g) n : ℂ) • v

theorem variational {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    {n : ℕ} {v : Bits (n+3) → ℂ} (h : GroundVector n y v) :
    energy x n ≤ energy y n + (x-y)*(y - response v) + (x-y)^2/2 := by
  have m := mean_le h.1
    (((sumGround_iff (by omega : 2 < n+3) _ _).mpr (ring_ground (coupling x) n)).1)
  have e := congrArg (mean v) (change_field (N := n+3) hx hy)
  rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul,
    mean_eq h.1 h.2, mean_one h.1] at e
  generalize spinSum (n+3) (coupling x) = X at m e
  simp only [smul_eq_mul, mul_one] at e
  have p : 0 < ((n+3:ℕ) : ℝ) := by positivity
  unfold response energy
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left m (sq_nonneg (1+x))]

/-- At every accuracy some arbitrarily large rings have a ground vector
whose mean field per site does not exceed g by more than this accuracy. -/
def test (g : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ∃ v, GroundVector n g v ∧ response v ≤ g + ε

private theorem positive {x : ℝ} (h : 1 ≤ x) : 0 ≤ density x :=
  mul_nonneg (sq_nonneg _) (density_nonneg (range h))

theorem test_of_zero {g : ℝ} (hg : 1 ≤ g) (hz : density g = 0) : test g := by
  intro ε hε
  have hp : 1 ≤ g+ε := by linarith
  have h := (limit hp).sub (limit hg)
  have hb : -(ε^2/2) < density (g+ε) - density g := by
    nlinarith [positive hp]
  apply Eventually.frequently
  filter_upwards [h.eventually (lt_mem_nhds hb)] with n hn
  obtain ⟨v, hv, he⟩ :=
    ((sumGround_iff (by omega : 2 < n+3) _ _).mpr (ring_ground (coupling g) n)).2
  have hv' : GroundVector n g v := ⟨hv,he⟩
  refine ⟨v,hv',?_⟩
  change -(ε^2/2) < energy (g+ε) n - energy g n at hn
  nlinarith [variational hp hg hv']

private theorem backward {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (h : test y) :
    density x ≤ density y + (x-y)^2/2 := by
  have hy := hx.trans hxy
  have hle (ε : ℝ) (he : 0 < ε) : density x ≤ density y + (y-x)*ε + (x-y)^2/2 := by
    apply le_of_tendsto_of_tendsto_of_frequently (limit hx)
      (((limit hy).add_const ((y-x)*ε)).add_const _)
    refine (h ε he).mono ?_
    rintro n ⟨v,hv,ha⟩
    exact (variational hx hy hv).trans (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr ha)])
  have cont : Continuous (fun ε : ℝ => density y + (y-x)*ε + (x-y)^2/2) := by fun_prop
  simpa using ge_of_tendsto (cont.continuousWithinAt (x := 0) (s := Ioi 0))
    (eventually_mem_nhdsWithin.mono hle)

private theorem continuous_density : ContinuousOn density (Ici 1) := by
  have hc : ContinuousOn coupling (Ici 1) :=
    (continuousOn_const.div (continuousOn_const.add continuousOn_id) (by
      intro g hg
      change 1 ≤ g at hg
      change 1 + g ≠ 0
      linarith))
  exact (show Continuous (fun g : ℝ => (1+g)^2) by fun_prop).continuousOn.mul
    (density_continuous.comp hc fun _ h => range h)

private theorem backward_closure {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y)
    (h : y ∈ closure {g | test g}) : density x ≤ density y + (x-y)^2/2 := by
  have hc := continuous_density.continuousAt (Ici_mem_nhds (hx.trans_lt hxy))
  have hs := (mem_closure_iff_frequently.mp h).and_eventually (eventually_gt_nhds hxy)
  have cont : ContinuousAt (fun t : ℝ => density t + (x-t)^2/2) y := hc.add (by fun_prop)
  exact ge_of_tendsto_of_frequently cont (hs.mono fun _ ht => backward hx ht.2.le ht.1)

/-- A downhill interval would force a negative slope on an open set.
Tilt the density by a small positive linear function, minimize, and
compare the minimum with a point just to its left. -/
theorem monotone_of_dense {G : ℝ} (h : Icc 1 G ⊆ closure {g | test g}) :
    MonotoneOn density (Icc 1 G) := by
  intro x hx y hy hxy
  by_contra! bad
  have hpos := sub_pos.mpr (hxy.lt_of_ne (by rintro rfl; exact lt_irrefl _ bad))
  let c := (density x - density y) / 2 / (y-x)
  have hc₁ : 0 < c := div_pos (half_pos (sub_pos.mpr bad)) hpos
  have hc₂ : c * (y-x) = (density x - density y)/2 := div_mul_cancel₀ _ hpos.ne'
  have sub : Icc x y ⊆ Ici 1 := fun _ ha => hx.1.trans ha.1
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxy)
    ((continuous_density.mono sub).add
     (show ContinuousOn (fun s => c*s) (Icc x y) by fun_prop))
  have small : density t + c*t ≤ density y + c*y := hmin (right_mem_Icc.mpr hxy)
  have lt : x < t := ht.1.lt_of_ne (by rintro rfl; nlinarith)
  obtain ⟨w,hw,hwt⟩ := exists_between (max_lt lt (show t-c < t by linarith))
  obtain ⟨hw₁,hw₂⟩ := max_lt_iff.mp hw
  have low : density t + c*t ≤ density w + c*w := hmin ⟨hw₁.le, hwt.le.trans ht.2⟩
  have up := backward_closure (hx.1.trans hw₁.le) hwt
    (h ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩)
  nlinarith [mul_pos (sub_pos.mpr hwt) (sub_pos.mpr hw₂)]

private theorem iff_zero {g : ℝ} (hg : 1 ≤ g) :
    restored (coupling g) ↔ density g = 0 := by
  have h : (1+g)^2 ≠ 0 := pow_ne_zero _ (by linarith)
  rw [restored_iff (range hg), density, mul_eq_zero, or_iff_right h]

/-- With restoration at the upper g endpoint, a dense family of
finite-ring response tests is necessary and sufficient. -/
theorem interval_iff {G : ℝ} (hG : 1 ≤ G) (hz : restored (coupling G)) :
    (∀ α ∈ Icc (coupling G) (1/2), restored α) ↔
      Icc 1 G ⊆ closure {g | test g} := by
  constructor
  · intro h g hg
    have lo : coupling G ≤ coupling g :=
      one_div_le_one_div_of_le (by linarith [hg.1]) (by linarith [hg.2])
    exact subset_closure (test_of_zero hg.1 ((iff_zero hg.1).mp (h _ ⟨lo,(range hg.1).2⟩)))
  · intro h α hα
    have hpos : 0 < α := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hα.1
    let g := 1/α-1
    have h₁ : 1 ≤ g := by
      have := one_div_le_one_div_of_le hpos hα.2
      unfold g
      norm_num at this ⊢
      linarith
    have h₂ : g ≤ G := by
      have := one_div_le_one_div_of_le (one_div_pos.mpr (by linarith : 0 < 1+G)) hα.1
      rw [one_div_one_div] at this
      unfold g
      linarith
    have e : coupling g = α := by rw [coupling, show 1+g = 1/α by unfold g; ring, one_div_one_div]
    rw [← e, iff_zero h₁]
    exact le_antisymm ((monotone_of_dense h ⟨h₁,h₂⟩ ⟨hG,le_rfl⟩ h₂).trans_eq
      ((iff_zero hG).mp hz)) (positive h₁)

end
end Theory.KitaevPauli.Response
