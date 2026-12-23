import Kitaev.Cut.Positive

/-! Adding one site: the square stays connected and the ground sign is kept. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Theory.KitaevCut
open Matrix Set
noncomputable section
section Step
variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℝ} {D T J : Matrix ι ι ℝ}

structure Site (e : ℝ) (D T J : Matrix ι ι ℝ) : Prop where
  dsym : Dᵀ = D
  tsym : Tᵀ = T
  tsq : T*T = 1
  anti : D*T + T*D = (2:ℝ) • (e • (1 : Matrix ι ι ℝ) - J)
  tpos : ∀ x y, 0 ≤ T x y
  jpos : ∀ x y, 0 ≤ J x y
  jle : ∀ v, v ⬝ᵥ (J *ᵥ v) ≤ v ⬝ᵥ v
  neg : Neg (D*D)
  conn : Conn (D*D)

/-- The charge with the coupling to the new site scaled by `t`. -/
def P (e t : ℝ) (D T : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks D ((t*e) • 1) ((t*e) • 1) (-D - (2:ℝ) • T)

theorem P_symm (h : Site e D T J) (t : ℝ) : (P e t D T)ᵀ = P e t D T := by
  rw [P, fromBlocks_transpose]
  simp [h.dsym, h.tsym]

theorem P_sq (h : Site e D T J) (t : ℝ) : P e t D T * P e t D T =
    fromBlocks (D*D + ((t*e)^2) • 1) ((-(2*(t*e))) • T) ((-(2*(t*e))) • T)
      (D*D + (4:ℝ) • ((1+e) • (1 : Matrix ι ι ℝ) - J) + ((t*e)^2) • 1) := by
  have h2 : (-D - (2:ℝ) • T) * (-D - (2:ℝ) • T) = D*D + (2:ℝ) • (D*T + T*D) + (4:ℝ) • (T*T) := by
    simp only [sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
    module
  rw [P, fromBlocks_multiply, h2, h.anti, h.tsq]
  congr 1
  · simp only [smul_mul_assoc, one_mul, smul_smul, pow_two]
  · simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  · simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  · simp only [smul_mul_assoc, one_mul, smul_smul]; module

theorem P_neg (h : Site e D T J) {t : ℝ} (ht : 0 ≤ t*e) : Neg (P e t D T * P e t D T) := by
  rw [P_sq h]
  rintro (x | x) (y | y) hxy
  · have hne : x ≠ y := fun c => hxy (by rw [c])
    simpa [one_apply_ne hne] using h.neg x y hne
  · have := mul_nonneg ht (h.tpos x y)
    simp only [fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul]; nlinarith
  · have := mul_nonneg ht (h.tpos x y)
    simp only [fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]; nlinarith
  · have hne : x ≠ y := fun c => hxy (by rw [c])
    have h1 := h.neg x y hne
    have h2 := h.jpos x y
    simp only [fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      one_apply_ne hne, smul_eq_mul]
    linarith

theorem T_row (h : Site e D T J) (x : ι) : ∃ y, T x y ≠ 0 := by
  by_contra hc
  push Not at hc
  have := congrFun (congrFun h.tsq x) x
  simp [mul_apply, hc] at this

theorem P_conn (h : Site e D T J) {t : ℝ} (ht : 0 < t*e) : Conn (P e t D T * P e t D T) := by
  rw [P_sq h]
  intro S hS hcl
  have cr {x y : ι} (hy : T x y ≠ 0) : ((-(2*(t*e))) • T) x y ≠ 0 := by
    rw [Matrix.smul_apply, smul_eq_mul]; exact mul_ne_zero (by linarith) hy
  have a1 {x : ι} (hx : Sum.inl x ∈ S) : ∃ y, Sum.inr y ∈ S := by
    obtain ⟨y, hy⟩ := T_row h x
    exact ⟨y, hcl _ hx _ (cr hy)⟩
  have a2 {x : ι} (hx : Sum.inr x ∈ S) : ∃ y, Sum.inl y ∈ S := by
    obtain ⟨y, hy⟩ := T_row h x
    exact ⟨y, hcl _ hx _ (cr hy)⟩
  have b1 {x : ι} (hx : Sum.inl x ∈ S) : Sum.inl ⁻¹' S = univ := by
    refine h.conn _ ⟨x, hx⟩ fun a ha b hb => ?_
    by_cases hab : a = b
    · rw [← hab]; exact ha
    · refine hcl _ ha _ ?_
      simpa only [fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, one_apply_ne hab, smul_zero,
        add_zero] using hb
  have b2 {x : ι} (hx : Sum.inr x ∈ S) : Sum.inr ⁻¹' S = univ := by
    refine h.conn _ ⟨x, hx⟩ fun a ha b hb => ?_
    by_cases hab : a = b
    · rw [← hab]; exact ha
    · refine hcl _ ha _ ?_
      have h1 := lt_of_le_of_ne (h.neg a b hab) hb
      have h2 := h.jpos a b
      simp only [fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        one_apply_ne hab, smul_eq_mul]
      apply ne_of_lt
      linarith
  have both : (∃ x, Sum.inl x ∈ S) ∧ ∃ y, Sum.inr y ∈ S := by
    obtain ⟨x | x, hx⟩ := hS
    · exact ⟨⟨x, hx⟩, a1 hx⟩
    · exact ⟨a2 hx, ⟨x, hx⟩⟩
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := both
  refine eq_univ_of_forall ?_
  rintro (z | z)
  · exact (b1 hx ▸ mem_univ z : z ∈ Sum.inl ⁻¹' S)
  · exact (b2 hy ▸ mem_univ z : z ∈ Sum.inr ⁻¹' S)

theorem dot_sum (x y : ι ⊕ ι → ℝ) :
    x ⬝ᵥ y = (x ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inl) + (x ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr) := Fintype.sum_sum_type _

theorem q_P (h : Site e D T J) (t : ℝ) (v : ι ⊕ ι → ℝ) : q (P e t D T) v =
    q D (v ∘ Sum.inl) + q D (v ∘ Sum.inr) + 4*((1+e) * ((v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr)) -
      (v ∘ Sum.inr) ⬝ᵥ (J *ᵥ (v ∘ Sum.inr))) + (t*e)^2 * (v ⬝ᵥ v) -
      4*(t*e) * ((v ∘ Sum.inl) ⬝ᵥ (T *ᵥ (v ∘ Sum.inr))) := by
  rw [q_eq (P_symm h t), P_sq h, fromBlocks_mulVec, dot_sum, dot_sum v v, q_eq h.dsym, q_eq h.dsym]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [symm_dot h.tsym (v ∘ Sum.inr) (v ∘ Sum.inl), dotProduct_comm (T *ᵥ (v ∘ Sum.inr))]
  ring

theorem q_path (h : Site e D T J) (t : ℝ) (v : ι ⊕ ι → ℝ) : q (P e t D T) v =
    (1-t) * q (P e 0 D T) v + t * q (P e 1 D T) v - t*(1-t)*e^2 * (v ⬝ᵥ v) := by
  rw [q_P h, q_P h 0, q_P h 1]; ring

theorem q_start (h : Site e D T J) (v : ι ⊕ ι → ℝ) : q D (v ∘ Sum.inl) + q D (v ∘ Sum.inr) +
    4*e*((v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr)) ≤ q (P e 0 D T) v := by
  rw [q_P h]
  have := h.jle (v ∘ Sum.inr)
  nlinarith

theorem start_unique (h : Site e D T J) (he : 0 < e) {u : ι → ℝ} {s : ℝ} (hu : Good D u s)
    {v : ι ⊕ ι → ℝ} {r : ℝ} (hv : Good (P e 0 D T) v r) : s = r := by
  let a := v ∘ Sum.inl
  let b := v ∘ Sum.inr
  have low (w : ι → ℝ) : r^2 * (w ⬝ᵥ w) ≤ q D w := by
    have := hv.least (Sum.elim w 0)
    rw [q_P h, dot_sum] at this
    simpa [q] using this
  have e1 : q (P e 0 D T) v = r^2 * (a ⬝ᵥ a + b ⬝ᵥ b) := by
    rw [q, hv.eig, dotProduct_smul, smul_dotProduct, dot_sum v v]
    simp only [smul_eq_mul, a, b]; ring
  have e2 := q_start h v
  have hb : b ⬝ᵥ b = 0 := by
    have := low a
    have := low b
    have := dot_self_nonneg b
    have : 4*e*(b ⬝ᵥ b) ≤ 0 := by linarith
    nlinarith
  have hb0 := dot_self_eq_zero' hb
  have ha : a ≠ 0 := by
    intro h0
    have := hv.unit
    rw [dot_sum, show v ∘ Sum.inl = a from rfl, show v ∘ Sum.inr = b from rfl, h0, hb0] at this
    simp at this
  have ev : D *ᵥ a = r • a := by
    funext x
    have := congrFun hv.eig (Sum.inl x)
    simpa [P, fromBlocks_mulVec, a] using this
  exact eig_unique h.dsym (hu.pos h.neg h.conn) (fun x => hv.nonneg _) ha hu.eig ev

theorem step_sign [Nonempty ι] (h : Site e D T J) (he : 0 < e) {κ : ℝ} (hκ : e^2/4 < κ)
    (low0 : ∀ v, κ * (v ⬝ᵥ v) ≤ q D v) (low1 : ∀ v, κ * (v ⬝ᵥ v) ≤ q (P e 1 D T) v)
    (h0 : ∃ u s, Good D u s ∧ s < 0) : ∃ u s, Good (P e 1 D T) u s ∧ s < 0 := by
  obtain ⟨u, s, hu, hs⟩ := h0
  have hu' : Good (P e 0 D T) (Sum.elim u 0) s := by
    refine ⟨?_, ?_, ?_, fun v => ?_⟩
    · rintro (x | x)
      · exact hu.nonneg x
      · exact le_rfl
    · rw [dot_sum]; simpa using hu.unit
    · rw [P, fromBlocks_mulVec]
      ext (x | x)
      · simp [hu.eig]
      · simp
    · refine le_trans ?_ (q_start h v)
      have a1 := hu.least (v ∘ Sum.inl)
      have a2 := hu.least (v ∘ Sum.inr)
      have a3 := dot_self_nonneg (v ∘ Sum.inr)
      rw [dot_sum]
      nlinarith [mul_nonneg he.le a3]
  refine sign_path (A := fun t => P e t D T) ?_ (fun t ht => ?_) (fun t ht a b c d hab hcd => ?_)
    (fun t ht a b hab => ?_) ⟨_, s, hu', hs⟩
  · unfold P
    exact continuous_const.matrix_fromBlocks (by fun_prop) (by fun_prop) continuous_const
  · rcases eq_or_lt_of_le ht.1 with rfl | hp
    · exact ⟨_, _, hu'⟩
    · exact exists_good (P_symm h t) (P_neg h (mul_pos hp he).le) (P_conn h (mul_pos hp he))
  · rcases eq_or_lt_of_le ht.1 with rfl | hp
    · exact (start_unique h he hu hab).symm.trans (start_unique h he hu hcd)
    · exact eig_unique (P_symm h t) (hab.pos (P_neg h (mul_pos hp he).le) (P_conn h (mul_pos hp he)))
        hcd.nonneg hcd.ne hab.eig hcd.eig
  · rintro rfl
    have e1 : q (P e t D T) a = 0 := by rw [q, hab.eig]; simp
    have e2 := q_path h t a
    have e3 := low1 a
    have e4 : κ ≤ q (P e 0 D T) a := by
      have a1 := low0 (a ∘ Sum.inl)
      have a2 := low0 (a ∘ Sum.inr)
      have a3 := dot_self_nonneg (a ∘ Sum.inr)
      have a4 := hab.unit
      rw [dot_sum] at a4
      nlinarith [q_start h a, mul_nonneg he.le a3]
    rw [hab.unit] at e2 e3
    have t1 := ht.1
    have t2 := ht.2
    have m1 := mul_le_mul_of_nonneg_left e4 (sub_nonneg.mpr t2)
    have m2 := mul_le_mul_of_nonneg_left e3 t1
    have m3 : t*(1-t)*e^2 ≤ e^2/4 := by nlinarith [mul_nonneg (sq_nonneg e) (sq_nonneg (2*t-1))]
    nlinarith

theorem Site.step (h : Site e D T J) (he : 0 < e) :
    Site e (P e 1 D T) (fromBlocks 0 1 1 0) (fromBlocks 0 T T 0) where
  dsym := P_symm h 1
  tsym := by rw [fromBlocks_transpose]; simp
  tsq := by rw [fromBlocks_multiply]; simp
  anti := by
    have r : e • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) - fromBlocks 0 T T 0 =
        fromBlocks (e • 1) (-T) (-T) (e • 1) := by
      rw [← fromBlocks_one, fromBlocks_smul]
      ext (x | x) (y | y) <;> simp
    rw [r, P, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, fromBlocks_smul]
    congr 1 <;> simp only [zero_mul, mul_zero, mul_one, one_mul, zero_add, add_zero] <;> module
  tpos := by
    rintro (x | x) (y | y) <;> simp [one_apply] <;> split <;> norm_num
  jpos := by
    rintro (x | x) (y | y) <;> simp [h.tpos]
  jle v := by
    rw [fromBlocks_mulVec, dot_sum, dot_sum v v]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, add_zero]
    let a := v ∘ Sum.inl
    let b := v ∘ Sum.inr
    have s := dot_self_nonneg (a - T *ᵥ b)
    have r : (T *ᵥ b) ⬝ᵥ (T *ᵥ b) = b ⬝ᵥ b := by rw [← symm_dot h.tsym, mulVec_mulVec, h.tsq, one_mulVec]
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, r, dotProduct_comm (T *ᵥ b) a] at s
    have w := symm_dot h.tsym b a
    rw [dotProduct_comm (T *ᵥ b) a] at w
    show a ⬝ᵥ (T *ᵥ b) + b ⬝ᵥ (T *ᵥ a) ≤ a ⬝ᵥ a + b ⬝ᵥ b
    linarith
  neg := P_neg h (by linarith)
  conn := P_conn h (by linarith)

end Step
end
end Theory.KitaevCut
