import Kitaev.Cut.Cut

/-! The right soft end as an inequality for sums over words. `Λ` acts on the bits below `a`. -/

set_option autoImplicit false
namespace Theory.KitaevCut
open Finset Matrix
noncomputable section

section Soft
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The swap of the first bit. -/
def X (ι : Type) [DecidableEq ι] : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 0 1 1 0

/-- Bonds beyond the first site: `P e 0 D T` anticommutes with the swap up to the next bond. -/
theorem swap_anti (e : ℝ) (D T : Matrix ι ι ℝ) :
    P e 0 D T * X ι + X ι * P e 0 D T = -((2:ℝ) • fromBlocks 0 T T 0) := by
  rw [P, X, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, fromBlocks_smul, fromBlocks_neg]
  congr 1 <;> simp <;> module

end Soft

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : ℝ} {D T J : Matrix ι ι ℝ}

theorem image {M : Matrix ι ι ℝ} (h : Mᵀ = M) (h2 : M*M = 1) (v : ι → ℝ) : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ v := by
  rw [← symm_dot h, mulVec_mulVec, h2, one_mulVec]

omit [Fintype ι] in
theorem X_symm : (X ι)ᵀ = X ι := by rw [X, fromBlocks_transpose]; simp
theorem X_sq : X ι * X ι = 1 := by rw [X, fromBlocks_multiply]; simp

theorem dot_sum_right {κ : Type} [Fintype κ] (s : Finset ℕ) (a : κ → ℝ) (c : ℕ → ℝ) (b : ℕ → κ → ℝ) :
    a ⬝ᵥ (∑ u ∈ s, c u • b u) = ∑ u ∈ s, c u * (a ⬝ᵥ b u) := by
  rw [dotProduct_sum]; exact sum_congr rfl fun u _ => by rw [dotProduct_smul, smul_eq_mul]

theorem soft_gen (h : Site e D T J) (p : ℕ) {Λ : ℕ → ℕ → ℝ} (sΛ : ∀ u < p, ∀ w < p, Λ u w = Λ w u)
    (v : ℕ → ι ⊕ ι → ℝ) : 0 ≤ ∑ u ∈ range p, q (P e 0 D T) (v u) -
      2 * ∑ u ∈ range p, ∑ w ∈ range p, Λ u w * (v u ⬝ᵥ ((fromBlocks 0 T T 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *ᵥ v w)) +
      ∑ u ∈ range p, (∑ w ∈ range p, Λ u w • v w) ⬝ᵥ (∑ w ∈ range p, Λ u w • v w) := by
  have ps := P_symm h 0
  have e1 : ∀ u, (X ι *ᵥ ∑ w ∈ range p, Λ u w • v w) = ∑ w ∈ range p, Λ u w • (X ι *ᵥ v w) := fun u => by
    rw [mulVec_sum]; exact sum_congr rfl fun w _ => mulVec_smul _ _ _
  have t : ∀ u, (P e 0 D T *ᵥ v u + X ι *ᵥ ∑ w ∈ range p, Λ u w • v w) ⬝ᵥ (P e 0 D T *ᵥ v u + X ι *ᵥ ∑ w ∈ range p, Λ u w • v w) =
      q (P e 0 D T) (v u) + 2 * ∑ w ∈ range p, Λ u w * ((P e 0 D T *ᵥ v u) ⬝ᵥ (X ι *ᵥ v w)) +
        (∑ w ∈ range p, Λ u w • v w) ⬝ᵥ (∑ w ∈ range p, Λ u w • v w) := by
    intro u
    rw [add_dotProduct, dotProduct_add, dotProduct_add, image X_symm X_sq,
      dotProduct_comm (X ι *ᵥ ∑ w ∈ range p, Λ u w • v w), e1, dot_sum_right, q]
    ring
  have s : 2 * ∑ u ∈ range p, ∑ w ∈ range p, Λ u w * ((P e 0 D T *ᵥ v u) ⬝ᵥ (X ι *ᵥ v w)) =
      -(2 * ∑ u ∈ range p, ∑ w ∈ range p, Λ u w * (v u ⬝ᵥ ((fromBlocks 0 T T 0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) *ᵥ v w))) := by
    have c : ∑ u ∈ range p, ∑ w ∈ range p, Λ u w * ((P e 0 D T *ᵥ v u) ⬝ᵥ (X ι *ᵥ v w)) =
        ∑ u ∈ range p, ∑ w ∈ range p, Λ u w * ((X ι *ᵥ v u) ⬝ᵥ (P e 0 D T *ᵥ v w)) := by
      rw [sum_comm]
      refine sum_congr rfl fun u hu => sum_congr rfl fun w hw => ?_
      rw [sΛ w (mem_range.1 hw) u (mem_range.1 hu), dotProduct_comm]
    rw [two_mul]
    nth_rewrite 2 [c]
    rw [← sum_add_distrib, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun w _ => ?_
    rw [← symm_dot ps, ← symm_dot X_symm, mulVec_mulVec, mulVec_mulVec, ← mul_add, ← dotProduct_add, ← add_mulVec,
      swap_anti, neg_mulVec, smul_mulVec, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    ring
  have r : 0 ≤ ∑ u ∈ range p, (P e 0 D T *ᵥ v u + X ι *ᵥ ∑ w ∈ range p, Λ u w • v w) ⬝ᵥ
      (P e 0 D T *ᵥ v u + X ι *ᵥ ∑ w ∈ range p, Λ u w • v w) := sum_nonneg fun _ _ => dot_self_nonneg _
  simp only [t, sum_add_distrib, ← mul_sum] at r
  linarith
end

namespace Window

/-- `Λ` on the bits below `a`. -/
def act (a : ℕ) (Λ : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) (x : ℕ) : ℝ := ∑ w ∈ range (2^a), Λ (x % 2^a) w * φ (w + 2^a*(x / 2^a))

theorem act_apply {a : ℕ} (Λ : ℕ → ℕ → ℝ) (φ : ℕ → ℝ) {u : ℕ} (hu : u < 2^a) (y : ℕ) :
    act a Λ φ (u+2^a*y) = ∑ w ∈ range (2^a), Λ u w * φ (w+2^a*y) := by
  rw [act, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hu, zero_add]

theorem dot_wd' (m : ℕ) (u v : Cube m ⊕ Cube m → ℝ) :
    u ⬝ᵥ v = ∑ x ∈ range (2^(m+1)), u (wd (m+1) x) * v (wd (m+1) x) := dot_wd (m+1) u v
theorem J_wd' (m : ℕ) (u : Cube m ⊕ Cube m → ℝ) {y : ℕ} (hy : y < 2^(m+1)) :
    ((fromBlocks 0 (T m) (T m) 0 : Matrix (Cube m ⊕ Cube m) (Cube m ⊕ Cube m) ℝ) *ᵥ u) (wd (m+1) y) =
      u (wd (m+1) (y ^^^ msk (m+1) 0)) := J_wd (m+1) u hy

/-- **Soft right end on words.** -/
theorem soft_right {e : ℝ} (he : 0 < e) {n a : ℕ} (ha : a < n) {Λ : ℕ → ℕ → ℝ}
    (sΛ : ∀ u < 2^a, ∀ w < 2^a, Λ u w = Λ w u) (φ : ℕ → ℝ) :
    0 ≤ ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range (n-a), hh (1+e) n (a+(k+1)) φ + ∑ x ∈ range (2^n), act a Λ φ x^2 -
      2 * ∑ x ∈ range (2^n), φ x * act a Λ φ (x ^^^ msk n a) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = a+(m+1) := ⟨n-a-1, by omega⟩
  -- one configuration for every word
  have ex : ∀ f : ℕ → ℝ, ∃ v : Cube m ⊕ Cube m → ℝ, ∀ y < 2^(m+1), v (wd (m+1) y) = f y := by
    classical
    intro f
    refine ⟨fun c : Cube (m+1) => if h : ∃ x, x < 2^(m+1) ∧ wd (m+1) x = c then f h.choose else 0, fun x hx => ?_⟩
    have h : ∃ y, y < 2^(m+1) ∧ wd (m+1) y = wd (m+1) x := ⟨x, hx, rfl⟩
    simp only [dif_pos h]
    rw [wd_inj (m+1) _ _ h.choose_spec.1 hx h.choose_spec.2]
  choose v hv using fun u => ex fun y => φ (u+2^a*y)
  have key := soft_gen (site he m) (2^a) sΛ v
  -- the three terms
  have f1 : ∀ u, q (P e 0 (D e m) (T m)) (v u) = ∑ y ∈ range (2^(m+1)), φ (u+2^a*y)^2 +
      ∑ k ∈ range (m+1), hh (1+e) (m+1) (k+1) (fun y => φ (u+2^a*y)) := by
    intro u
    have p1 := q_P (site he m) 1 (v u)
    have p0 := q_P (site he m) 0 (v u)
    have c : q (P e 1 (D e m) (T m)) (v u) = En (1+e) (m+1) fun y => φ (u+2^a*y) := by
      refine (q_chain he (m+1) (v u)).trans ?_
      have : ∀ ψ : ℕ → ℝ, (∀ y < 2^(m+1), ψ y = φ (u+2^a*y)) → En (1+e) (m+1) ψ = En (1+e) (m+1) fun y => φ (u+2^a*y) := by
        intro ψ hψ
        rw [En, En]; congr 1
        · exact sum_congr rfl fun y hy => by rw [hψ y (mem_range.1 hy)]
        · refine sum_congr rfl fun k _ => sum_congr rfl fun y hy => ?_
          rw [hψ y (mem_range.1 hy), hψ _ (Nat.xor_lt_two_pow (mem_range.1 hy) (msk_lt _ _))]
      exact this _ fun y hy => hv u y hy
    have h0 : hh (1+e) (m+1) 0 (fun y => φ (u+2^a*y)) = e^2 * (v u ⬝ᵥ v u) -
        2*e * (v u ⬝ᵥ ((fromBlocks 0 (T m) (T m) 0 : Matrix (Cube m ⊕ Cube m) (Cube m ⊕ Cube m) ℝ) *ᵥ v u)) := by
      have j : v u ⬝ᵥ ((fromBlocks 0 (T m) (T m) 0 : Matrix (Cube m ⊕ Cube m) (Cube m ⊕ Cube m) ℝ) *ᵥ v u) =
          ∑ y ∈ range (2^(m+1)), φ (u+2^a*y) * φ (u+2^a*(y ^^^ msk (m+1) 0)) := by
        rw [dot_wd']
        refine sum_congr rfl fun y hy => ?_
        rw [J_wd' m _ (mem_range.1 hy), hv u y (mem_range.1 hy), hv u _ (Nat.xor_lt_two_pow (mem_range.1 hy) (msk_lt _ _))]
      have d : v u ⬝ᵥ v u = ∑ y ∈ range (2^(m+1)), φ (u+2^a*y)^2 :=
        (dot_wd' m (v u) (v u)).trans (sum_congr rfl fun y hy => by rw [hv u y (mem_range.1 hy), pow_two])
      rw [j, d, hh, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [sl, if_pos rfl]; ring
    have tt : v u ⬝ᵥ ((fromBlocks 0 (T m) (T m) 0 : Matrix (Cube m ⊕ Cube m) (Cube m ⊕ Cube m) ℝ) *ᵥ v u) =
        2 * ((v u ∘ Sum.inl) ⬝ᵥ (T m *ᵥ (v u ∘ Sum.inr))) := by
      rw [fromBlocks_mulVec, dot_sum]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, add_zero]
      rw [symm_dot (site he m).tsym (v u ∘ Sum.inr) (v u ∘ Sum.inl), dotProduct_comm (T m *ᵥ (v u ∘ Sum.inr))]; ring
    have E : En (1+e) (m+1) (fun y => φ (u+2^a*y)) = ∑ y ∈ range (2^(m+1)), φ (u+2^a*y)^2 +
        (∑ k ∈ range (m+1), hh (1+e) (m+1) (k+1) (fun y => φ (u+2^a*y)) + hh (1+e) (m+1) 0 (fun y => φ (u+2^a*y))) := by
      rw [En, sum_range_succ' _ (m+1)]
    rw [c, E, h0, tt] at p1
    rw [p0]; linarith
  have f2 : ∀ u w, v u ⬝ᵥ ((fromBlocks 0 (T m) (T m) 0 : Matrix (Cube m ⊕ Cube m) (Cube m ⊕ Cube m) ℝ) *ᵥ v w) =
      ∑ y ∈ range (2^(m+1)), φ (u+2^a*y) * φ (w+2^a*(y ^^^ msk (m+1) 0)) := by
    intro u w
    rw [dot_wd']
    refine sum_congr rfl fun y hy => ?_
    rw [J_wd' m _ (mem_range.1 hy), hv u y (mem_range.1 hy), hv w _ (Nat.xor_lt_two_pow (mem_range.1 hy) (msk_lt _ _))]
  have f3 : ∀ u < 2^a, (∑ w ∈ range (2^a), Λ u w • v w) ⬝ᵥ (∑ w ∈ range (2^a), Λ u w • v w) =
      ∑ y ∈ range (2^(m+1)), act a Λ φ (u+2^a*y)^2 := by
    intro u hu
    rw [dot_wd']
    refine sum_congr rfl fun y hy => ?_
    have : (∑ w ∈ range (2^a), Λ u w • v w) (wd (m+1) y) = act a Λ φ (u+2^a*y) := by
      have sa : ∀ c : Cube m ⊕ Cube m, (∑ w ∈ range (2^a), Λ u w • v w) c = ∑ w ∈ range (2^a), Λ u w * v w c := fun c => by
        rw [Finset.sum_apply]; rfl
      rw [act_apply Λ φ hu]
      exact (sa _).trans (sum_congr rfl fun w _ => congrArg _ (hv w y (mem_range.1 hy)))
    exact (congrArg₂ (· * ·) this this).trans (pow_two _).symm
  have f3' := sum_congr (s₁ := range (2^a)) rfl fun u hu => f3 u (mem_range.1 hu)
  rw [f3'] at key
  simp only [f1, f2] at key
  have g1 : ∑ x ∈ range (2^(a+(m+1))), φ x * act a Λ φ (x ^^^ msk (a+(m+1)) a) =
      ∑ u ∈ range (2^a), ∑ w ∈ range (2^a), Λ u w * ∑ y ∈ range (2^(m+1)), φ (u+2^a*y) * φ (w+2^a*(y ^^^ msk (m+1) 0)) := by
    rw [split_pow]
    refine sum_congr rfl fun u hu => ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y hy => ?_
    have hu := mem_range.1 hu
    have := xor_mid (v := 0) hu (mem_range.1 hy) (msk_lt (m+1) 0)
    have ms := msk_add (n := a+(m+1)) (p := a) (by omega) 0
    rw [add_zero, show a+(m+1)-a = m+1 by omega] at ms
    rw [ms]
    simp only [mul_zero, add_zero] at this
    rw [this, act_apply Λ φ hu, mul_sum]
    exact sum_congr rfl fun w _ => by ring
  have g2 : ∑ k ∈ range (a+(m+1)-a), hh (1+e) (a+(m+1)) (a+(k+1)) φ =
      ∑ u ∈ range (2^a), ∑ k ∈ range (m+1), hh (1+e) (m+1) (k+1) (fun y => φ (u+2^a*y)) := by
    rw [show a+(m+1)-a = m+1 by omega, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have := hh_split (g := 1+e) (n := a+(m+1)) (p := a) (k := k+1) (by omega) φ (fun h => absurd h (Nat.succ_ne_zero k))
    rwa [show a+(m+1)-a = m+1 by omega] at this
  rw [split_pow a (m+1) fun x => φ x^2, split_pow a (m+1) fun x => act a Λ φ x^2, g1, g2]
  rw [sum_add_distrib] at key
  linarith

end Window
end
end Theory.KitaevCut
