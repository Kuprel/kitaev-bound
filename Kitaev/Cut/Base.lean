import Kitaev.Cut.Step

/-! The base of the recursion. A pair of blocks is cut at an empty run of the left block;
the cut certificate bounds the rest, the noise certificate bounds the cost of choosing the run. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Theory.KitaevCut
open Finset
noncomputable section

/-- Distinct positions have mean at least `(m+1)/2`. -/
theorem positions : ∀ (n : ℕ) (a : Fin n → ℝ), (∀ i, a i = 0 ∨ a i = 1) →
    (∑ i, a i) * (∑ i, a i + 1) / 2 ≤ ∑ i, a i * ((i:ℕ) + 1) ∧ ∑ i, a i ≤ n
  | 0, a, _ => by simp
  | n+1, a, h => by
    obtain ⟨p, q⟩ := positions n (fun i => a i.castSucc) fun i => h _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    push_cast
    rcases h (Fin.last n) with e | e <;> rw [e]
    · constructor <;> linarith
    · constructor
      · nlinarith
      · linarith

namespace Form
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

/-- An envelope that is one member of a family with bounded change costs little energy. -/
theorem env {C : Type} [Fintype C] (pos : ∀ ψ, 0 ≤ F.E ψ) (f : C → ℝ → ℝ) (c : C) {L m : ℝ} {y : X → ℝ}
    (one : ∀ a, ∑ c, f c a ^ 2 = 1) (lip : ∀ a b, ∑ c, (f c a - f c b)^2 ≤ L * (a-b)^2)
    {ψ : X → ℝ} (hψ : ∀ x, 0 ≤ ψ x) :
    F.E (fun x => m * f c (y x) * ψ x) ≤ m^2 * (F.E ψ + L * F.N (F.var y) ψ) := by
  have h := F.one_le (fun c x => m * f c (y x)) m (by
    intro x; simp only [mul_pow, ← mul_sum, one, mul_one]) pos c ψ
  refine h.trans ?_
  have := F.N_mono (m := F.dist fun c x => m * f c (y x)) (m' := fun k x => m^2 * L * F.var y k x) (by
    intro k x
    simp only [dist, ← mul_sub, mul_pow, ← mul_sum, var]
    have := mul_le_mul_of_nonneg_left (lip (y x) (y (F.σ k x))) (sq_nonneg m)
    linarith) hψ
  rw [N_smul] at this
  linarith

/-- **The base step.** `s`,`c`: the decision as a function of the content `a`. `m₁ f`: envelope of its change.
`m₂ g`: envelope of `s/√(a n)`. -/
theorem base {n : ℕ} (hn : 0 < n) (pos : ∀ ψ, 0 ≤ F.E ψ) {A : Fin n → X → ℝ} (h01 : ∀ i x, A i x = 0 ∨ A i x = 1)
    {a V : X → ℝ} (ha : ∀ x, a x = (∑ i, A i x)/n) {κ : X → ℝ} {C δ ρ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (cut : ∀ i, ∀ ψ : X → ℝ, (∀ x, 0 ≤ ψ x) → (∀ x, A i x = 0 → ψ x = 0) →
      ∑ x, (V x - δ * (n - ((i:ℕ)+1))) * ψ x ^ 2 ≤ F.E ψ)
    (noise : F.Noise (fun k x => ∑ i, |A i x - A i (F.σ k x)|) κ C)
    (few : ∀ k x, ∑ i, |A i x - A i (F.σ k x)| ≤ ρ)
    {s c : ℝ → ℝ} (circ : ∀ y, s y^2 + c y^2 = 1) (s0 : ∀ y, 0 ≤ s y) (c0 : ∀ y, 0 ≤ c y) (sz : s 0 = 0)
    {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂] (f : I₁ → ℝ → ℝ) (i₁ : I₁) (g : I₂ → ℝ → ℝ) (i₂ : I₂)
    {L₁ L₂ m₁ m₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (f0 : ∀ y, 0 ≤ f i₁ y) (g0 : ∀ y, 0 ≤ g i₂ y)
    (f1 : ∀ y, ∑ c, f c y ^ 2 = 1) (g1 : ∀ y, ∑ c, g c y ^ 2 = 1)
    (f2 : ∀ y z, ∑ c, (f c y - f c z)^2 ≤ L₁ * (y-z)^2) (g2 : ∀ y z, ∑ c, (g c y - g c z)^2 ≤ L₂ * (y-z)^2)
    (e1 : ∀ y z, 0 ≤ y → 0 ≤ z → (s y - s z)^2 + (c y - c z)^2 ≤ (m₁ * f i₁ y) * (m₁ * f i₁ z) * (y-z)^2)
    (e2 : ∀ y : ℝ, 1 ≤ y*n → y ≤ 1 → s y ^ 2 ≤ (m₂ * g i₂ y)^2 * (y*n))
    {ψ : X → ℝ} (hψ : ∀ x, 0 ≤ ψ x) :
    ∑ x, (s (a x)^2 * (V x - δ * (n - (a x * n + 1)/2)) - κ x * (ρ/n^2 * (m₁ * f i₁ (a x))^2 + (m₂ * g i₂ (a x))^2 +
      ρ/n^2 * (ρ/n^2*C*m₁^2*L₁ + C*m₂^2*L₂))) * ψ x^2 ≤
      (1 + ρ/n^2*C*m₁^2*(1+L₁*(ρ/n^2*C)) + C*m₂^2*(1+L₂*(ρ/n^2*C))) * F.E ψ := by
  classical
  have NR : (0:ℝ) < n := by exact_mod_cast hn
  have a0 : ∀ x, 0 ≤ a x := fun x => by
    rw [ha]; exact div_nonneg (sum_nonneg fun i _ => by rcases h01 i x with h | h <;> simp [h]) NR.le
  have an : ∀ x, ∑ i, A i x = a x * n := fun x => by rw [ha]; field_simp
  have asq : ∀ i x, A i x ^ 2 = A i x := fun i x => by rcases h01 i x with h | h <;> simp [h]
  -- noise of the content
  have va : F.Noise (F.var a) (fun x => ρ/n^2 * κ x) (ρ/n^2*C) := by
    intro φ hφ
    have := F.N_mono (m := F.var a) (m' := fun k x => ρ/n^2 * ∑ i, |A i x - A i (F.σ k x)|) (by
      intro k x
      have t0 : 0 ≤ ∑ i, |A i x - A i (F.σ k x)| := sum_nonneg fun _ _ => abs_nonneg _
      have t1 : |∑ i, (A i x - A i (F.σ k x))| ≤ ∑ i, |A i x - A i (F.σ k x)| := abs_sum_le_sum_abs _ _
      have t2 : a x - a (F.σ k x) = (∑ i, (A i x - A i (F.σ k x)))/n := by
        rw [ha, ha, ← sub_div, sum_sub_distrib]
      rw [var, t2, div_pow, ← sq_abs]
      have t3 : |∑ i, (A i x - A i (F.σ k x))|^2 ≤ ρ * ∑ i, |A i x - A i (F.σ k x)| := by
        rw [pow_two]; exact mul_le_mul (t1.trans (few k x)) t1 (abs_nonneg _) hρ
      calc _ ≤ (ρ * ∑ i, |A i x - A i (F.σ k x)|)/n^2 := by gcongr
        _ = _ := by ring) hφ
    rw [N_smul] at this
    have h := mul_le_mul_of_nonneg_left (noise φ hφ) (by positivity : 0 ≤ ρ/n^2)
    refine this.trans (h.trans (le_of_eq ?_))
    rw [mul_add, mul_sum]; congr 1
    · exact sum_congr rfl fun x _ => by ring
    · ring
  -- the family of weights
  let w : Option (Fin n) → X → ℝ := fun o x => o.elim (c (a x)) fun i => s (a x) * (A i x / √(∑ i, A i x))
  have sN : ∀ x, ¬ 0 < ∑ i, A i x → s (a x) = 0 := fun x h => by
    have : ∑ i, A i x = 0 := le_antisymm (not_lt.1 h) (sum_nonneg fun i _ => by rcases h01 i x with h | h <;> simp [h])
    rw [ha, this, zero_div, sz]
  have K1 : ∀ x, 0 < ∑ i, A i x → ∑ i, (A i x / √(∑ i, A i x))^2 = 1 := fun x h => by
    simp only [div_pow, asq, Real.sq_sqrt h.le, ← sum_div]; exact div_self h.ne'
  have sK : ∀ x, s (a x)^2 * ∑ i, (A i x / √(∑ i, A i x))^2 = s (a x)^2 := fun x => by
    by_cases h : 0 < ∑ i, A i x
    · rw [K1 x h, mul_one]
    · rw [sN x h]; ring
  have w1 : ∀ x, ∑ o, w o x ^ 2 = 1 := fun x => by
    simp only [w, Fintype.sum_option, Option.elim, mul_pow, ← mul_sum]
    rw [sK]; linarith [circ (a x)]
  have wd : ∀ k x, F.dist w k x ≤ (m₁ * f i₁ (a x)) * (m₁ * f i₁ (a (F.σ k x))) * F.var a k x +
      (m₂ * g i₂ (a x)) * (m₂ * g i₂ (a (F.σ k x))) * ∑ i, |A i x - A i (F.σ k x)| := by
    intro k x
    set x' := F.σ k x
    have e := e1 (a x) (a x') (a0 x) (a0 x')
    have u0 := mul_nonneg hm₂ (g0 (a x))
    have u0' := mul_nonneg hm₂ (g0 (a x'))
    have t0 : 0 ≤ ∑ i, |A i x - A i x'| := sum_nonneg fun _ _ => abs_nonneg _
    have key : ∑ i, (s (a x) * (A i x / √(∑ i, A i x)) - s (a x') * (A i x' / √(∑ i, A i x')))^2 ≤
        (s (a x) - s (a x'))^2 + (m₂ * g i₂ (a x)) * (m₂ * g i₂ (a x')) * ∑ i, |A i x - A i x'| := by
      by_cases h : 0 < ∑ i, A i x
      · by_cases h' : 0 < ∑ i, A i x'
        · have cd := cut_dist (fun i => h01 i x) (fun i => h01 i x') h h'
          have ex : ∑ i, (s (a x) * (A i x / √(∑ i, A i x)) - s (a x') * (A i x' / √(∑ i, A i x')))^2 =
              (s (a x) - s (a x'))^2 + s (a x) * s (a x') *
                ∑ i, (A i x / √(∑ i, A i x) - A i x' / √(∑ i, A i x'))^2 := by
            have k1 := K1 x h
            have k2 := K1 x' h'
            have r1 : ∑ i, (s (a x) * (A i x / √(∑ i, A i x)) - s (a x') * (A i x' / √(∑ i, A i x')))^2 =
              (s (a x)^2 - s (a x)*s (a x')) * ∑ i, (A i x / √(∑ i, A i x))^2 +
              (s (a x')^2 - s (a x)*s (a x')) * ∑ i, (A i x' / √(∑ i, A i x'))^2 + s (a x) * s (a x') *
                ∑ i, (A i x / √(∑ i, A i x) - A i x' / √(∑ i, A i x'))^2 := by
              rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
              exact sum_congr rfl fun i _ => by ring
            rw [r1, k1, k2]; ring
          rw [ex]
          have ge1 : ∀ x, 0 < ∑ i, A i x → 1 ≤ a x * n := fun x h => by
            rw [← an]
            obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
            rcases h01 i x with q | q
            · exact absurd q hi
            · rw [← q]; exact single_le_sum (f := fun i => A i x)
                (fun i _ => by rcases h01 i x with h | h <;> simp [h]) (mem_univ i)
          have le1 : ∀ x, a x ≤ 1 := fun x => by
            rw [ha, div_le_one NR]; exact (positions n (fun i => A i x) fun i => h01 i x).2
          have sb : ∀ x, 0 < ∑ i, A i x → s (a x) / √(∑ i, A i x) ≤ m₂ * g i₂ (a x) := fun x h => by
            rw [div_le_iff₀ (Real.sqrt_pos.2 h)]
            have := e2 (a x) (ge1 x h) (le1 x)
            rw [← an, ← Real.sq_sqrt h.le, ← mul_pow] at this
            exact (sq_le_sq₀ (s0 _) (mul_nonneg (mul_nonneg hm₂ (g0 _)) (Real.sqrt_nonneg _))).1 this
          have p := mul_le_mul (sb x h) (sb x' h') (div_nonneg (s0 _) (Real.sqrt_nonneg _)) u0
          have := mul_le_mul_of_nonneg_left cd (mul_nonneg (s0 (a x)) (s0 (a x')))
          have r : s (a x) * s (a x') * ((∑ i, |A i x - A i x'|) / (√(∑ i, A i x) * √(∑ i, A i x'))) =
              s (a x) / √(∑ i, A i x) * (s (a x') / √(∑ i, A i x')) * ∑ i, |A i x - A i x'| := by
            field_simp
          rw [r] at this
          linarith [mul_le_mul_of_nonneg_right p t0]
        · rw [sN x' h']
          simp only [zero_mul, sub_zero, mul_pow, ← mul_sum]
          rw [sK]; linarith [mul_nonneg (mul_nonneg u0 u0') t0]
      · rw [sN x h]
        simp only [zero_mul, zero_sub, neg_sq, mul_pow, ← mul_sum]
        rw [sK]; linarith [mul_nonneg (mul_nonneg u0 u0') t0]
    simp only [dist, w, Fintype.sum_option, Option.elim]
    simp only [var] at e ⊢
    linarith
  have gl := F.glue w w1 (fun o x => o.elim 0 fun i => V x - δ * (n - ((i:ℕ)+1))) ψ (by
    rintro (_ | i)
    · simpa using pos _
    · refine cut i _ (fun x => mul_nonneg (mul_nonneg (s0 _) (div_nonneg ?_ (Real.sqrt_nonneg _))) (hψ x)) fun x h => ?_
      · rcases h01 i x with h | h <;> simp [h]
      · simp [w, h])
  have nw := F.N_mono wd hψ
  rw [N_add, N_move, N_move] at nw
  have fψ : ∀ x, 0 ≤ m₁ * f i₁ (a x) * ψ x := fun x => mul_nonneg (mul_nonneg hm₁ (f0 _)) (hψ x)
  have gψ : ∀ x, 0 ≤ m₂ * g i₂ (a x) * ψ x := fun x => mul_nonneg (mul_nonneg hm₂ (g0 _)) (hψ x)
  have n1 := va _ fψ
  have n2 := noise _ gψ
  have v := va ψ hψ
  have E1 := F.env pos f i₁ (m := m₁) (y := a) f1 f2 hψ
  have E2 := F.env pos g i₂ (m := m₂) (y := a) g1 g2 hψ
  have q0 : 0 ≤ ρ/n^2*C := by positivity
  have E1' := mul_le_mul_of_nonneg_left (E1.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left v hL₁) _) (sq_nonneg m₁))) q0
  have E2' := mul_le_mul_of_nonneg_left (E2.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left v hL₂) _) (sq_nonneg m₂))) hC
  -- the mean of the cut positions
  have mp : ∑ x, s (a x)^2 * (V x - δ * (n - (a x * n + 1)/2)) * ψ x^2 ≤
      ∑ x, (∑ o, w o x ^ 2 * (o.elim 0 fun i : Fin n => V x - δ * (n - ((i:ℕ)+1)))) * ψ x ^ 2 := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp only [w, Fintype.sum_option, Option.elim, mul_zero, zero_add]
    by_cases h : 0 < ∑ i, A i x
    · have p := (positions n (fun i => A i x) fun i => h01 i x).1
      have r1 : ∑ i : Fin n, (s (a x) * (A i x / √(∑ i, A i x)))^2 * (V x - δ * (n - ((i:ℕ)+1))) =
          s (a x)^2 * ((V x - δ*n) + δ * ((∑ i : Fin n, A i x * ((i:ℕ)+1)) / ∑ i, A i x)) := by
        have : ∀ i : Fin n, (s (a x) * (A i x / √(∑ i, A i x)))^2 * (V x - δ * (n - ((i:ℕ)+1))) =
            s (a x)^2 * ((V x - δ*n) * (A i x / ∑ i, A i x) + δ * (A i x * ((i:ℕ)+1) / ∑ i, A i x)) := fun i => by
          rw [mul_pow, div_pow, asq, Real.sq_sqrt h.le]; ring
        rw [sum_congr rfl fun i _ => this i, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div,
          ← sum_div, div_self h.ne', mul_one]
      rw [r1]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have : (a x * n + 1)/2 ≤ (∑ i : Fin n, A i x * ((i:ℕ)+1)) / ∑ i, A i x := by
        rw [le_div_iff₀ h, ← an]; linarith
      nlinarith [mul_le_mul_of_nonneg_left this hδ]
    · rw [sN x h]; simp
  have sum_eq : ∑ x, (s (a x)^2 * (V x - δ * (n - (a x * n + 1)/2)) - κ x * (ρ/n^2 * (m₁ * f i₁ (a x))^2 +
      (m₂ * g i₂ (a x))^2 + ρ/n^2 * (ρ/n^2*C*m₁^2*L₁ + C*m₂^2*L₂))) * ψ x^2 =
      ∑ x, s (a x)^2 * (V x - δ * (n - (a x * n + 1)/2)) * ψ x^2 -
        ∑ x, ρ/n^2 * κ x * (m₁ * f i₁ (a x) * ψ x)^2 - ∑ x, κ x * (m₂ * g i₂ (a x) * ψ x)^2 -
        (ρ/n^2*C*m₁^2*L₁ + C*m₂^2*L₂) * ∑ x, ρ/n^2 * κ x * ψ x^2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [sum_eq]
  nlinarith

end Form
end
end Theory.KitaevCut
