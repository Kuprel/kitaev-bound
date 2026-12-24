import Kitaev.Gap.Between
import Kitaev.Gap.RingMain

/-! From finitely many couplings to all couplings in between. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Ring
open Finset Theory.ManyBitPauli KitaevPauli KitaevPauli.Ring Filter Topology
open KitaevGap.Window (En hh sl Up Dn)
open scoped Fin.CommRing
noncomputable section

theorem NoiseLow.mono {e C νq ν dν : ℝ} {r N₀ N₁ : ℕ} (h : νq ≤ ν) (hN : N₀ ≤ N₁)
    (a : NoiseLow e r N₀ C νq dν) : NoiseLow e r N₁ C ν dν := by
  intro N _ hN' f
  have S : 0 ≤ (N:ℝ) * ∑ x, f x^2 := by
    have := sum_nonneg fun x (_ : x ∈ (univ : Finset (Bits N))) => sq_nonneg (f x); positivity
  have := a N (hN.trans hN') f
  have := mul_le_mul_of_nonneg_right h S
  linarith

theorem TwoLow.mono {e C θ θ' : ℝ} {r N₀ N₁ : ℕ} (h : θ' ≤ θ) (hN : N₀ ≤ N₁)
    (a : TwoLow e r N₀ C θ) : TwoLow e r N₁ C θ' := by
  intro N _ hN' f
  have S : 0 ≤ (N:ℝ) * ∑ x, f x^2 := by
    have := sum_nonneg fun x (_ : x ∈ (univ : Finset (Bits N))) => sq_nonneg (f x); positivity
  have := a N (hN.trans hN') f
  have := mul_le_mul_of_nonneg_right h S
  linarith

/-- A coupling between two others as an average. -/
theorem between {e₁ e₂ e : ℝ} (h : e₂ < e₁) (h1 : e₂ ≤ e) (h2 : e ≤ e₁) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ e = (1-t)*e₁+t*e₂ := by
  have p : 0 < e₁-e₂ := sub_pos.2 h
  refine ⟨(e₁-e)/(e₁-e₂), div_nonneg (by linarith) p.le, (div_le_one p).2 (by linarith), ?_⟩
  field_simp; ring

/-- Two bounds on the constants at every coupling between two certificates. The numbers `aᵢ` and
`bᵢ` are roots from below of what is left in each bound. -/
theorem noise_between {e₁ e₂ C ν₁ ν₂ d₁ d₂ s u A B a₁ a₂ b₁ b₂ : ℝ} {r N₀ : ℕ} (h : e₂ < e₁)
    (x : NoiseLow e₁ r N₀ C ν₁ d₁) (y : NoiseLow e₂ r N₀ C ν₂ d₂)
    (hA₁ : d₁ + a₁^2 ≤ s*e₁^2 + A) (hA₂ : d₂ + a₂^2 ≤ s*e₂^2 + A) (hA : s*(e₁-e₂)^2 ≤ (a₁+a₂)^2)
    (hB₁ : d₁ + u*ν₁ + b₁^2 ≤ s*e₁^2 + B) (hB₂ : d₂ + u*ν₂ + b₂^2 ≤ s*e₂^2 + B)
    (hB : (s+u*C)*(e₁-e₂)^2 ≤ (b₁+b₂)^2) {e : ℝ} (h1 : e₂ ≤ e) (h2 : e ≤ e₁) :
    ∃ ν d, NoiseLow e r N₀ C ν d ∧ d ≤ s*e^2 + A ∧ d + u*ν ≤ s*e^2 + B := by
  obtain ⟨t, t0, t1, rfl⟩ := between h h1 h2
  refine ⟨(1-t)*ν₁ + t*ν₂ + C*(t*(1-t)*(e₁-e₂)^2), (1-t)*d₁ + t*d₂, ?_, ?_, ?_⟩
  · intro N _ hN f
    have a := mul_le_mul_of_nonneg_left (x N hN f) (sub_nonneg.2 t1)
    have b := mul_le_mul_of_nonneg_left (y N hN f) t0
    have m := EF_mix e₁ e₂ t f
    have n := Noi_mix e₁ e₂ t r f
    have m' : C * _ = C * _ := congrArg (C * ·) m
    linarith
  · have := quad_ok t0 t1 (le_sub_iff_add_le'.2 hA₁) (le_sub_iff_add_le'.2 hA₂) hA
    linarith
  · have := quad_ok t0 t1 (le_sub_iff_add_le'.2 hB₁) (le_sub_iff_add_le'.2 hB₂) hB
    linarith

/-- The number of runs at every coupling between two certificates. -/
theorem two_between {e₁ e₂ C θ θ' : ℝ} {r N₀ : ℕ} (hC : 0 ≤ C) (h : e₂ < e₁)
    (a : TwoLow e₁ r N₀ C θ) (b : TwoLow e₂ r N₀ C θ)
    (hθ : θ' + C*(e₁-e₂)^2/4 ≤ θ) {e : ℝ} (h1 : e₂ ≤ e) (h2 : e ≤ e₁) : TwoLow e r N₀ C θ' := by
  obtain ⟨t, t0, t1, rfl⟩ := between h h1 h2
  exact TwoLow.mix t0 t1 hC hθ a b

/-- The bound for chains at `ε = 0` from the bounds nearby. -/
theorem ChainLow.zero {c δ : ℝ} (hδ : 0 < δ) (H : ∀ e, 0 < e → e ≤ δ → ChainLow e c) :
    ChainLow 0 c := by
  intro n hn φ u d
  have cont : Continuous fun e : ℝ => En (1+e) n φ := by unfold En hh; fun_prop
  have t : Tendsto (fun e : ℝ => En (1+e) n φ) (𝓝[>] 0) (𝓝 (En (1+0) n φ)) :=
    (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto t (Filter.mem_of_superset (Ioc_mem_nhdsGT hδ) fun e he =>
      H e he.1 he.2 n hn φ u d)

end
end Theory.KitaevGap.Ring
