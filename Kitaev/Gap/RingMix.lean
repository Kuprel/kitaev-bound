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

/-- The same average with two different gains per run. -/
theorem NoiseLow.mix' {e₁ e₂ t C νq dν₁ dν₂ ν : ℝ} {r N₀ : ℕ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hC : 0 ≤ C)
    (hν : νq + C*(e₁-e₂)^2/4 ≤ ν)
    (a : NoiseLow e₁ r N₀ C νq dν₁) (b : NoiseLow e₂ r N₀ C νq dν₂) :
    NoiseLow ((1-t)*e₁+t*e₂) r N₀ C ν ((1-t)*dν₁+t*dν₂) := by
  intro N _ hN f
  have a := mul_le_mul_of_nonneg_left (a N hN f) (sub_nonneg.2 h1)
  have b := mul_le_mul_of_nonneg_left (b N hN f) h0
  have m := EF_mix e₁ e₂ t f
  have n := Noi_mix e₁ e₂ t r f
  have S : 0 ≤ (N:ℝ) * ∑ x, f x^2 := by
    have := sum_nonneg fun x (_ : x ∈ (univ : Finset (Bits N))) => sq_nonneg (f x); positivity
  have q : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have w : C*(t*(1-t)*(e₁-e₂)^2) * (N * ∑ x, f x^2) ≤ (ν-νq) * (N * ∑ x, f x^2) := by
    refine mul_le_mul_of_nonneg_right ?_ S
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q (sq_nonneg (e₁-e₂))) hC
    linarith
  have m' : C * _ = C * _ := congrArg (C * ·) m
  linarith

/-- A coupling between two others as an average. -/
theorem between {e₁ e₂ e : ℝ} (h : e₂ < e₁) (h1 : e₂ ≤ e) (h2 : e ≤ e₁) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ e = (1-t)*e₁+t*e₂ := by
  have p : 0 < e₁-e₂ := sub_pos.2 h
  refine ⟨(e₁-e)/(e₁-e₂), div_nonneg (by linarith) p.le, (div_le_one p).2 (by linarith), ?_⟩
  field_simp; ring

/-- The gain at every coupling between two certificates. -/
theorem noise_between {e₁ e₂ C νq dν₁ dν₂ ν c G s : ℝ} {r N₀ : ℕ} (hC : 0 ≤ C) (hs : 0 ≤ s)
    (h : e₂ < e₁)
    (a : NoiseLow e₁ r N₀ C νq dν₁) (b : NoiseLow e₂ r N₀ C νq dν₂) (hν : νq + C*(e₁-e₂)^2/4 ≤ ν)
    (g₁ : G + s*(e₁-e₂)^2/4 ≤ c + s*e₁^2 - dν₁) (g₂ : G + s*(e₁-e₂)^2/4 ≤ c + s*e₂^2 - dν₂) {e : ℝ}
    (h1 : e₂ ≤ e) (h2 : e ≤ e₁) :
    ∃ dν, NoiseLow e r N₀ C ν dν ∧ G ≤ c + s*e^2 - dν := by
  obtain ⟨t, t0, t1, rfl⟩ := between h h1 h2
  refine ⟨_, NoiseLow.mix' t0 t1 hC hν a b, ?_⟩
  have q : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have w := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q (sq_nonneg (e₁-e₂))) hs
  have a := mul_le_mul_of_nonneg_left g₁ (sub_nonneg.2 t1)
  have b := mul_le_mul_of_nonneg_left g₂ t0
  linarith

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

/-- **The gap on the whole range from its three parts.** -/
theorem gap_range {ε₀ c C νq C₀ θ G : ℝ} {r N₀ : ℕ} (hr : 1 ≤ r) (h0 : 0 < ε₀)
    (ch : ∀ e, 0 < e → e ≤ ε₀ → ChainLow e c)
    (no : ∀ e, 0 ≤ e → e ≤ ε₀ → ∃ dν, NoiseLow e r N₀ C νq dν ∧ G ≤ c + ((r:ℝ)-1)*e^2 - dν)
    (tw : ∀ e, 0 ≤ e → e ≤ ε₀ → TwoLow e r N₀ C₀ θ)
    (G1 : G ≤ 1) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (ν0 : 0 ≤ νq) (C0 : 0 ≤ C) (C0' : 0 ≤ C₀)
    (hδ : 2*νq < G*θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Set.Icc (1/(2+ε₀)) (1/2), ∀ (N : ℕ) [NeZero N], 2 < N →
    Separated N α δ := by
  have p : 0 < 2+ε₀ := by linarith
  refine uniform_gap (r := r) (N₀ := N₀) (C := C) (νq := νq) (C₀ := C₀) (θ := θ) (G := G) hr
      (by positivity) (one_div_le_one_div_of_le (by norm_num) (by linarith)) (fun α hα => ?_) G1 θ0
      θ1 ν0 C0 C0' hδ
  have a0 : 0 < α := lt_of_lt_of_le (by positivity) hα.1
  have e0 : 0 ≤ 1/α-2 := by
    have := one_div_le_one_div_of_le a0 hα.2
    norm_num at this ⊢; linarith
  have e1 : 1/α-2 ≤ ε₀ := by
    have := one_div_le_one_div_of_le (by positivity) hα.1
    rw [one_div_one_div] at this; linarith
  obtain ⟨dν, n, g⟩ := no _ e0 e1
  refine ⟨c, dν, ?_, n, tw _ e0 e1, g⟩
  rcases e0.lt_or_eq with q | q
  · exact ch _ q e1
  · rw [← q]; exact ChainLow.zero h0 ch

end
end Theory.KitaevGap.Ring
