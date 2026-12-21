import Kitaev.Goldstone.Bound
import Kitaev.SpinEstimate

/-!
# Gaplessness at positive energy density

For N ≥ 4 and N e(α) ≥ 2 there is an actual excited eigenvalue
within 8π/(N√e(α)) of the finite periodic ground energy. All final
statements refer to eigenvalues of the Pauli sum and no trial operators.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli
open Matrix ManyBitPauli KitaevStrict KitaevLimit KitaevBound Goldstone UnsolvedTargets.Kitaev
open scoped Real ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {α E δ : ℝ}

/-- A bound on every other eigenvalue suffices to use the trial estimate. -/
theorem periodic_gap_bound (hN : 4 ≤ N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hE : sumGround N α E) (hδ : 0 < δ)
    (h : ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) →
        E + δ ≤ L) :
    δ^2 * (2*E/N) ≤
      28*α^2*(1+α)^2*(2*Real.sin (π/N))^2 := by
  have n : 2 < N := by omega
  have dim := (finite_doublet n hα hE).2
  rw [spinSum_eq n] at dim h
  obtain ⟨D, hd⟩ := GroundDoublet.of_eigenvalues (Ring.psd n α).isHermitian hδ dim h
  exact gap_bound hN hα ((sumGround_iff n _ _).mp hE) hd hδ.le

private theorem step_square (N : ℕ) [NeZero N] : (step N)^2 ≤ (2*π/N)^2 := by
  have h : 0 ≤ step N := (wave_step (0 : Fin N)) ▸ norm_nonneg _
  exact pow_le_pow_left₀ h (step_bound N) 2

private theorem trial_margin (hN : 4 ≤ N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hE : sumGround N α E) (large : 2 ≤ N * densityE α) :
    densityE α ≤ 2*E/N := by
  have n : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  have lo : N*densityE α - 1 ≤ E := by
    have h := (sumGround_iff (by omega : 2 < N) α E).mp hE
    obtain ⟨k, rfl⟩ : ∃ k, N = k+3 := ⟨N-3, by omega⟩
    rw [ground_unique h (ring_ground α k)]
    have upper : Real.sqrt 2 * α ≤ 1 := by
      have : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      nlinarith [hα.1, hα.2]
    linarith [(abs_le.mp (KitaevPauli.ring_error ⟨hα.1.le,hα.2.le⟩ k)).1]
  apply (le_div_iff₀ hn).mpr
  linarith

theorem excitation_below (hN : 4 ≤ N) (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hE : sumGround N α E) (large : 2 ≤ N * densityE α) :
    ∃ L : ℝ, Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) ∧
      E < L ∧ L < E + 8*π/(N*√(densityE α)) := by
  have hn : 0 < (N:ℝ) := by positivity
  have he : 0 < densityE α :=
    pos_of_mul_pos_right (by linarith : (0:ℝ) < N*densityE α) hn.le
  let d := 8*π/(N*√(densityE α))
  have hd : 0 < d := by unfold d; positivity
  by_contra! missing
  have sep : ∀ L : ℝ, L ≠ E → Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) →
      E + d ≤ L := by
    intro L ne eigen
    have lt : E < L := by
      obtain ⟨v, hv⟩ := eigen.exists_hasEigenvector
      exact (eigen_ge hE.1 hv.2 hv.apply_eq_smul).lt_of_ne ne.symm
    exact missing L eigen lt
  have small : 28*α^2*(1+α)^2 < 16 := by
    calc
      _ ≤ 28*(1/2:ℝ)^2*(1+1/2)^2 := by
        have := hα.1
        gcongr <;> exact hα.2.le
      _ < _ := by norm_num
  have bad : d^2*densityE α < d^2*densityE α := by
    calc
      _ ≤ d^2 * (2*E/N) :=
        mul_le_mul_of_nonneg_left (trial_margin hN hα hE large) (sq_nonneg d)
      _ ≤ 28*α^2*(1+α)^2*(step N)^2 := periodic_gap_bound hN hα hE hd sep
      _ ≤ 28*α^2*(1+α)^2*(2*π/N)^2 :=
        mul_le_mul_of_nonneg_left (step_square N) (by positivity)
      _ < 16*(2*π/N)^2 := mul_lt_mul_of_pos_right small (by positivity)
      _ = d^2*densityE α := by
        unfold d
        rw [div_pow, div_pow, mul_pow (N:ℝ), Real.sq_sqrt he.le]
        field_simp
        ring
  exact (lt_irrefl _ bad)

/-- At positive density the rescaled gap NΔ is eventually bounded. -/
theorem scaled_gapless (hα : α ∈ Set.Ioo (0:ℝ) (1/2)) (he : 0 < densityE α) :
    ∃ n : ℕ, ∀ (N : ℕ) [NeZero N], n ≤ N → ∀ E : ℝ, sumGround N α E →
      ∃ L : ℝ, Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) ∧
        E < L ∧ N * (L-E) < 8*π/√(densityE α) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2/densityE α)
  refine ⟨4+m, ?_⟩
  intro N _ hN E hE
  have large : 2 ≤ N*densityE α :=
    (div_le_iff₀ he).mp (hm.le.trans (by exact_mod_cast (show m ≤ N by omega)))
  obtain ⟨L, hv, h, t⟩ := excitation_below (by omega) hα hE large
  refine ⟨L, hv, h, ?_⟩
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [mul_comm, ← lt_div_iff₀ hn, div_div, mul_comm (√(densityE α))]
  linarith

/-- At any fixed positive density the gap above the doublet goes to zero. -/
theorem gapless (hα : α ∈ Set.Ioo (0:ℝ) (1/2)) (he : 0 < densityE α) (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ (N : ℕ) [NeZero N], n ≤ N → ∀ E : ℝ, sumGround N α E →
      ∃ L : ℝ, Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) ∧
        E < L ∧ L < E + δ := by
  obtain ⟨m, hm⟩ := scaled_gapless hα he
  obtain ⟨k, hk⟩ := exists_nat_gt (8*π/√(densityE α)/δ)
  refine ⟨max m k, ?_⟩
  intro N _ hN E hE
  obtain ⟨hmN, hkN⟩ := max_le_iff.mp hN
  obtain ⟨L, hv, h₁, h₂⟩ := hm N hmN E hE
  have bound := (div_le_iff₀ hδ).mp (hk.le.trans (Nat.cast_le.mpr hkN))
  have gap := lt_of_mul_lt_mul_left (h₂.trans_le bound) (Nat.cast_nonneg N)
  exact ⟨L, hv, h₁, by linarith⟩

/-- Even if the gap closes, unbounded NΔ along some subsequence suffices
for restoration at this coupling. -/
theorem restored_of_scaled_gap (hα : α ∈ Set.Ioo (0:ℝ) (1/2))
    (hg : ∀ (c : ℝ), 0 < c → ∀ n : ℕ, ∃ (N : ℕ) (_ : NeZero N), n ≤ N ∧
      ∃ E : ℝ, sumGround N α E ∧ ∀ L : ℝ, E < L →
        Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) → c ≤ N * (L-E)) :
    restored α := by
  have ha : α ∈ Set.Icc (0:ℝ) (1/2) := ⟨hα.1.le,hα.2.le⟩
  apply (restored_iff ha).mpr
  by_contra ne
  have he := (density_nonneg ha).lt_of_ne (Ne.symm ne)
  obtain ⟨m, hm⟩ := scaled_gapless hα he
  obtain ⟨N, nz, hN, E, hE, hs⟩ := hg (8*π/√(densityE α)) (by positivity) m
  obtain ⟨L, hv, h, t⟩ := hm N hN E hE
  exact (hs L h hv).not_gt t

/-- A fixed positive lower bound on the gap along even one unbounded
subsequence forces restoration at this coupling. -/
theorem restored_of_gap (hα : α ∈ Set.Ioo (0:ℝ) (1/2)) (hδ : 0 < δ)
    (hg : ∀ n : ℕ, ∃ (N : ℕ) (_ : NeZero N), n ≤ N ∧ ∃ E : ℝ, sumGround N α E ∧
      ∀ L : ℝ, E < L → Module.End.HasEigenvalue (spinSum N α).toLin' (L : ℂ) →
        E + δ ≤ L) : restored α := by
  have ha : α ∈ Set.Icc (0:ℝ) (1/2) := ⟨hα.1.le,hα.2.le⟩
  apply (restored_iff ha).mpr
  by_contra ne
  have he := (density_nonneg ha).lt_of_ne (Ne.symm ne)
  obtain ⟨n, hn⟩ := gapless hα he hδ
  obtain ⟨N, nz, hN, E, hE, hs⟩ := hg n
  obtain ⟨L, hv, h, t⟩ := hn N hN E hE
  exact (hs L h hv).not_gt t

end Theory.KitaevPauli
