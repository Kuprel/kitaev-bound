import ProofAudit
import Kitaev.Gap.RingMix
import R0000Good
import R0220Good
import R0400Good
import R0525Good
import R0620Good
import I0000Good
import I0350Good
import I0620Good

/-!
# The two bounds for a whole ring

Write `e = 1/α - 2`. Five certificates bound the cost of a localization on a ring, and
three show that a state of low energy has many runs. They hold at the couplings listed
below, and each pair of neighbors gives the bound at every coupling between them. The
last theorem derives the gap from these bounds and a bound for chains.
-/

set_option autoImplicit false
namespace Theory.KitaevGap.Ring
open Raw KitaevCut.Cert KitaevPauli

theorem noise_node {r : RawR} (G : r.Good) {e ν d : ℝ} (hK : r.K = 39) (hC : r.C = 70*2^44)
    (he : (r.u:ℝ)/r.D = e) (hν : (r.νq:ℝ)/2^44 ≤ ν) (hd : (r.dν:ℝ)/2^44 = d) :
    NoiseLow e 16 45 70 ν d := by
  have h := G.low
  rw [show r.ε = e from he, hK, hC, hd,
    show ((70*2^44 : ℤ):ℝ)/2^44 = 70 by push_cast; norm_num] at h
  exact h.mono hν (by norm_num)

theorem count_node {r : RawI} (G : r.Good) {e θ : ℝ} (hK : r.K = 23) (hC : r.C = 40*2^44)
    (he : (r.u:ℝ)/r.D = e) (hθ : θ ≤ (r.θ:ℝ)/2^44) : TwoLow e 16 45 40 θ := by
  have h := G.low
  rw [show r.ε = e from he, hK, hC, show ((40*2^44 : ℤ):ℝ)/2^44 = 40 by push_cast; norm_num] at h
  exact h.mono hθ (by norm_num)

theorem noise0000 : NoiseLow 0 16 45 70 (76/10^6) 0 :=
  noise_node R0000_good rfl rfl (by simp [R0000]) (by simp only [R0000]; norm_num)
    (by simp [R0000])
theorem noise0220 : NoiseLow (11/500) 16 45 70 (793/10^6) (175101050101/2^44) :=
  noise_node R0220_good rfl rfl (by simp only [R0220]; norm_num)
    (by simp only [R0220]; norm_num) (by simp only [R0220]; norm_num)
theorem noise0400 : NoiseLow (1/25) 16 45 70 (2758/10^6) (592325292834/2^44) :=
  noise_node R0400_good rfl rfl (by simp only [R0400]; norm_num)
    (by simp only [R0400]; norm_num) (by simp only [R0400]; norm_num)
theorem noise0525 : NoiseLow (21/400) 16 45 70 (4717/10^6) (1029606672977/2^44) :=
  noise_node R0525_good rfl rfl (by simp only [R0525]; norm_num)
    (by simp only [R0525]; norm_num) (by simp only [R0525]; norm_num)
theorem noise0620 : NoiseLow (31/500) 16 45 70 (7613/10^6) (1443111501686/2^44) :=
  noise_node R0620_good rfl rfl (by simp only [R0620]; norm_num)
    (by simp only [R0620]; norm_num) (by simp only [R0620]; norm_num)

theorem count0000 : TwoLow 0 16 45 40 (975/1000) :=
  count_node I0000_good rfl rfl (by simp [I0000]) (by simp only [I0000]; norm_num)
theorem count0350 : TwoLow (7/200) 16 45 40 (975/1000) :=
  count_node I0350_good rfl rfl (by simp only [I0350]; norm_num)
    (by simp only [I0350]; norm_num)
theorem count0620 : TwoLow (31/500) 16 45 40 (9078/10000) :=
  count_node I0620_good rfl rfl (by simp only [I0620]; norm_num)
    (by simp only [I0620]; norm_num)

/-- The cost of a localization at every coupling. -/
theorem ring_noise {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 31/500) :
    ∃ d, NoiseLow e 16 45 70 (93/10000) d ∧ -(248/10000) ≤ 0 + 15*e^2 - d := by
  rcases le_total e (11/500) with a | a
  · exact noise_between (by norm_num) (by norm_num) (by norm_num) noise0220
      (noise0000.mono (by norm_num) le_rfl) (by norm_num) (by norm_num) (by norm_num) h0 a
  rcases le_total e (1/25) with b | b
  · exact noise_between (by norm_num) (by norm_num) (by norm_num) noise0400
      (noise0220.mono (by norm_num) le_rfl) (by norm_num) (by norm_num) (by norm_num) a b
  rcases le_total e (21/400) with c | c
  · exact noise_between (by norm_num) (by norm_num) (by norm_num) noise0525
      (noise0400.mono (by norm_num) le_rfl) (by norm_num) (by norm_num) (by norm_num) b c
  · exact noise_between (by norm_num) (by norm_num) (by norm_num) noise0620
      (noise0525.mono (by norm_num) le_rfl) (by norm_num) (by norm_num) (by norm_num) c h1

/-- The number of runs at every coupling. -/
theorem ring_count {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 31/500) : TwoLow e 16 45 40 (9/10) := by
  rcases le_total e (7/200) with a | a
  · exact two_between (by norm_num) (by norm_num) count0350 count0000 (by norm_num) h0 a
  · exact two_between (by norm_num) (by norm_num) count0620
      (count0350.mono (by norm_num) le_rfl) (by norm_num) a h1

/-- The gap from a bound for chains. -/
theorem gap_of_chains {c : ℝ} (hc : 456/10000 ≤ c) (c1 : c ≤ 1)
    (chains : ∀ e, 0 < e → e ≤ 31/500 → ChainLow e c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Set.Icc (500/1031 : ℝ) (1/2), ∀ (N : ℕ) [NeZero N], 2 < N →
      Separated N α δ := by
  have h := gap_range (ε₀ := 31/500) (c := c) (C := 70) (νq := 93/10000) (C₀ := 40)
    (θ := 9/10) (G := c - 248/10000) (r := 16) (N₀ := 45) (by norm_num) (by norm_num) chains
    (fun e h0 h1 => (ring_noise h0 h1).imp fun d h => ⟨h.1, by push_cast; linarith [h.2]⟩)
    (fun e h0 h1 => ring_count h0 h1) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith)
  rwa [show (1:ℝ)/(2+31/500) = 500/1031 by norm_num] at h

end Theory.KitaevGap.Ring

#audit_theorem Theory.KitaevGap.Ring.ring_noise
#audit_theorem Theory.KitaevGap.Ring.ring_count
