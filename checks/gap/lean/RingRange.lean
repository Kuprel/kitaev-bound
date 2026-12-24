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
below, and each pair of neighbors gives the bound at every coupling between them. With a
bound for chains they leave a window without eigenvalues, which gives the gap.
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

/-- The cost of a localization at every coupling, in two bounds. -/
theorem ring_noise {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 31/500) :
    ∃ ν d, NoiseLow e 16 45 70 ν d ∧ d ≤ 15*e^2 + 244/10^4 ∧ d + 3*ν ≤ 15*e^2 + 475/10^4 := by
  rcases le_total e (11/500) with a | a
  · exact noise_between (a₁ := 147/1000) (a₂ := 156/1000) (b₁ := 205/1000) (b₂ := 217/1000)
      (by norm_num) noise0220 noise0000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h0 a
  rcases le_total e (1/25) with b | b
  · exact noise_between (a₁ := 121/1000) (a₂ := 147/1000) (b₁ := 171/1000) (b₂ := 205/1000)
      (by norm_num) noise0400 noise0220 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) a b
  rcases le_total e (21/400) with c | c
  · exact noise_between (a₁ := 84/1000) (a₂ := 121/1000) (b₁ := 127/1000) (b₂ := 171/1000)
      (by norm_num) noise0525 noise0400 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) b c
  · exact noise_between (a₁ := 5/1000) (a₂ := 84/1000) (b₁ := 17/1000) (b₂ := 127/1000)
      (by norm_num) noise0620 noise0525 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) c h1

/-- The number of runs at every coupling. -/
theorem ring_count {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 31/500) : TwoLow e 16 45 40 (9/10) := by
  rcases le_total e (7/200) with a | a
  · exact two_between (by norm_num) (by norm_num) count0350 count0000 (by norm_num) h0 a
  · exact two_between (by norm_num) (by norm_num) count0620
      (count0350.mono (by norm_num) le_rfl) (by norm_num) a h1

/-- The numbers that exclude an eigenvalue. -/
theorem no_level {G ν l T l₀ T₀ x : ℝ} (hG : 234/10^4 ≤ G) (hν : 3*ν ≤ G - 3/10^4)
    (hx : x ≤ 1/10^9) (hl : l ≤ l₀) (hl₀ : l₀ ≤ 234/10^4) (hT : T₀ ≤ T) (hT₀ : 2/3 ≤ T₀)
    (num : 154/10^4 + 2/10^9 < (234/10^4 - l₀)*T₀) : ¬ (G - l)*T ≤ 2*(ν + x) := fun w => by
  have a : (G - l₀)*T₀ ≤ (G - l)*T :=
    mul_le_mul (by linarith) hT (by linarith) (by linarith)
  have b := mul_le_mul_of_nonneg_left hT₀ (sub_nonneg.2 hG)
  linarith

/-- **The gap of large rings** from a bound for chains. -/
theorem large_rings (chains : ∀ e, 0 < e → e ≤ 31/500 → ChainLow e (478/10^4)) {N : ℕ} [NeZero N]
    (hN : 10^9 ≤ N) : ∀ α ∈ Set.Icc (500/1031 : ℝ) (1/2), Separated N α (6/10^4) := by
  have N9 : (10:ℝ)^9 ≤ N := by exact_mod_cast hN
  have N0 : (0:ℝ) < N := by linarith
  rw [show (6/10^4 : ℝ) = 62/10^5 - 2/10^5 by norm_num]
  refine gap_of_window (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) fun α hα L lo hi ev => ?_
  have a0 : 0 < α := lt_of_lt_of_le (by norm_num) hα.1
  have L0 : 0 < L := lt_trans (by norm_num) lo
  have i1 : 1/α ≤ 1031/500 := by
    have := one_div_le_one_div_of_le (by norm_num) hα.1; norm_num at this ⊢; exact this
  have e0 : 0 ≤ 1/α-2 := by
    have := one_div_le_one_div_of_le a0 hα.2; norm_num at this ⊢; linarith
  have e1 : 1/α-2 ≤ 31/500 := by linarith
  have ch : ChainLow (1/α-2) (478/10^4) := by
    rcases e0.lt_or_eq with q | q
    · exact chains _ q e1
    · rw [← q]; exact ChainLow.zero (by norm_num) chains
  obtain ⟨ν, d, no, hd, hν⟩ := ring_noise e0 e1
  have l1 : 2*L/α^2 ≤ 8504/1000*L := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) i1 2) L0.le
    calc 2*L/α^2 = 2*(L*(1/α)^2) := by field_simp
      _ ≤ _ := by linarith
  have l0 : 0 ≤ 2*L/α^2 := by positivity
  have w := window (G := 478/10^4 + ((16:ℕ)-1:ℝ)*(1/α-2)^2 - d) (r := 16) (by norm_num) (by omega)
    (by omega) (by omega) ⟨a0, hα.2⟩ ch no (ring_count e0 e1) le_rfl ev L0 (by linarith)
    (by push_cast; linarith)
  generalize 2*L/α^2 = l at *
  have x1 : l/N ≤ 1/10^11 := by
    rw [div_le_iff₀ N0]; linarith
  have root : ∀ {a b : ℝ}, 0 ≤ b → a ≤ L → 0 < a → 3/(2*a*10^9) ≤ b^2 → √(3/(2*L*N)) ≤ b :=
    fun {a b} hb ha a0 h => Real.sqrt_le_iff.2 ⟨hb, le_trans (by gcongr) h⟩
  have G0 : 234/10^4 ≤ 478/10^4 + ((16:ℕ)-1:ℝ)*(1/α-2)^2 - d := by push_cast; linarith
  have G1 : 3*ν ≤ 478/10^4 + ((16:ℕ)-1:ℝ)*(1/α-2)^2 - d - 3/10^4 := by push_cast; linarith
  rw [mul_div_assoc, mul_div_assoc] at w
  rcases le_total L (35/10^5) with q | q
  · have s := root (a := 2/10^5) (b := 139/16000) (by norm_num) lo.le (by norm_num) (by norm_num)
    exact no_level G0 G1 (by linarith) (l1.trans (by linarith : _ ≤ (3/1000:ℝ))) (by norm_num)
      (by push_cast; linarith : (76/100:ℝ) ≤ _) (by norm_num) (by norm_num) w
  · have s := root (a := 35/10^5) (b := 34/16000) (by norm_num) q (by norm_num) (by norm_num)
    exact no_level G0 G1 (by linarith) (l1.trans (by linarith : _ ≤ (53/10^4:ℝ))) (by norm_num)
      (by push_cast; linarith : (865/1000:ℝ) ≤ _) (by norm_num) (by norm_num) w

end Theory.KitaevGap.Ring

#audit_theorem Theory.KitaevGap.Ring.ring_noise
#audit_theorem Theory.KitaevGap.Ring.ring_count
