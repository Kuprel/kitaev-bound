import Kitaev.Gap.RingWin
import Kitaev.Gap.AtHalf

/-! Three bounds that hold for all long chains and rings give a uniform gap. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Ring
open Matrix Theory Theory.ManyBitPauli UnsolvedTargets.Kitaev KitaevBound KitaevLimit KitaevStrict
    KitaevPauli KitaevPauli.Ring
open scoped Fin.CommRing ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

section
variable {N : ℕ} [NeZero N]

theorem parity_or (x : Bits N) : paritySign x = 1 ∨ paritySign x = -1 := by
  have : paritySign x * paritySign x = 1 := by
    rw [paritySign, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by rw [neg_mul_neg, z_sq]
  exact mul_self_eq_one_iff.1 this

/-- The parity. -/
def Par (N : ℕ) [NeZero N] : Register N := stack (JW.Z N) N

theorem Par_row (u : Bits N → ℂ) (x : Bits N) : (Par N *ᵥ u) x = (paritySign x : ℂ) * u x := by
  have a : ∀ n : ℕ, (stack (JW.Z N) n *ᵥ u) x = ((∏ p ∈ Finset.range n, Ls x (p : Fin N) : ℝ) : ℂ)
      * u x := by
    intro n
    induction n generalizing u with
    | zero => simp [stack]
    | succ n ih => rw [stack, ← mulVec_mulVec, ih, Z_row, Finset.prod_range_succ]; push_cast; ring
  rw [Par, a, ← Fin.prod_univ_eq_prod_range (fun p => Ls x (p : Fin N))]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by rw [Fin.cast_val_eq_self]; rfl

theorem refl_sector {u : Bits N → ℂ} (hs : ∀ x, negative x → u x = 0) (x : Bits N)
    (hx : ¬ negative x) : ((refl N).val *ᵥ u) x = 0 := by
  have e : Par N *ᵥ u = u := funext fun y => by
    rw [Par_row]
    rcases parity_or y with h | h
    · rw [h, Complex.ofReal_one, one_mul]
    · rw [hs y h, mul_zero]
  have r := congrFun (congrArg (· *ᵥ u) (refl_parity (N := N))) x
  simp only [neg_mulVec, ← mulVec_mulVec] at r
  rw [show stack (JW.Z N) N = Par N from rfl, e, Pi.neg_apply, Par_row,
      (parity_or x).resolve_right hx, Complex.ofReal_one, one_mul] at r
  exact CharZero.eq_neg_self_iff.1 r

theorem charge_sector {α : ℝ} {v : Bits N → ℂ} (hs : ∀ x, ¬ negative x → v x = 0) (x : Bits N)
    (hx : negative x) : (charge N α *ᵥ v) x = 0 := by
  rw [charge_row, zero_mul, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hs, mul_zero]
  rw [negative, parity_flip, hx]; norm_num

theorem refl_ham (hN : 2 < N) (α : ℝ) (u : Bits N → ℂ) :
    hamiltonian N α *ᵥ ((refl N).val *ᵥ u) = (refl N).val *ᵥ (hamiltonian N α *ᵥ u) := by
  rw [← spinSum_eq hN, mulVec_mulVec, mulVec_mulVec, refl_spinSum hN]

theorem refl_sq (u : Bits N → ℂ) : sq ((refl N).val *ᵥ u) = sq u := by
  have hR : (refl N).valᴴ * (refl N).val = 1 := (Unitary.mem_iff.1 (refl N).2).1
  have := dot_self ((refl N).val *ᵥ u)
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hR, one_mulVec, dot_self] at this
  exact_mod_cast this.symm

theorem charge_ham (α : ℝ) (u : Bits N → ℂ) :
    hamiltonian N α *ᵥ (charge N α *ᵥ u) = charge N α *ᵥ (hamiltonian N α *ᵥ u) := by
  rw [hamiltonian, mulVec_mulVec, mulVec_mulVec]
  congr 1
  rw [smul_mul_assoc, mul_smul_comm, pow_two, mul_assoc]

/-- One flip changes at most `r` runs. -/
theorem cnt_flip {r : ℕ} (hr : r ≤ N) (i : Fin N) (x : Bits N) :
    |cnt r (Ring.flip i x) - cnt r x| ≤ r := by
  rw [cnt, cnt, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have s : ∑ j, |run r j (Ring.flip i x) - run r j x| = ∑ p ∈ Finset.range N,
      |run r (i - (p : Fin N)) (Ring.flip i x) - run r (i - (p : Fin N)) x| := by
    rw [← Fin.sum_univ_eq_sum_range (fun p => |run r (i - (p : Fin N)) (Ring.flip i x)
        - run r (i - (p : Fin N)) x|)]
    refine (Fintype.sum_equiv (Equiv.subLeft i) _ _ fun j => ?_).symm
    rw [Equiv.subLeft_apply, Fin.cast_val_eq_self]
  have sp : ∀ h : ℕ → ℝ, ∑ p ∈ Finset.range N, h p = ∑ p ∈ Finset.range r,
      h p + ∑ p ∈ Finset.range (N-r), h (r+p) := fun h => by
    rw [← Finset.sum_range_add, Nat.add_sub_cancel' hr]
  rw [s, sp]
  have z : ∑ p ∈ Finset.range (N-r), |run r (i - ((r+p : ℕ) : Fin N)) (Ring.flip i x)
      - run r (i - ((r+p : ℕ) : Fin N)) x| = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp := Finset.mem_range.1 hp
    rw [run, run, sub_eq_zero.2, abs_zero]
    refine if_congr (forall₂_congr fun q hq => ?_) rfl rfl
    rw [flip_other]
    intro h
    have e : i - ((r+p : ℕ) : Fin N) + ((q : ℕ) : Fin N)
        = i - ((r+p : ℕ) : Fin N) + ((r+p : ℕ) : Fin N) := by rw [h]; ring
    exact site_ne _ (by omega : q < N) (by omega : r+p < N) (by omega) e
  rw [z, add_zero]
  calc _ ≤ ∑ p ∈ Finset.range r, (1:ℝ) := Finset.sum_le_sum fun p _ => by
        rcases run_or r (i - (p : Fin N)) (Ring.flip i x) with h | h <;>
            rcases run_or r (i - (p : Fin N)) x with h' | h' <;> rw [h, h'] <;> norm_num
    _ = r := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

theorem wsq_nonneg (r : ℕ) (v : Bits N → ℂ) :
    0 ≤ wsq (cnt r) v := Finset.sum_nonneg fun x _ => mul_nonneg (cnt_nonneg r x) (sq_nonneg _)

/-- **The two eigenvectors together.** -/
theorem key {α L c C νq dν C₀ θ t G : ℝ} {r N₀ : ℕ} (hr : 1 ≤ r) (hN : r+2 ≤ N) (h2 : 2 < N)
    (hN₀ : N₀ ≤ N) (hα : α ∈ Set.Ioc (0:ℝ) (1/2))
    (ch : ChainLow (1/α-2) c) (no : NoiseLow (1/α-2) r N₀ C νq dν) (tw : TwoLow (1/α-2) r N₀ C₀ θ)
    {v : Bits N → ℂ} (hv : hamiltonian N α *ᵥ v = (L:ℂ) • v) (hs : ∀ x, ¬ negative x → v x = 0)
    (hL : 2*L ≤ 1) (L0 : 0 ≤ L) (ht : 0 < t)
    (hG : G ≤ c + ((r:ℝ)-1)*(1/α-2)^2 - dν) (hl : 2*L/α^2 ≤ G) :
    (G - 2*L/α^2) * ((θ*N - C₀*(2*L/α^2)) * (2*L*sq v)) ≤ (νq*N + C*(2*L/α^2)) * (2*(2*L*sq v))
    + (G - 2*L/α^2) * ((t*(2*L*sq v) + 3*N*(r:ℝ)^2*sq v/t)/2) := by
  obtain ⟨q1, q2⟩ := transfer hα h2 (fun i x => cnt_flip (by omega : r ≤ N) i x) hv hs hL ht
  set u := charge N α *ᵥ v with hu
  set w := (refl N).val *ᵥ u with hw
  have hw1 : hamiltonian N α *ᵥ w = (L:ℂ) • w := by
    rw [hw, refl_ham h2, hu, charge_ham, hv, mulVec_smul, mulVec_smul]
  have hw2 : ∀ x, ¬ negative x → w x = 0 := refl_sector (charge_sector hs)
  have hw3 : sq w = 2*L*sq v := by rw [hw, refl_sq, q1]
  have e1 := runs_eigen hr hN h2 hN₀ hα ch no hv hs
  have e2 := runs_eigen hr hN h2 hN₀ hα ch no hw1 hw2
  have e : (1:ℝ)+(1/α-2) = 1/α-1 := by ring
  have E : ∀ f : Bits N → ℝ, (∀ x, Fr (1/α-1) f x = 2*L/α^2 * f x) →
      EF (1/α-1) f = 2*L/α^2 * ∑ x, f x^2 := fun f h => by
    rw [EF_row, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [h]; ring
  have e3 : θ * (N * sq w) ≤ C₀ * (2*L/α^2 * sq w) + wsq (cnt r) w + wsq (cnt r) u := by
    have a := tw N hN₀ (fre w)
    have b := tw N hN₀ (fim w)
    rw [e, E _ fun x => (Fr_eigen hα h2 hw1 hw2 x).1] at a
    rw [e, E _ fun x => (Fr_eigen hα h2 hw1 hw2 x).2] at b
    rw [mirror r hr u hw2, ← split_sum, ← split_one]
    linarith
  rw [hw3] at e2 e3
  set lam := 2*L/α^2 with hlam
  have g0 : 0 ≤ G - lam := by linarith
  have n1 := wsq_nonneg r v
  have n2 := wsq_nonneg r w
  have a1 : (G - lam) * wsq (cnt r) v ≤ (νq * N + C * lam) * sq v :=
    (mul_le_mul_of_nonneg_right (by linarith) n1).trans e1
  have a2 : (G - lam) * wsq (cnt r) w ≤ (νq * N + C * lam) * (2*L*sq v) :=
    (mul_le_mul_of_nonneg_right (by linarith) n2).trans e2
  have a3 := mul_le_mul_of_nonneg_left (e3.trans (add_le_add_right q2 _)) g0
  have a4 := mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 2*L)
  linarith

theorem window_real {G θ νq C C₀ N lam δ s : ℝ} (N0 : 0 < N) (G1 : G ≤ 1) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1)
    (C0 : 0 ≤ C) (C0' : 0 ≤ C₀) (δ0 : 0 < δ) (hδ : δ ≤ G*θ - 2*νq)
    (big1 : 2*C ≤ N) (big2 : 2*C₀ ≤ N) (lam0 : 0 ≤ lam) (lam_le : lam ≤ δ/4) (g0 : 0 ≤ G - lam)
    (s0 : 0 < s)
    (k : (G - lam)*((θ*N - C₀*lam)*s) ≤ (νq*N + C*lam)*(2*s) + (G - lam)*(δ*N/8*s)) : False := by
  have k3 : (G-lam)*(θ*N - C₀*lam - δ*N/8) ≤ 2*(νq*N + C*lam) := by
    have : ((G-lam)*(θ*N - C₀*lam - δ*N/8)) * s ≤ (2*(νq*N + C*lam)) * s := by
      have e : ((G-lam)*(θ*N - C₀*lam - δ*N/8)) * s = (G - lam)*((θ*N - C₀*lam)*s)
          - (G - lam)*(δ*N/8*s) := by ring
      have e' : (2*(νq*N + C*lam)) * s = (νq*N + C*lam)*(2*s) := by ring
      rw [e, e']; linarith
    exact le_of_mul_le_mul_right this s0
  have c1 : C₀*lam ≤ N*δ/8 := by
    have := mul_le_mul big2 lam_le lam0 N0.le
    linarith
  have c2 : C*lam ≤ N*δ/8 := by
    have := mul_le_mul big1 lam_le lam0 N0.le
    linarith
  have c3 : (G-lam)*((θ-δ/4)*N) ≤ (G-lam)*(θ*N - C₀*lam - δ*N/8) :=
    mul_le_mul_of_nonneg_left (by linarith) g0
  have c5 : (G*θ - δ/2)*N ≤ (G-lam)*((θ-δ/4)*N) := by
    have : G*θ - δ/2 ≤ (G-lam)*(θ-δ/4) := by
      have h1 := mul_nonneg lam0 δ0.le
      have h2 := mul_le_mul lam_le θ1 θ0 (by linarith : (0:ℝ) ≤ δ/4)
      have h3 := mul_le_mul_of_nonneg_right G1 (by linarith : (0:ℝ) ≤ δ/4)
      linarith
    calc _ ≤ ((G-lam)*(θ-δ/4))*N := mul_le_mul_of_nonneg_right this N0.le
      _ = _ := by ring
  have fin : (G*θ - δ/2)*N ≤ (2*νq + δ/4)*N := (c5.trans (c3.trans k3)).trans (by linarith)
  have := le_of_mul_le_mul_right fin N0
  linarith

/-- **The forbidden window**, for vectors of one sector. -/
theorem sector_window {a₀ α L c C νq dν C₀ θ G δ : ℝ} {r N₀ : ℕ} (hr : 1 ≤ r) (hN : r+2 ≤ N)
    (h2 : 2 < N) (hN₀ : N₀ ≤ N) (ha₀ : 0 < a₀) (hα : α ∈ Set.Icc a₀ (1/2))
    (ch : ChainLow (1/α-2) c) (no : NoiseLow (1/α-2) r N₀ C νq dν) (tw : TwoLow (1/α-2) r N₀ C₀ θ)
    (hG : G ≤ c + ((r:ℝ)-1)*(1/α-2)^2 - dν) (G1 : G ≤ 1) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (ν0 : 0 ≤ νq)
    (C0 : 0 ≤ C) (C0' : 0 ≤ C₀) (δ0 : 0 < δ) (hδ : δ ≤ G*θ - 2*νq)
    (big1 : 2*C ≤ N) (big2 : 2*C₀ ≤ N)
    {v : Bits N → ℂ} (v0 : v ≠ 0) (hv : hamiltonian N α *ᵥ v = (L:ℂ) • v)
    (hs : ∀ x, ¬ negative x → v x = 0)
    (lo : 96*(r:ℝ)^2/δ^2/N < L) (hi : L ≤ δ*a₀^2/8) : False := by
  have hα' : α ∈ Set.Ioc (0:ℝ) (1/2) := ⟨ha₀.trans_le hα.1, hα.2⟩
  have α0 := hα'.1
  have N0 : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have G0 : 0 < G := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) θ0
    linarith
  have Gθ : G*θ ≤ G := mul_le_of_le_one_right G0.le θ1
  have δG : δ ≤ G := by linarith
  have δ1 : δ ≤ 1 := by linarith
  have L0 : 0 < L := lt_of_le_of_lt (by positivity) lo
  have a1 : a₀ ≤ 1/2 := hα.1.trans hα.2
  have sa : a₀^2 ≤ 1/4 := (pow_le_pow_left₀ ha₀.le a1 2).trans (by norm_num)
  have lam_le : 2*L/α^2 ≤ δ/4 := by
    rw [div_le_iff₀ (by positivity)]
    have : a₀^2 ≤ α^2 := pow_le_pow_left₀ ha₀.le hα.1 2
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ δ/4)
    linarith
  have lam0 : 0 ≤ 2*L/α^2 := by positivity
  have hL : 2*L ≤ 1 := by
    have := mul_le_mul δ1 sa (by positivity) (by norm_num)
    linarith
  have S0 : 0 < sq v := pos_sum v0
  have t0 : 0 < δ*N/8 := by positivity
  have k := key hr hN h2 hN₀ hα' ch no tw hv hs hL L0.le t0 hG (by linarith)
  generalize 2*L/α^2 = lam at *
  have g0 : 0 ≤ G - lam := by linarith
  -- the error of the transfer
  have err : (δ*N/8*(2*L*sq v) + 3*N*(r:ℝ)^2*sq v/(δ*N/8))/2 ≤ δ*N/8*(2*L*sq v) := by
    have b : 3*N*(r:ℝ)^2*sq v/(δ*N/8) ≤ δ*N/8*(2*L*sq v) := by
      rw [div_le_iff₀ t0]
      have h1 : 96*(r:ℝ)^2 ≤ L*N*δ^2 :=
        ((div_lt_iff₀ (by positivity : 0 < δ^2)).1 ((div_lt_iff₀ N0).1 lo)).le
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ N*sq v/32)
      calc 3*N*(r:ℝ)^2*sq v = 96*(r:ℝ)^2*(N*sq v/32) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    linarith
  have k2 := k.trans (add_le_add_right (mul_le_mul_of_nonneg_left err g0) _)
  have s0 : 0 < 2*L*sq v := by positivity
  generalize 2*L*sq v = s at *
  exact absurd (window_real N0 G1 θ0 θ1 C0 C0' δ0 hδ big1 big2 lam0 lam_le g0 s0 k2) id

/-- An eigenvector of one sector. -/
theorem to_sector (hN : 2 < N) {α L : ℝ} (ev : Module.End.HasEigenvalue (spinSum N α).toLin' (L:ℂ))
    :
    ∃ v : Bits N → ℂ, v ≠ 0 ∧ hamiltonian N α *ᵥ v = (L:ℂ) • v ∧ ∀ x, ¬ negative x → v x = 0 := by
  obtain ⟨w, hw⟩ := ev.exists_hasEigenvector
  have h1 : hamiltonian N α *ᵥ w = (L:ℂ) • w := by
    have := hw.apply_eq_smul; rwa [toLin'_apply, spinSum_eq hN] at this
  have com : ∀ u : Bits N → ℂ, charge N α *ᵥ (Par N *ᵥ u) = -(Par N *ᵥ (charge N α *ᵥ u)) := by
    intro u; funext x
    rw [Pi.neg_apply, Par_row, charge_row, charge_row, zero_mul, zero_add, zero_mul, zero_add,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Par_row, parity_flip]; push_cast; ring
  have com2 : hamiltonian N α *ᵥ (Par N *ᵥ w) = Par N *ᵥ (hamiltonian N α *ᵥ w) := by
    have q : ∀ u : Bits N → ℂ, hamiltonian N α *ᵥ u = (1/2:ℂ) • (charge N α *ᵥ (charge N α *ᵥ u)) :=
      fun u => by
      rw [hamiltonian, smul_mulVec, pow_two, mulVec_mulVec]
    rw [q, q, com, mulVec_neg, com, neg_neg, mulVec_smul]
  by_cases h : ∀ x, negative x → w x = 0
  · refine ⟨(refl N).val *ᵥ w, fun z => hw.2 ?_, by rw [refl_ham hN, h1, mulVec_smul],
        refl_sector h⟩
    have hR : (refl N).valᴴ * (refl N).val = 1 := (Unitary.mem_iff.1 (refl N).2).1
    have := congrArg ((refl N).valᴴ *ᵥ ·) z
    simpa only [mulVec_mulVec, hR, one_mulVec, mulVec_zero] using this
  · push Not at h
    obtain ⟨y, hy, hy'⟩ := h
    refine ⟨w - Par N *ᵥ w, fun z => hy' ?_, by rw [mulVec_sub, com2, h1, mulVec_smul, smul_sub],
        fun x hx => ?_⟩
    · have := congrFun z y
      rw [Pi.sub_apply, Par_row, hy, Pi.zero_apply] at this
      push_cast at this
      have : 2 * w y = 0 := by linear_combination this
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    · rw [Pi.sub_apply, Par_row, (parity_or x).resolve_right hx]; simp
end

/-- **A uniform gap from three bounds.** -/
theorem uniform_gap {a₀ C νq C₀ θ G : ℝ} {r N₀ : ℕ} (hr : 1 ≤ r) (ha₀ : 0 < a₀) (ha : a₀ ≤ 1/2)
    (H : ∀ α ∈ Set.Icc a₀ (1/2), ∃ c dν, ChainLow (1/α-2) c ∧ NoiseLow (1/α-2) r N₀ C νq dν ∧
    TwoLow (1/α-2) r N₀ C₀ θ ∧ G ≤ c + ((r:ℝ)-1)*(1/α-2)^2 - dν)
    (G1 : G ≤ 1) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (ν0 : 0 ≤ νq) (C0 : 0 ≤ C) (C0' : 0 ≤ C₀)
    (hδ : 2*νq < G*θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ Set.Icc a₀ (1/2), ∀ (N : ℕ) [NeZero N], 2 < N → Separated N α δ := by
  set δ := G*θ - 2*νq with hd
  have δ0 : 0 < δ := by rw [hd]; linarith
  obtain ⟨g, g0, gap⟩ := gap_half
  set c' := min (δ*a₀^2/8) (g/2) with hc'
  have c0 : 0 < c' := lt_min (by positivity) (by linarith)
  set K := 96*(r:ℝ)^2/δ^2 with hK
  have K0 : 0 ≤ K := by positivity
  obtain ⟨k, hk⟩ := exists_nat_ge (max (max (2*C) (2*C₀)) (2*K/c'))
  refine remove_cutoff isCompact_Icc (fun a h => ⟨ha₀.trans_le h.1, h.2⟩) (D := c'/2) (by linarith)
      (k := k+N₀+r+3) ?_
  intro a hA N _ hN
  have hNk : (k:ℝ) ≤ N := by exact_mod_cast (by omega : k ≤ N)
  have N0 : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have b1 : 2*C ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans (hk.trans hNk)
  have b2 : 2*C₀ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans (hk.trans hNk)
  have b3 : K/N ≤ c'/2 := by
    have : 2*K/c' ≤ N := (le_max_right _ _).trans (hk.trans hNk)
    rw [div_le_iff₀ c0] at this
    rw [div_le_iff₀ N0]; linarith
  have sep := separated_of_window (N := N) (by omega) ha₀ ha (κ := K/N) (c := c') (by positivity)
      (by linarith) (fun α hα L ev => by
      by_contra f
      push Not at f
      obtain ⟨c, dν, ch, no, tw, hG⟩ := H α hα
      obtain ⟨v, v0, hv, hs⟩ := to_sector (by omega) ev
      exact sector_window hr (by omega) (by omega) (by omega) ha₀ hα ch no tw hG G1 θ0 θ1 ν0 C0 C0'
          δ0 le_rfl b1 b2 v0 hv hs f.1 (f.2.trans (min_le_left _ _)))
    (fun L ne ev => by
      have zero : sumGround N (1/2) 0 := (sumGround_iff (by omega) _ _).2 (ground_half (by omega))
      have := gap N (by omega) 0 zero L ne ev
      have := min_le_right (δ*a₀^2/8) (g/2)
      linarith) a hA
  exact sep.weaken (by linarith)

end
end Theory.KitaevGap.Ring
