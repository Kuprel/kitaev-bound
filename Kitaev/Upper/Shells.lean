import Kitaev.Upper.CoreTime

/-!
# Short windows and the discarded part of the generator

Only the short windows enter the exponential propagation estimate.
The commutator of the omitted generator is bounded on the class of
observables reached by that shorter evolution.
-/

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW
open Band MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {s q D : ℝ} {m : ℕ} {x : Register N}

def timeBox (q : ℝ) := Ioc (-(10*q)) (10*q)
def partDrive (N : ℕ) [NeZero N] (s : ℝ) (B : Set ℝ) :=
  ∫ t in B, f t • window (H N s) (residual N) t

def trimmed (N : ℕ) [NeZero N] (q s : ℝ) :=
  (1+2* |s|)⁻¹ • partDrive N s (timeBox q)

def quick (N : ℕ) [NeZero N] (q s : ℝ) := (shift N).S (trimmed N q s)

theorem part_cont (hN : 2 < N) (B : Set ℝ) :
    Continuous fun s => partDrive N s B := by
  refine continuous_of_dominated (F := fun s t => f t • window (H N s) (residual N) t)
    (fun s => (drive_int (Hself hN s) _).integrableOn.aestronglyMeasurable)
    (fun s => ae_of_all _ (drive_bound (Hself hN s) _))
    (moment_int.const_mul (‖residual N‖*timeScale)).integrableOn (ae_of_all _ ?_)
  intro t
  exact (continuous_const (y:=f t)).smul (window_cont (continuous_H (N:=N)) (continuous_const (y:=t)) (residual N))

theorem quick_cont (hN : 2 < N) (q : ℝ) : Continuous (quick N q) :=
  (shift N).sumL.continuous.comp
    ((show Continuous fun s : ℝ => (1+2* |s|)⁻¹ by fun_prop (disch:=intro t;positivity)).smul
      (part_cont hN _))

theorem part_sa (hN : 2 < N) (s : ℝ) (B : Set ℝ) : IsSelfAdjoint (partDrive N s B) := by
  have e := involL.integral_comp_comm ((drive_int (Hself hN s) (residual N)).integrableOn (s:=B))
  change involL _ = _
  apply e.symm.trans
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change involL (f t • window (H N s) (residual N) t) = _
  rw [map_smul,window_map]
  exact congrArg (fun z => f t • z) <| intervalIntegral.integral_congr fun u _ =>
    (evolve_sa (residual_sa hN) (H N s) u).star_eq

theorem quick_sa (hN : 2 < N) (q s : ℝ) : IsSelfAdjoint (quick N q s) := by
  have e : IsSelfAdjoint (trimmed N q s) :=
    (IsSelfAdjoint.all _).smul (part_sa hN _ _)
  rw [isSelfAdjoint_iff,quick,Shift.S,star_sum]
  exact Finset.sum_congr rfl fun _ _ => (e.map _).star_eq

theorem quick_norm (hN : 2 < N) (q s : ℝ) :
    ‖quick N q s‖ ≤ N*(‖residual N‖*timeScale*64) := by
  apply ((shift N).S_norm _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [trimmed,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))).trans
  apply (norm_integral_le_of_norm_le
    ((moment_int.const_mul _).integrableOn) (ae_of_all _ (drive_bound (Hself hN s) _))).trans
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) timeScale_pos.le)
  exact (setIntegral_le_integral moment_int (ae_of_all _ moment_nn)).trans moment_bound

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Register N →L[ℝ] E)

theorem test_int (hN : 2 < N) (s : ℝ) :
    Integrable (fun t => f t • L (window (H N s) (residual N) t)) volume := by
  simpa only [map_smul] using L.integrable_comp (drive_int (Hself hN s) (residual N))

theorem test_part [CompleteSpace E] (hN : 2 < N) (s : ℝ) (B : Set ℝ) :
    L (partDrive N s B) = ∫ t in B, f t • L (window (H N s) (residual N) t) := by
  rw [partDrive,← L.integral_comp_comm (drive_int (Hself hN s) _).integrableOn]
  simp only [map_smul]

theorem test_trim (s q : ℝ) :
    ‖L (trimmed N q s)‖ ≤ ‖L (partDrive N s (timeBox q))‖ := by
  rw [trimmed,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by simp))

end

/-- The rate applies to all radii at once and is independent of N and q. -/
theorem quick_rate (hN : 2 < N) (hq : 1 ≤ q) (hs : s ∈ Icc 0 (1/96)) :
    (expWeight (fixedScale hq)).Rate (quick N q s) 280000 := by
  apply rate_of_cut (fixedScale hq)
  intro x D hx k
  have p := cut_probe (fixedScale hq) hx k
  apply (test_trim _ s q).trans
  rw [test_part _ hN]
  exact short_average hq p.pos (test_int _ hN s)
    (fun t _ => window_main hq p hN hs t) (fun _ => window_far hq p hN hs)

theorem quick_error (hN : 2 < N) (hq : 1 ≤ q) (hs : s ∈ Icc 0 (1/96))
    (hm : (m:ℝ) = 140000*q^2) (dx : ‖x‖ ≤ D)
    (hx : (expWeight (fixedScale hq)).Has x (D*(expWeight (fixedScale hq)).w m)) :
    ‖br (generator N s - quick N q s) x‖ ≤ 23/10^9*D/q^16 := by
  have p := full_probe (fixedScale hq) dx hx
  have e : reduced N s - trimmed N q s = (1+2* |s|)⁻¹ • partDrive N s (timeBox q)ᶜ := by
    rw [reduced,trimmed,abs_of_nonneg hs.1,← smul_sub]
    unfold drive
    rw [← integral_add_compl (s:=timeBox q) measurableSet_Ioc (drive_int (Hself hN s) _)]
    unfold partDrive
    rw [add_sub_cancel_left]
  rw [reduced_sum hN hs.1,quick,← Shift.S_sub,e,br_rev,norm_neg]
  change ‖fullL x (_ • _)‖ ≤ _
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (le_add_of_nonneg_right (by positivity)))).trans
  rw [test_part _ hN]
  exact late_average hq p.pos (test_int _ hN s) (fun _ => window_late hq p hN hs hm)

end
end Theory.KitaevStrict.JW
