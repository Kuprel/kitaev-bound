import Kitaev.Stages.CorrectedDrive
import Kitaev.Stages.TransportRate
import Kitaev.Stages.Averaged
import Kitaev.Stages.Transport
import Kitaev.Upper.Shells

/-!
# Full and truncated generators in a stage

Only the truncated generator is used for exponential propagation.
The difference is controlled on observables with a specified tail.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {a q l s D : ℝ} {m : ℕ} {x : Register N}

open Rotor

def portion (N : ℕ) [NeZero N] (a s : ℝ) (B : Set ℝ) :=
  ∫ t in B, f t • window (scaled N a s) (Feed.packet N s) t

def truncG (N : ℕ) [NeZero N] (a q s : ℝ) :=
  a • (1+5/3* |s|)⁻¹ • portion N a s (box q)

def Q (N : ℕ) [NeZero N] (a q s : ℝ) := (shift N).S (truncG N a q s)

theorem packet_major (hn : 2 < N) (a s t : ℝ) :
    ‖f t • window (scaled N a s) (Feed.packet N s) t‖ ≤ 203/800*timeScale*moment t := by
  apply (drive_bound (scaled_sa hn _ _) _ _).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Feed.packet_norm s) timeScale_pos.le) (moment_nn _)

theorem portion_cont (hN : 2 < N) (a : ℝ) (B : Set ℝ) :
    Continuous fun s => portion N a s B := by
  refine continuous_of_dominated (F := fun s t => f t • window (scaled N a s) (Feed.packet N s) t)
    (fun s => (drive_int (scaled_sa hN a s) _).integrableOn.aestronglyMeasurable)
    (fun s => ae_of_all _ (packet_major hN a s))
    (moment_int.const_mul (203/800*timeScale)).integrableOn (ae_of_all _ ?_)
  intro t
  exact (continuous_const (y:=f t)).smul (packet_window a t)

theorem Q_cont (hN : 2 < N) (a q : ℝ) : Continuous (Q N a q) :=
  (shift N).sumL.continuous.comp ((continuous_const (y:=a)).smul
    ((show Continuous fun s : ℝ => (1+5/3* |s|)⁻¹ by fun_prop (disch:=intro t;positivity)).smul
      (portion_cont hN _ _)))

theorem portion_sa (hN : 2 < N) (a s : ℝ) (B : Set ℝ) :
    IsSelfAdjoint (portion N a s B) := by
  have e := involL.integral_comp_comm
    ((drive_int (scaled_sa hN a s) (Feed.packet N s)).integrableOn (s:=B))
  change involL _ = _
  apply e.symm.trans
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change involL (f t • window (scaled N a s) (Feed.packet N s) t) = _
  rw [map_smul,window_map]
  exact congrArg (fun z => f t • z) <| intervalIntegral.integral_congr fun u _ =>
    (evolve_sa (Feed.packet_sa s) (scaled N a s) u).star_eq

theorem Q_sa (hN : 2 < N) (a q s : ℝ) : IsSelfAdjoint (Q N a q s) := by
  have e : IsSelfAdjoint (truncG N a q s) :=
    (IsSelfAdjoint.all _).smul ((IsSelfAdjoint.all _).smul (portion_sa hN _ _ _))
  rw [isSelfAdjoint_iff,Q,Shift.S,star_sum]
  exact Finset.sum_congr rfl fun _ _ => (e.map _).star_eq

theorem Q_norm (hN : 2 < N) (a q s : ℝ) :
    ‖Q N a q s‖ ≤ N*(‖a‖*(203/800*timeScale*64)) := by
  apply ((shift N).S_norm _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [truncG,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))).trans
  apply (norm_integral_le_of_norm_le
    ((moment_int.const_mul _).integrableOn) (ae_of_all _ (packet_major hN a s))).trans
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 203/800) timeScale_pos.le)
  exact (setIntegral_le_integral moment_int (ae_of_all _ moment_nn)).trans moment_bound

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Register N →L[ℝ] E)

theorem probe_int (hN : 2 < N) (a s : ℝ) :
    Integrable (fun t => f t • L (window (scaled N a s) (Feed.packet N s) t)) volume := by
  simpa only [map_smul] using L.integrable_comp (drive_int (scaled_sa hN a s) (Feed.packet N s))

theorem portion_test [CompleteSpace E] (hN : 2 < N) (a s : ℝ) (B : Set ℝ) :
    L (portion N a s B) = ∫ t in B, f t • L (window (scaled N a s) (Feed.packet N s) t) := by
  rw [portion,← L.integral_comp_comm (drive_int (scaled_sa hN a s) _).integrableOn]
  simp only [map_smul]

omit [NeZero N] in
theorem scale_test (ha : 0 < a) (s : ℝ) (y : Register N) :
    ‖L (a • (1+5/3* |s|)⁻¹ • y)‖ ≤ a*‖L y‖ := by
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))

end

theorem Q_rate (hN : 18 < N) (w : Window a q l) (hs : s ∈ Icc 0 (1/620)) :
    (expWeight w.allowed).Rate ((9/10:ℝ) • Q N a q s) (transportLong a l - (640*a+630*a^2/l)) := by
  rw [Q,← Shift.S_real]
  apply rate_of_cut w.allowed
  intro x D hx k
  have p := cut_probe w.allowed hx k
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  apply (mul_le_mul_of_nonneg_left (scale_test _ w.pos s _) (by norm_num : (0:ℝ) ≤ 9/10)).trans
  rw [portion_test _ (by omega)]
  have h := short_mean w.ratio w.unit (mul_nonneg w.pos.le p.pos)
    (mul_nonneg w.slack p.pos)
    (probe_int _ (by omega) a s) (central w p hN hs)
    (fun _ => distant w p hN hs)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h w.pos.le)
    (by norm_num : (0:ℝ) ≤ 9/10)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right w.long_price p.pos)
  exact le_of_eq (by ring)

theorem Q_sides {M : ℕ} (hm : 12*M ≤ N) (hN : 18 < N) (w : Window a q l) (hs : s ∈ Icc 0 (1/620)) :
    Side.Rate (width l q) M ((9/10:ℝ) • Q N a q s) (transportLong a l - (640*a+630*a^2/l)) := by
  intro x A B hx k hk i hi
  have p := Side.probe hx w.allowed hm hk hi
  rw [Q,← Shift.S_real,Shift.t_S]
  change ‖cutL k ((shift N).t i x) ((9/10:ℝ) • truncG N a q s)‖ ≤ _
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  apply (mul_le_mul_of_nonneg_left (scale_test _ w.pos s _) (by norm_num : (0:ℝ) ≤ 9/10)).trans
  rw [portion_test _ (by omega)]
  have h := short_mean w.ratio w.unit (mul_nonneg w.pos.le p.pos)
    (mul_nonneg w.slack p.pos)
    (probe_int _ (by omega) a s) (central w p hN hs)
    (fun _ => distant w p hN hs)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h w.pos.le)
    (by norm_num : (0:ℝ) ≤ 9/10)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right w.long_price p.pos)
  exact le_of_eq (by ring)

theorem Q_error (hN : 18 < N) (w : Window a q l) (hs : s ∈ Icc 0 (1/620))
    (hm : (m:ℝ) ≤ 1800000*q^2) (dx : ‖x‖ ≤ D)
    (hx : (expWeight w.allowed).Has x (D*(expWeight w.allowed).w m)) :
    ‖br (carrier N a s - Q N a q s) x‖ ≤ 22/10^9*D*a/q^16 := by
  have p := full_probe w.allowed dx hx
  have e : a • grouped N a s - truncG N a q s =
      a • (1+5/3* |s|)⁻¹ • portion N a s (box q)ᶜ := by
    rw [grouped,truncG,abs_of_nonneg hs.1,← smul_sub,← smul_sub]
    unfold drive
    rw [← integral_add_compl (s:=box q) measurableSet_Ioc
      (drive_int (scaled_sa (show 2 < N by omega) a s) (Rotor.Feed.packet N s))]
    unfold portion
    rw [add_sub_cancel_left]
  rw [carrier,Q,← Shift.S_sub,e,br_rev,norm_neg]
  change ‖fullL x (_ • _)‖ ≤ _
  apply (scale_test _ w.pos s _).trans
  rw [portion_test _ (by omega)]
  have h := late_mean w.unit p.pos
    (probe_int _ (by omega) a s) (fun _ => outside w p hN hs hm)
  apply (mul_le_mul_of_nonneg_left h w.pos.le).trans_eq
  ring

end
end Theory.KitaevStrict.JW.Stages
