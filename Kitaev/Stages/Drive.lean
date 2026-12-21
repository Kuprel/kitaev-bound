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

def scaled (N : ℕ) [NeZero N] (a s : ℝ) := a • H N s

theorem scaled_sa (hN : 2 < N) (a s : ℝ) : IsSelfAdjoint (scaled N a s) :=
  (IsSelfAdjoint.all _).smul (Hself hN _)

theorem scaled_t (a s : ℝ) (j : ℤ) : (shift N).t j (scaled N a s) = scaled N a s := by
  rw [scaled,Shift.t_real,H,Shift.t_S]

theorem scaled_cont (a : ℝ) : Continuous (scaled N a) :=
  (continuous_const (y:=a)).smul continuous_H

def G (N : ℕ) [NeZero N] (a s : ℝ) := a • drive (scaled N a s) (totalV N)

theorem G_cont (hN : 2 < N) (a : ℝ) : Continuous (G N a) :=
  (continuous_const (y:=a)).smul (drive_cont (scaled_cont a) (scaled_sa hN a) _)

theorem G_sa (hN : 2 < N) (a s : ℝ) : IsSelfAdjoint (G N a s) :=
  (IsSelfAdjoint.all _).smul (drive_sa (scaled_sa hN a _) vself)

theorem G_norm (hN : 2 < N) (a s : ℝ) :
    ‖G N a s‖ ≤ ‖a‖*(‖totalV N‖*timeScale*3) := by
  rw [G,norm_smul]
  exact mul_le_mul_of_nonneg_left (drive_tight (scaled_sa hN _ _) _) (norm_nonneg _)

theorem G_sum (hN : 2 < N) (a s : ℝ) :
    G N a s = (shift N).S (a • drive (scaled N a s) (V N)) := by
  rw [Shift.S_real,drive_translate _ (scaled_sa hN _ _) (scaled_t _ _)]
  rfl

theorem G_t (hN : 2 < N) (a s : ℝ) (j : ℤ) : (shift N).t j (G N a s) = G N a s := by
  rw [G_sum hN,Shift.t_S]

theorem G_even (hN : 2 < N) (a s : ℝ) : EvenOp (G N a s) := by
  rw [G_sum hN,Shift.S]
  have h : EvenOp (drive (scaled N a s) (V N)) :=
    drive_comm (scaled_sa hN _ _) ((PiH hN s).smul_right _) PiV
  apply Commute.sum_right
  exact fun j _ => EvenOp.shift (h.smul_right a) j

def grouped (N : ℕ) [NeZero N] (a s : ℝ) :=
  (1+2*s)⁻¹ • drive (scaled N a s) (group N)

theorem G_grouped (hN : 2 < N) (hs : 0 ≤ s) (a : ℝ) :
    G N a s = (shift N).S (a • grouped N a s) := by
  let Y := (-2:ℝ) • H N s + (s^2*N) • (1:Register N)
  have cy : Commute Y (scaled N a s) :=
    (((Commute.refl _).smul_left _).add_left ((Commute.one_left _).smul_left _)).smul_right _
  have e : (shift N).S (residual N) = (1+2*s) • totalV N + Y := by
    rw [residual,Shift.S_sub,Shift.S_real,show (shift N).S (V N)=totalV N from rfl,
      show (shift N).S (h N 0) = H N 0 from rfl]
    unfold Y
    rw [H_form s]
    module
  have k := scaled_sa hN a s
  rw [grouped,Shift.S_real,Shift.S_real,drive_translate _ k (scaled_t _ _),group_sum,e,
    drive_add k,drive_zero_comm k cy,add_zero,drive_real,
    inv_smul_smul₀ (by positivity : (1+2*s) ≠ 0)]
  rfl

def portion (N : ℕ) [NeZero N] (a s : ℝ) (B : Set ℝ) :=
  ∫ t in B, f t • window (scaled N a s) (group N) t

def truncG (N : ℕ) [NeZero N] (a q s : ℝ) :=
  a • (1+2* |s|)⁻¹ • portion N a s (box q)

def Q (N : ℕ) [NeZero N] (a q s : ℝ) := (shift N).S (truncG N a q s)

theorem portion_cont (hN : 2 < N) (a : ℝ) (B : Set ℝ) :
    Continuous fun s => portion N a s B := by
  refine continuous_of_dominated (F := fun s t => f t • window (scaled N a s) (group N) t)
    (fun s => (drive_int (scaled_sa hN a s) _).integrableOn.aestronglyMeasurable)
    (fun s => ae_of_all _ (drive_bound (scaled_sa hN a s) _))
    (moment_int.const_mul (‖group N‖*timeScale)).integrableOn (ae_of_all _ ?_)
  intro t
  exact (continuous_const (y:=f t)).smul (window_cont (scaled_cont a)
    (continuous_const (y:=t)) (group N))

theorem Q_cont (hN : 2 < N) (a q : ℝ) : Continuous (Q N a q) :=
  (shift N).sumL.continuous.comp ((continuous_const (y:=a)).smul
    ((show Continuous fun s : ℝ => (1+2* |s|)⁻¹ by fun_prop (disch:=intro t;positivity)).smul
      (portion_cont hN _ _)))

theorem portion_sa (hN : 2 < N) (a s : ℝ) (B : Set ℝ) :
    IsSelfAdjoint (portion N a s B) := by
  have e := involL.integral_comp_comm
    ((drive_int (scaled_sa hN a s) (group N)).integrableOn (s:=B))
  change involL _ = _
  apply e.symm.trans
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change involL (f t • window (scaled N a s) (group N) t) = _
  rw [map_smul,window_map]
  exact congrArg (fun z => f t • z) <| intervalIntegral.integral_congr fun u _ =>
    (evolve_sa (group_sa hN) (scaled N a s) u).star_eq

theorem Q_sa (hN : 2 < N) (a q s : ℝ) : IsSelfAdjoint (Q N a q s) := by
  have e : IsSelfAdjoint (truncG N a q s) :=
    (IsSelfAdjoint.all _).smul ((IsSelfAdjoint.all _).smul (portion_sa hN _ _ _))
  rw [isSelfAdjoint_iff,Q,Shift.S,star_sum]
  exact Finset.sum_congr rfl fun _ _ => (e.map _).star_eq

theorem Q_norm (hN : 2 < N) (a q s : ℝ) :
    ‖Q N a q s‖ ≤ N*(‖a‖*(‖group N‖*timeScale*64)) := by
  apply ((shift N).S_norm _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [truncG,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))).trans
  apply (norm_integral_le_of_norm_le
    ((moment_int.const_mul _).integrableOn) (ae_of_all _ (drive_bound (scaled_sa hN a s) _))).trans
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) timeScale_pos.le)
  exact (setIntegral_le_integral moment_int (ae_of_all _ moment_nn)).trans moment_bound

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Register N →L[ℝ] E)

theorem probe_int (hN : 2 < N) (a s : ℝ) :
    Integrable (fun t => f t • L (window (scaled N a s) (group N) t)) volume := by
  simpa only [map_smul] using L.integrable_comp (drive_int (scaled_sa hN a s) (group N))

theorem portion_test [CompleteSpace E] (hN : 2 < N) (a s : ℝ) (B : Set ℝ) :
    L (portion N a s B) = ∫ t in B, f t • L (window (scaled N a s) (group N) t) := by
  rw [portion,← L.integral_comp_comm (drive_int (scaled_sa hN a s) _).integrableOn]
  simp only [map_smul]

omit [NeZero N] in
theorem scale_test (ha : 0 < a) (s : ℝ) (y : Register N) :
    ‖L (a • (1+2* |s|)⁻¹ • y)‖ ≤ a*‖L y‖ := by
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  apply mul_le_mul_of_nonneg_left _ ha.le
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by simp))

end

theorem Q_rate (hN : 18 < N) (w : Window a q l) (hs : s ∈ Icc 0 (1/640)) :
    (expWeight w.allowed).Rate (Q N a q s) (transportLong a l - (600*a+630*a^2/l)) := by
  apply rate_of_cut w.allowed
  intro x D hx k
  have p := cut_probe w.allowed hx k
  apply (scale_test _ w.pos s _).trans
  rw [portion_test _ (by omega)]
  have h := short_mean w.ratio w.unit (mul_nonneg w.pos.le p.pos)
    (mul_nonneg w.slack p.pos)
    (probe_int _ (by omega) a s) (central w p hN hs)
    (fun _ => distant w p hN hs)
  apply (mul_le_mul_of_nonneg_left h w.pos.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right w.long_price p.pos)
  exact le_of_eq (by ring)

theorem Q_sides {M : ℕ} (hm : 12*M ≤ N) (hN : 18 < N) (w : Window a q l) (hs : s ∈ Icc 0 (1/640)) :
    Side.Rate (width l q) M (Q N a q s) (transportLong a l - (600*a+630*a^2/l)) := by
  intro x A B hx k hk i hi
  have p := Side.probe hx w.allowed hm hk hi
  rw [Q,Shift.t_S]
  change ‖cutL k ((shift N).t i x) (truncG N a q s)‖ ≤ _
  apply (scale_test _ w.pos s _).trans
  rw [portion_test _ (by omega)]
  have h := short_mean w.ratio w.unit (mul_nonneg w.pos.le p.pos)
    (mul_nonneg w.slack p.pos)
    (probe_int _ (by omega) a s) (central w p hN hs)
    (fun _ => distant w p hN hs)
  apply (mul_le_mul_of_nonneg_left h w.pos.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right w.long_price p.pos)
  exact le_of_eq (by ring)

theorem Q_error (hN : 18 < N) (w : Window a q l) (hs : s ∈ Icc 0 (1/640))
    (hm : (m:ℝ) ≤ 1800000*q^2) (dx : ‖x‖ ≤ D)
    (hx : (expWeight w.allowed).Has x (D*(expWeight w.allowed).w m)) :
    ‖br (G N a s - Q N a q s) x‖ ≤ 22/10^9*D*a/q^16 := by
  have p := full_probe w.allowed dx hx
  have e : a • grouped N a s - truncG N a q s =
      a • (1+2* |s|)⁻¹ • portion N a s (box q)ᶜ := by
    rw [grouped,truncG,abs_of_nonneg hs.1,← smul_sub,← smul_sub]
    unfold drive
    rw [← integral_add_compl (s:=box q) measurableSet_Ioc
      (drive_int (scaled_sa (by omega) a s) _)]
    unfold portion
    rw [add_sub_cancel_left]
  rw [G_grouped (by omega) hs.1,Q,← Shift.S_sub,e,br_rev,norm_neg]
  change ‖fullL x (_ • _)‖ ≤ _
  apply (scale_test _ w.pos s _).trans
  rw [portion_test _ (by omega)]
  have h := late_mean w.unit p.pos
    (probe_int _ (by omega) a s) (fun _ => outside w p hN hs hm)
  apply (mul_le_mul_of_nonneg_left h w.pos.le).trans_eq
  ring

end
end Theory.KitaevStrict.JW.Stages
