import Kitaev.Stages.PatchTail
import Kitaev.Stages.ProvedEnds

/-!
# An increment relative to the value at the start of a stage

The derivative of (1+dt) F is obtained by transporting a corrected
density. Its displacement is r=t+1/d, so multiplying the scalar
remainder by d gives coefficient k(d)(1+dt)²/d.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

open Taper Rotor
variable {N : ℕ} [NeZero N] {u : Register N} {a b d t : ℝ}

variable {B : TaperBlock}

def factor (d t : ℝ) := 1 + d*t
def curvature (d : ℝ) := 1521/4000 + 31/10/d
def drift (d t : ℝ) := curvature d*(t/d+t^2+d*t^3/3)

def termAt (B : TaperBlock) (u : Register N) (a b d t : ℝ) :=
  d • adj (along u a b t) (low (scaled N a (b+t)) (patch (ends N) B (b+t) (t+d⁻¹) (curvature d)))
def changeAt (B : TaperBlock) (u : Register N) (a b d t : ℝ) := ∫ z in (0:ℝ)..t, termAt B u a b d z
def deviation (B : TaperBlock) (u : Register N) (a b d t c₀ c : ℝ) :=
  ((factor d t*c-c₀)/N + drift d t) • (1:Register N) - changeAt B u a b d t

omit [NeZero N] in
theorem size_ok (B : TaperBlock) (hN : 1073741824 ≤ N) : size B < N := by unfold size;have := B.hi;omega

theorem termAt_sa (hN : size B < N) (u : Register N) (a b d t : ℝ) :
    IsSelfAdjoint (termAt B u a b d t) := by
  have k := (size_lb B).trans_lt hN
  exact (IsSelfAdjoint.all _).smul (adj_sa _ (low_sa (scaled_sa k _ _)
    (patch_sa (ends_ok ((show 9 ≤ size B by have := size_min B;omega).trans hN.le)) hN _ _ _)))

theorem termAt_cont (hN : 2 < N) (u : Register N) (a b d : ℝ) :
    Continuous (termAt B u a b d) := by
  have z := patch_cont (ends N) B b d (curvature d)
  have c := along_cont hN u a b
  have e : Continuous (fun t => scaled N a (b+t)) :=
    (scaled_cont a).comp (continuous_const.add continuous_id)
  exact (continuous_const (y:=d)).smul
    ((c.star.mul (low_joint e (fun _ => scaled_sa hN a _) z)).mul c)

theorem change_sa (hN : size B < N) (u : Register N) (a b d t : ℝ) :
    IsSelfAdjoint (changeAt B u a b d t) := by
  have k := (size_lb B).trans_lt hN
  have e := involL.intervalIntegral_comp_comm
    ((termAt_cont (B:=B) k u a b d).intervalIntegrable 0 t (μ:=volume))
  change involL _ = _
  apply e.symm.trans
  exact intervalIntegral.integral_congr fun z _ => (termAt_sa hN u a b d z).star_eq

theorem deviation_sa (hN : size B < N) (u : Register N) (a b d t c₀ c : ℝ) :
    IsSelfAdjoint (deviation B u a b d t c₀ c) :=
  ((IsSelfAdjoint.all _).smul (star_one _)).sub (change_sa hN u a b d t)

theorem term_sum (h : Frame u) (hn : 9 ≤ N) (hd : 0 < d) (a b t : ℝ) :
    (shift N).S (termAt B u a b d t) = d • F (along u a b t) (b+t) +
      factor d t • (low (a • F (along u a b t) (b+t))
        (adj (along u a b t) (totalV N + D (H N (b+t)))) + ((b+t)*N) • (1:Register N)) +
      ((curvature d*factor d t^2/d)*N) • (1:Register N) := by
  have hN : 2 < N := by omega
  let w := along u a b t
  have y := h.along_frame hN a b t
  rw [termAt,Shift.S_real,y.translate,low_translate _ (scaled_sa hN _ _) (scaled_t _ _),
    patch_sum (ends_ok hn),low_adj (scaled_sa hN _ _) y.unit,scaled,adj_smul,
    adj_add,adj_add,adj_smul,adj_smul,adj_add,adj_smul,adj_fixed y.unit (Commute.one_left _)]
  have sa : IsSelfAdjoint (a • F w (b+t)) := (IsSelfAdjoint.all _).smul (F_sa hN _ _)
  let L := lowL sa
  have hh : L (F w (b+t)) = F w (b+t) := low_fixed sa ((Commute.refl _).smul_right _)
  have ht : L 1 = 1 := low_fixed sa (Commute.one_left _)
  change L (adj (along u a b t) (H N (b+t))) = _ at hh
  change d • L _ = _
  rw [map_add,map_add,map_smul,map_smul,map_add,map_smul,hh,ht]
  have e : d*(t+d⁻¹) = factor d t := by unfold factor;field_simp;ring
  have k : d*(curvature d*(t+d⁻¹)^2*N) = (curvature d*factor d t^2/d)*N := by
    unfold factor
    field_simp
    ring
  rw [smul_add,smul_add,smul_smul,smul_smul d,e,k]
  rfl

theorem factor_deriv (d t : ℝ) : HasDerivAt (factor d) d t := by
  unfold factor
  simpa only [mul_one] using (((hasDerivAt_id' t).const_mul d).const_add (1:ℝ))

theorem drift_deriv (hd : 0 < d) (t : ℝ) :
    HasDerivAt (drift d) (curvature d*factor d t^2/d) t := by
  unfold drift factor
  have e := hasDerivAt_id' t
  convert (((e.div_const d).add (e.pow 2)).add
    (((e.pow 3).const_mul d).div_const (3:ℝ))).const_mul (curvature d) using 1
  all_goals first | rfl | norm_num; field_simp; ring

theorem change_sum (h : Frame u) (hn : 9 ≤ N) (hd : 0 < d) (a b t : ℝ) :
    (shift N).S (changeAt B u a b d t) =
      factor d t • F (along u a b t) (b+t) + (drift d t*N) • (1:Register N) - F u b := by
  have hN : 2 < N := by omega
  let Y := fun z => factor d z • F (along u a b z) (b+z) + (drift d z*N) • (1:Register N)
  let X := fun z => (shift N).sumL (termAt B u a b d z)
  have f (z : ℝ) : HasDerivAt Y (X z) z := by
    change HasDerivAt Y ((shift N).S (termAt B u a b d z)) z
    rw [term_sum h hn hd,add_comm (d • F _ _)]
    exact ((factor_deriv d z).smul (h.derivative hN a b z)).add
      (((drift_deriv hd z).mul_const (N:ℝ)).smul_const (1:Register N))
  have c : Continuous X := (shift N).sumL.continuous.comp (termAt_cont (B:=B) hN u a b d)
  change (shift N).sumL (changeAt B u a b d t) = _
  rw [changeAt,← ContinuousLinearMap.intervalIntegral_comp_comm _
    ((termAt_cont (B:=B) hN u a b d).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => f z) (c.intervalIntegrable _ _)]
  simp [Y,along_zero hN,factor,drift]

theorem deviation_sum (h : Frame u) (hN : 9 ≤ N) (hd : 0 < d) (a b t c₀ c : ℝ) :
    (shift N).S (deviation B u a b d t c₀ c) =
      (F u b - c₀ • (1:Register N)) - factor d t • (F (along u a b t) (b+t) - c • (1:Register N)) := by
  rw [deviation,Shift.S_sub,change_sum h hN hd,Shift.S_real,Shift.S_one,smul_smul,add_mul,
    div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  module

theorem sample_range (hb : 0 ≤ b) (ht : 0 ≤ t) (he : b+t ≤ 1/620) (hd : 210 ≤ d)
    (hh : t ≤ 1/1000000) : Allowed (b+t) (t+d⁻¹) (curvature d) := by
  have hp : 0 < d := by linarith
  have h : d⁻¹ ≤ (210:ℝ)⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hd
  unfold curvature
  rw [div_eq_mul_inv (31/10) d]
  exact ⟨by positivity,he,by positivity,by linarith,by linarith,by linarith⟩

theorem term_below (h : Frame u) (hN : size B < N) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (he : b+t ≤ 1/620) (hd : 210 ≤ d) (hh : t ≤ 1/1000000) (a : ℝ) :
    (-(d*penalty B)) • (1:Register N) ≤ termAt B u a b d t := by
  have k := (size_lb B).trans_lt hN
  have e₀ := patch_below (ends_ok (by have := size_min B;omega)) hN (sample_range hb ht he hd hh)
  have c := scaled_below k e₀ a (b+t)
  have e := star_left_conjugate_le_conjugate c (along u a b t)
  change adj (along u a b t) _ ≤ adj (along u a b t) _ at e
  rw [adj_smul,adj_fixed (h.along_frame k a b t).unit (Commute.one_left _)] at e
  have v := smul_le_smul_of_nonneg_left e (show 0 ≤ d by linarith)
  rw [smul_smul,mul_neg] at v
  exact v

theorem change_below (h : Frame u) (hN : size B < N) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (he : b+t ≤ 1/620) (hd : 210 ≤ d) (hh : t ≤ 1/1000000) (a : ℝ) :
    (-(d*penalty B)*t) • (1:Register N) ≤ changeAt B u a b d t := by
  have k := (size_lb B).trans_lt hN
  let X := (-(d*penalty B)) • (1:Register N)
  have v : (∫ _ in (0:ℝ)..t, X) ≤ changeAt B u a b d t := by
    rw [changeAt,intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_on (continuous_const.integrableOn_Ioc ..)
      ((termAt_cont (B:=B) k u a b d).integrableOn_Ioc ..) measurableSet_Ioc
      (fun z hz => term_below h hN hb hz.1.le (by linarith [hz.2]) hd (hz.2.trans hh) a)
  rw [intervalIntegral.integral_const,sub_zero] at v
  dsimp only [X] at v
  rw [smul_smul,mul_comm t] at v
  exact v

end
end Theory.KitaevStrict.JW.Stages
