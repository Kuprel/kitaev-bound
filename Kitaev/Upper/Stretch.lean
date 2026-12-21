import Kitaev.Upper.BlendWeight
import Kitaev.Upper.Transport

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

open Band


namespace JW
open Taper
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### Differentiating the transported Hamiltonian with a scalar factor -/

def gain : ℝ := 2200
def stretch (s : ℝ) := 1 + gain*s
def sample (s : ℝ) := 2*s + gain⁻¹
def offset (s : ℝ) := s/(2*gain)+s^2/2+gain*s^3/6

lemma gain_pos : 0 < gain := by norm_num [gain]

def inputH (N : ℕ) [NeZero N] (s : ℝ) :=
  (shift N).t (-12000) (localH N (sample s) extent)
def portion (N : ℕ) [NeZero N] (s : ℝ) :=
  gain • adj (U N s) (low (H N s) (inputH N s))
def increment (N : ℕ) [NeZero N] (s : ℝ) := ∫ t in (0:ℝ)..s, portion N t

theorem input_sa (hN : extent < N) (s : ℝ) : IsSelfAdjoint (inputH N s) :=
  (local_sa (by have := extent_big;omega) hN _).map ((shift N).t (-12000))

theorem portion_sa (hN : extent < N) (s : ℝ) : IsSelfAdjoint (portion N s) :=
  (IsSelfAdjoint.all _).smul (adj_sa _ (low_sa (Hself (by have := extent_big;omega) _) (input_sa hN _)))

theorem portion_cont (hN : 2 < N) : Continuous (portion N) := by
  have z : Continuous (inputH N) :=
    (autoL ((shift N).t (-12000))).continuous.comp
      ((local_cont (show 1 < N by omega) extent).comp
        (by unfold sample;fun_prop : Continuous sample))
  have a := (path hN).cont
  exact (continuous_const (y:=gain)).smul
    ((a.star.mul (low_joint continuous_H (Hself hN) z)).mul a)

theorem increment_sa (hN : extent < N) (s : ℝ) : IsSelfAdjoint (increment N s) := by
  have k : 2 < N := by have := extent_big;omega
  have e := involL.intervalIntegral_comp_comm ((portion_cont k).intervalIntegrable 0 s (μ:=volume))
  change involL _ = _
  apply e.symm.trans
  exact intervalIntegral.integral_congr fun t _ => (portion_sa hN t).star_eq

theorem displaced (N : ℕ) [NeZero N] (s : ℝ) :
    H N (sample s) = H N s + (s+gain⁻¹) • totalV N +
      (((sample s)^2-s^2)/2*N) • (1:Register N) := by
  rw [H_form,H_form s,sample]
  module

theorem transported_sample (hN : 2 < N) (s : ℝ) :
    adj (U N s) (H N (sample s)) = moved N s + (s+gain⁻¹) • tangent N s +
      (((sample s)^2-s^2)/2*N) • (1:Register N) := by
  rw [displaced,adj_add,adj_add,adj_smul,adj_smul,adj_fixed ((path hN).unit s) (Commute.one_left _)]
  rfl

theorem portion_sum (hN : 2 < N) (s : ℝ) :
    (shift N).S (portion N s) = gain • moved N s +
      stretch s • (low (moved N s) (tangent N s) + (s*N) • (1:Register N)) +
      ((stretch s^2/(2*gain))*N) • (1:Register N) := by
  rw [portion,Shift.S_real,translate_adj hN,low_translate _ (Hself hN _) (fun _ => Shift.t_S ..),
    inputH,Shift.S_t,local_total extent_big,low_adj (Hself hN _) ((path hN).unit _),transported_sample hN]
  let L := lowL (moved_sa hN s)
  have hh : L (moved N s) = moved N s := low_fixed (moved_sa hN _) (Commute.refl _)
  have ht : L 1 = 1 := low_fixed (moved_sa hN _) (Commute.one_left _)
  change gain • L _ = _
  rw [map_add,map_add,map_smul,map_smul,hh,ht]
  have a : gain*(s+gain⁻¹) = stretch s := by unfold stretch gain;ring
  have b : gain*(((sample s)^2-s^2)/2*N) = stretch s*(s*N)+(stretch s^2/(2*gain))*N := by
    unfold sample stretch gain;ring
  rw [smul_add,smul_add,smul_smul,smul_smul,a,b,add_smul]
  change _ = gain • moved N s + stretch s • (L (tangent N s) + _) + _
  rw [smul_add (stretch s),smul_smul]
  abel

theorem stretch_deriv (s : ℝ) : HasDerivAt stretch gain s := by
  unfold stretch
  exact (by simpa only [mul_one] using (((hasDerivAt_id' s).const_mul gain).const_add (1:ℝ)))

theorem offset_deriv (s : ℝ) : HasDerivAt offset (stretch s^2/(2*gain)) s := by
  unfold offset stretch gain
  have a := (hasDerivAt_id' s)
  convert ((a.div_const (2*2200:ℝ)).add ((a.pow 2).div_const (2:ℝ))).add
    (((a.pow 3).const_mul (2200:ℝ)).div_const (6:ℝ)) using 1 <;> first | rfl | norm_num;ring

theorem increment_sum (hN : 2 < N) (s : ℝ) :
    (shift N).S (increment N s) =
      stretch s • moved N s + (offset s*N) • (1:Register N) - H N 0 := by
  let F := fun t => stretch t • moved N t + (offset t*N) • (1:Register N)
  let d := fun t => (shift N).sumL (portion N t)
  have f (u : ℝ) : HasDerivAt F (d u) u := by
    change HasDerivAt F ((shift N).S (portion N u)) u
    rw [portion_sum hN,add_comm (gain • moved N u)]
    exact ((stretch_deriv u).smul (moved_deriv hN u)).add
      (((offset_deriv u).mul_const (N:ℝ)).smul_const (1:Register N))
  have c : Continuous d := (shift N).sumL.continuous.comp (portion_cont hN)
  change (shift N).sumL (increment N _) = _
  rw [increment,← ContinuousLinearMap.intervalIntegral_comp_comm _
    ((portion_cont hN).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => f u) (c.intervalIntegrable _ _)]
  simp [F,moved_init hN,stretch,offset]

def errorSite (N : ℕ) [NeZero N] (s c : ℝ) :=
  (stretch s*c/N + offset s) • (1 : Register N) - increment N s

theorem sum_errorSite (hN : 2 < N) (s c : ℝ) :
    (shift N).S (errorSite N s c) = H N 0 - stretch s • (moved N s - c • (1 : Register N)) := by
  rw [errorSite,Shift.S_sub,increment_sum hN,Shift.S_real,Shift.S_one,smul_smul,add_mul,
    div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  module

theorem errorSite_sa (hN : extent < N) (s c : ℝ) : IsSelfAdjoint (errorSite N s c) :=
  ((IsSelfAdjoint.all _).smul (star_one _)).sub (increment_sa hN s)

theorem sample_mem (hs : s ∈ Icc 0 stepSize) : sample s ∈ Icc 0 (1/96) := by
  have a := hs.1
  have b := hs.2
  unfold stepSize at b
  unfold sample gain
  constructor <;> linarith

theorem small_source (hN : extent < N) (hs : s ∈ Icc 0 stepSize) :
    (-(gain*5/(((extent:ℝ)+1)^2-4))) • (1:Register N) ≤ portion N s := by
  have k : 2 < N := by have := extent_big;omega
  have e₀ := (shift N).t_mono (-12000) (local_lower k extent_big hN (sample_mem hs))
  rw [Shift.t_real,map_one] at e₀
  have a := low_lower k e₀ s
  have e := star_left_conjugate_le_conjugate a (U N s)
  change adj (U N s) _ ≤ adj (U N s) _ at e
  rw [adj_smul,adj_fixed ((path k).unit _) (Commute.one_left _)] at e
  have t := smul_le_smul_of_nonneg_left e gain_pos.le
  rw [smul_smul,mul_neg,← mul_div_assoc] at t
  exact t

theorem increment_lower (hN : extent < N) (hs : s ∈ Icc 0 stepSize) :
    (-(gain*5/(((extent:ℝ)+1)^2-4))*s) • (1:Register N) ≤ increment N s := by
  have k : 2 < N := by have := extent_big;omega
  let b := (-(gain*5/(((extent:ℝ)+1)^2-4))) • (1:Register N)
  have t : (∫ _ in (0:ℝ)..s, b) ≤ increment N s := by
    rw [increment,intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le hs.1]
    exact setIntegral_mono_on (continuous_const.integrableOn_Ioc ..)
      ((portion_cont k).integrableOn_Ioc ..) measurableSet_Ioc (fun t ht => small_source hN ⟨ht.1.le,ht.2.trans hs.2⟩)
  rw [intervalIntegral.integral_const,sub_zero] at t
  dsimp only [b] at t
  rw [smul_smul,mul_comm s] at t
  exact t

end JW

end
end Theory.KitaevStrict
