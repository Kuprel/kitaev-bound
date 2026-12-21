import Kitaev.Stages.MixedSquare

/-!
# Tuning the linear coefficient

Writing ρ for half the relative excess of the diagonal weights,
the linear coefficient is (1/2+v)/(1+ρ). The translation sum then
recovers the Hamiltonian up to a scalar at most 5/(16 L²).
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Midpoint
open Taper

variable {N : ℕ} [NeZero N] {L : ℕ} {v : ℝ}

def rho (L : ℕ) := (5/(((L:ℝ)+1)^2-4))/2
def tilt (L : ℕ) (v : ℝ) := (1/2+v)/(1+rho L)
def correction (L : ℕ) (c : ℝ) := rho L * (1/4-(1+rho L)*c^2/2)

def density (N : ℕ) [NeZero N] (v : ℝ) (L : ℕ) :=
  (2*Bsum L)⁻¹ • test N (tilt L v) L - correction L (tilt L v) • (1:Register N)

theorem rho_bound (hL : 800 ≤ L) :
    0 ≤ rho L ∧ rho L ≤ 1/100000 ∧ rho L*(1+rho L) ≤ (5/2)/(L:ℝ)^2 := by
  have h : (800:ℝ) ≤ L := by exact_mod_cast hL
  have p : 0 < (L:ℝ) := by linarith
  have u : (L:ℝ)^2+5/2 ≤ ((L:ℝ)+1)^2-4 := by linarith
  have k : 0 < ((L:ℝ)+1)^2-4 := by nlinarith
  have e : rho L * (((L:ℝ)+1)^2-4) = 5/2 := by unfold rho;field_simp
  have f : 0 ≤ rho L := by unfold rho;positivity
  refine ⟨f,?_,?_⟩
  · apply le_of_mul_le_mul_right _ k
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  have g : rho L * (L:ℝ)^2 ≤ 5/2 := by
    linarith [mul_le_mul_of_nonneg_left u f]
  linarith [mul_le_mul_of_nonneg_left g f,mul_le_mul_of_nonneg_left u f]

theorem tilt_bound (hL : 800 ≤ L) (hv : v ∈ Icc 0 (1/96)) :
    0 ≤ tilt L v ∧ tilt L v ≤ 511/1000 := by
  have a := (rho_bound hL).1
  have b := hv.1
  unfold tilt
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [hv.2])⟩

theorem budget (hL : 800 ≤ L) (hv : v ∈ Icc 0 (1/96)) :
    0 ≤ correction L (tilt L v) ∧ correction L (tilt L v) ≤ (5/16)/(L:ℝ)^2 := by
  obtain ⟨p,h,g⟩ := rho_bound hL
  obtain ⟨k,u⟩ := tilt_bound hL hv
  have z : (1+rho L) * tilt L v ^2 ≤ (1+1/100000) * (511/1000)^2 :=
    mul_le_mul (by linarith) (pow_le_pow_left₀ k u 2) (by positivity) (by norm_num)
  have w : 1/2 ≤ (1+rho L) * tilt L v := by
    unfold tilt
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith [hv.1]
  have m : (1-rho L)/4 ≤ (1+rho L)*tilt L v^2 := by
    linarith [sq_nonneg (tilt L v-1/2),mul_nonneg p (sq_nonneg (tilt L v-1/2))]
  unfold correction
  refine ⟨mul_nonneg p (by linarith),?_⟩
  rw [div_eq_mul_inv _ ((L:ℝ)^2)] at g ⊢
  linarith [mul_le_mul_of_nonneg_left m p]

theorem total (hL : 2 ≤ L) (v : ℝ) : (shift N).S (density N v L) = H N v := by
  have h := (bounds hL).1
  have k : A L = (1+2*rho L) * Bsum L := by
    unfold rho
    linarith [(bounds hL).2.2]
  have z : (0:ℝ) < 1+rho L := by
    have a : (2:ℝ) ≤ L := by exact_mod_cast hL
    have p : 0 < ((L:ℝ)+1)^2-4 := by nlinarith
    unfold rho;positivity
  have g : (shift N).S (X N 0) = (shift N).S (X N 1) := by
    simpa only [tX,add_zero] using ((shift N).S_t 1 (X N 0)).symm
  rw [density,test,Shift.S_sub,Shift.S_real,Shift.S_real,Shift.S_add,blend_total,blend_total,H]
  change (2*Bsum L)⁻¹ • (A L • (shift N).S (single N (tilt L v)) +
    Bsum L • (shift N).S (link N (tilt L v))) - _ = _
  rw [k,sub_eq_iff_eq_add,inv_smul_eq_iff₀ (by positivity : 2*Bsum L ≠ 0),local_split]
  generalize hc : tilt L v = c
  have hv : v = (1+rho L)*c-1/2 := by
    rw [← hc,tilt,mul_div_cancel₀ _ z.ne']
    ring
  rw [hv,single,link,onsite,bond,triple,zero_add,correction]
  simp only [Shift.S_sub,Shift.S_add,Shift.S_real,g]
  module

theorem sa (hn : 2 < N) (hL : L < N) (v : ℝ) :
    IsSelfAdjoint (density N v L) :=
  ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.of_nonneg (pos hn hL _))).sub
    ((IsSelfAdjoint.all _).smul (star_one _))

theorem cont (N : ℕ) [NeZero N] (L : ℕ) :
    Continuous (fun v : ℝ => density N v L) := by
  have a : Continuous (fun v : ℝ => single N (tilt L v)) := by
    unfold single tilt;fun_prop
  have b : Continuous (fun v : ℝ => link N (tilt L v)) := by
    unfold link tilt;fun_prop
  have f : Continuous (fun v : ℝ => correction L (tilt L v)) := by
    unfold correction tilt;fun_prop
  exact ((continuous_const (y:=(2*Bsum L)⁻¹)).smul
    ((blend_cont a L (diagWt L)).add (blend_cont b L (pairWt L)))).sub (f.smul continuous_const)

end Midpoint

end
end Theory.KitaevStrict.JW.Stages
