import Kitaev.Upper.Taper
import Kitaev.Upper.Spectral

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval


namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}


namespace Taper
variable {L : ℕ}


/-! ### Bounds and symmetries of the local square -/

theorem unit_eq (hN : 1 < N) (s : ℝ) :
    unitSq N s = (1-(p N).e 0) + (2*s) • (1-(p N).e 0) + s^2 • (1 : Register N) :=
  r_sq hN s 0

theorem unit_norm (hs : s ∈ Icc 0 (1/96)) :
    ‖unitSq N s‖ ≤ 2 := by
  have e : ‖r N s 0‖ ≤ 5/4 := by
    rw [r]
    apply (normR _ (siteB _).norm).trans
    rw [a]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_one,Real.norm_eq_abs,abs_of_nonneg hs.1]
    linarith [pn ((p N).proj 0).one_sub,hs.2]
  exact (norm_mul_le ..).trans ((mul_self_le_mul_self (norm_nonneg _) e).trans (by norm_num))

theorem cross_norm (hs : s ∈ Icc 0 (1/96)) : ‖cross N s‖ ≤ 6 := by
  have h : ‖h N s‖ ≤ 2 := by
    have q := norm_add_le (h N s-h N 0) (h N 0)
    rw [sub_add_cancel] at q
    linarith [nh_diff (N:=N) ⟨hs.1,hs.2.trans (by norm_num)⟩,nh0 (N:=N),hs.2]
  rw [cross]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  linarith [unit_norm (N:=N) hs]

theorem unit_comm (hN : 1 < N) {x : Register N} (a : Commute x (Z N 0)) (s : ℝ) :
    Commute x (unitSq N s) := by
  rw [unit_eq hN]
  exact ((p_comm a).add_right ((p_comm a).smul_right _)).add_right ((Commute.one_right _).smul_right _)

theorem unit_off (hN : 1 < N) (s : ℝ) : Off 0 2 (unitSq N s) :=
  fun _ _ hg hi => unit_comm hN (far_site hg hi).1 s

theorem cross_off (hN : 1 < N) (s : ℝ) : Off 0 2 (cross N s) :=
  fun i g hg hi => ((offh s i g hg hi).smul_right _).sub_right (unit_off hN s i g hg hi)

theorem blend_even {x : Register N} (h : EvenOp x) (L : ℕ) (c : ℕ → ℝ) :
    EvenOp (blend L c x) :=
  by
    apply Commute.sum_right
    intro i _
    exact (h.shift i).smul_right _

theorem local_even (hN : 1 < N) (s : ℝ) (L : ℕ) : EvenOp (localH N s L) := by
  have e : EvenOp (unitSq N s) := unit_comm hN (PiZ _) _
  have f : EvenOp (cross N s) := ((Ph s).smul_right _).sub_right e
  exact (((blend_even e _ _).add_right (blend_even f _ _)).sub_right
    (e.smul_right _)).smul_right _

theorem unit_sa (hN : 1 < N) (s : ℝ) : IsSelfAdjoint (unitSq N s) := by
  rw [isSelfAdjoint_iff,unitSq,star_mul,rself hN]

theorem local_sa (hN : 2 < N) (hL : L < N) (s : ℝ) : IsSelfAdjoint (localH N s L) :=
  (IsSelfAdjoint.all _).smul ((IsSelfAdjoint.of_nonneg (test_nonneg hN hL s)).sub
    ((IsSelfAdjoint.all _).smul (unit_sa (by omega) _)))

theorem local_lower (hN : 2 < N) (hL : 2 ≤ L) (k : L < N) (hs : s ∈ Icc 0 (1/96)) :
    (-(5/(((L:ℝ)+1)^2-4))) • (1:Register N) ≤ localH N s L := by
  obtain ⟨p,q,e⟩ := bounds hL
  have t := leR (unit_sa (show 1 < N by omega) s) (unit_norm hs)
  have u := smul_le_smul_of_nonneg_left t (sub_nonneg.mpr q)
  apply le_trans _ (smul_le_smul_of_nonneg_left
    (sub_le_sub (test_nonneg hN k s) u) (by positivity : 0 ≤ (2*Bsum L)⁻¹))
  rw [zero_sub,smul_neg,smul_smul,smul_smul,e,← neg_smul]
  apply le_of_eq
  congr 1
  field_simp

theorem blend_cont {x : ℝ → Register N} (h : Continuous x) (L : ℕ) (c : ℕ → ℝ) :
    Continuous (fun t => blend L c (x t)) := by
  apply continuous_finsetSum
  intro i _
  exact (continuous_const (y:=c i)).smul ((autoL ((shift N).t i)).continuous.comp h)

theorem local_cont (hN : 1 < N) (L : ℕ) :
    Continuous (fun t : ℝ => localH N t L) := by
  have u : Continuous (unitSq N) := by
    simp_rw [show unitSq N = _ from funext (unit_eq hN)]
    fun_prop
  have v : Continuous (h N) := by
    rw [show h N = _ from funext (h_form (N:=N))]
    fun_prop
  have a : Continuous (cross N) := ((continuous_const (y:=(2:ℝ))).smul v).sub u
  exact (continuous_const (y:=(2*Bsum L)⁻¹)).smul
    (((blend_cont u L (diagWt L)).add (blend_cont a L (pairWt L))).sub
    ((continuous_const (y:=A L-Bsum L)).smul u))

end Taper

end JW

end
end Theory.KitaevStrict

