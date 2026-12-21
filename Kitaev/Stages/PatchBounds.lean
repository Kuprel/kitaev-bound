import Kitaev.Stages.Patch

/-!
Order and norm estimates for the corrected density
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
variable {N : ℕ} [NeZero N]

variable {p : Ends N} {B : TaperBlock} {s r k : ℝ}

theorem patch_cont (p : Ends N) (B : TaperBlock) (b d k : ℝ) :
    Continuous fun t : ℝ => patch p B (b+t) (t+d⁻¹) k := by
  have z : Continuous (fun t : ℝ => source N B (tilt (b+t) (t+d⁻¹))) :=
    (autoL ((shift N).t (-(B.half:ℤ)))).continuous.comp
      ((Midpoint.cont N (size B)).comp
        (by unfold tilt amp;fun_prop :
          Continuous fun t : ℝ => tilt (b+t) (t+d⁻¹)))
  have a : Continuous (fun t : ℝ => (amp (t+d⁻¹))⁻¹) :=
    Continuous.inv₀ (by unfold amp;fun_prop) (fun _ => (amp_pos _).ne')
  have h : Continuous (fun t : ℝ => amp (t+d⁻¹)) := by unfold amp;fun_prop
  unfold patch poly D tailPiece reserve rebate delay Ends.mix tilt
  fun_prop

theorem tailPiece_below (hp : p.Valid) (hn : 6 ≤ N) (w : Allowed s r k) :
    (rebate s r k-162*r*s*(8/5)) • (1:Register N) ≤ tailPiece p s r k := by
  have a := smul_nonneg (amp_pos r).le (hp.inside w.short).nonneg
  have b := smul_nonneg w.ref.1 (h0_nn (show 2 < N by omega))
  have c := smul_le_smul_of_nonneg_left
    (leR (D_sa (by omega) Vself) (DV_bound hn)) w.beta.1
  rw [tailPiece,sub_smul,mul_smul (162*r*s),sub_eq_add_neg,add_comm]
  apply add_le_add_left
  exact (neg_le_neg c).trans (by rw [sub_eq_add_neg];exact le_add_of_nonneg_left (add_nonneg a b))

theorem amp_inv (r : ℝ) : (amp r)⁻¹ ∈ Icc (0:ℝ) 1 :=
  ⟨(inv_pos.mpr (amp_pos r)).le,inv_le_one_of_one_le₀ (amp_one r)⟩

theorem patch_below (hp : p.Valid) (hn : size B < N) (w : Allowed s r k) :
    (-penalty B) • (1:Register N) ≤ patch p B s r k := by
  have hn' : 12 ≤ N := by have := size_min B;omega
  have a := poly_below (by omega) (source_sa hn _) (source_lower hn w.param)
    (thrice hn' w.param B) w.time.1
  have b := tailPiece_below hp (by omega) w
  apply le_trans _ (add_le_add (smul_le_smul_of_nonneg_left a (amp_inv r).1)
    (smul_le_smul_of_nonneg_left b (sq_nonneg r)))
  rw [smul_smul,smul_smul,← add_smul]
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  have d := mul_le_of_le_one_left (show 0 ≤ penalty B by unfold penalty;positivity) (amp_inv r).2
  linarith [w.rim]

theorem tailPiece_size (hp : p.Valid) (hn : 6 ≤ N) (w : Allowed s r k) :
    ‖tailPiece p s r k‖ ≤ 185 := by
  unfold tailPiece
  apply (norm_add_le ..).trans
  apply (add_le_add_left (norm_sub_le ..) _).trans
  apply (add_le_add_left (add_le_add_left (norm_add_le ..) _) _).trans
  simp only [norm_smul,Real.norm_eq_abs,norm_one,abs_of_pos (amp_pos r),
    abs_of_nonneg w.ref.1,abs_of_nonneg w.beta.1,abs_of_nonneg w.cash.1]
  have t := (hp.inside w.short).size
  have e := h0_bound (N:=N)
  have f := DV_bound hn
  have a := w.ref.2
  have b := w.beta.2
  have c := w.cash.2
  have d := w.small
  have := w.ref.1
  have := w.beta.1
  calc
    _ ≤ (201:ℝ)/200*180 + 2*1 + 2/1000*(8/5) + 1*1 := by gcongr
    _ ≤ _ := by norm_num

theorem poly_size (hn : 12 ≤ N) (w : Allowed s r k) (B : TaperBlock) :
    ‖poly (source N B (tilt s r)) (delay r)‖ ≤ 714/1000 := by
  unfold poly
  apply (norm_add_le ..).trans
  apply (add_le_add_left (norm_add_le ..) _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg w.time.1,
    abs_of_nonneg (by positivity)]
  have a := w.time.1
  have b := w.time.2
  have d := once hn w.param B
  have e := twice hn w.param B
  have f := source_size (N:=N) (by omega) w.param B
  calc
    _ ≤ (702:ℝ)/1000+51/10000*(23/10)+(51/10000)^2/2*(36/5) := by gcongr
    _ ≤ _ := by norm_num

theorem patch_size (hp : p.Valid) (hn : 12 ≤ N) (w : Allowed s r k) (B : TaperBlock) :
    ‖patch p B s r k‖ ≤ 719/1000 := by
  unfold patch
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (amp_inv r).1,
    abs_of_nonneg (sq_nonneg _)]
  have a := (amp_inv r).2
  have b := w.lo
  have c := w.hi
  have d := poly_size hn w B
  have e := tailPiece_size hp (by omega) w
  calc
    _ ≤ (1:ℝ)*(714/1000)+(1/200)^2*185 := by gcongr
    _ ≤ _ := by norm_num
end Rotor

end
end Theory.KitaevStrict.JW.Stages
