import Kitaev.Stages.Sandwich
import Kitaev.Upper.LocalFlow
import Kitaev.Stages.Source

/-!
# Squares of local approximants

Complete a square before making the order estimate. The additive
loss is then the tier multiplier times the squared error in the factor.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N r : ℕ} [NeZero N] {x y : Register N} {d v : ℝ} {B : TaperBlock}

omit [NeZero N] in
theorem square_nonneg (h : IsSelfAdjoint x) : 0 ≤ x*x := by
  simpa only [h.star_eq] using star_mul_self_nonneg x

omit [NeZero N] in
theorem square_order (L : Tier) (h : IsSelfAdjoint x) (k : IsSelfAdjoint y) (hd : ‖x-y‖ ≤ d) :
    L.keep • (x*x) ≤ y*y + (L.m*d^2) • (1:Register N) := by
  have a := h.sub k
  have b := square_nonneg a
  have g := leR (IsSelfAdjoint.of_nonneg b)
    ((norm_mul_le ..).trans ((mul_self_le_mul_self (norm_nonneg _) hd).trans_eq (sq d).symm))
  have u := smul_le_smul_of_nonneg_left g (show 0 ≤ L.m by linarith [L.valid])
  rw [smul_smul] at u
  apply le_trans _ (add_le_add le_rfl u)
  let z := L.m • x - (L.m+1) • y
  have e : IsSelfAdjoint z :=
    ((IsSelfAdjoint.all _).smul h).sub ((IsSelfAdjoint.all _).smul k)
  have hp : 0 < L.m+1 := by linarith [L.valid]
  have eq : (L.m+1) • (y*y + L.m • ((x-y)*(x-y)) - L.keep • (x*x)) = z*z := by
    rw [smul_sub,smul_smul,show (L.m+1)*L.keep = L.m from mul_div_cancel₀ _ hp.ne']
    unfold z
    simp only [sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc]
    module
  rw [← sub_nonneg]
  have g' := smul_nonneg (inv_pos.mpr hp).le (square_nonneg e)
  rwa [← eq,inv_smul_smul₀ hp.ne'] at g'

theorem Approx.square (L : Tier) (h : IsSelfAdjoint x) (e : tail r x ≤ d) :
    Approx L r (x*x) (L.m*d^2) := by
  obtain ⟨y,hy,k,w⟩ := self_closest h r
  have t := w.trans e
  refine ⟨y*y,?_,square_nonneg k,square_order L h k (by rw [norm_sub_rev];exact t),square_order L k h t⟩
  exact fun i g hg hi => (hy i g hg hi).mul_right (hy i g hg hi)

theorem source_size (hv : v ∈ Icc 0 (1/96)) (B : TaperBlock) :
    ‖source N B v‖ ≤ 1041/1000 := by
  rw [source,Shift.norm_t]
  have z := Midpoint.estimate (v:=v) (F:=LinearMap.id (R:=ℝ) (M:=Register N)) (size_min B) hv
    (by norm_num : (0:ℝ) ≤ 103/100) (fun x _ h i _ => by rw [LinearMap.id_apply,Shift.norm_t];exact h)
  exact z.trans (by norm_num)

theorem source_off (hv : v ∈ Icc 0 (1/96)) (B : TaperBlock) :
    Off 0 (B.half+2) (source N B v) := by
  let r := B.half+2
  let L := (insideSpace N r).mkQL.toLinearMap.comp
    (autoL ((shift N).t (-(B.half:ℤ)))).toLinearMap
  have h (y : Register N) (hy : Off 0 2 y) (_ : ‖y‖ ≤ 103/100)
      (i : ℕ) (hi : i < size B) : ‖L ((shift N).t i y)‖ ≤ 0 := by
    change tail r ((shift N).t _ ((shift N).t i y)) ≤ _
    rw [Shift.add]
    have e : rd N (-(B.half:ℤ)+i)+2 ≤ r := by
      unfold size at hi
      have := rd_abs N (-(B.half:ℤ)+i)
      unfold r
      omega
    simpa only [sub_self,norm_zero] using tail_le
      (x:=(shift N).t (-(B.half:ℤ)+i) y) (interior (hy.shift _) e)
  have a := Midpoint.estimate (v:=v) (size_min B) hv le_rfl h
  rw [mul_zero,norm_le_zero_iff] at a
  exact (Submodule.Quotient.mk_eq_zero (insideSpace N r)).mp a


end
end Theory.KitaevStrict.JW.Stages
