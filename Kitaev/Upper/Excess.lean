import Kitaev.Upper.Moment

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval

namespace Band
open Real


/-! ### How much time lies beyond a prescribed propagation distance -/

theorem no_drop {F D : ℝ → ℝ} (df : ∀ x, HasDerivAt F (D x) x) (f0 : F 0 = 0)
    (dn : ∀ x, 0 ≤ x → 0 ≤ D x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x := by
  have e : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=D) (convex_Ici _)
      (fun t _ => (df t).continuousAt.continuousWithinAt)
      (fun t _ => (df t).hasDerivWithinAt)
    intro t ht
    exact dn t (interior_subset ht)
  rw [← f0]
  exact e (by simp) hx hx

theorem cos_upper_four (x : ℝ) (hx : 0 ≤ x) :
    cos x ≤ 1-x^2/2+x^4/24 := by
  apply sub_nonneg.mp
  apply no_drop (F:=fun t => 1-t^2/2+t^4/24-cos t)
    (D:=fun t => sin t-(t-t^3/6)) _ (by norm_num)
    (fun _ h => sub_nonneg.mpr (sin_ge_sub_cube h)) x hx
  intro t
  have a := hasDerivAt_id' t
  convert (((hasDerivAt_const t (1:ℝ)).sub ((a.pow 2).div_const (2:ℝ))).add
    ((a.pow 4).div_const (24:ℝ))).sub (hasDerivAt_cos _) using 1 <;> first | rfl | norm_num;ring

theorem sin_upper_five (x : ℝ) (hx : 0 ≤ x) :
    sin x ≤ x-x^3/6+x^5/120 := by
  apply sub_nonneg.mp
  apply no_drop (F:=fun t => t-t^3/6+t^5/120-sin t)
    (D:=fun t => 1-t^2/2+t^4/24-cos t) _ (by norm_num)
    (fun t h => sub_nonneg.mpr (cos_upper_four t h)) x hx
  intro t
  have a := hasDerivAt_id' t
  convert ((a.sub ((a.pow 3).div_const (6:ℝ))).add
    ((a.pow 5).div_const (120:ℝ))).sub (hasDerivAt_sin _) using 1 <;> first | rfl | norm_num;ring

def major (t : ℝ) := 1-29/200*t^2

theorem sinc_major {t : ℝ} (p : 0 < t) (q : t ≤ 3/2) :
    0 ≤ sinc t ∧ sinc t ≤ major t := by
  rw [sinc_of_ne_zero p.ne']
  refine ⟨div_nonneg (sin_nonneg_of_nonneg_of_le_pi p.le (by linarith [pi_gt_three])) p.le,?_⟩
  rw [div_le_iff₀ p,major]
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le q 2) (pow_nonneg p.le 3)
  linarith [sin_upper_five t p.le,show 0 ≤ t^3 by positivity]

def remain (a t : ℝ) := max 0 (|t| - a)
def raw (a t : ℝ) := remain a t * sinc t^20

theorem remain_nn (a t : ℝ) : 0 ≤ remain a t := le_max_left ..
theorem remain_le {a : ℝ} (h : 0 ≤ a) (t : ℝ) : remain a t ≤ |t| :=
  max_le (abs_nonneg _) (sub_le_self _ h)
theorem raw_cont (a : ℝ) : Continuous (raw a) := by unfold raw remain; fun_prop
theorem raw_int {a : ℝ} (h : 0 ≤ a) : Integrable (raw a) volume := by
  apply sinc_first_int.mono' (raw_cont a).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  have := remain_nn a x
  rw [raw,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (remain_le h x) (by positivity)

-- A cubic in t which touches t-a at the chosen positive b.
def cubic (a b t : ℝ) := (1-3*a/(2*b))*t + a/(2*b^3)*t^3

theorem cubic_over {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (ht : 0 ≤ t) :
    t-a ≤ cubic a b t := by
  have k : 0 ≤ a*(t-b)^2*(t+2*b) := by positivity
  rw [← sub_nonneg,cubic]
  field_simp
  linarith

def primitive (a b t : ℝ) :=
  -((1-3*a/(2*b))*100/609*major t^21 +
    a/(2*b^3)*(200/29)*(100/609*major t^21-50/319*major t^22))

theorem derivative_primitive (a b t : ℝ) :
    HasDerivAt (primitive a b) (cubic a b t * major t^20) t := by
  have v : HasDerivAt major (-(29/100)*t) t := by
    unfold major
    convert (hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id' t).pow 2).const_mul (29/200:ℝ))
      using 1 <;> first | rfl | norm_num;ring
  let u := (v.pow 21).const_mul ((1-3*a/(2*b))*100/609)
  let y := (v.pow 21).const_mul (100/609:ℝ)
  let z := (v.pow 22).const_mul (50/319:ℝ)
  have g := (u.add ((y.sub z).const_mul (a/(2*b^3)*(200/29)))).neg
  convert g using 1 <;> try rfl
  unfold cubic
  norm_num
  rw [show major t ^ 21 = major t ^ 20 * (1-29/200*t^2) by rw [pow_succ];rfl]
  ring

theorem tail_inner {a b : ℝ} (ha : 0 ≤ a) (hu : a ≤ 3/2) (hb : 0 < b) :
    (∫ t in Ioc a (3/2:ℝ), raw a t) ≤ primitive a b (3/2) - primitive a b a := by
  let f := fun t => cubic a b t * major t^20
  have c : Continuous f := by unfold f cubic major;fun_prop
  have m (t : ℝ) (ht : t ∈ Ioc a (3/2:ℝ)) : raw a t ≤ f t := by
    have p := lt_of_le_of_lt ha ht.1
    have v := sinc_major p ht.2
    rw [raw,remain,abs_of_pos p,max_eq_right (sub_nonneg.mpr ht.1.le)]
    have w := cubic_over ha hb p.le
    exact mul_le_mul w (pow_le_pow_left₀ v.1 v.2 _) (by positivity)
      ((sub_nonneg.mpr ht.1.le).trans w)
  apply (setIntegral_mono_on (raw_int ha).integrableOn (c.integrableOn_Ioc ..)
    measurableSet_Ioc m).trans_eq
  rw [← intervalIntegral.integral_of_le hu]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => derivative_primitive a b x) (c.intervalIntegrable _ _)

theorem raw_outer {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in Ioi (3/2:ℝ), raw a t) ≤ (2/3:ℝ)^18/18 := by
  have k : IntegrableOn (fun t : ℝ => t^(-19:ℝ)) (Ioi (3/2)) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have e (t : ℝ) (ht : t ∈ Ioi (3/2:ℝ)) : raw a t ≤ t^(-19:ℝ) := by
    have p : 0 < t := lt_trans (by norm_num : (0:ℝ) < 3/2) ht
    apply (mul_le_mul_of_nonneg_right (remain_le ha t) (by positivity : 0 ≤ sinc t ^ 20)).trans
    rw [abs_of_pos p,sinc_of_ne_zero p.ne',div_pow,
      show (-19:ℝ)=-(↑(19:ℕ):ℝ) by norm_num,rpow_neg p.le,rpow_natCast]
    have u : sin t^20 ≤ 1 := by
      rw [← Even.pow_abs (by decide : Even 20)]
      exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one t)
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right u (by positivity)) p.le).trans_eq
      (by field_simp)
  apply (setIntegral_mono_on (raw_int ha).integrableOn k measurableSet_Ioi e).trans
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  rw [show (-19:ℝ)+1=-(↑(18:ℕ):ℝ) by norm_num,rpow_neg (by norm_num),rpow_natCast]
  norm_num

theorem raw_half {a b : ℝ} (ha : 0 ≤ a) (hu : a ≤ 3/2) (hb : 0 < b) :
    (∫ t in Ioi (0:ℝ), raw a t) ≤ primitive a b (3/2) - primitive a b a + (2/3:ℝ)^18/18 := by
  have i := raw_int ha
  have e (x y : ℝ) (hy : x ≤ y) : (∫ t in Ioi x, raw a t) =
      (∫ t in Ioc x y, raw a t) + ∫ t in Ioi y, raw a t := by
    have de : Disjoint (Ioc x y) (Ioi y) := Set.disjoint_left.mpr fun _ h k =>
      (not_lt_of_ge h.2) k
    rw [← setIntegral_union de measurableSet_Ioi i.integrableOn i.integrableOn,Ioc_union_Ioi_eq_Ioi hy]
  have v : (∫ t in Ioc 0 a, raw a t) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [raw,remain,abs_of_pos ht.1,max_eq_left (sub_nonpos.mpr ht.2),zero_mul]
  rw [e 0 a ha,v,zero_add,e a _ hu]
  exact add_le_add (tail_inner ha hu hb) (raw_outer ha)

theorem avg_excess {a b C : ℝ} (ha : 0 ≤ a) (hu : a ≤ 3/2) (hb : 0 < b) (hc : 0 ≤ C)
    (cost : primitive a b (3/2) - primitive a b a + (2/3:ℝ)^18/18 ≤ C*4/5) :
    (∫ t, f t*remain a t) ≤ 2*C := by
  have z := integral_comp_neg_Iic 0 (raw a)
  simp only [raw,remain,sinc_neg,abs_neg,neg_zero] at z
  have w := integral_add_compl (s:=Iic (0:ℝ)) measurableSet_Iic (raw_int ha)
  simp only [raw,remain,compl_Iic] at w
  rw [z] at w
  have v := (raw_half ha hu hb).trans cost
  have tf (x : ℝ) : f x * remain a x = mass⁻¹ * raw a x := by unfold f raw;ring
  simp_rw [tf]
  rw [integral_const_mul,← div_eq_inv_mul,div_le_iff₀ mass_pos]
  dsimp [raw,remain] at v ⊢
  linarith [mul_le_mul_of_nonneg_left mass_better hc]

theorem avg_first : (∫ t : ℝ, f t * |t|) ≤ 2*(206/1000) := by
  have v := avg_excess (a:=0) (b:=1) (C:=206/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [primitive,major])
  simpa only [remain,sub_zero,show ∀ x : ℝ, max 0 |x| = |x| from fun x => max_eq_right (abs_nonneg x)] using v

theorem excess_half : (∫ t, f t * remain (1/2) t) ≤ 2*(31/1000) :=
  avg_excess (b:=3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [primitive,major])

theorem excess_one : (∫ t, f t * remain 1 t) ≤ 2*(91/100000) :=
  avg_excess (b:=9/8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [primitive,major])

end Band

end
end Theory.KitaevStrict

