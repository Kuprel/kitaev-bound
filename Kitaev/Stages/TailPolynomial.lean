import Kitaev.Stages.Profile

/-!
# A uniform bound for the trigonometric tail

The two identities below are sum-of-squares certificates on [-1,1].
Each has an explicit residual polynomial with small integer coefficients
relative to the common denominator.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section


namespace Pulse

private def residual (r : ℕ → ℤ) (x : ℝ) := (∑ i ∈ Finset.range 21, (r i:ℝ)*x^i)/10^28

private theorem residual_le (r : ℕ → ℤ)
    (hr : ∑ i ∈ Finset.range 21, (r i).natAbs ≤ 10^26) {x : ℝ} (h : |x| ≤ 1) :
    residual r x ≤ 1/100 := by
  have a (i : ℕ) (_ : i ∈ Finset.range 21) : (r i:ℝ)*x^i ≤ (↑(r i).natAbs:ℝ) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_pow,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) h)
  have v := Finset.sum_le_sum a
  rw [← Nat.cast_sum] at v
  have m : (↑(∑ i ∈ Finset.range 21, (r i).natAbs) : ℝ) ≤ 10^26 := by exact_mod_cast hr
  unfold residual
  linarith only [v,m]

private def pPlus (x : ℝ) := ((-244118158231843)*x^0 + (489611027063527)*x^1 + (10668222688463421)*x^2 + (-6333176136332965)*x^3 + (-77761796230914374)*x^4 + (22917403967878328)*x^5 + (205562493014295585)*x^6 + (-30603642136663628)*x^7 + (-226198644072732455)*x^8 + (13553616890876388)*x^9 + (88145988325720669)*x^10) / 10^14
private def qPlus (x : ℝ) := ((-37316055813722)*x^0 + (1299012053825533)*x^1 + (888263052638278)*x^2 + (-25110700221397575)*x^3 + (-5399253738945734)*x^4 + (116266590629046395)*x^5 + (10673737778665398)*x^6 + (-187679570830646121)*x^7 + (-6353519797392999)*x^8 + (97400975458002331)*x^9) / 10^14
private def restPlus (i : ℕ) : ℤ := (#[-48260297330067,-971732181308174,2392268617389296,22394288207581024,-18566356436757732,-130076624586638906,73324598835252368,316818253591860630,-191021545227642891,-368626131482319354,324117695018724901,163378243791044144,-319066075806282562,53363797272740998,73246705943620381,-57092387652359028,221892385099843399,-9953540581859916,-241492887449862584,10463934721488482,75034313012374000] : Array ℤ)[i]?.getD 0

set_option maxHeartbeats 1700000 in
private theorem identityPlus (x : ℝ) :
    (pPlus x)^2 + (1-x^2)*(qPlus x)^2 =
      96/25 + 2^15*(1-x)^5 * poly x + residual restPlus x := by
  norm_num [pPlus,qPlus,residual,restPlus,poly,coeff,Finset.sum_range_succ]
  ring

private theorem lowerPlus (x : ℝ) (h : |x| ≤ 1) :
    0 ≤ 77/20 + 2^15*(1-x)^5 * poly x := by
  have p : 0 ≤ 1-x^2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have q := add_nonneg (sq_nonneg (pPlus x)) (mul_nonneg p (sq_nonneg (qPlus x)))
  rw [identityPlus] at q
  linarith only [q,residual_le restPlus (by decide +kernel) h]

private def pMinus (x : ℝ) := ((-107963946886563)*x^0 + (-203866954107951)*x^1 + (7082489045871755)*x^2 + (2338328283430234)*x^3 + (-64779210535526110)*x^4 + (-8750208529034107)*x^5 + (194812326264526052)*x^6 + (12282105384235065)*x^7 + (-232721225181229342)*x^8 + (-5685423064446322)*x^9 + (95928608412589944)*x^10) / 10^14
private def qMinus (x : ℝ) := ((64479632231235)*x^0 + (2264074133537711)*x^1 + (-2209852412361743)*x^2 + (-31996095925517518)*x^3 + (13466639577837919)*x^4 + (124143276242133443)*x^5 + (-25613359681758108)*x^6 + (-179348298017678923)*x^7 + (14657837351062377)*x^8 + (86516259452912862)*x^9) / 10^14
private def restMinus (i : ℕ) : ℤ := (#[-84034300421806,-311919204069004,4745574962171357,7738880155124330,-32380068781960111,-46760867244640176,21291773579930111,68421856994790312,205049084597612915,118732843635805784,-416209598112189761,-409588651793403792,155174403735519043,308917896577013992,174019819844564334,126747299721222156,-91367339523814072,-287609209987350950,-44235164468389845,113912409414842116,24089789324892092] : Array ℤ)[i]?.getD 0

set_option maxHeartbeats 1700000 in
private theorem identityMinus (x : ℝ) :
    (pMinus x)^2 + (1-x^2)*(qMinus x)^2 =
      96/25 - 2^15*(1-x)^5 * poly x + residual restMinus x := by
  norm_num [pMinus,qMinus,residual,restMinus,poly,coeff,Finset.sum_range_succ]
  ring

private theorem lowerMinus (x : ℝ) (h : |x| ≤ 1) :
    0 ≤ 77/20 - 2^15*(1-x)^5 * poly x := by
  have p : 0 ≤ 1-x^2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have q := add_nonneg (sq_nonneg (pMinus x)) (mul_nonneg p (sq_nonneg (qMinus x)))
  rw [identityMinus] at q
  linarith only [q,residual_le restMinus (by decide +kernel) h]

theorem amp_sharp (t : ℝ) : |t|^10 * |amplitude t| ≤ 77/20 := by
  rw [← abs_pow,← abs_mul,amp_edge,edge_eq,abs_le]
  exact ⟨by linarith only [lowerPlus _ (abs_cos_le_one (t/2))],
    by linarith only [lowerMinus _ (abs_cos_le_one (t/2))]⟩

theorem sharp_decay (t : ℝ) : f t * |t|^20 ≤ 25 := by
  change weight t * |t|^20 ≤ _
  have h := pow_le_pow_left₀ (by positivity) (amp_sharp t) 2
  rw [mul_pow,← pow_mul,show 10*2=20 by decide,sq_abs,mul_comm] at h
  rw [weight,mul_assoc,inv_mul_le_iff₀ integral_pos,shape]
  linarith [integral_le]

end Pulse
theorem sharp_outer {a : ℝ} (ha : 0 < a) :
    (∫ t in (Ioc (-a) a)ᶜ, f t) ≤ 27/10/a^19 := by
  have h := outer (Y:=f) (b:=25) ha (by decide : 0 < 19) f_int (fun t _ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
    exact Pulse.sharp_decay t)
  apply (le_abs_self _).trans (h.trans _)
  push_cast
  field_simp
  norm_num

theorem sharp_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t b : ℝ} {x : E} (ht0 : 0 < |t|) (h : ‖x‖ ≤ b*t^2) :
    ‖f t • x‖ * |t|^(17+1:ℕ) ≤ 25*b := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (f_nn _)]
  have : 0 ≤ b*t^2 := (norm_nonneg _).trans h
  have ht := abs_pos.mp ht0
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_left this (sq_pos_of_ne_zero ht)
  calc
    _ ≤ f t * (b*t^2) * |t|^(17+1:ℕ) := by have := f_nn t; gcongr
    _ = f t * |t|^20 * b := by rw [← sq_abs t]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Pulse.sharp_decay t) hb

end
end Theory.KitaevStrict.JW.Stages
