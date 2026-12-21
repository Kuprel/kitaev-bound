import Kitaev.Stages.Source

/-!
# An anticommuting triple in the tapered density

The three reflections Z₀X₁, X₀ and Z₁ anticommute in pairs. Moving
one-site terms to this orientation introduces a telescoping boundary
term and an error controlled by the change of taper weights.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages.Midpoint
open KitaevBound KitaevLimit Taper Finset
set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {L : ℕ} {a b c v : ℝ}

def core (N : ℕ) [NeZero N] (c : ℝ) :=
  (1/2:ℝ) • (Z N 0 * X N 1) - c • (X N 0 + Z N 1)

def endpoint (N : ℕ) [NeZero N] (c : ℝ) :=
  c • Z N 0 - (c/2) • X N 0

private theorem three_square {E : Type*} [CStarAlgebra E] {x y z : E} (c : ℝ)
    (sx : star x = x) (sy : star y = y) (sz : star z = z)
    (xx : x*x = 1) (yy : y*y = 1) (zz : z*z = 1)
    (xy : x*y = -(y*x)) (xz : x*z = -(z*x)) (zy : z*y = -(y*z)) :
    star ((1/2:ℝ) • x - c • (y+z)) * ((1/2:ℝ) • x - c • (y+z)) =
      (1/4+2*c^2) • (1:E) := by
  simp only [star_sub,star_smul,star_add,star_trivial,sx,sy,sz,mul_sub,sub_mul,mul_add,add_mul,
    mul_smul_comm,smul_mul_assoc,xx,yy,zz,xy,xz,zy]
  module

private theorem core_estimate {E : Type*} [CStarAlgebra E] [Nontrivial E] (a b x z : E)
    (sa : star a = a) (sb : star b = b) (sx : star x = x) (sz : star z = z)
    (aa : a*a = 1) (bb : b*b = 1) (xx : x*x = 1) (zz : z*z = 1)
    (ab : Commute a b) (bx : Commute b x) (az : Commute a z)
    (xa : x*a = -(a*x)) (bz : b*z = -(z*b)) (zx : z*x = -(x*z))
    (hc : 0 ≤ c) (hu : c ≤ 511/1000) :
    ‖(1/2:ℝ) • (a*b) - c • (x+z)‖ ≤ 881/1000 := by
  have ax : a*b*x = -(x*(a*b)) := by
    rw [mul_assoc,bx.eq,← mul_assoc,← mul_assoc x,xa,neg_mul,neg_neg]
  have aq : a*b*z = -(z*(a*b)) := by
    rw [mul_assoc,bz,mul_neg,← mul_assoc,az.eq,mul_assoc]
  have s : star (a*b) = a*b := by rw [star_mul,sa,sb,ab.eq]
  have e : a*b*(a*b) = 1 := by
    rw [mul_assoc,← mul_assoc b,← ab.eq,mul_assoc a b,bb,mul_one,aa]
  have k := CStarRing.norm_star_mul_self (x:=(1/2:ℝ) • (a*b) - c • (x+z))
  rw [three_square c s sx sz e xx zz ax aq zx,norm_smul,norm_one,mul_one,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)] at k
  nlinarith [pow_le_pow_left₀ hc hu 2]

theorem core_size (hN : 2 < N) (hc : 0 ≤ c) (hu : c ≤ 511/1000) :
    ‖core N c‖ ≤ 881/1000 := by
  have h : 1 < N := by omega
  have d : Commute (Z N 0) (X N 1) := ZX_far
    (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
  exact core_estimate (Z N 0) (X N 1) (X N 0) (Z N 1) (Zs _) (Xs _) (Xs _) (Zs _)
    (Zsq _) (Xsq _) (Xsq _) (Zsq _) d (tt_comm ..) (tt_comm ..)
    (XZ_same h) (XZ_same h) (by simpa only [zero_add] using (ZX_right (j:=0) h)) hc hu

theorem endpoint_size (hc : 0 ≤ c) (hu : c ≤ 511/1000) :
    ‖endpoint N c‖ ≤ 77/100 := by
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc,abs_of_nonneg (by positivity)]
  linarith only [hu,mul_le_of_le_one_right hc (x_unit (N:=N) 0),mul_le_of_le_one_right hc (z_unit (N:=N) 0)]

def corrected (N : ℕ) [NeZero N] (c a b : ℝ) :=
  a^2 • single N c + (a*b) • link N c +
    (a^2 • endpoint N c - b^2 • (shift N).t 1 (endpoint N c))

theorem rearrange (N : ℕ) [NeZero N] (c a b : ℝ) :
    corrected N c a b =
      (a^2*(1/4+c^2/2)+a*b*(c^2/2)) • (1:Register N) + (a*b) • core N c +
      ((c/2*(a-b)) • (a • Z N 0 - b • X N 1) +
       (c*(a-b)) • (b • Z N 1 - a • X N 0)) := by
  simp only [corrected,single,link,endpoint,core,map_sub,Shift.t_real,tZ,tX,add_zero]
  module

omit [NeZero N] in
theorem change_weight {x y : Register N} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖a • x - b • y‖ ≤ a+b := by
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  exact add_le_add (mul_le_of_le_one_right ha hx) (mul_le_of_le_one_right hb hy)

def allowance (a b : ℝ) := 383/1000*a^2 + 2/1000*b^2 + 1012/1000*(a*b) + 193*(a-b)^2

set_option maxHeartbeats 500000 in
theorem corrected_size (hN : 2 < N) (hc : 0 ≤ c) (hu : c ≤ 511/1000) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖corrected N c a b‖ ≤ allowance a b := by
  rw [rearrange]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_add_le ..) (norm_add_le ..)).trans
  have h : ‖b • Z N 1 - a • X N 0‖ ≤ a+b := by
    rw [add_comm a b]
    exact change_weight hb ha (z_unit _) (x_unit _)
  have g := change_weight (N:=N) ha hb (z_unit 0) (x_unit 1)
  rw [norm_smul,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,Real.norm_eq_abs,norm_one,mul_one,abs_of_nonneg (by positivity : 0 ≤ a*b),
    abs_of_nonneg (by positivity : 0 ≤ a^2*(1/4+c^2/2)+a*b*(c^2/2)),
    abs_mul,abs_mul c,abs_of_nonneg hc,abs_of_nonneg (by positivity : 0 ≤ c/2)]
  have j := pow_le_pow_left₀ hc hu 2
  have f : (a+b)*|a-b| ≤ (a^2+b^2)/500+250*(a-b)^2 := by
    have p := sq_nonneg (a+b-500*|a-b|)
    nlinarith only [p,sq_abs (a-b),sq_nonneg (a-b)]
  have r := mul_le_mul_of_nonneg_left (core_size hN hc hu) (mul_nonneg ha hb)
  have y := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ c/2*|a-b|)
  have z := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c*|a-b|)
  unfold allowance
  linarith only [r,y,z,f,mul_le_mul_of_nonneg_right hu (show 0 ≤ (a+b)*|a-b| by positivity),
    mul_le_mul_of_nonneg_right j (sq_nonneg a),mul_le_mul_of_nonneg_right j (mul_nonneg ha hb),
    sq_nonneg a,sq_nonneg b,sq_nonneg (a-b),mul_nonneg ha hb]

def boundary (N : ℕ) [NeZero N] (c : ℝ) (L i : ℕ) :=
  (w L i)^2 • (shift N).t i (endpoint N c)

theorem sum_eq (N : ℕ) [NeZero N] (L : ℕ) (c : ℝ) :
    (∑ i ∈ range L, (shift N).t i (corrected N c (w L i) (w L (i+1)))) =
    test N c L + boundary N c L 0 := by
  have e (i : ℕ) : (shift N).t i (corrected N c (w L i) (w L (i+1))) =
      diagWt L i • (shift N).t i (single N c) + pairWt L i • (shift N).t i (link N c) +
        (boundary N c L i - boundary N c L (i+1)) := by
    simp only [corrected,diagWt,pairWt,boundary,map_add,map_sub,Shift.t_real,Shift.add,
      Nat.cast_add,Nat.cast_one]
  simp only [e,sum_add_distrib,sum_range_sub',test,blend]
  simp [boundary,end_zero]


theorem cost_total (hL : 800 ≤ L) :
    ∑ i ∈ range L, allowance (w L i) (w L (i+1)) + (w L 0)^2*(77/100) ≤ 1401/1000*Bsum L := by
  have e (a b : ℝ) : allowance a b =
      386385/1000*a^2 - 384988/1000*(a*b) - 193002/1000*(a^2-b^2) := by
    unfold allowance
    ring
  obtain ⟨p,_,g⟩ := bounds (show 2 ≤ L by omega)
  have h : A L - Bsum L ≤ 1/100000*Bsum L := by
    rw [g]
    apply mul_le_mul_of_nonneg_right _ p.le
    have q : (800:ℝ) ≤ L := by exact_mod_cast hL
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have v := Finset.sum_range_sub' (fun i => w L i ^ 2) L
  simp only [end_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero] at v
  simp only [e,sum_sub_distrib,← Finset.mul_sum,v]
  change 386385/1000*A L - 384988/1000*Bsum L - _ + _ ≤ _
  linarith only [p,h,sq_nonneg (w L 0)]

theorem test_bound (hN : 2 < N) (hL : 800 ≤ L) (hc : 0 ≤ c) (hu : c ≤ 511/1000) :
    ‖test N c L‖ ≤ 1401/1000*Bsum L := by
  rw [← add_sub_cancel_right (test N c L) (boundary N c L 0),← sum_eq]
  apply (norm_sub_le ..).trans
  apply le_trans _ (cost_total hL)
  apply add_le_add
  · apply (norm_sum_le ..).trans
    refine sum_le_sum fun i hi => ?_
    rw [Shift.norm_t]
    exact corrected_size hN hc hu (nn (by have := mem_range.mp hi;omega)) (nn (by have := mem_range.mp hi;omega))
  · rw [boundary,norm_smul,Shift.norm_t,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (endpoint_size hc hu) (sq_nonneg _)

theorem density_bound (hN : 2 < N) (hL : 800 ≤ L) (hv : v ∈ Set.Icc 0 (1/96)) :
    ‖density N v L‖ ≤ 702/1000 := by
  have pos := (bounds (show 2 ≤ L by omega)).1
  obtain ⟨h,k⟩ := tilt_bound hL hv
  obtain ⟨p,m⟩ := budget hL hv
  have t : correction L (tilt L v) ≤ 1/1000 := by
    have r : (800:ℝ) ≤ L := by exact_mod_cast hL
    apply m.trans
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [density]
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),
    abs_of_nonneg p,norm_one,mul_one]
  apply (add_le_add (mul_le_mul_of_nonneg_left (test_bound hN hL h k) (by positivity)) t).trans
  rw [← le_sub_iff_add_le,inv_mul_le_iff₀ (by positivity)]
  linarith only [pos]

end
end Theory.KitaevStrict.JW.Stages.Midpoint
