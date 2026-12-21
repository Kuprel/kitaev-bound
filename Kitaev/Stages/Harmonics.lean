import Kitaev.Upper.Moment

/-!
The cosine coefficients give a narrow nonnegative filter. The second table represents its amplitude multiplied by the tenth power of time.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Pulse
open Finset

def tone (i : ℕ) : ℤ := (#[623112768,1236225269,1206610720,1158296209,1092172732,1008628997,907555519,789107340,655199573,511242380,367011120,235573223,129855655,57735802,18474094,3198599]: Array ℤ)[i]?.getD 0
def edge (i : ℕ) : ℤ := (#[170356736,-146432,93184,-10240,-81920,-23487488,-798698496,209920,-168960,126976,2744436736,145408,-179200,-5614304256,-140288,84992,10299112448,15360,-17338180608,13836181504,-3275365376]: Array ℤ)[i]?.getD 0
def coeff (i : ℕ) : ℤ := (#[689275,-6807345,-143137358,-96977092,3313571432,7170067968,-19235250848,-64913141120,15069952384,203046228992,118399230976,-232569132032,-263744841728,39963922432,151339778048,52405846016]: Array ℤ)[i]?.getD 0

def cosSum (n : ℕ) (v : ℕ → ℤ) (x : ℝ) :=
  (∑ i ∈ range n, (v i : ℝ) * cos (i*x))/10^10

def poly (z : ℝ) := (∑ i ∈ range 16, (coeff i : ℝ)*z^i)/10^10

def signal (t : ℝ) := cosSum 16 tone (t/2)
def amplitude (t : ℝ) := sinc (t/4)^10 * signal t
def shape (t : ℝ) := (amplitude t)^2

theorem amp_cont : Continuous amplitude := by unfold amplitude signal cosSum;fun_prop
theorem shape_cont : Continuous shape := amp_cont.pow _
theorem shape_nonneg (t : ℝ) : 0 ≤ shape t := sq_nonneg _
theorem shape_even (t : ℝ) : shape (-t) = shape t := by
  simp only [shape,amplitude,signal,cosSum,neg_div,mul_neg,cos_neg,sinc_neg]

theorem cosSum_bound {n : ℕ} {v : ℕ → ℤ} {B : ℕ}
    (s : (∑ i ∈ range n, (v i).natAbs) ≤ B) (x : ℝ) :
    |cosSum n v x| ≤ B / (10:ℝ)^10 := by
  rw [cosSum,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^10)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (show (∑ i ∈ range n, ((v i).natAbs:ℝ)) ≤ B by exact_mod_cast s)
  exact sum_le_sum fun i _ => by
    rw [abs_mul,show ((v i).natAbs:ℝ) = |(v i:ℝ)| by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs] ]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem signal_bound (t : ℝ) : |signal t| ≤ 1 := by
  apply (cosSum_bound (v:=tone) (B:=10^10) (n:=16) (by decide +kernel) (t/2)).trans
  norm_num

theorem shape_le (t : ℝ) : shape t ≤ 1 := by
  rw [shape,amplitude,← sq_abs,abs_mul,abs_pow]
  exact pow_le_one₀ (by positivity) (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _))
    (abs_nonneg _) (signal_bound t))

def T : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, z => z
  | n+2, z => 2*z*T (n+1) z - T n z

theorem cheb (x : ℝ) (k : ℕ) : cos (k*x) = T k (cos x) := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [T]
  | one => norm_num [T]
  | more n h g =>
    rw [T,← h,← g]
    have e := cos_add_cos (((n+2:ℕ):ℝ)*x) ((n:ℝ)*x)
    push_cast at *
    rw [show ((n+2)*x+n*x)/2=((n:ℝ)+1)*x by ring,show ((n+2)*x-n*x)/2=x by ring] at e
    linarith

set_option maxHeartbeats 1600000 in
theorem signal_eq (t : ℝ) : signal t = poly (cos (t/2)) := by
  simp only [signal,cosSum,poly,cheb]
  generalize cos (t/2) = z
  norm_num [sum_range_succ,tone,coeff,T]
  ring

set_option maxHeartbeats 3000000 in
theorem edge_eq (t : ℝ) :
    cosSum 21 edge (t/2) = (2:ℝ)^15*(1-cos (t/2))^5 * poly (cos (t/2)) := by
  simp only [cosSum,poly,cheb]
  generalize cos (t/2) = z
  norm_num [sum_range_succ,edge,coeff,T]
  ring

theorem amp_edge (t : ℝ) : t^10*amplitude t = cosSum 21 edge (t/2) := by
  have h : 1-cos (t/2) = 2*sin (t/4)^2 := by
    rw [show t/2 = 2*(t/4) by ring,cos_two_mul']
    nlinarith [sin_sq_add_cos_sq (t/4)]
  rw [edge_eq,h,amplitude,signal_eq,← mul_assoc,← mul_pow,
    show t*sinc (t/4)=4*sin (t/4) by rw [← sinc_mul];ring]
  ring

theorem amp_decay (t : ℝ) : |t|^10 * |amplitude t| ≤ 271/50 := by
  rw [← abs_pow,← abs_mul,amp_edge]
  apply (cosSum_bound (v:=edge) (B:=54200000000) (n:=21) (by decide +kernel) (t/2)).trans
  norm_num

end Pulse

end
end Theory.KitaevStrict.JW.Stages
