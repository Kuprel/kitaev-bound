import Kitaev.Stages.EdgeCos
import Kitaev.Stages.Carrier

/-!
Use the oscillation in the tail of the filter to bound the high exponential moment.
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

theorem edge_modulus (t u : ℝ) :
    |cosSum 21 edge (t/2) - cosSum 21 edge (u/2)| ≤ 50 * |t-u| := by
  have h : (∑ i ∈ range 21, (edge i).natAbs*i) ≤ 100*10^10 := by decide +kernel
  rw [cosSum,cosSum,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 10^10),
    div_le_iff₀ (by norm_num),← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ i ∈ range 21, (↑((edge i).natAbs*i):ℝ)*(|t-u|/2))
  · refine sum_le_sum fun i _ => ?_
    rw [← mul_sub,abs_mul,Nat.cast_mul,← Int.cast_natCast (edge i).natAbs,
      Int.natCast_natAbs,Int.cast_abs,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_cos_sub_cos_le ..).trans_eq
    rw [← mul_sub,← sub_div,abs_mul,abs_div,Nat.abs_cast,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← sum_mul,← Nat.cast_sum]
  apply le_trans _ (show 100*10^10*(|t-u|/2)=50*|t-u| *10^10 by ring).le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

def edgePoly (x : ℝ) := 2^20*((1-x)/2)^5 * poly x

theorem edge_eval (t : ℝ) : cosSum 21 edge (t/2) = edgePoly (cos (t/2)) := by
  rw [edge_eq,edgePoly]
  ring

theorem edge_error {i : ℕ} (hi : i ≤ 3072) :
    |cosSum 21 edge (mesh i/2) - edgePoly (approxCos i)| ≤ 1/500 := by
  obtain ⟨h,v⟩ := rounded_cos hi
  set x := cos (mesh i/2)
  have e : |x| ≤ 1 := abs_cos_le_one _
  have u (z : ℝ) (a : |z| ≤ 1) : |(1-z)/2| ≤ 1 := by
    rw [abs_le] at a ⊢;constructor <;> linarith
  have w := power_diff (u _ e) (u _ h) 5
  rw [show (1-x)/2 - (1-approxCos i)/2 = -(x-approxCos i)/2 by ring,
    abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),Nat.cast_ofNat] at w
  have p : |poly x| ≤ 1 := by rw [← signal_eq];exact signal_bound _
  have q := (poly_diff e h).trans (mul_le_mul_of_nonneg_left v (by norm_num))
  rw [edge_eval,edgePoly,edgePoly]
  let m := approxCos i
  rw [show 2^20*((1-x)/2)^5*poly x - 2^20*((1-m)/2)^5*poly m =
      2^20*((((1-x)/2)^5-((1-m)/2)^5)*poly x+((1-m)/2)^5*(poly x-poly m)) by ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2^20)]
  apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (by positivity)).trans
  rw [abs_mul,abs_mul,abs_pow]
  have b := mul_le_of_le_one_right
    (abs_nonneg ((((1-x)/2)^5-((1-m)/2)^5))) p
  have c := mul_le_of_le_one_left (abs_nonneg (poly x-poly m))
    (pow_le_one₀ (abs_nonneg _) (u _ h) (n:=5))
  linarith only [v,w,q,b,c]

def edgeD : ℕ := snaps^20*10^10
def edgeN (i : ℕ) :=
  2^15*((snaps:ℤ)-snap i)^5*total (fun j => coeff j*(snap i)^j*(snaps:ℤ)^(15-j)) 16

theorem edgeD_pos : 0 < (edgeD:ℝ) := by unfold edgeD snaps;positivity

theorem edge_scalar (d : ℕ) (h : 0 < (d:ℝ)) (a b : ℤ) :
    (↑(2^15*((d:ℤ)-a)^5*b:ℤ):ℝ)/↑(d^20*10^10:ℕ) =
      2^20*((1-(a:ℝ)/d)/2)^5*((b:ℝ)/(d^15*10^10:ℝ)) := by
  push_cast
  field_simp
  ring

theorem edgeN_eq (i : ℕ) :
    (edgeN i:ℝ)/edgeD = edgePoly (approxCos i) := by
  have h : 0 < (snaps:ℝ) := by norm_num [snaps]
  have t := edge_scalar snaps h (snap i)
    (total (fun j => coeff j*(snap i)^j*(snaps:ℤ)^(15-j)) 16)
  rw [quotient (snap i) snaps h] at t
  exact t

theorem edge_cell {i : ℕ} (hi : i ≤ 3072) {t : ℝ} (ht : t ∈ Set.Icc (mesh i) (mesh (i+1))) :
    |cosSum 21 edge (t/2)| ≤ (9*(edgeN i).natAbs + (edgeD:ℝ))/(9*edgeD) := by
  have v := edge_modulus t (mesh i)
  rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at v
  have e := edge_error hi
  rw [← edgeN_eq] at e
  have g : (9*(edgeN i).natAbs + (edgeD:ℝ))/(9*edgeD) = |(edgeN i:ℝ)/edgeD|+1/9 := by
    have hd := edgeD_pos
    rw [abs_div,abs_of_pos hd,← Int.cast_natCast (edgeN i).natAbs,
      Int.natCast_natAbs,Int.cast_abs]
    field_simp
  rw [g]
  linarith only [abs_sub_abs_le_abs_sub (cosSum 21 edge (t/2)) (cosSum 21 edge (mesh i/2)),
    abs_sub_abs_le_abs_sub (cosSum 21 edge (mesh i/2)) ((edgeN i:ℝ)/edgeD),v,e,ht.2,mesh_diff i]

def exactUpper (i : ℕ) :=
  if 1280 ≤ i ∧ i ≤ 3072 then
    precision * ((9*(edgeN i).natAbs+edgeD)*512^10)^2 / (9*edgeD*i^10)^2 + 1
  else upper i

theorem exactUpper_le {i : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (mesh i) (mesh (i+1))) :
    shape t ≤ (exactUpper i:ℝ)/precision := by
  unfold exactUpper
  split_ifs with hi
  · have u : 0 < i := by omega
    have v : 0 < mesh i := by unfold mesh;positivity
    have g := edge_cell hi.2 ht
    rw [← amp_edge,abs_mul,abs_pow] at g
    have a : |amplitude t| ≤ ((9*(edgeN i).natAbs + (edgeD:ℝ))/(9*edgeD))/(mesh i)^10 := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ v.le (ht.1.trans (le_abs_self _)) 10) (abs_nonneg _)).trans g
    have p := edgeD_pos
    apply le_trans _ (rounded_up _ (by push_cast;positivity))
    rw [shape,← sq_abs (amplitude t)]
    apply (pow_le_pow_left₀ (abs_nonneg _) a 2).trans_eq
    unfold mesh
    push_cast
    field_simp
    ring
  · exact upper_le ht

end Pulse

end
end Theory.KitaevStrict.JW.Stages
