import Kitaev.Stages.Sample
import Kitaev.Stages.Curvature

/-!
# Rational enclosures at the mesh points

The factors below clear the denominators of the sixth- and eighth-degree
bounds for sinc and of the degree-fifteen polynomial.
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

def minorD : ℕ := 5040*2048^6
def minorN (i : ℕ) :=
  minorD + 42*2048^2*i^4 - (840*2048^4*i^2 + i^6)
def majorD : ℕ := 72*2048^2*minorD
def majorN (i : ℕ) := 72*2048^2*minorN i + i^8

theorem minor_eq (i : ℕ) (hi : i ≤ 1280) :
    (minorN i:ℝ) / minorD = minor (mesh i/4) := by
  have k : 840*2048^4*i^2+i^6 ≤ minorD := by
    apply le_trans (b:=840*2048^4*1280^2+1280^6)
    · gcongr
    · decide
  rw [minorN,Nat.cast_sub (k.trans (Nat.le_add_right ..))]
  unfold minorD minor mesh
  push_cast
  ring

theorem major_eq (i : ℕ) (hi : i ≤ 1280) :
    (majorN i:ℝ) / majorD = major (mesh i/4) := by
  rw [major,← minor_eq i hi,majorD,majorN]
  unfold minorD mesh
  push_cast
  ring

def coordD : ℕ := (2048*minorD)^2
def coordN (i : ℕ) : ℤ := coordD - 2*((i:ℤ)*minorN i)^2

theorem coord_eq (i : ℕ) (hi : i ≤ 1280) :
    (coordN i:ℝ) / coordD = node (mesh i/4) := by
  rw [node,← minor_eq i hi,coordN,coordD]
  unfold mesh minorD
  push_cast
  ring

def total (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => total g n + g n

theorem total_real (g : ℕ → ℤ) (n : ℕ) :
    (total g n : ℝ) = ∑ i ∈ range n, (g i:ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Int.cast_add,ih,sum_range_succ]

def sampleD : ℕ := coordD^15 * 10^10
def sampleN (i : ℕ) :=
  total (fun j => coeff j*(coordN i)^j*(coordD:ℤ)^(15-j)) 16

theorem sampleD_pos : 0 < (sampleD:ℝ) := by unfold sampleD coordD minorD;positivity

theorem quotient (a : ℤ) (d : ℕ) (hd : 0 < (d:ℝ)) :
    ((total (fun j => coeff j*a^j*(d:ℤ)^(15-j)) 16 : ℤ):ℝ) /
      ((d:ℝ)^15 * 10^10) = poly ((a:ℝ)/d) := by
  rw [poly,total_real,← div_div,Finset.sum_div]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  push_cast
  have z : (d:ℝ)^15 = (d:ℝ)^(15-j)*(d:ℝ)^j := by
    rw [← pow_add,Nat.sub_add_cancel (show j ≤ 15 by have := mem_range.mp hj;omega)]
  rw [z,div_pow]
  field_simp

theorem sampleD_real : (sampleD:ℝ) = (coordD:ℝ)^15*10^10 := by
  have f (d : ℕ) : (↑(d^15*10^10:ℕ):ℝ) = (d:ℝ)^15*10^10 := by push_cast; norm_num
  exact f coordD

theorem sample_eq (i : ℕ) (hi : i ≤ 1280) :
    (sampleN i:ℝ) / sampleD = poly (node (mesh i/4)) := by
  have h := quotient (coordN i) coordD (by unfold coordD minorD;positivity)
  rw [coord_eq i hi,← sampleD_real] at h
  exact h

def floorSignal (i : ℕ) := (4000*min (sampleN i) (sampleN (i+1)) - (sampleD:ℤ)).toNat
def ceilSignal (i : ℕ) := 4000*max (sampleN i).natAbs (sampleN (i+1)).natAbs + sampleD

theorem signal_bounds {i : ℕ} {t : ℝ} (hi : i < 1280)
    (ht : t ∈ Icc (mesh i) (mesh (i+1))) :
    (floorSignal i:ℝ)/(4000*sampleD) ≤ |signal t| ∧
    |signal t| ≤ (ceilSignal i:ℝ)/(4000*sampleD) := by
  have hp := sampleD_pos
  have hl := sample_error (i:=i) (by omega)
  have hu := sample_error (i:=i+1) hi
  rw [← sample_eq _ (by omega),abs_le] at hl
  rw [← sample_eq _ hi,abs_le] at hu
  have h := signal_cell ht (by unfold mesh;push_cast;linarith)
  have mm : (↑(min (sampleN i) (sampleN (i+1))):ℝ) / sampleD ≤
      min (signal (mesh i)) (signal (mesh (i+1))) + 1/5000 := by
    rw [← min_add_add_right]
    refine le_min ((div_le_div_of_nonneg_right (b:=(sampleN i:ℝ)) ?_ hp.le).trans (by linarith only [hl]))
      ((div_le_div_of_nonneg_right (b:=(sampleN (i+1):ℝ)) ?_ hp.le).trans (by linarith only [hu]))
    · exact_mod_cast min_le_left (sampleN i) (sampleN (i+1))
    · exact_mod_cast min_le_right (sampleN i) (sampleN (i+1))
  let B := max (sampleN i).natAbs (sampleN (i+1)).natAbs
  have v (j : ℕ) (hj : (sampleN j).natAbs ≤ B) :
      |(sampleN j:ℝ) / sampleD| ≤ B / (sampleD:ℝ) := by
    rw [abs_div,abs_of_pos hp]
    apply div_le_div_of_nonneg_right _ hp.le
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hj
  have a := abs_le.mp (v i (le_max_left ..))
  have b := abs_le.mp (v (i+1) (le_max_right ..))
  have y : |signal t| ≤ B/(sampleD:ℝ)+1/4000 := by
    have p : max (signal (mesh i)) (signal (mesh (i+1))) ≤ B/(sampleD:ℝ) + 1/5000 :=
      max_le (by linarith only [hl,a]) (by linarith only [hu,b])
    have q : -(B/(sampleD:ℝ)) - 1/5000 ≤ min (signal (mesh i)) (signal (mesh (i+1))) :=
      le_min (by linarith only [hl,a]) (by linarith only [hu,b])
    rw [abs_le]
    constructor <;> linarith only [p,q,h]
  constructor
  · have f : (↑(min (sampleN i) (sampleN (i+1))):ℝ) / sampleD - 1/4000 ≤ |signal t| :=
      by linarith only [mm,h,le_abs_self (signal t)]
    let W : ℤ := 4000*min (sampleN i) (sampleN (i+1)) - (sampleD:ℤ)
    change (W.toNat:ℝ) / (4000*sampleD) ≤ _
    rcases le_total 0 W with r|r
    · rw [← Int.cast_natCast,Int.toNat_of_nonneg r]
      unfold W
      push_cast at f ⊢
      field_simp at f ⊢
      linarith only [f]
    · rw [Int.toNat_eq_zero.mpr r,Nat.cast_zero,zero_div]
      exact abs_nonneg _
  · apply y.trans_eq
    rw [ceilSignal,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    unfold B
    field_simp

end Pulse

end
end Theory.KitaevStrict.JW.Stages
