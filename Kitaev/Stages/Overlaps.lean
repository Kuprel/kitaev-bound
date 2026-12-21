import Kitaev.Stages.CommuteSum

/-!
Count successive overlaps using the actual length after each commutator.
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

open Finset

/-- Length of the union with the four-site term at offset i - 3. -/
def spanLen (n i : ℕ) : ℕ := n + (3-i) + (i+1-n)

/-- Number of possible strings of k successive overlapping commutators. -/
def walks : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n => ∑ i ∈ range (n+3), walks k (spanLen n i)

def rounds (N : ℕ) [NeZero N] : ℕ → Register N →ₗ[ℝ] Register N
  | 0 => LinearMap.id
  | k+1 => (rounds N k).comp (DL N)

theorem span_here {n : ℕ} {a : ℤ} {x : Register N}
    (hx : Within a (a+n) x) (i : ℕ) :
    Within (min a (a-3+i)) (min a (a-3+i)+↑(spanLen n i)) (jump x (a-3+i)) := by
  have f := hx.mono (min_le_left a (a-3+i)) (d:=min a (a-3+i)+↑(spanLen n i))
    (by unfold spanLen;omega)
  have g := (part_here (N:=N) (a-3+i)).mono (min_le_right a (a-3+i))
    (d:=min a (a-3+i)+↑(spanLen n i)) (by unfold spanLen;omega)
  exact fun j z h e => ((f.mul g) j z h e).sub_right ((g.mul f) j z h e)

theorem count_bound (k : ℕ) {n : ℕ} {a : ℤ} {x : Register N}
    (hn : 1 ≤ n) (hx : Within a (a+n) x) (hN : n+3*k ≤ N) :
    ‖rounds N k x‖ ≤ (walks k n:ℝ)*(177/500)^k*‖x‖ := by
  induction k generalizing n a x with
  | zero => simp [rounds,walks]
  | succ k ih =>
    change ‖rounds N k (D x)‖ ≤ _
    rw [local_terms hx (by omega),map_smul,map_sum,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by norm_num : (0:ℝ) ≤ 1/128))
    have each (i : ℕ) (hi : i ∈ range (n+3)) :
        ‖rounds N k (jump x (a-3+i))‖ ≤
          (walks k (spanLen n i):ℝ)*(177/500)^k*(5664/125*‖x‖) := by
      have r := mem_range.mp hi
      exact (ih (by unfold spanLen;omega) (span_here hx i) (by unfold spanLen;omega)).trans
        (mul_le_mul_of_nonneg_left (jump_size (by omega) ..) (by positivity))
    apply (mul_le_mul_of_nonneg_left (sum_le_sum each) (by norm_num : (0:ℝ) ≤ 1/128)).trans
    rw [walks,Nat.cast_sum,← sum_mul,← sum_mul]
    exact le_of_eq (by ring)

theorem counts : walks 3 1 = 244 ∧ walks 3 2 = 335 ∧ walks 3 3 = 460 := by
  decide

end Rotor

end
end Theory.KitaevStrict.JW.Stages
