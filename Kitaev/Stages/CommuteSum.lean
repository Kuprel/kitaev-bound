import Kitaev.Stages.Rotation

/-!
# Restricting a commutator to the terms that meet an interval

For each active index the joined interval grows by at most two sites.
Counting before summing retains this saving in iterated commutators.

-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
open Finset
variable {N : ℕ} [NeZero N]

variable {a : ℤ} {n : ℕ} {x y : Register N}

def jump (x : Register N) (j : ℤ) := x * part N j - part N j * x

theorem local_terms (hx : Within a (a+n) x) (hN : n+3 ≤ N) :
    D x = (1/128:ℝ) • ∑ i ∈ range (n+3), jump x (a-3+i) := by
  have f : piece (part N) (a-3) (a-3+N) =
      piece (part N) (a-3) (a+n) + piece (part N) (a+n) (a-3+N) :=
    piece_split _ (by omega) (by omega)
  have c : Commute (piece (part N) (a+n) (a-3+N)) x :=
    (piece_within part_here le_rfl (d:=a+N) (by omega)).right
      (piece_even part_even ..) hx le_rfl le_rfl
  rw [D,W,piece_total part_shift _ (a-3),f,mul_smul_comm,smul_mul_assoc,← smul_sub,
    mul_add,add_mul,c.eq,add_sub_add_right_eq_sub]
  rw [piece,show (a+(n:ℤ)-(a-3)).toNat=n+3 by omega,mul_sum,sum_mul,← sum_sub_distrib]
  rfl

theorem jump_here (k : 1 ≤ n) (hx : Within a (a+n) x) (j : ℤ) (l : a-3 ≤ j) (r : j < a+n) :
    Within (min a j) (min a j+↑(n+3:ℕ)) (jump x j) := by
  have f := hx.mono (min_le_left a j) (d:=min a j+↑(n+3:ℕ)) (by omega)
  have g := (part_here (N:=N) j).mono (min_le_right a j) (d:=min a j+↑(n+3:ℕ)) (by omega)
  exact fun i z h e => ((f.mul g) i z h e).sub_right ((g.mul f) i z h e)

theorem jump_size (hN : 1 < N) (x : Register N) (j : ℤ) :
    ‖jump x j‖ ≤ 5664/125*‖x‖ := by
  apply (norm_sub_le ..).trans
  apply (add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans
  linarith [mul_le_mul_of_nonneg_right (part_size (N:=N) hN j) (norm_nonneg x)]

theorem D_here (hn : 1 ≤ n) (hx : Within a (a+n) x) (hN : n+3 ≤ N) :
    Within (a-3) (a-3+↑(n+6:ℕ)) (D x) := by
  rw [local_terms hx hN]
  apply Within.real
  intro k g hg v
  apply Commute.sum_right
  intro i hi
  have ri := mem_range.mp hi
  exact (jump_here hn hx (a-3+i) (by omega) (by omega)).mono
    (by omega) (d:=a-3+↑(n+6:ℕ)) (by omega) k g hg v

def DL (N : ℕ) [NeZero N] : Register N →ₗ[ℝ] Register N where
  toFun := D
  map_add' := D_add
  map_smul' := D_scale

theorem increase (hn : 1 ≤ n) {u : ℝ} (hu : 0 ≤ u) (L : Register N →ₗ[ℝ] Register N)
    (h : ∀ {b : ℤ} {y : Register N}, Within b (b+↑(n+3:ℕ)) y → ‖L y‖ ≤ u*‖y‖)
    (hx : Within a (a+n) x) (hN : n+3 ≤ N) :
    ‖L (D x)‖ ≤ ((n+3:ℕ):ℝ)*(177/500)*u*‖x‖ := by
  rw [local_terms hx hN,map_smul,map_sum,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by norm_num : (0:ℝ) ≤ 1/128))
  have k (i : ℕ) (hi : i ∈ range (n+3)) :
      ‖L (jump x (a-3+i))‖ ≤ u*(5664/125*‖x‖) := by
    have ri := mem_range.mp hi
    exact (h (jump_here hn hx _ (by omega) (by omega))).trans
      (mul_le_mul_of_nonneg_left (jump_size (by omega) ..) hu)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum k) (by norm_num : (0:ℝ) ≤ 1/128)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem D_size (hn : 1 ≤ n) (hx : Within a (a+n) x) (hN : n+3 ≤ N) :
    ‖D x‖ ≤ ((n+3:ℕ):ℝ)*(177/500)*‖x‖ := by
  have f := increase hn (by norm_num : (0:ℝ) ≤ 1) LinearMap.id
    (fun _ => by simp) hx hN
  rwa [mul_one] at f

theorem D_two (hn : 1 ≤ n) (hx : Within a (a+n) x) (hN : n+6 ≤ N) :
    ‖D (D x)‖ ≤ ((n+3:ℕ):ℝ)*(177/500)*(((n+3+3:ℕ):ℝ)*(177/500))*‖x‖ :=
  increase hn (by positivity) (DL N)
    (fun b => D_size (by omega) b (by omega)) hx (by omega)

end Rotor

end
end Theory.KitaevStrict.JW.Stages
