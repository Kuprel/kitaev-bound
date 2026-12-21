import Kitaev.Stages.CommuteSum

/-!
# Second-order unitary expansion

Differentiate the quadratic polynomial in the opposite moving frame.
Only the quadratic term times the third commutator survives. A norm
estimate then gives a lower bound with a cubic remainder.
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

variable {x : Register N} {a C t : ℝ}

def angle (N : ℕ) [NeZero N] := (-Complex.I) • W N

theorem angle_sa (hN : 2 < N) : IsSelfAdjoint (angle N) := by
  rw [isSelfAdjoint_iff,angle,star_smul,W_skew hN]
  simp

theorem angle_D (x : Register N) : Complex.I • br x (angle N) = D x := by
  rw [angle,br,mul_smul_comm,smul_mul_assoc,← smul_sub,smul_smul,mul_neg,
    Complex.I_mul_I,neg_neg,one_smul,D]

theorem angle_evolve (hN : 2 < N) (x : Register N) (t : ℝ) :
    HasDerivAt (fun v => evolve (angle N) v x) (-evolve (angle N) t (D x)) t := by
  have h := angle_sa hN
  have r : adj (star (wave (angle N) t)) (angle N) = angle N :=
    adj_fixed (adj_star_mem (wave_unit h _))
      (by rw [wave_star h];exact wave_comm (.refl _) _)
  convert evolve_deriv h x t using 1
  all_goals try rfl
  rw [← angle_D,evolve,adj_c,adj_br (adj_star_mem (wave_unit h _)),r,br_rev,smul_neg,neg_neg]
  rfl

def poly (x : Register N) (t : ℝ) := x + t • D x + (t^2/2) • D (D x)

theorem poly_sa (hN : 2 < N) (hx : IsSelfAdjoint x) (t : ℝ) : IsSelfAdjoint (poly x t) :=
  (hx.add ((IsSelfAdjoint.all _).smul (D_sa hN hx))).add
    ((IsSelfAdjoint.all _).smul (D_sa hN (D_sa hN hx)))

def path (x : Register N) (s : ℝ) := evolve (angle N) s (poly x s)

theorem path_deriv (hN : 2 < N) (x : Register N) (s : ℝ) :
    HasDerivAt (path x) ((s^2/2) • -evolve (angle N) s (D (D (D x)))) s := by
  have u := hasDerivAt_id' s
  have h := ((angle_evolve hN x s).add (u.smul (angle_evolve hN (D x) s))).add
    (((u.pow 2).div_const 2).smul (angle_evolve hN (D (D x)) s))
  convert h using 1
  all_goals try rfl
  · funext v
    simp only [path,poly,evolve,adj_add,adj_smul,Pi.add_apply,Pi.pow_apply]
    rfl
  · norm_num

theorem path_error (hN : 2 < N) (hc : ‖D (D (D x))‖ ≤ C) (ht : 0 ≤ t) :
    ‖path x t - x‖ ≤ t^3/6*C := by
  have h (v : ℝ) : HasDerivAt (fun s => path x s-x)
      ((v^2/2) • -evolve (angle N) v (D (D (D x)))) v := (path_deriv hN x v).sub_const _
  have p (v : ℝ) : HasDerivAt (fun s : ℝ => s^3/6*C) (v^2/2*C) v := by
    convert (((hasDerivAt_id' v).pow 3).div_const 6).mul_const C using 1 <;> first | rfl | (simp only [Nat.cast_ofNat];ring)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f:=fun s => path x s-x)
    (f':=fun s => (s^2/2) • -evolve (angle N) s (D (D (D x))))
    (B:=fun s => s^3/6*C) (B':=fun s => s^2/2*C)
    (fun s _ => (h s).continuousAt.continuousWithinAt)
    (fun s _ => (h s).hasDerivWithinAt) (by simp [path,poly]) p
    (fun s _ => by rw [norm_smul,Real.norm_of_nonneg (by positivity),norm_neg,evolve_norm (angle_sa hN)]
                   exact mul_le_mul_of_nonneg_left hc (by positivity)) (right_mem_Icc.mpr ht)

theorem poly_below (hN : 2 < N) (hx : IsSelfAdjoint x)
    (ha : a • (1:Register N) ≤ x) (hc : ‖D (D (D x))‖ ≤ C) (ht : 0 ≤ t) :
    (a-t^3/6*C) • (1:Register N) ≤ poly x t := by
  have sa : IsSelfAdjoint (path x t) := evolve_sa (poly_sa hN hx _) _ _
  have e := leR (hx.sub sa) (by rw [norm_sub_rev];exact path_error hN hc ht :
    ‖x-path x t‖ ≤ t^3/6*C)
  have v : (a-t^3/6*C) • (1:Register N) ≤ path x t := by
    rw [sub_smul]
    exact (sub_le_sub_right ha _).trans (sub_le_comm.mp e)
  have u := wave_unit (angle_sa hN) t
  have y : adj (wave (angle N) t) ((a-t^3/6*C) • (1:Register N)) ≤
      adj (wave (angle N) t) (path x t) := star_left_conjugate_le_conjugate v _
  rwa [adj_fixed u ((Commute.one_left _).smul_left _),path,evolve,adj_cancel u] at y

end Rotor

end
end Theory.KitaevStrict.JW.Stages
