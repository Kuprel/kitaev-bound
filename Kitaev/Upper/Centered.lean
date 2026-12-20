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

open Band


/-! ### Removing the commuting part of the transport generator -/

section
variable {A : Type*} [CStarAlgebra A] {H x : A}

theorem drive_add (h : IsSelfAdjoint H) (x y : A) :
    drive H (x+y) = drive H x + drive H y := by
  have k (t : ℝ) : window H (x+y) t = window H x t + window H y t := by
    simp only [window,evolve,adj_add]
    exact intervalIntegral.integral_add (evol_int _ _ _ _) (evol_int _ _ _ _)
  simp only [drive,k,smul_add]
  exact integral_add (drive_int h x) (drive_int h y)

theorem drive_real (H x : A) (b : ℝ) : drive H (b • x) = b • drive H x := by
  have k (t : ℝ) : f t • window H (b • x) t = b • f t • window H x t := by
    simp only [window,evolve,adj_smul,intervalIntegral.integral_smul]
    rw [smul_comm]
  simp only [drive,k,integral_smul]

theorem drive_zero_comm (h : IsSelfAdjoint H) (c : Commute x H) : drive H x = 0 := by
  have e (t : ℝ) : evolve H t x = x :=
    adj_fixed (adj_star_mem (wave_unit h _)) (by rw [wave_star h]; exact wave_comm c _)
  have v : (∫ t : ℝ, f t * (timeScale*t)) = 0 := by
    have z := integral_neg_eq_self (fun t : ℝ => f t * (timeScale*t)) volume
    simp only [f,mul_neg, Real.sinc_neg,integral_neg] at z
    unfold f
    linarith
  simp only [drive,window,e,intervalIntegral.integral_const,sub_zero,smul_smul,
    integral_smul_const,v,zero_smul]

end

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}

/-- The centered perturbation is half a reflection. -/
def residual (N : ℕ) [NeZero N] := V N - (2:ℝ) • h N 0

theorem residual_norm (hN : 2 < N) : ‖residual N‖ ≤ 1/2 := by
  let a := 1-(p N).e 0
  let b := 1-(q N).e 1
  have pa : IsStarProjection a := ((p N).proj _).one_sub
  have pb : IsStarProjection b := ((q N).proj _).one_sub
  have ab : Commute a b := cmp hN
  have v : Commute a (1-b) := (Commute.one_right _).sub_right ab
  have w : Commute (1-a) b := (Commute.one_left _).sub_left ab
  have q : Commute (1-b) (1-a) := (Commute.one_right _).sub_right v.symm
  have r : a*(1-b)*((1-a)*b) = 0 := by
    rw [← mul_assoc, mul_assoc a (1-b),q.eq,
      ← mul_assoc a, mul_sub a, mul_one,pm pa,sub_self,zero_mul,zero_mul]
  have t := (pa.mul pb.one_sub v).add
    (pa.one_sub.mul pb w) r
  have z : residual N = a*(1-b)+(1-a)*b-(1/2:ℝ) • (1:Register N) := by
    rw [mul_sub a 1 b,sub_mul 1 a b,mul_one,one_mul,residual,h_0,V,two_smul]
    unfold a b
    abel
  rw [z]
  exact centered t

theorem residual_off : Off 0 2 (residual N) := fun i g hg h =>
  (offV i g hg h).sub_right ((offh _ i g hg h).smul_right _)

theorem residual_even : EvenOp (residual N) :=
  (show Commute _ _ from PiV).sub_right ((show Commute _ _ from Ph _).smul_right _)

theorem residual_sa (hN : 2 < N) : IsSelfAdjoint (residual N) :=
  Vself.sub ((IsSelfAdjoint.all _).smul (hself hN 0))

def reduced (N : ℕ) [NeZero N] (s : ℝ) :=
  (1+2*s)⁻¹ • drive (H N s) (residual N)

theorem reduced_sum (hN : 2 < N) (hs : 0 ≤ s) :
    generator N s = (shift N).S (reduced N s) := by
  let Y := (-2:ℝ) • H N s + (s^2*N) • (1:Register N)
  have cy : Commute Y (H N s) :=
    ((Commute.refl _).smul_left _).add_left ((Commute.one_left _).smul_left _)
  have e : (shift N).S (residual N) = (1+2*s) • totalV N + Y := by
    rw [residual,Shift.S_sub,Shift.S_real,show (shift N).S (V N)=totalV N from rfl,
      show (shift N).S (h N 0) = H N 0 from rfl]
    unfold Y
    rw [H_form s]
    module
  rw [reduced,Shift.S_real,drive_translate _ (Hself hN _) (fun _ => Shift.t_S ..),e,
    drive_add (Hself hN _),drive_zero_comm (Hself hN _) cy,add_zero,drive_real,
    inv_smul_smul₀ (by positivity : (1+2*s) ≠ 0)]
  rfl

theorem reduced_even (hN : 2 < N) (s : ℝ) : EvenOp (reduced N s) :=
  (drive_comm (Hself hN _) (PiH hN s) residual_even).smul_right _

theorem reduced_sa (hN : 2 < N) (s : ℝ) : IsSelfAdjoint (reduced N s) :=
  (IsSelfAdjoint.all _).smul (drive_sa (Hself hN _) (residual_sa hN))

theorem reduced_norm (hN : 2 < N) (hs : 0 ≤ s) : ‖reduced N s‖ ≤ 11/40*timeScale := by
  rw [reduced,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))).trans
  apply (drive_first (Hself hN _) _).trans
  linarith [mul_le_mul_of_nonneg_right (residual_norm hN) timeScale_pos.le]

end JW

end
end Theory.KitaevStrict

