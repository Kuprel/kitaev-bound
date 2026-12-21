import Kitaev.Stages.Margins

/-!
Local density for a change of generator

The translated correction supplies the negative commutator terms
needed to match the tangent of the path. This identity is algebraic.
Only the estimates on the individual summands require small parameters.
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

def tailPiece (p : Ends N) (s r k : ℝ) : Register N :=
  amp r • p.mix (tilt s r) + reserve r • h N 0 - (162*r*s) • D (V N) +
    rebate s r k • (1:Register N)

def patch (p : Ends N) (B : TaperBlock) (s r k : ℝ) : Register N :=
  (amp r)⁻¹ • poly (source N B (tilt s r)) (delay r) + r^2 • tailPiece p s r k

variable {p : Ends N} {B : TaperBlock}

theorem tailPiece_sa (hp : p.Valid) (hn : 2 < N) (s r k : ℝ) :
    IsSelfAdjoint (tailPiece p s r k) :=
  ((((IsSelfAdjoint.all _).smul (hp.sa _)).add ((IsSelfAdjoint.all _).smul (hself hn _))).sub
    ((IsSelfAdjoint.all _).smul (D_sa hn Vself))).add ((IsSelfAdjoint.all _).smul
      (IsSelfAdjoint.one _))

theorem patch_sa (hp : p.Valid) (hn : size B < N) (s r k : ℝ) :
    IsSelfAdjoint (patch p B s r k) := by
  have a := (size_lb B).trans_lt hn
  exact ((IsSelfAdjoint.all _).smul (poly_sa a (source_sa hn _) _)).add
    ((IsSelfAdjoint.all _).smul (tailPiece_sa hp a s r k))

theorem poly_sum (x : Register N) (t : ℝ) :
    (shift N).S (poly x t) = poly ((shift N).S x) t := by
  simp only [poly,Shift.S_add,Shift.S_real,D_sum]

theorem HD (t : ℝ) : D (H N t) = D (H N 0) + t • D (totalV N) := by
  rw [H_form t,D_add,D_add,D_scale,D_scale,D_one,smul_zero,add_zero]

set_option maxHeartbeats 1200000 in
theorem patch_sum (hp : p.Valid) (B : TaperBlock) (s r k : ℝ) :
    (shift N).S (patch p B s r k) =
      H N s + r • (totalV N + D (H N s) + (s*N) • (1:Register N)) +
        (k*r^2*N) • (1:Register N) := by
  rw [patch,Shift.S_add,Shift.S_real,poly_sum,source_sum,Shift.S_real,
    tailPiece,Shift.S_add,Shift.S_sub,Shift.S_add,Shift.S_real,
    hp.identity,Shift.S_real,Shift.S_real,D_sum,Shift.S_real,S_one,
    show (shift N).S (h N 0) = H N 0 from rfl,
    show (shift N).S (V N) = totalV N from rfl,poly,HD,HD s,
    D_add,D_scale,H_form (tilt s r),H_form s]
  apply smul_right_injective _ (amp_pos r).ne'
  dsimp only
  rw [smul_add,smul_inv_smul₀ (amp_pos r).ne',smul_comm (amp r) (r^2)]
  rw [reserve,mul_comm (162:ℝ) (amp r)⁻¹]
  simp only [target,smul_add,smul_sub,sub_smul,mul_smul,
    smul_inv_smul₀ (amp_pos r).ne']
  unfold delay rebate tilt amp
  module
end Rotor

end
end Theory.KitaevStrict.JW.Stages
