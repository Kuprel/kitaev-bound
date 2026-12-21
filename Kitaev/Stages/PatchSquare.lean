import Kitaev.Stages.PatchBounds

/-!
A positive square root with bounded support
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

variable {p : Ends N} {B : TaperBlock} {s r k : ℝ}

theorem patch_off (hp : p.Valid) (hn : 9 ≤ N) (w : Allowed s r k) (B : TaperBlock) :
    Off 0 (B.half+6) (patch p B s r k) := by
  intro i g hg hi
  have a := (source_off w.param B).mono (show B.half+2 ≤ B.half+6 by omega) i g hg hi
  have b := once_off hn w.param B i g hg hi
  have c := twice_off hn w.param B i g hg hi
  have d := (hp.inside w.short).localOp i g hg (by omega)
  have e := offh 0 i g hg (by omega)
  have f := DV_off (by omega) i g hg (by omega)
  unfold patch poly tailPiece
  exact ((((a.add_right (b.smul_right _)).add_right (c.smul_right _)).smul_right _).add_right
    (((((d.smul_right _).add_right (e.smul_right _)).sub_right (f.smul_right _)).add_right
      ((Commute.one_right _).smul_right _)).smul_right _))

def guarded (p : Ends N) (B : TaperBlock) (s r k : ℝ) :=
  patch p B s r k + penalty B • (1:Register N)

theorem guarded_pos (hp : p.Valid) (hn : size B < N) (w : Allowed s r k) :
    0 ≤ guarded p B s r k := by
  have a := patch_below hp hn w
  rw [neg_smul] at a
  exact neg_le_iff_add_nonneg.mp a

theorem guarded_bound (hp : p.Valid) (hn : size B < N) (w : Allowed s r k) :
    ‖guarded p B s r k‖ ≤ 106/100 := by
  have hn' : 9 ≤ N := by have := size_min B; omega
  have m : (800:ℝ) ≤ size B := by exact_mod_cast size_min B
  have b : penalty B ≤ 1/1000 := by
    rw [penalty,div_le_iff₀ (by positivity)]
    nlinarith
  unfold guarded
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (by unfold penalty;positivity)]
  linarith [patch_size hp hn' w B]

theorem square_guarded (hp : p.Valid) (hn : size B < N) (w : Allowed s r k) :
    ∃ z : Register N, IsSelfAdjoint z ∧ z*z = guarded p B s r k ∧
      Off 0 (B.half+6) z ∧ ‖z‖ ≤ 103/100 ∧ 0 ≤ z := by
  have a := guarded_pos hp hn w
  have hn' : 9 ≤ N := by have := size_min B;omega
  let y := guarded p B s r k
  have hs := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg y)
  have e := CFC.sqrt_mul_sqrt_self y a
  refine ⟨CFC.sqrt y,hs,e,?_,?_,CFC.sqrt_nonneg y⟩
  · intro i g hg hi
    have h : Commute g y :=
      (patch_off hp hn' w B i g hg hi).add_right ((Commute.one_right _).smul_right _)
    rw [CFC.sqrt_eq_cfc]
    exact (h.symm.cfc_nnreal _).symm
  have ny : ‖y‖ ≤ 106/100 := guarded_bound hp hn w
  have v : ‖star (CFC.sqrt y)*CFC.sqrt y‖ = ‖CFC.sqrt y‖*‖CFC.sqrt y‖ :=
    CStarRing.norm_star_mul_self
  rw [hs.star_eq,e] at v
  nlinarith

end Rotor

end
end Theory.KitaevStrict.JW.Stages
