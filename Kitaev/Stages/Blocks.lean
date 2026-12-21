import Kitaev.Stages.Inner

/-!
Iterating the vacuum estimate on three nested blocks.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {r s t : ℕ} {y : Register N} {D : ℝ}

/-- Each earlier coefficient is multiplied by the squared retention
of every subsequent comparison. -/
theorem three_blocks (hN : 1 < N) (hr : 2800 ≤ r) (hs : r+66 ≤ s) (ht : s+66 ≤ t)
    (hn : 2*t < N) (hd : 0 ≤ D) (hy : IsSelfAdjoint y)
    (by' : y ≤ D • (1:Register N)) (ann : y*P N = 0)
    (a : Approx coreTier (r-65) (D • (1:Register N) - y) (coreTier.χ*D))
    (b : Approx midTier (s-65) (D • (1:Register N) - y) (midTier.χ*D))
    (c : Approx rimTier (t-65) (D • (1:Register N) - y) (rimTier.χ*D)) :
    y ≤ (742148/10^6*D) • (system hN).D (-(r:ℤ)) (2*r) +
        (242443/10^6*D) • (system hN).D (-(s:ℤ)) (2*s) +
        (31842/10^6*D) • (system hN).D (-(t:ℤ)) (2*t) +
        (4215/10^6*D) • (1:Register N) := by
  let S := system hN
  let F := S.D (-(r:ℤ)) (2*r)
  let G := S.D (-(s:ℤ)) (2*s)
  let H := S.D (-(t:ℤ)) (2*t)
  have pf : IsStarProjection F := S.dP _ (by omega)
  have pg : IsStarProjection G := S.dP _ (by omega)
  have ph : IsStarProjection H := S.dP _ (by omega)
  have af : F*P N = 0 := S.kill _ (by omega)
  have ag : G*P N = 0 := S.kill _ (by omega)
  have l := refine_block coreTier hN (r:=r) (by omega) (by omega) hd
    (B:=1) (C:=250112/10^6) (by norm_num) (by norm_num [Tier.keep,coreTier])
    hy ann (x:=0) (by simp) (by simp)
    (by simpa using (System.Near.one (S:=S) (a:= -((r-64:ℕ):ℤ)) (m:=2*(r-64))).real 0)
    (by simpa using by') a
  simp only [smul_zero,zero_add,mul_one] at l
  let X := (coreTier.keep^2*D) • F
  have xs : IsSelfAdjoint X := (IsSelfAdjoint.all _).smul pf.isSelfAdjoint
  have xa : X*P N = 0 := by unfold X;rw [smul_mul_assoc,af,smul_zero]
  have m := refine_block midTier hN (r:=s) (by omega) (by omega) hd
    (B:=250112/10^6) (C:=31930/10^6) (by norm_num) (by norm_num [Tier.keep,midTier])
    hy ann xs xa ((S.near_D (by omega) (by omega)).real _) l b
  let Y := midTier.keep^2 • X + (midTier.keep^2*(250112/10^6)*D) • G
  have ys : IsSelfAdjoint Y :=
    ((IsSelfAdjoint.all _).smul xs).add ((IsSelfAdjoint.all _).smul pg.isSelfAdjoint)
  have ya : Y*P N = 0 := by unfold Y;rw [add_mul,smul_mul_assoc,xa,smul_mul_assoc,ag,smul_zero,smul_zero,add_zero]
  have g := refine_block rimTier hN (r:=t) (by omega) (by omega) hd
    (B:=31930/10^6) (C:=4215/10^6) (by norm_num) (by norm_num [Tier.keep,rimTier]) hy ann ys ya
    ((((S.near_D (by omega) (by omega)).real _).real _).add ((S.near_D (by omega) (by omega)).real _)) m c
  apply g.trans
  unfold Y X
  simp only [smul_add,smul_smul,← mul_assoc]
  exact add_le_add (add_le_add (add_le_add
    (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num [Tier.keep,coreTier,midTier,rimTier]) hd) pf.nonneg)
    (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num [Tier.keep,midTier,rimTier]) hd) pg.nonneg))
    (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num [Tier.keep,rimTier]) hd) ph.nonneg)) le_rfl

end
end Theory.KitaevStrict.JW.Stages
