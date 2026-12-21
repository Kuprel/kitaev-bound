import Kitaev.Stages.Lift
import Kitaev.Stages.Tiers
import Kitaev.Upper.Invariance

/-!
# Order bound at the inner radius

The two comparisons for a positive approximant and the collar estimate
turn a scalar upper bound into one localized on the excited sector.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
variable {N : ℕ} [NeZero N] {r : ℕ} {x y z : Register N} {D e c : ℝ}

theorem approx_scalar {L : Tier} (hn : 0 ≤ c) : Approx L r (c • (1:Register N)) 0 := by
  have h := smul_nonneg hn (zero_le_one : (0:Register N) ≤ 1)
  have g := smul_le_smul_of_nonneg_right L.hi h
  rw [one_smul] at g
  refine ⟨_,fun _ _ _ _ => (Commute.one_right _).smul_right _,h,?_,?_⟩ <;>
    simpa only [zero_smul,add_zero] using g

theorem lower_ground (hN : 1 < N) (hy : IsSelfAdjoint y) (by' : y ≤ D • (1:Register N))
    (ann : y*P N = 0) : D • P N ≤ D • (1:Register N) - y := by
  let S := system hN
  have s : IsSelfAdjoint (D • (1:Register N) - y) :=
    ((IsSelfAdjoint.all _).smul (star_one _)).sub hy
  have e : (D • (1:Register N) - y)*P N = D • P N := by
    rw [sub_mul,ann,sub_zero,smul_mul_assoc,one_mul]
  have k : P N * (D • (1:Register N) - y) = D • P N := by
    have hp : star (P N) = P N := ps S.gp
    simpa only [star_mul,hp,s.star_eq,star_smul,star_trivial] using congrArg star e
  rw [← k]
  exact ord_self S.gp (show Commute (P N) _ from k.trans e.symm) (sub_nonneg.mpr by')


/- Previous local terms annihilate the ground space. Subtracting them
before applying the vacuum test leaves only the scalar remainder for
the next radius. The approximation is always to the original operator. -/
set_option maxHeartbeats 500000 in
theorem refine_block (L : Tier) (hN : 1 < N) (hr : 65 ≤ r) (hn : 2*r < N)
    (hd : 0 ≤ D) {B C : ℝ} (hb : 0 ≤ B)
    (hc : 1 - L.keep^2 + L.keep^2*B/10000 + (1+L.keep)*L.χ ≤ C)
    (hy : IsSelfAdjoint y) (ann : y*P N = 0)
    (sx : IsSelfAdjoint x) (ax : x*P N = 0)
    (loc : (system hN).Near (-((r-64:ℕ):ℤ)) (2*(r-64)) x)
    (by' : y ≤ x + (B*D) • (1:Register N))
    (a : Approx L (r-65) (D • (1:Register N) - y) (L.χ*D)) :
    y ≤ L.keep^2 • x + (L.keep^2*B*D) • (system hN).D (-(r:ℤ)) (2*r) + (C*D) • (1:Register N) := by
  let S := system hN
  let W := S.W (-(r:ℤ)) (2*r)
  let z := D • (1:Register N) - y
  let q := (B*D-D) • (1:Register N) + x
  have low : (B*D) • P N ≤ z + q := by
    rw [show z+q=(B*D) • (1:Register N) - (y-x) by unfold z q;rw [sub_smul];abel]
    exact lower_ground hN (hy.sub sx) (sub_le_iff_le_add'.mpr by') (by rw [sub_mul,ann,ax,sub_zero])
  obtain ⟨w,hw,_,l,k⟩ := a
  have hw' : S.Near (-((r-64:ℕ):ℤ)) (2*(r-64))
      (w + (L.χ*D) • (1:Register N) + L.keep • q) :=
    (((show Off 0 (r-65) w from hw).near hN (by omega)).add (System.Near.one.real _)).add
      (((System.Near.one.real _).add loc).real _)
  have u := smul_le_smul_of_nonneg_left low L.positive
  rw [smul_smul,smul_add] at u
  have v := Vacuum.both S (r:=r) (by omega) hn hw' (mul_nonneg L.positive (mul_nonneg hb hd))
    (u.trans (add_le_add l le_rfl))
  have g := smul_le_smul_of_nonneg_left v L.positive
  rw [smul_smul,smul_add,smul_add,smul_add] at g
  have j := g.trans (add_le_add (add_le_add (add_le_add k le_rfl) le_rfl) le_rfl)
  suffices eq :
      L.keep^2 • x + (L.keep^2*B*D) • (1-W) + (C*D) • (1:Register N) =
      y + ((D • (1:Register N) - y + (L.χ*D) • (1:Register N) +
      L.keep • ((L.χ*D) • (1:Register N)) + L.keep • (L.keep • q) +
      L.keep • ((L.keep*(B*D)/10000) • (1:Register N))) -
      (L.keep*(L.keep*(B*D))) • W) +
      ((C-(1-L.keep^2+L.keep^2*B/10000+(1+L.keep)*L.χ))*D) • (1:Register N) by
    change y ≤ L.keep^2 • x + (L.keep^2*B*D) • (1-W) + (C*D) • (1:Register N)
    rw [eq]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sub_nonneg.mpr j))
      (smul_nonneg (mul_nonneg (sub_nonneg.mpr hc) hd) zero_le_one)
  unfold q
  module

end
end Theory.KitaevStrict.JW.Stages
