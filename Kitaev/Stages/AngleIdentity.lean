import Kitaev.Stages.QuoteSeries
import Kitaev.Stages.AngleData
import Kitaev.Stages.Resolve

/-! Exact cancellation in the difference and in the square of the difference. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

theorem plain_angle_eq {N : ℕ} [NeZero N] (hN : 9 ≤ N) :
    plainAngle.op N 0 = shortAngle.op N 0 :=
  equivalent_op hN (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem shortAngle_skew {N : ℕ} [NeZero N] (hN : 9 ≤ N) :
    star (shortAngle.op N 0) = -shortAngle.op N 0 := by
  have h : (reverseOp shortAngle).op N 0 = (scale (-1) shortAngle).op N 0 :=
    equivalent_op hN (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [reverse_op,op,neg_smul,one_smul] using h


open Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open Theory.KitaevStrict Theory.KitaevStrict.JW Finset
noncomputable section
variable {N : ℕ} [NeZero N]

private theorem refine_op {x y : Formula} (hN : 9 ≤ N) (hx : x.width ≤ 9) (hy : y.width ≤ 9)
    (same : Refines (expand x 0) (expand y 0)) : x.op N 0 = y.op N 0 := by
  have f (i : ℕ) (hi : i < 2^9) :
      vec N 9 i * x.op N 0 = vec N 9 i * y.op N 0 := by
    rw [x.vec_op hN (by omega) hi,y.vec_op hN (by omega) hi]
    refine sum_congr rfl fun j _ => ?_
    have e : x.matrix 9 0 i j = y.matrix 9 0 i j := by
      rw [matrix,matrix,← expand_eq _ (by omega) _ hi,← expand_eq y (by omega) _ hi,
        same _ i]
    rw [e]
  have g (z : Formula) : z.op N 0 =
      ∑ i ∈ range (2^9), star (vec N 9 i)*(vec N 9 i*z.op N 0) := by
    simp_rw [← mul_assoc]
    rw [← sum_mul,parse,one_mul]
  rw [g x,g y]
  exact sum_congr rfl fun i hi => by rw [f i (mem_range.mp hi)]

def squareExpr := add (scale 524176 one) (mul shortAngle shortAngle)

private def block000 :=
  (add (add (add (add (scale (34) (mul (b 0) (b 1)))
      (scale (-6) (mul (b 0) (mul (z 0) (mul (b 1) (z 1))))))
      (add (scale (40) (mul (b 0) (b 2)))
      (scale (5) (mul (b 1) (b 2)))))
      (add (add (scale (-71) (mul (z 0) (mul (b 1) (b 2))))
      (scale (108) (mul (b 0) (mul (z 1) (b 2)))))
      (add (scale (18) (mul (b 0) (mul (z 0) (mul (b 2) (z 2)))))
      (scale (-15) (mul (b 1) (mul (z 1) (mul (b 2) (z 2))))))))
      (add (add (add (scale (-31) (mul (z 0) (mul (b 1) (mul (z 1) (mul (b 2) (z 2))))))
      (scale (-36) (mul (b 0) (mul (z 0) (mul (z 1) (mul (b 2) (z 2)))))))
      (add (scale (10) (mul (b 0) (mul (b 1) (z 2))))
      (scale (57) (mul (b 0) (mul (z 0) (mul (b 1) (mul (z 1) (z 2))))))))
      (add (add (scale (-11) (mul (b 0) (b 3)))
      (scale (-34) (mul (b 1) (b 3))))
      (add (scale (-45) (mul (z 0) (mul (b 1) (b 3))))
      (add (scale (27) (mul (b 0) (mul (z 1) (b 3))))
      (scale (-4) (mul (b 2) (b 3))))))))

private def pair000 : Series :=
  by_elab return quoteSeries (expand (mul block000 shortAngle) 0)

private theorem reduc000 :
    Refines (expand (mul block000 shortAngle) 0) (fromSeries pair000) :=
  (Refines.direct (expand (mul block000 shortAngle) 0)).compress pair000 (by decide +kernel)

private def block001 :=
  (add (add (add (add (scale (3) (mul (z 0) (mul (b 2) (b 3))))
      (scale (-11) (mul (b 0) (mul (z 0) (mul (b 1) (mul (b 2) (b 3)))))))
      (add (scale (31) (mul (b 0) (mul (b 1) (mul (z 1) (mul (b 2) (b 3))))))
      (scale (-68) (mul (z 1) (mul (b 2) (b 3))))))
      (add (add (scale (94) (mul (z 0) (mul (z 1) (mul (b 2) (b 3)))))
      (scale (50) (mul (b 0) (mul (b 1) (mul (b 2) (mul (z 2) (b 3)))))))
      (add (scale (-4) (mul (b 0) (mul (z 0) (mul (b 1) (mul (z 1) (mul (b 2) (mul (z 2) (b 3))))))))
      (scale (18) (mul (b 0) (mul (z 2) (b 3)))))))
      (add (add (add (scale (25) (mul (b 1) (mul (z 2) (b 3))))
      (scale (-153) (mul (b 0) (mul (z 1) (mul (z 2) (b 3))))))
      (add (scale (17) (mul (b 0) (mul (z 0) (mul (b 3) (z 3)))))
      (scale (-10) (mul (b 1) (mul (z 1) (mul (b 3) (z 3)))))))
      (add (add (scale (13) (mul (z 0) (mul (b 1) (mul (z 1) (mul (b 3) (z 3))))))
      (scale (3) (mul (b 0) (mul (z 0) (mul (z 1) (mul (b 3) (z 3)))))))
      (add (scale (45) (mul (b 0) (mul (b 1) (mul (b 2) (mul (b 3) (z 3))))))
      (add (scale (-4) (mul (b 0) (mul (z 0) (mul (b 1) (mul (z 1) (mul (b 2) (mul (b 3) (z 3))))))))
      (scale (21) (mul (b 2) (mul (z 2) (mul (b 3) (z 3))))))))))

private def pair001 : Series :=
  by_elab return quoteSeries (expand (mul block001 shortAngle) 0)

private theorem reduc001 :
    Refines (expand (mul block001 shortAngle) 0) (fromSeries pair001) :=
  (Refines.direct (expand (mul block001 shortAngle) 0)).compress pair001 (by decide +kernel)

private def block010 :=
  (add (add (add (add (scale (-11) (mul (z 0) (mul (b 2) (mul (z 2) (mul (b 3) (z 3))))))
      (scale (-36) (mul (b 0) (mul (z 0) (mul (b 1) (mul (b 2) (mul (z 2) (mul (b 3) (z 3)))))))))
      (add (scale (3) (mul (b 0) (mul (b 1) (mul (z 1) (mul (b 2) (mul (z 2) (mul (b 3) (z 3))))))))
      (scale (-22) (mul (z 1) (mul (b 2) (mul (z 2) (mul (b 3) (z 3))))))))
      (add (add (scale (-26) (mul (z 0) (mul (z 1) (mul (b 2) (mul (z 2) (mul (b 3) (z 3)))))))
      (scale (1) (mul (b 0) (mul (z 0) (mul (z 2) (mul (b 3) (z 3)))))))
      (add (scale (-101) (mul (b 1) (mul (z 1) (mul (z 2) (mul (b 3) (z 3))))))
      (scale (-7) (mul (z 0) (mul (b 1) (mul (z 1) (mul (z 2) (mul (b 3) (z 3))))))))))
      (add (add (add (scale (-13) (mul (b 0) (mul (z 0) (mul (z 1) (mul (z 2) (mul (b 3) (z 3)))))))
      (scale (91) (mul (b 0) (mul (b 1) (z 3)))))
      (add (scale (8) (mul (b 0) (mul (z 0) (mul (b 1) (mul (z 1) (z 3))))))
      (scale (16) (mul (b 0) (mul (b 2) (z 3))))))
      (add (add (scale (-22) (mul (b 1) (mul (b 2) (z 3))))
      (scale (-6) (mul (z 0) (mul (b 1) (mul (b 2) (z 3))))))
      (add (scale (9) (mul (b 0) (mul (z 1) (mul (b 2) (z 3)))))
      (add (scale (-9) (mul (b 0) (mul (z 0) (mul (b 2) (mul (z 2) (z 3))))))
      (scale (67) (mul (b 1) (mul (z 1) (mul (b 2) (mul (z 2) (z 3)))))))))))

private def pair010 : Series :=
  by_elab return quoteSeries (expand (mul block010 shortAngle) 0)

private theorem reduc010 :
    Refines (expand (mul block010 shortAngle) 0) (fromSeries pair010) :=
  (Refines.direct (expand (mul block010 shortAngle) 0)).compress pair010 (by decide +kernel)

private def block011 :=
  (add (add (add (add (scale (-13) (mul (z 0) (mul (b 1) (mul (z 1) (mul (b 2) (mul (z 2) (z 3)))))))
      (scale (-15) (mul (b 0) (mul (z 0) (mul (z 1) (mul (b 2) (mul (z 2) (z 3))))))))
      (add (scale (32) (mul (b 0) (mul (b 1) (mul (z 2) (z 3)))))
      (scale (-2) (mul (b 0) (mul (z 0) (mul (b 1) (mul (z 1) (mul (z 2) (z 3)))))))))
      (add (add (scale (45) (mul (b 1) (b 4)))
      (scale (9) (mul (b 2) (b 4))))
      (add (scale (6) (mul (z 1) (mul (b 2) (b 4))))
      (add (scale (-7) (mul (b 1) (mul (z 2) (b 4))))
      (scale (9) (mul (b 3) (b 4)))))))
      (add (add (add (scale (14) (mul (z 1) (mul (b 3) (b 4))))
      (scale (16) (mul (b 1) (mul (z 1) (mul (b 2) (mul (b 3) (b 4)))))))
      (add (scale (10) (mul (b 1) (mul (b 2) (mul (z 2) (mul (b 3) (b 4))))))
      (scale (-84) (mul (z 2) (mul (b 3) (b 4))))))
      (add (add (scale (99) (mul (z 1) (mul (z 2) (mul (b 3) (b 4)))))
      (scale (-47) (mul (b 1) (mul (b 2) (mul (b 3) (mul (z 3) (b 4)))))))
      (add (scale (11) (mul (b 1) (mul (z 1) (mul (b 2) (mul (z 2) (mul (b 3) (mul (z 3) (b 4))))))))
      (add (scale (-35) (mul (b 1) (mul (z 3) (b 4))))
      (scale (50) (mul (b 2) (mul (z 3) (b 4)))))))))

private def pair011 : Series :=
  by_elab return quoteSeries (expand (mul block011 shortAngle) 0)

private theorem reduc011 :
    Refines (expand (mul block011 shortAngle) 0) (fromSeries pair011) :=
  (Refines.direct (expand (mul block011 shortAngle) 0)).compress pair011 (by decide +kernel)

private def block100 :=
  (add (add (add (add (scale (-139) (mul (b 1) (mul (z 2) (mul (z 3) (b 4)))))
      (scale (-23) (mul (b 1) (mul (z 1) (mul (b 4) (z 4))))))
      (add (scale (-3) (mul (b 2) (mul (z 2) (mul (b 4) (z 4)))))
      (scale (-14) (mul (z 1) (mul (b 2) (mul (z 2) (mul (b 4) (z 4))))))))
      (add (add (scale (11) (mul (b 1) (mul (z 1) (mul (z 2) (mul (b 4) (z 4))))))
      (scale (49) (mul (b 1) (mul (b 2) (mul (b 3) (mul (b 4) (z 4)))))))
      (add (scale (-40) (mul (b 1) (mul (z 1) (mul (b 2) (mul (z 2) (mul (b 3) (mul (b 4) (z 4))))))))
      (scale (6) (mul (b 3) (mul (z 3) (mul (b 4) (z 4))))))))
      (add (add (add (scale (9) (mul (z 1) (mul (b 3) (mul (z 3) (mul (b 4) (z 4))))))
      (scale (11) (mul (b 1) (mul (z 1) (mul (b 2) (mul (b 3) (mul (z 3) (mul (b 4) (z 4)))))))))
      (add (scale (-6) (mul (b 1) (mul (b 2) (mul (z 2) (mul (b 3) (mul (z 3) (mul (b 4) (z 4))))))))
      (scale (-23) (mul (z 2) (mul (b 3) (mul (z 3) (mul (b 4) (z 4))))))))
      (add (add (scale (-12) (mul (z 1) (mul (z 2) (mul (b 3) (mul (z 3) (mul (b 4) (z 4)))))))
      (scale (22) (mul (b 1) (mul (z 1) (mul (z 3) (mul (b 4) (z 4)))))))
      (add (scale (-66) (mul (b 2) (mul (z 2) (mul (z 3) (mul (b 4) (z 4))))))
      (add (scale (3) (mul (z 1) (mul (b 2) (mul (z 2) (mul (z 3) (mul (b 4) (z 4)))))))
      (scale (3) (mul (b 1) (mul (z 1) (mul (z 2) (mul (z 3) (mul (b 4) (z 4))))))))))))

private def pair100 : Series :=
  by_elab return quoteSeries (expand (mul block100 shortAngle) 0)

private theorem reduc100 :
    Refines (expand (mul block100 shortAngle) 0) (fromSeries pair100) :=
  (Refines.direct (expand (mul block100 shortAngle) 0)).compress pair100 (by decide +kernel)

private def block101 :=
  (add (add (add (add (scale (57) (mul (b 1) (mul (b 2) (z 4))))
      (scale (-7) (mul (b 1) (mul (z 1) (mul (b 2) (mul (z 2) (z 4)))))))
      (add (scale (-31) (mul (b 1) (mul (b 3) (z 4))))
      (scale (20) (mul (b 2) (mul (b 3) (z 4))))))
      (add (add (scale (-44) (mul (z 1) (mul (b 2) (mul (b 3) (z 4)))))
      (scale (-8) (mul (b 1) (mul (z 2) (mul (b 3) (z 4))))))
      (add (scale (-15) (mul (b 1) (mul (z 1) (mul (b 3) (mul (z 3) (z 4))))))
      (add (scale (55) (mul (b 2) (mul (z 2) (mul (b 3) (mul (z 3) (z 4))))))
      (scale (-35) (mul (z 1) (mul (b 2) (mul (z 2) (mul (b 3) (mul (z 3) (z 4)))))))))))
      (add (add (add (scale (17) (mul (b 1) (mul (b 2) (mul (z 3) (z 4)))))
      (scale (-8) (mul (b 1) (mul (z 1) (mul (b 2) (mul (z 2) (mul (z 3) (z 4))))))))
      (add (scale (-34) (mul (b 2) (b 5)))
      (scale (-15) (mul (b 3) (b 5)))))
      (add (add (scale (-41) (mul (z 2) (mul (b 3) (b 5))))
      (scale (12) (mul (b 2) (mul (z 3) (b 5)))))
      (add (scale (-44) (mul (b 4) (b 5)))
      (add (scale (-17) (mul (z 2) (mul (b 4) (b 5))))
      (scale (-5) (mul (b 2) (mul (z 2) (mul (b 3) (mul (b 4) (b 5)))))))))))

private def pair101 : Series :=
  by_elab return quoteSeries (expand (mul block101 shortAngle) 0)

private theorem reduc101 :
    Refines (expand (mul block101 shortAngle) 0) (fromSeries pair101) :=
  (Refines.direct (expand (mul block101 shortAngle) 0)).compress pair101 (by decide +kernel)

private def block110 :=
  (add (add (add (add (scale (-73) (mul (b 2) (mul (b 3) (mul (z 3) (mul (b 4) (b 5))))))
      (scale (-49) (mul (z 3) (mul (b 4) (b 5)))))
      (add (scale (127) (mul (z 2) (mul (z 3) (mul (b 4) (b 5)))))
      (scale (-3) (mul (b 2) (mul (b 3) (mul (b 4) (mul (z 4) (b 5))))))))
      (add (add (scale (9) (mul (b 2) (mul (z 2) (mul (b 3) (mul (z 3) (mul (b 4) (mul (z 4) (b 5))))))))
      (scale (33) (mul (b 2) (mul (z 4) (b 5)))))
      (add (scale (57) (mul (b 3) (mul (z 4) (b 5))))
      (scale (-124) (mul (b 2) (mul (z 3) (mul (z 4) (b 5))))))))
      (add (add (add (scale (6) (mul (b 2) (mul (z 2) (mul (b 5) (z 5)))))
      (scale (-5) (mul (b 3) (mul (z 3) (mul (b 5) (z 5))))))
      (add (scale (1) (mul (z 2) (mul (b 3) (mul (z 3) (mul (b 5) (z 5))))))
      (scale (2) (mul (b 2) (mul (z 2) (mul (z 3) (mul (b 5) (z 5))))))))
      (add (add (scale (66) (mul (b 2) (mul (b 3) (mul (b 4) (mul (b 5) (z 5))))))
      (scale (12) (mul (b 2) (mul (z 2) (mul (b 3) (mul (z 3) (mul (b 4) (mul (b 5) (z 5)))))))))
      (add (scale (-6) (mul (b 4) (mul (z 4) (mul (b 5) (z 5)))))
      (add (scale (2) (mul (z 2) (mul (b 4) (mul (z 4) (mul (b 5) (z 5))))))
      (scale (-23) (mul (b 2) (mul (z 2) (mul (b 3) (mul (b 4) (mul (z 4) (mul (b 5) (z 5)))))))))))))

private def pair110 : Series :=
  by_elab return quoteSeries (expand (mul block110 shortAngle) 0)

private theorem reduc110 :
    Refines (expand (mul block110 shortAngle) 0) (fromSeries pair110) :=
  (Refines.direct (expand (mul block110 shortAngle) 0)).compress pair110 (by decide +kernel)

private def block111 :=
  (add (add (add (add (scale (3) (mul (b 2) (mul (b 3) (mul (z 3) (mul (b 4) (mul (z 4) (mul (b 5) (z 5))))))))
      (scale (-20) (mul (z 3) (mul (b 4) (mul (z 4) (mul (b 5) (z 5)))))))
      (add (scale (-10) (mul (z 2) (mul (z 3) (mul (b 4) (mul (z 4) (mul (b 5) (z 5)))))))
      (scale (9) (mul (b 2) (mul (z 2) (mul (z 4) (mul (b 5) (z 5))))))))
      (add (add (scale (-21) (mul (b 3) (mul (z 3) (mul (z 4) (mul (b 5) (z 5))))))
      (scale (4) (mul (z 2) (mul (b 3) (mul (z 3) (mul (z 4) (mul (b 5) (z 5))))))))
      (add (scale (10) (mul (b 2) (mul (z 2) (mul (z 3) (mul (z 4) (mul (b 5) (z 5)))))))
      (add (scale (44) (mul (b 2) (mul (b 3) (z 5))))
      (scale (31) (mul (b 2) (mul (z 2) (mul (b 3) (mul (z 3) (z 5))))))))))
      (add (add (add (scale (15) (mul (b 2) (mul (b 4) (z 5))))
      (scale (-8) (mul (b 3) (mul (b 4) (z 5)))))
      (add (scale (18) (mul (z 2) (mul (b 3) (mul (b 4) (z 5)))))
      (scale (-1) (mul (b 2) (mul (z 3) (mul (b 4) (z 5)))))))
      (add (add (scale (24) (mul (b 2) (mul (z 2) (mul (b 4) (mul (z 4) (z 5))))))
      (scale (45) (mul (b 3) (mul (z 3) (mul (b 4) (mul (z 4) (z 5)))))))
      (add (scale (15) (mul (b 2) (mul (z 2) (mul (z 3) (mul (b 4) (mul (z 4) (z 5)))))))
      (add (scale (-49) (mul (b 2) (mul (b 3) (mul (z 4) (z 5)))))
      (scale (10) (mul (b 2) (mul (z 2) (mul (b 3) (mul (z 3) (mul (z 4) (z 5))))))))))))

private def pair111 : Series :=
  by_elab return quoteSeries (expand (mul block111 shortAngle) 0)

private theorem reduc111 :
    Refines (expand (mul block111 shortAngle) 0) (fromSeries pair111) :=
  (Refines.direct (expand (mul block111 shortAngle) 0)).compress pair111 (by decide +kernel)

private def many := add (scale 524176 one) (add (add (add (mul block000 shortAngle) (mul block001 shortAngle)) (add (mul block010 shortAngle) (mul block011 shortAngle))) (add (add (mul block100 shortAngle) (mul block101 shortAngle)) (add (mul block110 shortAngle) (mul block111 shortAngle))))

private theorem many_ok :
    Refines (expand many 0) (expand squareAngle 0) := by
  have h := (Refines.direct (expand (scale 524176 one) 0)).add
    (((reduc000.add reduc001).add (reduc010.add reduc011)).add ((reduc100.add reduc101).add (reduc110.add reduc111)))
  have e := Tree.matches_eq (show (collect (Poly.plus (expand (scale 524176 one) 0) (fromSeries (join (join (join pair000 pair001) (join pair010 pair011)) (join (join pair100 pair101) (join pair110 pair111)))))).matchesTree (collect (expand squareAngle 0)) = true
    from by decide +kernel)
  intro w i
  refine (h w i).trans ?_
  rw [← collect_eval,← collect_eval (expand squareAngle 0),← e]
  rfl

theorem square_angle_eq {N : ℕ} [NeZero N] (hN : 9 ≤ N) :
    squareExpr.op N 0 = squareAngle.op N 0 := by
  rw [← refine_op hN (by decide +kernel) (by decide +kernel) many_ok]
  have h : shortAngle = (add (add (add (block000) (block001)) (add (block010) (block011))) (add (add (block100) (block101)) (add (block110) (block111)))) := rfl
  simp only [squareExpr,many,op,add_mul,h]

end

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
