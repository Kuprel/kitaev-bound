import Kitaev.Upper.OpenChain

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### A weighted comparison at the first failed bond -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}
variable [PartialOrder A] [StarOrderedRing A]

section Reflect

variable {p u x y z : A}

/-- A weighted square for two subspaces interchanged by a reflection.
The coefficient paid on y is the reciprocal of that used on x. -/
theorem weighted_swap (hp : IsStarProjection p) (hx : IsStarProjection x)
    (hy : IsStarProjection y) (hu : u=(2:ℝ) • p - 1) (e : u*x=y*u)
    {t : ℝ} (ht : 0 < t) :
    ((1-t)/2) • x - ((t⁻¹-1)/2) • y ≤ (1-p)*(x+y) := by
  have us : star u = u := by rw [hu,star_sub,star_one,star_smul,star_trivial,ps hp]
  have uu : u*u=1 := by
    rw [hu,sub_mul,mul_sub,one_mul,mul_one,smul_mul_smul_comm,pm hp];module
  have ex : x*u = u*y := by simpa only [star_mul,ps hx,ps hy,us] using congrArg star e
  have w := star_mul_self_nonneg (t • x-u*y)
  rw [star_sub,star_smul,star_trivial,ps hx,star_mul,ps hy, us,
    sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, pm hx, smul_mul_assoc,
    ← mul_assoc x u y, ex, mul_assoc u y y, pm hy, mul_smul_comm, ← e,
    mul_assoc u x x, pm hx, e, mul_assoc y u, ← mul_assoc u u y, uu, one_mul, pm hy] at w
  rw [← e] at w
  apply le_of_smul_le_smul_left _ (show 0 < 2*t by positivity)
  rw [← sub_nonneg]
  apply w.trans_eq
  simp only [hu,smul_sub,smul_smul,mul_add,sub_mul,one_mul,smul_mul_assoc]
  rw [show 2*t*((t⁻¹-1)/2) = 1-t by field_simp]
  module

theorem switch_mul {s t : A} (a : u*x=s*u) (b : u*y=t*u) :
    u*(x*y) = s*t*u := by rw [← mul_assoc,a,mul_assoc,b,mul_assoc]

theorem switch_compl (a : u*x=(1-x)*u) : u*(1-x)=x*u := by
  rw [mul_sub,mul_one,a,sub_mul,one_mul,sub_sub_cancel]

theorem first_pair (hp : IsStarProjection p) (hx : IsStarProjection x)
    (hu : u = (2:ℝ) • p - 1) (e : u*x=(1-x)*u) :
    (13/110:ℝ) • x - (13/84:ℝ) • (1-x) ≤ 1-p := by
  have h := weighted_swap hp hx hx.one_sub hu e (by norm_num : (0:ℝ) < 42/55)
  rw [add_sub_cancel, mul_one,
    show (1-(42:ℝ)/55)/2 = 13/110 by norm_num,
    show (((42:ℝ)/55)⁻¹-1)/2 = 13/84 by norm_num] at h
  exact h

theorem paired (hp : IsStarProjection p) (hx : IsStarProjection x)
    (hy : IsStarProjection y) (h : Commute x y)
    (hu : u = (2:ℝ) • p - 1) (e : u*x=(1-x)*u) (f : u*y=(1-y)*u) :
    (13/110:ℝ) • (x*y) + (1/14:ℝ) • (x*(1-y)) -
      ((1/12:ℝ) • (1-x) + (1/14:ℝ) • ((1-x)*(1-y))) ≤ 1-p := by
  have a := weighted_swap hp (hx.mul hy h) (hx.one_sub.mul hy.one_sub (negLR h))
    hu (switch_mul e f) (by norm_num : (0:ℝ) < 42/55)
  have b := weighted_swap hp (hx.mul hy.one_sub (negR h)) (hx.one_sub.mul hy (negL h))
    hu (switch_mul e (switch_compl f)) (by norm_num : (0:ℝ) < 6/7)
  apply le_trans _ ((add_le_add a b).trans_eq ?_)
  · apply le_of_eq
    simp only [sub_mul,mul_sub,mul_one,one_mul]
    module
  · rw [← mul_add, show x*y+(1-x)*(1-y)+(x*(1-y)+(1-x)*y) = 1 by noncomm_ring,mul_one]

theorem paired_bound (hp : IsStarProjection p) (hx : IsStarProjection x)
    (hy : IsStarProjection y) (hz : IsStarProjection z) (h : Commute x y)
    (k : Commute x z) (l : Commute y z) (g : Commute p z)
    (hu : u = (2:ℝ) • p - 1) (e : u*x=(1-x)*u) (f : u*y=(1-y)*u) :
    (13/110:ℝ) • (x*y*z) + (1/14:ℝ) • (x*(1-y)*z) -
      ((1/12:ℝ) • (1-x) + (1/14:ℝ) • ((1-x)*(1-y))) ≤ (1-p)*z := by
  let b := (1/12:ℝ) • (1-x) + (1/14:ℝ) • ((1-x)*(1-y))
  have hb : 0 ≤ b := add_nonneg (smul_nonneg (by norm_num) hx.one_sub.nonneg)
    (smul_nonneg (by norm_num) (hx.one_sub.mul hy.one_sub (negLR h)).nonneg)
  have bc : Commute b z := ((negL k).smul_left _).add_left
    (((negL k).mul_left (negL l)).smul_left _)
  have r := mul_ord' hz ((((k.mul_left l).smul_left _).add_left
    ((k.mul_left (negL l)).smul_left _)).sub_left bc) (negL g) (paired hp hx hy h hu e f)
  rw [sub_mul,add_mul,smul_mul_assoc,smul_mul_assoc] at r
  exact (sub_le_sub_left (bc.eq.le.trans (ord_self hz bc.symm hb)) _).trans r

end Reflect

namespace Pair
variable (C : Pair T)

def fail (a : ℤ) (j : ℕ) := C.q.V a j * (1-C.q.e (a+j))

def reserve (a : ℤ) (j : ℕ) :=
  (1/12:ℝ) • C.fail a j + (1/14:ℝ) • (C.fail a j * (1-C.q.e (a+j+1)))

theorem failP (a : ℤ) (j : ℕ) : IsStarProjection (C.fail a j) :=
  (C.q.vP ..).mul (C.q.proj _).one_sub (negR (C.q.comV ..))

theorem failC (a : ℤ) (j : ℕ) (i : ℤ) : Commute (C.fail a j) (1-C.q.e i) :=
  negR ((C.q.comV ..).mul_left (negL (C.q.com ..)))

theorem reserve_nn (a : ℤ) (j : ℕ) : 0 ≤ C.reserve a j := by
  have t := C.failP a j
  exact add_nonneg (smul_nonneg (by norm_num) t.nonneg)
    (smul_nonneg (by norm_num) (t.mul (C.q.proj _).one_sub (C.failC ..)).nonneg)

theorem reserve_le (a : ℤ) (j : ℕ) : C.reserve a j ≤ (13/84:ℝ) • C.fail a j := by
  have c := C.failC a j (a+j+1)
  have f := c.eq.le.trans (ord_self (C.q.proj _).one_sub c.symm (C.failP a j).nonneg)
  exact (add_le_add le_rfl (smul_le_smul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 1/14))).trans_eq
    (by module)

theorem first_bond (hN : 2 < N) (a : ℤ) :
    (13/110:ℝ) • C.fail a 1 - (13/84:ℝ) • C.fail a 0 ≤ C.h0 a := by
  have g : Commute (C.p.e a) (1-C.q.e (a+1)) :=
    negR (C.distant (by omega) (by omega))
  have k := negR (C.q.com a (a+1))
  have f := first_pair (C.p.proj _) (C.q.proj _) rfl (C.flip₀ a)
  have r := mul_ord' (C.q.proj (a+1)).one_sub
    ((k.smul_left _).sub_left ((negL k).smul_left _)) (negL g) f
  rw [sub_mul, smul_mul_assoc, smul_mul_assoc] at r
  have t := (negL k).eq.le.trans
    (ord_self (C.q.proj _).one_sub (negL k).symm (C.q.proj _).one_sub.nonneg)
  simp only [fail,Cells.V0,Cells.V1,Nat.cast_one,Nat.cast_zero,add_zero,one_mul,h0]
  exact (sub_le_sub_left (smul_le_smul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 13/84)) _).trans r

theorem bond (a : ℤ) (j : ℕ) (h : j+2 < N) :
    (13/110:ℝ) • C.fail a (j+2) +
      (1/14:ℝ) • (C.fail a (j+1) * (1-C.q.e (a+j+1+1))) -
      C.reserve a j ≤ C.h0 (a+j+1) := by
  let i : ℤ := a+j
  let Q := C.q.V a j
  have c (r : ℤ) : Commute Q (C.q.e r) := C.q.comV ..
  have d : Commute Q (C.p.e (i+1)) := C.right_com a (by omega)
  have l := negR (c (i+1+1))
  have g : Commute (C.p.e (i+1)) (1-C.q.e (i+1+1)) := negR (C.distant (by omega) (by omega))
  have r := paired_bound (C.p.proj (i+1)) (C.q.proj i) (C.q.proj (i+1))
    (C.q.proj (i+1+1)).one_sub (C.q.com ..) (negR (C.q.com ..))
    (negR (C.q.com ..)) g rfl (C.flip₁ i) (C.flip₀ (i+1))
  have cl := (negR d).mul_right l
  have v := mul_ord (C.q.vP a j)
    ((((((c i).mul_right (c (i+1))).mul_right l).smul_right _).add_right
      ((((c i).mul_right (negR (c (i+1)))).mul_right l).smul_right _)).sub_right
      (((negR (c i)).smul_right _).add_right (((negR (c i)).mul_right
        (negR (c (i+1)))).smul_right _))) cl r
  have e := v.trans (ord_self (C.q.vP ..) cl (C.h0_pos (by omega) (i+1)))
  rw [mul_sub _ _ (_ + _),mul_add,mul_add]
    at e
  simp only [fail,reserve, Cells.VS,Nat.cast_add,Nat.cast_one,add_assoc, i,
    mul_smul_comm,mul_assoc,h0, show (↑(2:ℕ):ℤ)=1+1 by norm_num] at e ⊢
  exact e

theorem count_succ (a : ℤ) (j : ℕ) :
    1-C.q.V a (j+1) = 1-C.q.V a j + C.fail a j := by
  rw [Cells.VS,fail,mul_sub,mul_one];abel

/-- The last two possible first failures retain a positive credit. This
pays for the only negative terms when another bond is appended. -/
theorem open_credit (a : ℤ) (j : ℕ) (h : j+2 < N) :
    (23/660:ℝ) • (1-C.q.V a (j+2)) +
      (1/12:ℝ) • C.fail a (j+1) + C.reserve a j ≤ C.pinned a (j+2) := by
  induction j with
  | zero =>
    have e : C.fail a 0 = 1-C.q.e a := by simp [fail]
    have q := C.first_bond (by omega) a
    have v : (23/660:ℝ) • C.fail a 0 + (13/84:ℝ) • C.fail a 0 + C.reserve a 0 ≤
        1-C.q.e a := by
      apply (add_le_add le_rfl (C.reserve_le a 0)).trans
      rw [← add_smul,← add_smul,← e]
      exact (smul_le_smul_of_nonneg_right (by norm_num :
        (23/660:ℝ)+13/84+13/84 ≤ 1) (C.failP a 0).nonneg).trans_eq (one_smul ..)
    rw [pinned,show 0+2-1=1 by rfl,show C.H a 1=C.h0 a by simp [H],
      C.count_succ a 1,Cells.V1,← e]
    rw [← e] at v
    exact le_trans (le_of_eq (by module)) (add_le_add v q)
  | succ j ih =>
    rw [pinned,show j+1+2-1=j+1+1 by omega,C.Hs,← add_assoc,
      show a+↑(j+1:ℕ) = a+j+1 by omega]
    have q := ih (by omega)
    rw [pinned,show j+2-1=j+1 by omega] at q
    rw [show j+1+2=j+2+1 by omega, C.count_succ a (j+2),
      show C.reserve a (j+1) = (1/12:ℝ) • C.fail a (j+1) +
        (1/14:ℝ) • (C.fail a (j+1) * (1-C.q.e (a+j+1+1))) by
        rw [reserve,Nat.cast_succ,← add_assoc]]
    apply le_trans _ (add_le_add q (C.bond a j (by omega)))
    exact le_of_eq (by module)

theorem directed_gap (a : ℤ) (n : ℕ) (h : 1 ≤ n) (k : n < N) :
    (23/660:ℝ) • (1-C.q.V a n) ≤ C.pinned a n := by
  rcases n with _|_|j
  · omega
  · rw [Cells.V1,pinned,Nat.sub_self,H0,add_zero]
    exact (smul_le_smul_of_nonneg_right (by norm_num : (23/660:ℝ) ≤ 1)
      (C.q.proj _).one_sub.nonneg).trans_eq (one_smul ..)
  · apply le_trans _ (C.open_credit a j k)
    exact le_trans (le_add_of_nonneg_right (smul_nonneg (by norm_num)
      (C.failP ..).nonneg)) (le_add_of_nonneg_right (C.reserve_nn ..))

end Pair

end
end Theory.KitaevStrict
