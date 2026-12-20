import Kitaev.Upper.Vacua

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Vacuum generators in the original Jordan–Wigner register -/

section Sign
variable {A : Type*} [CStarAlgebra A] {x y : A}

def plusP (x : A) := (1/2:ℝ) • ((1:A) + x)

theorem plus_proj (hs : star x = x) (ht : x*x = 1) : IsStarProjection (plusP x) := by
  have a : IsSelfAdjoint x := hs
  refine ⟨?_, IsSelfAdjoint.smul (.all (1/2:ℝ)) ((show IsSelfAdjoint (1:A) from star_one _).add a)⟩
  change plusP x * plusP x = plusP x
  rw [plusP,smul_mul_smul_comm,add_mul,mul_add x,ht,one_mul,mul_one]
  module

theorem plus_comm (h : Commute x y) : Commute (plusP x) (plusP y) :=
  (((Commute.one_left _).add_left ((Commute.one_right _).add_right h)).smul_left _).smul_right _

theorem plus_fix (h : x*x=1) : x * plusP x = plusP x := by
  rw [plusP,mul_smul_comm,mul_add,mul_one,h,add_comm]

theorem plus_anti (h : x*y=-(y*x)) (g : x*x=1) : x * plusP y * x = 1-plusP y := by
  rw [plusP,mul_smul_comm,mul_add,mul_one,h,smul_mul_assoc,add_mul,
    neg_mul,mul_assoc,g,mul_one]
  module

theorem plus_half (h : x*y=-(y*x)) (g : x*x=1) :
    plusP x * plusP y * plusP x = (1/2:ℝ) • plusP x := by
  have w : (1+x)*(1+y)*(1+x) = (((1:A) + x) + (1+x)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, g, h,
      neg_mul, mul_assoc y x x]
    abel
  rw [plusP,plusP,smul_mul_smul_comm,smul_mul_smul_comm,w]
  module

end Sign

open scoped Fin.CommRing

namespace JW
variable {N : ℕ} [NeZero N]

def B (N : ℕ) [NeZero N] (j : ℤ) : Register N := b (j : Fin N)
def C (N : ℕ) [NeZero N] (j : ℤ) : Register N := c (j : Fin N)
def test (N : ℕ) [NeZero N] (d : ℤ) (z : ℂ) (i : ℤ) := z • (B N (i+d) * C N i)

def Z (N : ℕ) [NeZero N] := test N 0 Complex.I
def X (N : ℕ) [NeZero N] := test N 1 (-Complex.I)

theorem Bperiod {i j : ℤ} (h : Int.ModEq N i j) : B N i = B N j := by
  rw [B,B,(CharP.intCast_eq_intCast (Fin N) N).mpr h]

theorem Cperiod {i j : ℤ} (h : Int.ModEq N i j) : C N i = C N j := by
  rw [C,C,(CharP.intCast_eq_intCast (Fin N) N).mpr h]

@[simp] theorem Bs (i : ℤ) : star (B N i) = B N i := b_herm _
@[simp] theorem Cs (i : ℤ) : star (C N i) = C N i := c_herm _
@[simp] theorem Bsq (i : ℤ) : B N i * B N i = 1 := b_sq _
@[simp] theorem Csq (i : ℤ) : C N i * C N i = 1 := c_sq _

theorem BB {i j : ℤ} (h : ¬ Int.ModEq N i j) :
    B N i * B N j = -(B N j * B N i) :=
  b_anti (fun e => h ((CharP.intCast_eq_intCast (Fin N) N).mp e))

theorem CC {i j : ℤ} (h : ¬ Int.ModEq N i j) :
    C N i * C N j = -(C N j * C N i) :=
  c_anti (fun e => h ((CharP.intCast_eq_intCast (Fin N) N).mp e))

theorem BC (i j : ℤ) : B N i * C N j = -(C N j * B N i) := bc_anti _ _
theorem CB (i j : ℤ) : C N i * B N j = -(B N j * C N i) := cb_anti _ _

theorem test_sq {z : ℂ} (h : z * z = -1) (d i : ℤ) :
    test N d z i * test N d z i = 1 := by
  rw [test,smul_mul_smul_comm,h,neg_smul,one_smul,← mul_assoc,mul_assoc _ (C N i),
    CB, mul_neg, neg_mul, neg_neg, ← mul_assoc, Bsq, one_mul,Csq]

theorem test_sa {z : ℂ} (h : star z = -z) (d i : ℤ) : star (test N d z i) = test N d z i := by
  rw [test,star_smul,star_mul,h,Bs,Cs,CB,neg_smul,smul_neg,neg_neg]

theorem tt_far {i j d f : ℤ} (h₁ : ¬Int.ModEq N (i+d) (j+f))
    (h₂ : ¬Int.ModEq N i j) (z w : ℂ) : Commute (test N d z i) (test N f w j) :=
  ((show Commute (B N (i+d)*C N i) (B N (j+f)*C N j) from
    comm_pairs (BB h₁) (BC ..) (CB ..) (CC h₂)).smul_left z).smul_right w

theorem tt_comm (d : ℤ) (z : ℂ) (i j : ℤ) : Commute (test N d z i) (test N d z j) := by
  by_cases h : Int.ModEq N i j
  · rw [test,test,Bperiod (h.add_right d),Cperiod h]
  · exact tt_far (fun e => h (Int.ModEq.add_right_cancel (Int.ModEq.refl d) e)) h z z

theorem C_test {i j : ℤ} (h : ¬Int.ModEq N i j) (d : ℤ) (z : ℂ) :
    Commute (C N i) (test N d z j) :=
  (show Commute (C N i) (B N (j+d) * C N j) from comm_two (CB ..) (CC h)).smul_right z

theorem B_test {i j d : ℤ} (h : ¬Int.ModEq N i (j+d)) (z : ℂ) :
    Commute (B N i) (test N d z j) :=
  (show Commute (B N i) (B N (j+d) * C N j) from comm_two (BB h) (BC ..)).smul_right z

theorem C_anti (d i : ℤ) (z : ℂ) :
    C N i * test N d z i = -(test N d z i * C N i) := by
  rw [test,mul_smul_comm,← mul_assoc, CB,neg_mul,mul_assoc, smul_neg, smul_mul_assoc,mul_assoc]

theorem B_anti (d i : ℤ) (z : ℂ) :
    B N (i+d) * test N d z i = -(test N d z i * B N (i+d)) := by
  rw [test,mul_smul_comm, smul_mul_assoc, mul_assoc _ (C N i),CB,mul_neg,smul_neg,neg_neg]

theorem tests (d : ℤ) (z : ℂ) (hz : star z = -z) (h : z * z = -1) :
    Tests N (fun i => plusP (test N d z i)) (C N) where
  p i := plus_proj (test_sa hz d i) (test_sq h d i)
  com i j := plus_comm (tt_comm d z i j)
  sa := Cs
  sq := Csq
  flip i := plus_anti (C_anti d i z) (Csq i)
  other _ _ h := ((Commute.one_right _).add_right (C_test h d z)).smul_right _

theorem Ztests : Tests N (fun i => plusP (Z N i)) (C N) :=
  tests 0 Complex.I (by simp) Complex.I_mul_I

theorem Xtests : Tests N (fun i => plusP (X N i)) (C N) :=
  tests 1 (-Complex.I) (by simp) (by simp)

@[simp] theorem Zsq (i : ℤ) : Z N i * Z N i = 1 := test_sq Complex.I_mul_I _ _
@[simp] theorem Xsq (i : ℤ) : X N i * X N i = 1 := test_sq (by simp) _ _
@[simp] theorem Zs (i : ℤ) : star (Z N i) = Z N i := test_sa (by simp) _ _
@[simp] theorem Xs (i : ℤ) : star (X N i) = X N i := test_sa (by simp) _ _

theorem ZX_far {i j : ℤ} (h : ¬Int.ModEq N i j) (k : ¬Int.ModEq N i (j+1)) :
    Commute (Z N i) (X N j) := tt_far (by simpa) h _ _

theorem ZX_right {j : ℤ} (h : 1 < N) :
    Z N (j+1) * X N j = -(X N j * Z N (j+1)) := by
  have a := C_test (N := N) (i := j+1) (j := j)
    (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) 1 (-Complex.I)
  rw [Z, test, add_zero, X, smul_mul_assoc, mul_assoc, a.eq, ← mul_assoc, B_anti,
    neg_mul,smul_neg,mul_smul_comm, mul_assoc]

theorem XZ_same {j : ℤ} (h : 1 < N) :
    X N j * Z N j = -(Z N j * X N j) := by
  have a := B_test (N := N) (i := j+1) (j := j) (d := 0)
    (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) Complex.I
  rw [X,test,Z,smul_mul_assoc,mul_assoc,C_anti,mul_neg,← mul_assoc,a.eq,
    smul_neg,mul_smul_comm,mul_assoc]

theorem bridge (j : ℤ) : Z N j * B N (j+1) = B N j * X N j := by
  rw [Z, X, test, test, add_zero, smul_mul_assoc,mul_smul_comm,mul_assoc,
    CB, mul_neg,smul_neg,neg_smul]

theorem bridge_stack (n : ℕ) : stack (Z N) n * B N n = B N 0 * stack (X N) n := by
  induction n with
  | zero => simp [stack]
  | succ n ih => rw [stack,Nat.cast_succ,mul_assoc,bridge,← mul_assoc,ih,stack,mul_assoc]

theorem parity_zero {n : ℕ} (h : 0 < n) (k : n ≤ N) :
    B N 0 * stack (Z N) n = -(stack (Z N) n * B N 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases v : n=0
    · simpa [v,stack,Z] using (B_anti (N := N) 0 0 Complex.I)
    have a : Commute (B N 0) (Z N n) := B_test (mod_ne (by omega) (by omega)) _
    rw [stack, ← mul_assoc, ih (by omega) (by omega), neg_mul,mul_assoc, a.eq, mul_assoc]

theorem parity_twist : stack (Z N) N = -stack (X N) N := by
  have v := bridge_stack (N := N) N
  rw [Bperiod (N := N) (i := N) (j := 0) (by simp [Int.ModEq])] at v
  have u := congrArg (B N 0 * ·) (parity_zero (NeZero.pos N) le_rfl)
  rwa [v,mul_neg,← mul_assoc, Bsq,one_mul, ← mul_assoc, Bsq,one_mul] at u

theorem fixed_vac {T : Shift N (Register N)} (p : Cells T) {y : ℤ → Register N}
    (hp : ∀ i, p.e i = plusP (y i)) (hy : ∀ i, y i * y i = 1) :
    stack y N * p.vac = p.vac ∧ p.vac * stack y N = p.vac := by
  have h (i : ℤ) : p.e i * p.vac = p.vac ∧ p.vac * p.e i = p.vac :=
    ⟨(p.comV 0 N i).eq.symm.trans (p.absorb_mod inside_full),p.absorb_mod inside_full⟩
  have u (i : ℤ) : y i * p.vac = p.vac := by
    calc
      _ = y i * p.e i * p.vac := by rw [mul_assoc,(h i).1]
      _ = _ := by rw [show y i * p.e i = p.e i by rw [hp,plus_fix (hy _)],(h i).1]
  have w (i : ℤ) : p.vac * y i = p.vac := by
    calc
      _ = p.vac * (p.e i * y i) := by rw [← mul_assoc,(h i).2]
      _ = _ := by
        rw [show p.e i * y i = p.e i by rw [hp,plusP,smul_mul_assoc,add_mul,one_mul,hy,add_comm],
          (h i).2]
  suffices ∀ n, stack y n * p.vac = p.vac ∧ p.vac * stack y n = p.vac from this N
  intro n
  induction n with
  | zero => simp [stack]
  | succ n ih => rw [stack, mul_assoc, u, ih.1, ← mul_assoc, ih.2,w]; exact ⟨rfl,rfl⟩

theorem twist {T : Shift N (Register N)} (p q : Cells T)
    (hp : ∀ i, p.e i = plusP (Z N i)) (hq : ∀ i, q.e i = plusP (X N i)) :
    p.vac * q.vac = 0 := by
  have v := congrArg (· * q.vac) (fixed_vac p hp Zsq).2
  rw [parity_twist,mul_neg,neg_mul, mul_assoc,(fixed_vac q hq Xsq).1] at v
  have a : (2:ℝ) • (p.vac*q.vac) = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp v
  exact (smul_eq_zero.mp a).resolve_left (by norm_num)

end JW

end
end Theory.KitaevStrict
