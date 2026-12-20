import Kitaev.Upper.Tests

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Exact periodic translations by simultaneous permutation of both species -/

namespace JW

section Reflection
variable {A I : Type*} [CStarAlgebra A] [DecidableEq I]

theorem diff_square (g : I → A) (hs : ∀ i, g i * g i = 1)
    (ha : ∀ {i j}, i ≠ j → g i * g j = -(g j * g i)) {i j : I} (h : i ≠ j) :
    (g i-g j)*(g i-g j) = 1+1 := by
  rw [sub_mul, mul_sub,mul_sub,hs,hs,ha h]
  abel

theorem reflect (g : I → A) (hs : ∀ i, g i * g i = 1)
    (ha : ∀ {i j}, i ≠ j → g i * g j = -(g j * g i)) {i j : I} (k : I) :
    (g i-g j)*g k = -(g (Equiv.swap i j k)*(g i-g j)) := by
  by_cases hi : k = i
  · rw [hi, Equiv.swap_apply_left,sub_mul,mul_sub,hs,hs]; abel
  by_cases hj : k = j
  · rw [hj, Equiv.swap_apply_right,sub_mul,mul_sub,hs,hs]; abel
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,sub_mul, mul_sub,ha hi,ha hj]
  abel

theorem double_unitary {x y : A} (hx : star x = x) (hy : star y = y)
    (sx : x*x = 1+1) (sy : y*y = 1+1) :
    (1/2:ℝ) • (x*y) ∈ unitary A := by
  have l (a b : A) (ha : a*a=1+1) (hb : b*b=1+1) :
      (1/2:ℝ) • (a*b) * ((1/2:ℝ) • (b*a)) = 1 := by
    rw [smul_mul_smul_comm, ← mul_assoc, mul_assoc a b b, hb, mul_add,mul_one,
      add_mul, ha]
    module
  rw [Unitary.mem_iff, star_smul, star_trivial,star_mul,hx,hy]
  exact ⟨l y x sy sx,l x y sx sy⟩

end Reflection

variable {N : ℕ}

def Implements (u : unitary (Register N)) (σ : Equiv.Perm (Fin N)) :=
  (∀ k, (u : Register N)*b k = b (σ k)*u.val) ∧
  (∀ k, (u : Register N)*c k = c (σ k)*u.val)

theorem permute (σ : Equiv.Perm (Fin N)) : ∃ u, Implements u σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    refine ⟨1,?_⟩
    simp [Implements]
  | swap_mul σ i j hij ih =>
    obtain ⟨u,hu,hv⟩ := ih
    let x := b i - b j
    let y := c i - c j
    have a : star x = x := by rw [show x=b i-b j from rfl,star_sub]; exact congrArg₂ (· - ·) (b_herm i) (b_herm j)
    have d : star y = y := by rw [show y=c i-c j from rfl,star_sub]; exact congrArg₂ (· - ·) (c_herm i) (c_herm j)
    have e : (1/2:ℝ) • (x*y) ∈ unitary (Register N) := double_unitary a d
      (diff_square b b_sq b_anti hij) (diff_square c c_sq c_anti hij)
    let w : unitary (Register N) := ⟨_, e⟩
    have wb (k : Fin N) : w.val * b k = b (Equiv.swap i j k) * w.val := by
      have t : y * b k = -(b k * y) := by
        dsimp only [y]; rw [sub_mul,mul_sub,cb_anti,cb_anti]; abel
      have r : x * b k = -(b (Equiv.swap i j k) * x) := reflect b b_sq b_anti k
      change (1/2:ℝ) • (x*y) * _ = _ * ((1/2:ℝ) • (x*y))
      rw [smul_mul_assoc,mul_assoc,t,mul_neg, ← mul_assoc,r,neg_mul,neg_neg,mul_smul_comm,mul_assoc]
    have wc (k : Fin N) : w.val * c k = c (Equiv.swap i j k) * w.val := by
      have t (l : Fin N) : x * c l = -(c l * x) := by
        dsimp only [x]; rw [sub_mul,mul_sub,bc_anti,bc_anti]; abel
      have r : y * c k = -(c (Equiv.swap i j k) * y) := reflect c c_sq c_anti k
      change (1/2:ℝ) • (x*y) * _ = _ * ((1/2:ℝ) • (x*y))
      rw [smul_mul_assoc,mul_assoc,r,mul_neg, ← mul_assoc,t,neg_mul,neg_neg,mul_smul_comm,mul_assoc]
    refine ⟨w*u, fun k => ?_, fun k => ?_⟩
    · change w.val*u.val*b k = b (Equiv.swap i j (σ k)) * (w.val*u.val)
      rw [mul_assoc,hu, ← mul_assoc,wb,mul_assoc]
    · change w.val*u.val*c k = c (Equiv.swap i j (σ k)) * (w.val*u.val)
      rw [mul_assoc,hv, ← mul_assoc,wc,mul_assoc]

open scoped Fin.CommRing
variable [NeZero N]

def rotate (N : ℕ) [NeZero N] (i : ℤ) : unitary (Register N) :=
  (permute (Equiv.addLeft (i : Fin N))).choose

theorem rB (i j : ℤ) :
    (rotate N i).val * B N j = B N (i+j) * (rotate N i).val := by
  rw [B,B,Int.cast_add]
  exact (permute (Equiv.addLeft (i : Fin N))).choose_spec.1 _

theorem rC (i j : ℤ) :
    (rotate N i).val * C N j = C N (i+j) * (rotate N i).val := by
  rw [C,C,Int.cast_add]
  exact (permute (Equiv.addLeft (i : Fin N))).choose_spec.2 _

theorem across {u v : unitary (Register N)} {x y : Register N}
    (hu : u.val * x = y * u.val) (hv : v.val * x = y * v.val) :
    Commute x (star v.val * u.val) := by
  have e : v.val * star v.val = 1 := Unitary.coe_mul_star_self v
  have f : star v.val * v.val = 1 := Unitary.coe_star_mul_self v
  have a : x * star v.val = star v.val * y := by
    calc
      _ = star v.val * (v.val * x) * star v.val := by rw [← mul_assoc,f,one_mul]
      _ = _ := by rw [hv,mul_assoc,mul_assoc,e,mul_one]
  show x * _ = _ * x
  rw [← mul_assoc,a,mul_assoc,mul_assoc,hu]

theorem unique {u v : unitary (Register N)}
    (hb : ∀ i, Commute (B N i) (star v.val * u.val))
    (hc : ∀ i, Commute (C N i) (star v.val * u.val)) :
    Unitary.conjStarAlgAut ℂ _ u = Unitary.conjStarAlgAut ℂ _ v := by
  obtain ⟨z,hz⟩ := Ztests.scalar
    (fun i => ((Commute.one_left _).add_left
      (((hb (i+0)).mul_left (hc i)).smul_left Complex.I)).smul_left _) hc
  refine (Unitary.conjStarAlgAut_ext_iff _ _).mpr ⟨z,?_⟩
  have e : v.val * star v.val = 1 := Unitary.coe_mul_star_self v
  simpa only [← mul_assoc, e,one_mul,mul_smul_comm,mul_one] using congrArg (v.val * ·) hz

def shift (N : ℕ) [NeZero N] : Shift N (Register N) where
  t i := Unitary.conjStarAlgAut ℂ _ (rotate N i)
  zero x := by
    have e : Unitary.conjStarAlgAut ℂ _ (rotate N 0) = Unitary.conjStarAlgAut ℂ _ 1 := by
      apply unique
      · exact fun j => across (rB 0 j) (by simp)
      · exact fun j => across (rC 0 j) (by simp)
    rw [e,map_one]
    rfl
  add a b x := by
    have e : Unitary.conjStarAlgAut ℂ _ (rotate N a * rotate N b) =
        Unitary.conjStarAlgAut ℂ _ (rotate N (a+b)) := by
      apply unique
      · intro i
        apply across (y := B N (a+b+i)) _ (rB _ _)
        change (rotate N a).val*(rotate N b).val*B N i =
          B N (a+b+i) * ((rotate N a).val*(rotate N b).val)
        rw [mul_assoc,rB,← mul_assoc,rB,add_assoc,mul_assoc]
      · intro i
        apply across (y := C N (a+b+i)) _ (rC _ _)
        change (rotate N a).val*(rotate N b).val*C N i =
          C N (a+b+i) * ((rotate N a).val*(rotate N b).val)
        rw [mul_assoc,rC,← mul_assoc,rC,add_assoc,mul_assoc]
    rw [← e,map_mul]
    rfl
  period := by
    intro a b h x
    have e : (a : Fin N) = b := (CharP.intCast_eq_intCast (Fin N) N).mpr h
    have w : rotate N a = rotate N b := congrArg
      (fun y : Fin N => (permute (Equiv.addLeft y)).choose) e
    rw [w]

@[simp] theorem tB (i j : ℤ) : (shift N).t i (B N j) = B N (i+j) := by
  change Unitary.conjStarAlgAut ℂ _ (rotate N i) (B N j) = _
  rw [Unitary.conjStarAlgAut_apply, rB, mul_assoc, show (rotate N i).val *
    star (rotate N i).val = 1 from Unitary.coe_mul_star_self _, mul_one]

@[simp] theorem tC (i j : ℤ) : (shift N).t i (C N j) = C N (i+j) := by
  change Unitary.conjStarAlgAut ℂ _ (rotate N i) (C N j) = _
  rw [Unitary.conjStarAlgAut_apply, rC, mul_assoc, show (rotate N i).val *
    star (rotate N i).val = 1 from Unitary.coe_mul_star_self _, mul_one]

@[simp] theorem tZ (i j : ℤ) : (shift N).t i (Z N j) = Z N (i+j) := by
  simp [Z,test]

@[simp] theorem tX (i j : ℤ) : (shift N).t i (X N j) = X N (i+j) := by
  simp [X,test, add_assoc]

def p (N : ℕ) [NeZero N] : Cells (shift N) where
  e i := plusP (Z N i)
  proj := Ztests.p
  com := Ztests.com
  shift _ _ := by simp [plusP]

def q (N : ℕ) [NeZero N] : Cells (shift N) where
  e i := plusP (X N i)
  proj := Xtests.p
  com := Xtests.com
  shift _ _ := by simp [plusP]

theorem toggle_plus {x y : Register N} (h : x*y=-(y*x)) (g : x*x=1) :
    ((2:ℝ) • plusP x-1)*plusP y = (1-plusP y)*((2:ℝ) • plusP x-1) := by
  have e : (2:ℝ) • plusP x-1=x := by rw [plusP];module
  rw [e,← plus_anti h g,mul_assoc,g,mul_one]

def system (h : 1 < N) : System (shift N) where
  p := p N
  q := q N
  far _ _ a b := plus_comm (ZX_far a b)
  half _ := plus_half (ZX_right h) (Zsq _)
  half' _ := plus_half (XZ_same h) (Xsq _)
  flip₀ j := toggle_plus (by rw [XZ_same h,neg_neg]) (Zsq j)
  flip₁ j := toggle_plus (ZX_right h) (Zsq (j+1))
  twist := twist _ _ (fun _ => rfl) (fun _ => rfl)
  u := C N
  us := tC
  fz := Ztests.asFrame rfl
  fx := Xtests.asFrame rfl

end JW

end
end Theory.KitaevStrict
