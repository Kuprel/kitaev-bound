import Kitaev.Upper.Square

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval


namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}


/-! ### Quadratic weights for a finite sum of local supercharges -/

namespace Taper

def w (L : ℕ) (i : ℕ) : ℝ := (i+1 : ℝ)*(L-(i:ℝ))

theorem end_zero (L : ℕ) : w L L = 0 := by simp [w]
theorem nn {L i : ℕ} (h : i ≤ L) : 0 ≤ w L i := by
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))

def A (L : ℕ) : ℝ := ∑ j ∈ Finset.range L, w L j ^ 2
def Bsum (L : ℕ) : ℝ := ∑ j ∈ Finset.range L, w L j * w L (j+1)

theorem power_totals (L : ℕ) :
    A L = ((L:ℝ)+1)*(((L:ℝ)+1)^2-1)*(((L:ℝ)+1)^2+1)/30 ∧
    Bsum L = ((L:ℝ)+1)*(((L:ℝ)+1)^2-1)*(((L:ℝ)+1)^2-4)/30 := by
  let f (x : ℝ) := x*(x+1)/2
  let g (x : ℝ) := x*(x+1)*(2*x+1)/6
  let h (x : ℝ) := x*(x+1)*(2*x+1)*(3*x^2+3*x-1)/30
  let P (x : ℝ) := h x - 2*((L:ℝ)+1)*(f x)^2 + ((L:ℝ)+1)^2*g x
  let D (x : ℝ) := 2*(f x)^2 - (3*(L:ℝ)+2)*g x + (L:ℝ)*((L:ℝ)+1)*f x
  have step (n : ℕ) :
      (∑ j ∈ Finset.range n, w L j ^ 2) = P n ∧
      (∑ j ∈ Finset.range n, w L j * w L (j+1)) = P n + D n := by
    induction n with
    | zero => simp [P,D,h,g,f]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih.1,Finset.sum_range_succ,ih.2]
      simp only [w,P,D,h,g,f,Nat.cast_succ]
      constructor <;> ring
  rw [A,Bsum,(step L).1,(step L).2]
  dsimp [P,D,h,g,f]
  constructor <;> ring


theorem bounds {L : ℕ} (hL : 2 ≤ L) :
    0 < Bsum L ∧ Bsum L ≤ A L ∧ A L - Bsum L = (5/(((L:ℝ)+1)^2-4))*Bsum L := by
  have l : (2:ℝ) ≤ L := by exact_mod_cast hL
  have p : 0 < ((L:ℝ)+1)^2-4 := by nlinarith
  have p' : 0 < ((L:ℝ)+1)^2-1 := by linarith
  rw [(power_totals L).1,(power_totals L).2]
  refine ⟨by positivity,?_,?_⟩
  · gcongr;linarith
  field_simp
  ring

variable {A₀ : Type*} [Ring A₀] [Algebra ℝ A₀]

def block (w : ℕ → ℝ) (R : ℕ → A₀) (l : ℕ) := ∑ i ∈ Finset.range l, w i • R i

theorem add_site {w : ℕ → ℝ} {R : ℕ → A₀} {n : ℕ}
    (h : ∀ i, i+1 < n → R i*R n + R n*R i = 0) :
    block w R n * R n + R n * block w R n =
    ∑ i ∈ Finset.range n, if i+1 = n then w i • (R i*R n + R n*R i) else 0 := by
  simp only [block,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_mul_assoc,mul_smul_comm,← smul_add]
  split
  · rfl
  · rw [h i (by have := Finset.mem_range.mp hi;omega),smul_zero]

def diagonal (w : ℕ → ℝ) (R : ℕ → A₀) (i : ℕ) := (w i ^ 2) • (R i*R i)
def pair (w : ℕ → ℝ) (R : ℕ → A₀) (i : ℕ) :=
  (w i*w (i+1)) • (R i*R (i+1) + R (i+1)*R i)

theorem expand {w : ℕ → ℝ} {R : ℕ → A₀} {n : ℕ}
    (h : ∀ i j, i+1 < j → j < n → R i*R j + R j*R i = 0) :
    block w R n * block w R n =
      (∑ i ∈ Finset.range n, diagonal w R i) + ∑ i ∈ Finset.range (n-1), pair w R i := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    have e : block w R (n+1) = block w R n + w n • R n := Finset.sum_range_succ ..
    have z := add_site (w:=w) (R:=R) (n:=n) (fun i g => h i n g (by omega))
    have v : block w R (n+1) * block w R (n+1) =
        block w R n * block w R n + diagonal w R n +
        w n • (block w R n * R n + R n * block w R n) := by
      rw [e,add_mul,mul_add,mul_add,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
        smul_mul_assoc,smul_smul,smul_add,diagonal,pow_two]
      abel
    rw [v,ih (fun i j a b => h i j a (by omega)),z,Finset.sum_range_succ _ n]
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_eq_single_of_mem (f:=fun i => if i+1=n+1 then
          w i • (R i*R (n+1)+R (n+1)*R i) else (0:A₀)) n (Finset.mem_range.mpr (by omega)),if_pos rfl,
        smul_smul,mul_comm (w (n+1)),show n+1+1-1=n+1 from rfl,Finset.sum_range_succ (pair w R)]
      · simp only [pair,Nat.add_sub_cancel]; abel
      · intro i _ hi
        rw [if_neg (by omega)]


variable {L : ℕ}

def blend (L : ℕ) (c : ℕ → ℝ) (x : Register N) :=
  ∑ i ∈ Finset.range L, c i • (shift N).t i x

def unitSq (N : ℕ) [NeZero N] (s : ℝ) := r N s 0 * r N s 0
def cross (N : ℕ) [NeZero N] (s : ℝ) := (2:ℝ) • h N s - unitSq N s

def diagWt (L i : ℕ) := (w L i)^2
def pairWt (L i : ℕ) := w L i * w L (i+1)

def testSq (N : ℕ) [NeZero N] (s : ℝ) (L : ℕ) :=
  blend L (diagWt L) (unitSq N s) + blend L (pairWt L) (cross N s)

def localH (N : ℕ) [NeZero N] (s : ℝ) (L : ℕ) :=
  (2*Bsum L)⁻¹ • (testSq N s L - (A L-Bsum L) • unitSq N s)

theorem apart (i j : ℕ) (p : i+1 < j) (q : j+1 < N) :
    r N s i * r N s j + r N s j * r N s i = 0 := by
  have e := congrArg ((shift N).t i) (r_far s (j-i) (by omega) (by omega : j-i+1 < N))
  simpa only [map_add,map_mul,tr,add_zero,show (i:ℤ)+↑(j-i:ℕ)=j by omega,map_zero] using e

theorem cross_eq (hN : 2 < N) (s : ℝ) :
    cross N s = r N s 0 * r N s 1 + r N s 1 * r N s 0 := by
  rw [cross,unitSq,← h_eq hN,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
  abel

theorem sq_eq (hN : 2 < N) (hL : L < N) (s : ℝ) :
    let u := block (w L) (fun i => r N s i) L
    u*u = testSq N s L := by
  let R := fun i : ℕ => r N s i
  have p (i j : ℕ) (v : i+1 < j) (u : j < L) :
      R i*R j + R j*R i = 0 := apart i j v (by omega)
  have t : (∑ i ∈ Finset.range (L-1), pair (w L) R i) = ∑ i ∈ Finset.range L, pair (w L) R i := by
    cases L with
    | zero => rfl
    | succ k => rw [Finset.sum_range_succ _ k]; simp [pair,end_zero]
  dsimp only
  rw [expand p,t,testSq,blend,blend,unitSq,cross_eq hN]
  simp only [diagonal,diagWt,R,map_mul,tr,add_zero,pair,pairWt,map_add,Nat.cast_succ]

theorem test_nonneg (hN : 2 < N) (hL : L < N) (s : ℝ) :
    0 ≤ testSq N s L := by
  let u := block (w L) (fun i => r N s i) L
  have e : star u = u := by simp [u,block,star_sum,rself (show 1 < N by omega)]
  exact (star_mul_self_nonneg u).trans_eq ((congrArg (· * u) e).trans (sq_eq hN hL s))

theorem blend_total (L : ℕ) (c : ℕ → ℝ) (x : Register N) :
    (shift N).S (blend L c x) = (∑ i ∈ Finset.range L, c i) • (shift N).S x := by
  rw [blend,Finset.sum_smul]
  have e (v : ℕ → Register N) :
      (shift N).S (∑ i ∈ Finset.range L, v i) = ∑ i ∈ Finset.range L, (shift N).S (v i) := by
    simp only [Shift.S,map_sum]
    exact Finset.sum_comm
  rw [e]
  simp only [Shift.S_real,Shift.S_t]

theorem local_total (hL : 2 ≤ L) (s : ℝ) :
    (shift N).S (localH N s L) = H N s := by
  rw [localH,testSq,Shift.S_real,Shift.S_sub,Shift.S_add,blend_total,blend_total,Shift.S_real,
    cross,Shift.S_sub,Shift.S_real,H]
  change (2*Bsum L)⁻¹ • (A L • (shift N).S (unitSq N s) +
    Bsum L • ((2:ℝ) • (shift N).S (h N s) - (shift N).S (unitSq N s)) -
      (A L - Bsum L) • (shift N).S (unitSq N s)) = _
  have p := (bounds hL).1
  apply (inv_smul_eq_iff₀ (by positivity : 2*Bsum L ≠ 0)).mpr
  module

end Taper

end JW

end
end Theory.KitaevStrict

