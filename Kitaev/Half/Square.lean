import Kitaev.Half.OpenChain
import Kitaev.Half.Translation

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### The square of a sum of nearest-neighbor odd terms -/

namespace Shift
variable {A : Type*} [CStarAlgebra A] {N : ℕ} (T : Shift N A)

theorem S_mul (x y : A) (h : ∀ i, T.t i y = y) : T.S (x*y) = T.S x * y := by
  simp [S, Finset.sum_mul,h]

theorem mul_S (x y : A) (h : ∀ i, T.t i x = x) : T.S (x*y) = x * T.S y := by
  simp [S, Finset.mul_sum,h]

theorem S_star (x : A) : star (T.S x) = T.S (star x) := by simp [S,star_sum,map_star]

theorem S_sq (hN : 2 < N) (x : A)
    (far : ∀ j : ℕ, 1 < j → j+1 < N → x*T.t j x + T.t j x*x = 0) :
    T.S x * T.S x = T.S (x*x+(x*T.t 1 x + T.t 1 x*x)) := by
  let f (i : ℤ) := x*T.t i x + T.t i x*x
  have t : ∑ j ∈ Finset.range N, f j = ∑ j ∈ ({0,1,N-1} : Finset ℕ), f j := by
    symm
    refine Finset.sum_subset (by
      intro i hi; simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rw [Finset.mem_range]; omega) ?_
    intro j hj h
    rw [Finset.mem_range] at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    exact far j (by omega) (by omega)
  have eq : T.t 1 (f (N-1 : ℕ)) = f 1 := by
    unfold f
    rw [map_add,map_mul,map_mul,T.add, show (1:ℤ)+(↑(N-1:ℕ) : ℤ)=N by omega,T.tn,add_comm]
  have z : T.S (f (N-1 : ℕ)) = T.S (f 1) := by rw [← T.S_t 1 (f _),eq]
  rw [Finset.sum_insert (by simp;omega),Finset.sum_insert (by simp;omega),
    Finset.sum_singleton,Nat.cast_zero,Nat.cast_one] at t
  have e : x*T.S x + T.S x*x = f 0+(f 1+f (N-1 : ℕ)) := by
    rw [S, Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    exact t
  have b := congrArg T.S e
  rw [T.S_add,T.S_mul _ _ (fun i => T.t_S i x), T.mul_S _ _ (fun i => T.t_S i x),
    T.S_add, T.S_add (f 1),z,show f 0 = x*x+x*x by simp [f],T.S_add] at b
  rw [T.S_add]
  apply (smul_right_injective A (show (2:ℝ) ≠ 0 by norm_num))
  dsimp only
  rw [two_smul,b,two_smul]
  unfold f
  abel

end Shift

namespace JW

variable {N : ℕ} [NeZero N]

def a (N : ℕ) [NeZero N] (s : ℝ) (i : ℤ) :=
  1 - (p N).e i + s • (1 : Register N)

def r (N : ℕ) [NeZero N] (s : ℝ) (i : ℤ) := a N s i * B N (i+1)
def R (N : ℕ) [NeZero N] (s : ℝ) := (shift N).S (r N s 0)
def h (N : ℕ) [NeZero N] (s : ℝ) :=
  (1-(p N).e 0)*(1-(q N).e 1) +
    s • ((1-(p N).e 0)+(1-(q N).e 1)-(1/2:ℝ) • (1 : Register N)) +
    (s^2/2) • (1 : Register N)
def H (N : ℕ) [NeZero N] (s : ℝ) := (shift N).S (h N s)

@[simp] theorem ta (s : ℝ) (i j : ℤ) : (shift N).t i (a N s j) = a N s (i+j) := by
  simp [a,Cells.shift]

@[simp] theorem tr (s : ℝ) (i j : ℤ) : (shift N).t i (r N s j) = r N s (i+j) := by
  simp [r,add_assoc]

theorem Ba {i j : ℤ} (h : ¬Int.ModEq N i j) (s : ℝ) : Commute (B N i) (a N s j) := by
  have u : Commute (B N i) (Z N j) := B_test (by simpa) _
  exact (negR (((Commute.one_right _).add_right u).smul_right _)).add_right
    ((Commute.one_right _).smul_right _)

theorem ap (i j : ℤ) (s : ℝ) : Commute (a N s i) (a N s j) :=
  ((negLR ((p N).com i j)).add_left
    ((Commute.one_left _).smul_left _)).add_right ((Commute.one_right _).smul_right _)

theorem aself (i : ℤ) (s : ℝ) : star (a N s i) = a N s i := by
  simp [a, ps ((p N).proj i)]

theorem rself (hN : 1 < N) (i : ℤ) (s : ℝ) : star (r N s i) = r N s i := by
  rw [r,star_mul,Bs,aself,(Ba (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) s).eq]

theorem r_far (s : ℝ) (j : ℕ) (hj : 1 < j) (hk : j+1 < N) :
    r N s 0 * (shift N).t j (r N s 0) + (shift N).t j (r N s 0) * r N s 0 = 0 := by
  have g : Commute (B N 1) (a N s j) := Ba (mod_ne (by omega) (by omega)) _
  have t : Commute (B N (j+1)) (a N s 0) := Ba
    (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) _
  have k : B N 1 * B N (j+1) = -(B N (j+1) * B N 1) := BB (mod_ne (by omega) (by omega))
  rw [tr,add_zero,r,r,zero_add,← mul_assoc,mul_assoc _ (B N 1),g.eq,
    ← mul_assoc (a N s 0), (ap 0 j s).eq, mul_assoc _ (B N 1),k,mul_neg,
    ← mul_assoc _ (a N s 0) (B N 1), mul_assoc _ (B N (j+1)) (a N s 0),
    t.eq,← mul_assoc (a N s j) (a N s 0), mul_assoc _ (B N (j+1)),neg_add_cancel]

theorem r_sq (hN : 1 < N) (s : ℝ) (i : ℤ) :
    r N s i * r N s i =
    (1-(p N).e i) + (2*s) • (1-(p N).e i) + s^2 • (1 : Register N) := by
  have g : Commute (B N (i+1)) (a N s i) := Ba
    (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) _
  rw [r, ← mul_assoc, mul_assoc _ (B N (i+1)),g.eq,mul_assoc,mul_assoc,Bsq,mul_one,a,
    add_mul,mul_add,mul_add,pm ((p N).proj i).one_sub, smul_mul_smul_comm,
    smul_mul_assoc,mul_smul_comm,mul_one,one_mul,mul_one]
  module

theorem a_step (s : ℝ) (i : ℤ) :
    (B N i * a N s i - a N s i * B N i) * B N (i+1) = -X N i := by
  have f : B N i * Z N i = -(Z N i * B N i) := by simpa [Z] using (B_anti (N := N) 0 i Complex.I)
  have v : B N i * a N s i - a N s i * B N i = -(B N i * Z N i) := by
    change B N i * (1-plusP (Z N i)+s • (1:Register N)) -
      (1-plusP (Z N i)+s • (1:Register N)) * B N i = _
    simp only [plusP,add_mul,mul_add,mul_sub,sub_mul,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,f]
    module
  rw [v,Z,test,add_zero,mul_smul_comm, ← mul_assoc,Bsq,one_mul,neg_mul,smul_mul_assoc,
    CB,smul_neg,X,test,neg_smul]

theorem r_next (hN : 2 < N) (s : ℝ) :
    r N s 0 * r N s 1 + r N s 1 * r N s 0 = -(a N s 0 * X N 1) := by
  have t : Commute (B N (1+1)) (a N s 0) := Ba
    (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) _
  have k : B N (1+1) * B N 1 = -(B N 1 * B N (1+1)) :=
    BB (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm)
  have e : r N s 1 * r N s 0 = -(a N s 0 * (a N s 1 * B N 1 * B N (1+1))) := by
    rw [r,r,zero_add,← mul_assoc,mul_assoc _ (B N (1+1)),t.eq,← mul_assoc,
      (ap 1 0 s).eq,mul_assoc _ (B N (1+1)),k,mul_neg,mul_assoc,mul_assoc]
  rw [e,r,r,zero_add,mul_assoc,← mul_assoc (B N 1), ← sub_eq_add_neg, ← mul_sub,← sub_mul,
    a_step,mul_neg]

theorem h_eq (hN : 2 < N) (s : ℝ) :
    (1/2:ℝ) • (r N s 0*r N s 0 + (r N s 0 * r N s 1 + r N s 1 * r N s 0)) = h N s := by
  rw [r_sq (by omega),r_next hN,a,h]
  have g : 1-(q N).e 1 = (1/2:ℝ) • ((1:Register N)-X N 1) := by
    change 1-plusP (X N 1) = _
    rw [plusP]; module
  rw [g,mul_smul_comm,mul_sub,mul_one,add_mul,smul_mul_assoc,one_mul]
  module

theorem square (hN : 2 < N) (s : ℝ) : (1/2:ℝ) • (R N s * R N s) = H N s := by
  rw [R,H,(shift N).S_sq hN _ (r_far s), ← Shift.S_real,tr,add_zero,h_eq hN]

theorem Rself (hN : 2 < N) (s : ℝ) : star (R N s) = R N s := by
  rw [R,Shift.S_star,rself (by omega)]

theorem Hpos (hN : 2 < N) (s : ℝ) : 0 ≤ H N s := by
  rw [← square hN]
  exact smul_nonneg (by norm_num) (by simpa [Rself hN] using star_mul_self_nonneg (R N s))

theorem Hself (hN : 2 < N) (s : ℝ) : IsSelfAdjoint (H N s) :=
  .of_nonneg (Hpos hN s)

end JW

end
end Theory.KitaevStrict
