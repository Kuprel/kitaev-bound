import Kitaev.Stages.Formula

/-!
# Exact matrix and positivity tests for a local polynomial

Testing against one integer column is enough when each matrix entry
has a certified bound. Uniqueness of the signed digits recovers every
coefficient. The Gram test is the one used for the pinned intervals,
with a dummy coordinate added at the beginning.

-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
open Finset
variable {N : ℕ} [NeZero N]

open KitaevPacking KitaevCheck
namespace Formula

def place (j : ℕ) : ℤ := (2^64)^j

theorem place_next (j : ℕ) : place (j+1) = 2^64*place j := pow_succ' _ _

theorem recover {d : ℕ} {f : ℕ → ℤ} (h : ∀ j < d, |f j| < 2^64)
    (e : ∑ j ∈ range d, f j*place j = 0) : ∀ j < d, f j = 0 := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ'] at e
    simp only [place_next,show place 0=1 by rfl,mul_one,
      mul_left_comm (f _) ((2:ℤ)^64),← mul_sum] at e
    have a : (2:ℤ)^64 ∣ f 0 := by
      refine ⟨-(∑ j ∈ range d, f (j+1)*place j),?_⟩
      rw [mul_neg];exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans e)
    have b := abs_lt.mp (h 0 (by omega))
    have y : f 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs a (by norm_num at b ⊢;omega)
    rw [y,add_zero,mul_eq_zero] at e
    have t := ih (f:=fun j => f (j+1)) (fun j hj => h (j+1) (by omega))
      (e.resolve_left (by norm_num))
    rintro (_|j) hj
    · exact y
    exact t j (by omega)

def pack (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => pack v k + v k * place k

theorem pack_eq (v : ℕ → ℤ) (d : ℕ) :
    pack v d = ∑ j ∈ range d, v j*place j := by
  induction d <;> simp_all [pack,sum_range_succ]

def pad (M : Pin.Table) (i j : ℕ) :=
  if i=0 ∨ j=0 then 0 else M (i-1) (j-1)

omit [NeZero N] in
theorem positive_form {M : Pin.Table} {G : Rows} {d : ℕ} (hu : d+1 ≤ 2048)
    (h : Pin.check (d+1) (pad M) G = true) (x : ℕ → Register N) :
    0 ≤ Pin.form d M x := by
  have y := Pin.checked (by omega) hu h (fun i => x (i-1))
  simpa [Pin.form,pad,sum_range_succ'] using y

def agrees (x : Formula) (n : ℕ) (M : Pin.Table) (i : ℕ) : Bool :=
  every (fun j => decide (|(M i j)| ≤ 2^61)) (2^n) &&
  (x.run n 0 place i == pack (M i) (2^n))

theorem read {x : Formula} {n i : ℕ} {M : Pin.Table}
    (hm : x.mass ≤ 2^61) (hi : i < 2^n) (ok : x.agrees n M i = true) :
    ∀ j < 2^n, x.matrix n 0 i j = M i j := by
  simp only [agrees,Bool.and_eq_true,every_eq,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨m,e⟩ := ok
  rw [x.run_eq _ hi,pack_eq] at e
  have u (j : ℕ) (hj : j < 2^n) : |x.matrix n 0 i j - M i j| < 2^64 := by
    have a := (x.matrix_abs (n:=n) (a:=0) (i:=i) j).trans hm
    have b := m j hj
    exact (abs_sub ..).trans_lt (by linarith)
  have g := recover (d:=2^n) (f:=fun j => x.matrix n 0 i j - M i j) u
    (by simp only [sub_mul,sum_sub_distrib,e,sub_self])
  exact fun j hj => sub_eq_zero.mp (g j hj)

theorem positive {x : Formula} {n : ℕ} {M : Pin.Table} {G : Rows}
    (hN : n ≤ N) (hw : x.width ≤ n) (hm : x.mass ≤ 2^61)
    (d : 2^n+1 ≤ 2048)
    (ok : every (x.agrees n M) (2^n) = true)
    (gram : Pin.check (2^n+1) (pad M) G = true) : 0 ≤ x.op N 0 := by
  apply (positive_form d gram (vec N n)).trans_eq
  calc
    _ = ∑ i ∈ range (2^n), (star (vec N n i)*vec N n i) * x.op N 0 := by
      apply sum_congr rfl
      intro i hi
      rw [mul_assoc,x.vec_op hN (by omega) (mem_range.mp hi),mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [read hm (mem_range.mp hi) (every_eq.mp ok i (mem_range.mp hi)) j (mem_range.mp hj),
        mul_smul_comm,Int.cast_smul_eq_zsmul]
    _ = _ := by rw [← sum_mul,parse,one_mul]
end Formula

end Rotor

end
end Theory.KitaevStrict.JW.Stages
