import Kitaev.Stages.RowCheck

/-!
# A row sum bound for a positive local operator

The norm obtained by adding the absolute coefficients of a polynomial
loses the cancellations between the boundary term and the raw stencil.
Use the same table as for positivity to bound the norm after cancellation.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevBound KitaevLimit Real MeasureTheory KitaevPacking KitaevCheck Finset

set_option autoImplicit false
noncomputable section

def rowTotal (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rowTotal f n + (f n).natAbs

def boundedRow (d c : ℕ) (M : Pin.Table) (i : ℕ) := decide (rowTotal (M i) d ≤ c)

theorem rowTotal_eq (f : ℕ → ℤ) (d : ℕ) :
    (rowTotal f d : ℝ) = ∑ j ∈ range d, |(f j:ℝ)| := by
  induction d with
  | zero => simp [rowTotal]
  | succ d ih =>
    rw [rowTotal,Nat.cast_add,ih,sum_range_succ,← Int.cast_natCast (f d).natAbs,
      Int.natCast_natAbs,Int.cast_abs]

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
-- pointwise bound
private theorem off_pair (x y : Register N) (t : ℝ) :
    t • (star x*y) + t • (star y*x) ≤ |t| • (star x*x) + |t| • (star y*y) := by
  apply sub_nonneg.mp
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    apply (smul_nonneg h (star_mul_self_nonneg (x-y))).trans_eq
    simp only [star_sub,mul_sub,sub_mul,smul_sub]
    abel
  · rw [abs_of_nonpos h]
    apply (smul_nonneg (neg_nonneg.mpr h) (star_mul_self_nonneg (x+y))).trans_eq
    simp only [star_add,mul_add,add_mul,smul_add,neg_smul]
    abel

omit [NeZero N] in
private theorem form_upper {d c : ℕ} (M : Pin.Table)
    (symm : ∀ i < d, ∀ j < d, M i j = M j i)
    (small : every (boundedRow d c M) d = true) (x : ℕ → Register N) :
    Pin.form d M x ≤ (c:ℝ) • ∑ i ∈ range d, star (x i)*x i := by
  let h (i j : ℕ) := (M i j:ℝ) • (star (x i)*x j)
  let f (i j : ℕ) := |(M i j:ℝ)| • (star (x i)*x i)
  have a : ∑ i ∈ range d, ∑ j ∈ range d, (h i j + h j i) ≤
      ∑ i ∈ range d, ∑ j ∈ range d, (f i j + f j i) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    simp only [h,f,symm j (mem_range.mp hj) i (mem_range.mp hi)]
    exact off_pair _ _ _
  simp only [sum_add_distrib] at a
  rw [sum_comm (f:=fun i j => h j i),sum_comm (f:=fun i j => f j i),
    ← two_smul ℝ,← two_smul ℝ] at a
  have b : Pin.form d M x ≤ ∑ i ∈ range d, ∑ j ∈ range d, f i j :=
    le_of_smul_le_smul_left a (by norm_num : (0:ℝ)<2)
  rw [smul_sum]
  refine b.trans (sum_le_sum fun i hi => ?_)
  have v := every_eq.mp small i (mem_range.mp hi)
  have z : rowTotal (M i) d ≤ c := of_decide_eq_true v
  simp only [f,← Finset.sum_smul,← rowTotal_eq]
  exact smul_le_smul_of_nonneg_right (by exact_mod_cast z) (star_mul_self_nonneg _)

theorem local_norm {x : Formula} {n c : ℕ} {M : Pin.Table} {G : Rows}
    (hN : n ≤ N) (hw : x.width ≤ n) (hm : x.mass ≤ 2^61)
    (d : 2^n ≤ 2048) (ok : every (x.agrees n M) (2^n) = true)
    (gram : Pin.Direct.check (2^n) M G = true)
    (small : every (boundedRow (2^n) c M) (2^n) = true) : ‖x.op N 0‖ ≤ (c:ℝ) := by
  have symm (i : ℕ) (hi : i < 2^n) (j : ℕ) (hj : j < 2^n) : M i j = M j i := by
    have t := square_eq.mp gram i hi j hj
    simp only [Pin.Direct.cell,Bool.and_eq_true,beq_iff_eq] at t
    exact t.1.2
  have v := form_upper M symm small (vec N n)
  have e : Pin.form (2^n) M (vec N n) = x.op N 0 := by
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
  rw [parse,e] at v
  exact (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity : 0 ≤ (c:ℝ))
    (positive hN hw hm d ok gram)).mpr (by rw [Algebra.algebraMap_eq_smul_one];exact v)

end
end Theory.KitaevStrict.JW.Stages.Rotor.Formula
