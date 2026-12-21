import Kitaev.Stages.Stencil
import Kitaev.Upper.Normalization

/-!
# A skew four-site rotation with an exact norm certificate
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
noncomputable section
namespace Rotor
variable {N : ℕ} [NeZero N]

namespace Formula

theorem parity (x : Formula) (a : ℕ) (p : x.homogeneous = true) :
    parityOp N*x.op N a = x.degree • (x.op N a*parityOp N) := by
  induction x generalizing a with
  | one => simp [degree,op]
  | z j => rw [degree,one_smul,op];exact (PiZ _).eq
  | b j => rw [degree,neg_smul,one_smul,op,PiB,neg_neg]
  | add x y u v =>
    simp only [homogeneous,Bool.and_eq_true,beq_iff_eq] at p
    rw [op,mul_add,u _ p.1.1,v _ p.1.2,add_mul,degree,smul_add,p.2]
  | mul x y u v =>
    simp only [homogeneous,Bool.and_eq_true] at p
    rw [op,← mul_assoc,u _ p.1,smul_mul_assoc,mul_assoc,v _ p.2,mul_smul_comm,
      smul_smul,degree,mul_comm y.degree,mul_assoc]
  | scale k x u => rw [op,mul_smul_comm,u _ p,smul_mul_assoc,degree,smul_comm k]
  | move l x u => exact u _ p

open KitaevPacking KitaevCheck Finset

def reverseOp : Formula → Formula
  | one => one
  | b i => b i
  | z i => z i
  | add x y => add x.reverseOp y.reverseOp
  | mul x y => mul y.reverseOp x.reverseOp
  | scale j x => scale j x.reverseOp
  | move j x => move j x.reverseOp

theorem reverse_op (x : Formula) (a : ℕ) : x.reverseOp.op N a = star (x.op N a) := by
  induction x generalizing a <;> simp [reverseOp,op,Bs,Zs, *]
  exact (Int.cast_commute _ _).eq

theorem vanishes {x : Formula} {n : ℕ}
    (hN : n ≤ N) (hw : x.width ≤ n) (hm : x.mass ≤ 2^61)
    (ok : every (x.agrees n (fun _ _ => 0)) (2^n) = true) : x.op N 0 = 0 := by
  have z (i : ℕ) (hi : i < 2^n) : vec N n i * x.op N 0 = 0 := by
    rw [x.vec_op hN (by omega) hi]
    refine sum_eq_zero fun j hj => ?_
    rw [read hm hi (every_eq.mp ok i hi) j (mem_range.mp hj),zero_smul]
  calc
    _ = (∑ i ∈ range (2^n), star (vec N n i)*vec N n i) * x.op N 0 := by rw [parse,one_mul]
    _ = 0 := by
      rw [sum_mul]
      refine sum_eq_zero fun i hi => ?_
      rw [mul_assoc,z _ (mem_range.mp hi),mul_zero]

def skewTest := add (reverseOp generator) generator

theorem generator_skew (hN : 4 ≤ N) : star (generator.op N 0) = -generator.op N 0 := by
  have a := vanishes (x:=skewTest) hN (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  rw [skewTest,op,reverse_op] at a
  exact eq_neg_of_add_eq_zero_left a

def sizeTest := add (scale 510760000 one) (scale 1000000 (mul generator generator))

private def sizeTable : Rows :=
  by_elab
    return Data.rows #[147573952836091772929,
      147573954671099772930,
      147573954671099772932,
      147573952836091772936,
      147573954671099772944,
      147573952836091772960,
      147573952836091772992,
      147573954671099773056,
      147573954671099773184,
      147573952836091773440,
      147573952836091773952,
      147573954671099774976,
      147573952836091777024,
      147573954671099781120,
      147573954671099789312,
      147573952836091805696]

private def sizeGram : Rows :=
  by_elab
    return Data.rows #[147586660484802347009,
      147610886062860140546,
      147610886062860140548,
      147586660484802347016,
      147610886062860140560,
      147586660484802347040,
      147586660484802347072,
      147610886062860140672,
      147610886062860140800,
      147586660484802347520,
      147586660484802348032,
      147610886062860142592,
      147586660484802351104,
      147610886062860148736,
      147610886062860156928,
      147586660484802379776]

private theorem sizeTest_pos (hN : 4 ≤ N) : 0 ≤ sizeTest.op N 0 :=
  positive (M:=sizeTable.entry) (G:=sizeGram) hN (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem generator_norm (hN : 4 ≤ N) : ‖generator.op N 0‖ ≤ 113/5 := by
  let y := generator.op N 0
  have h : 0 ≤ (510760000:ℝ) • (1:Register N) + (1000000:ℝ) • (y*y) := by
    have t := sizeTest_pos hN
    norm_num only [sizeTest,op,← Int.cast_smul_eq_zsmul ℝ,Int.cast_ofNat] at t
    exact t
  have f : star y * y ≤ ((113/5:ℝ)^2) • (1:Register N) := by
    apply le_of_smul_le_smul_left _ (show (0:ℝ) < 1000000 by norm_num)
    rw [show star y = -y from generator_skew hN,neg_mul,smul_neg,smul_smul,
      show (1000000:ℝ) * (113/5)^2 = 510760000 by norm_num]
    exact neg_le_iff_add_nonneg.mpr h
  have b := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg (113/5:ℝ))
      (star_mul_self_nonneg y)).mpr
    (by rw [Algebra.algebraMap_eq_smul_one];exact f)
  rw [CStarRing.norm_star_mul_self] at b
  change ‖y‖ ≤ 113/5
  nlinarith

theorem generator_properties :
    generator.width ≤ 4 ∧ generator.homogeneous = true ∧ generator.degree = 1 := by
  decide +kernel

end Formula
end Rotor
end
end Theory.KitaevStrict.JW.Stages
