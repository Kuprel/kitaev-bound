import Kitaev.Upper.Invariance

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Band
namespace JW
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### Supersymmetry forces one common energy on the two-dimensional block -/

section Scalar
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {e y d x : A}

theorem scalar_positive (he : IsStarProjection e) (ne : e ≠ 0)
    (single : ∀ u : A, ∃ z : ℂ, e*u*e = z • e)
    (h : 0 ≤ y) (t : e*y*e = y) : y = ‖y‖ • e := by
  obtain ⟨z,hz⟩ := single y
  rw [t] at hz
  have a := congrArg star hz
  rw [(IsSelfAdjoint.of_nonneg h).star_eq, star_smul,ps he,hz] at a
  have w : star z = z := smul_left_injective ℂ ne a.symm
  obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp w
  rw [Complex.coe_smul] at hz
  have r0 : 0 ≤ r := by
    apply (smul_le_smul_iff_of_pos_right (lt_of_le_of_ne he.nonneg ne.symm)).mp
    rw [zero_smul,← hz]
    exact h
  rw [hz,norm_smul,norm_proj he ne,mul_one,Real.norm_eq_abs,abs_of_nonneg r0]

theorem odd_zero (h : x*d = -(d*x)) (a : e*d = e) (b : d*e = e) :
    e*x*e = 0 := by
  have v : e*x*e = -(e*x*e) := by
    calc
      _ = e*(x*d)*e := by rw [mul_assoc e (x*d),mul_assoc x,b,mul_assoc]
      _ = _ := by rw [h,mul_neg,neg_mul, ← mul_assoc e d,a]
  have u : (2:ℝ) • (e*x*e) = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp v.symm
  exact (smul_eq_zero.mp u).resolve_left (by norm_num)

end Scalar

def edge (N : ℕ) [NeZero N] (s : ℝ) := (p N).vac * odd N s * (q N).vac
def level (N : ℕ) [NeZero N] (s : ℝ) := (1/2:ℝ) * ‖edge N s‖^2

theorem level_nonneg : 0 ≤ level N s := by unfold level;positivity

theorem edge_adj (hN : 2 < N) (s : ℝ) :
    star (edge N s) = (q N).vac * odd N s * (p N).vac := by
  rw [edge,star_mul,star_mul,ps (q N).vP_all,ps (p N).vP_all,odd_sa hN,mul_assoc]

theorem odd_block (hN : 2 < N) (s : ℝ) :
    P N * odd N s * P N = edge N s + star (edge N s) := by
  have a : (p N).vac * odd N s * (p N).vac = 0 :=
    odd_zero (odd_parity hN s) PiP.2 PiP.1
  have b : (q N).vac * odd N s * (q N).vac = 0 :=
    odd_zero (d := -parityOp N) (by rw [mul_neg,odd_parity hN,neg_mul])
      (by rw [mul_neg,PiQ.2,neg_neg]) (by rw [neg_mul,PiQ.1,neg_neg])
  rw [edge_adj hN,edge,P,add_mul,add_mul,mul_add,mul_add,a,b,zero_add,add_zero,add_comm]

theorem edge_left (s : ℝ) : (p N).vac * edge N s = edge N s := by
  rw [edge,← mul_assoc,← mul_assoc,pm (p N).vP_all]

theorem edge_right (s : ℝ) : edge N s * (q N).vac = edge N s := by
  rw [edge,mul_assoc,pm (q N).vP_all]

theorem edge_nil (s : ℝ) : edge N s * edge N s = 0 := by
  calc
    _ = edge N s * (q N).vac * ((p N).vac * edge N s) := by rw [edge_left,edge_right]
    _ = 0 := by rw [← mul_assoc,mul_assoc _ (q N).vac,tqp,mul_zero,zero_mul]

theorem vacua_square (hN : 2 < N) {v : Register N}
    (left : (p N).vac * v = v) (right : v * (q N).vac = v) :
    (v + star v) * (v + star v) = ‖v‖^2 • P N := by
  have a : v * star v = ‖v‖^2 • (p N).vac := by
    have g : star v * (p N).vac = star v := by
      simpa only [ps (p N).vP_all,star_mul] using! congrArg star left
    have t : (p N).vac * v = v := left
    rw [pow_two,← CStarRing.norm_self_mul_star]
    exact scalar_positive (p N).vP_all pne (system (show 1 < N by omega)).fz.single
      (mul_star_self_nonneg _) (by rw [← mul_assoc,t,mul_assoc,g])
  have b : star v * v = ‖v‖^2 • (q N).vac := by
    have g : (q N).vac * star v = star v := by
      simpa only [ps (q N).vP_all,star_mul] using! congrArg star right
    have t : v * (q N).vac = v := right
    rw [pow_two,← CStarRing.norm_star_mul_self]
    exact scalar_positive (q N).vP_all qne (system (show 1 < N by omega)).fx.single
      (star_mul_self_nonneg _) (by rw [← mul_assoc,g,mul_assoc,t])
  have z : v*v=0 := by
    calc
      _ = v * (q N).vac * ((p N).vac * v) := by rw [left,right]
      _ = 0 := by rw [← mul_assoc,mul_assoc _ (q N).vac,tqp,mul_zero,zero_mul]
  change (v+star v)*(v+star v) = ‖v‖^2 • P N
  rw [add_mul,mul_add,mul_add,z,← star_mul,z,star_zero,zero_add,add_zero,a,b,P,smul_add,add_comm]

theorem edge_sq (hN : 2 < N) (s : ℝ) :
    (edge N s + star (edge N s)) * (edge N s + star (edge N s)) =
      ‖edge N s‖^2 • P N :=
  vacua_square hN (edge_left s) (edge_right s)

theorem level_eq (hN : 2 < N) (h : Good N s) :
    moved N s * P N = level N s • P N := by
  have hp := proj (show 1 < N by omega)
  have c : Commute (P N) (odd N s) := separated_commute hp (moved_sa hN _) h.2 h.1
    (odd_sa hN _) (odd_comm hN _)
  have a : odd N s*P N = edge N s + star (edge N s) := by
    rw [← odd_block hN,c.eq, mul_assoc,pm hp]
  rw [moved_sq hN,smul_mul_assoc,show odd N s * odd N s * P N =
    odd N s * P N * (odd N s * P N) by
      rw [← mul_assoc,mul_assoc _ (P N) (odd N s),c.eq,← mul_assoc,mul_assoc _ (P N) (P N),pm hp],
    a,edge_sq hN,smul_smul,level]

end JW

end
end Theory.KitaevStrict
