import Kitaev.Upper.Picard

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### The transported Hamiltonian and supercharge -/

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ}

def skew (N : ℕ) [NeZero N] (s : ℝ) := Complex.I • generator N s
def U (N : ℕ) [NeZero N] := Ordered.solve (skew N)
def moved (N : ℕ) [NeZero N] (s : ℝ) := adj (U N s) (H N s)
def odd (N : ℕ) [NeZero N] (s : ℝ) := adj (U N s) (R N s)
def tangent (N : ℕ) [NeZero N] (s : ℝ) := adj (U N s) (totalV N)

theorem skew_cont (hN : 2 < N) : Continuous (skew N) :=
  (continuous_const (y := Complex.I)).smul (generator_cont hN)

theorem skew_bound (hN : 2 < N) (s : ℝ) :
    ‖skew N s‖ ≤ ‖totalV N‖ * timeScale * 64 := by
  rw [skew,norm_smul,Complex.norm_I,one_mul]
  exact drive_norm (Hself hN _) _

theorem path (hN : 2 < N) : Evolution (generator N) (U N) := by
  apply Evolution.of_deriv (Ordered.solve_zero (skew_cont hN) (skew_bound hN)) (generator_sa hN)
  intro s
  rw [← smul_mul_assoc]
  exact Ordered.solve_deriv (skew_cont hN) (skew_bound hN) _

theorem tU (hN : 2 < N) (s : ℝ) (j : ℤ) : (shift N).t j (U N s) = U N s :=
  Ordered.solve_fixed (skew_cont hN) (skew_bound hN) ((shift N).t j)
    (fun u => by rw [skew,map_smul,generator_t hN]) _

theorem PiU (hN : 2 < N) (s : ℝ) : Commute (parityOp N) (U N s) :=
  (path hN).conserved (generator_even hN) _

theorem translate_adj (hN : 2 < N) (s : ℝ) (x : Register N) :
    (shift N).S (adj (U N s) x) = adj (U N s) ((shift N).S x) := by
  rw [adj,Shift.S_mul _ _ _ (tU hN s),Shift.mul_S _ _ _ (by intro i; rw [map_star,tU hN])]
  rfl

theorem moved_deriv (hN : 2 < N) (s : ℝ) :
    HasDerivAt (moved N) (low (moved N s) (tangent N s) + (s*N) • (1:Register N)) s := by
  have e := path hN
  have a := e.derivative (H_deriv s)
  rw [add_right_comm, generator,drive_identity (Hself hN _), adj_add, low_adj (Hself hN _) (e.unit _),
    adj_smul, adj_fixed (e.unit _) (Commute.one_left _)] at a
  exact a

theorem moved_sq (hN : 2 < N) (s : ℝ) :
    moved N s = (1/2:ℝ) • (odd N s * odd N s) := by
  rw [moved,← square hN,adj_smul,adj_mul ((path hN).unit _)]
  rfl

theorem moved_init (hN : 2 < N) : moved N 0 = H N 0 := by rw [moved,(path hN).init,adj_id]

theorem moved_sa (hN : 2 < N) (s : ℝ) : IsSelfAdjoint (moved N s) :=
  adj_sa _ (Hself hN _)

theorem odd_sa (hN : 2 < N) (s : ℝ) : star (odd N s) = odd N s := by
  rw [odd,adj_star,Rself hN]

theorem moved_pos (hN : 2 < N) (s : ℝ) : 0 ≤ moved N s := by
  rw [moved_sq hN]
  exact smul_nonneg (by norm_num) (by simpa only [odd_sa hN] using star_mul_self_nonneg (odd N s))

theorem moved_cont (hN : 2 < N) : Continuous (moved N) :=
  continuous_iff_continuousAt.mpr fun s => (moved_deriv hN s).continuousAt

theorem odd_comm (hN : 2 < N) (s : ℝ) : Commute (odd N s) (moved N s) := by
  rw [moved_sq hN]
  exact ((Commute.refl _).mul_right (Commute.refl _)).smul_right _

theorem odd_parity (hN : 2 < N) (s : ℝ) :
    odd N s * parityOp N = -(parityOp N * odd N s) := by
  have a := congrArg (adj (U N s)) (PiR (N := N) s)
  have b : ∀ x, adj (U N s) (-x) = -adj (U N s) x := by intro x; simp [adj]
  rw [b,adj_mul ((path hN).unit _),adj_mul ((path hN).unit _),
    adj_fixed ((path hN).unit _) (PiU hN _)] at a
  exact a

/-- Uniform growth bound for the weighted norm along the parameter path. -/
def expansion : ℝ := 3^25

theorem exp_budget {s : ℝ} (hv : speed*s ≤ 25) : Real.exp (speed*s) ≤ expansion := by
  apply (Real.exp_le_exp.mpr hv).trans
  rw [show (25:ℝ)=(↑(25:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 25

theorem transported (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hv : speed*s ≤ 25)
    {x : Register N} (hx : weight.Has x 4) :
    weight.Has (adj (U N s) x) (4*expansion) := by
  have t := propagate_adjoint speed_pos.le (path hN)
    (fun _ ht => generator_rate hN ⟨ht.1,ht.2.trans hs.2⟩) hx hs.1
  exact t.mono (by linarith [exp_budget hv])

theorem moved_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hv : speed*s ≤ 25)
    {x : Register N} (hx : Off 0 2 x) (nx : ‖x‖ ≤ 2) (m : ℕ) :
    tail m (adj (U N s) x) ≤ (4*expansion)/weight.w (m+1) := by
  rw [le_div_iff₀ (weight.pos _)]
  have a := (Weight.of_off weight hx nx).mono
    (show 2*weight.w 2 ≤ 4 by norm_num [weight,scale,reach])
  exact (transported hN hs hv a).2 m

end JW

end
end Theory.KitaevStrict
