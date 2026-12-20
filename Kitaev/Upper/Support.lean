import Kitaev.Upper.Distance

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Local operators and polynomial tails -/

namespace JW
variable {N : ℕ} [NeZero N] {m n k : ℕ} {i j : ℤ} {x y : Register N} {D : ℝ}

def Off (j : ℤ) (m : ℕ) (x : Register N) : Prop :=
  ∀ i g, Site N i g → m < rd N (j-i) → Commute g x

theorem Off.mono (h : Off j m x) (a : m ≤ n) : Off j n x :=
  fun i g hg hi => h i g hg (lt_of_le_of_lt a hi)

theorem Off.full (h : N ≤ m) : Off j m x :=
  fun i _ _ hi => False.elim (by have := rd_lt (N := N) (j-i); omega)

theorem Off.sub (h : Off j m x) (e : Off j m y) : Off j m (x-y) :=
  fun i g hg hi => (h i g hg hi).sub_right (e i g hg hi)

theorem Off.shift (j : ℤ) (h : Off 0 m x) : Off j m ((JW.shift N).t j x) := by
  intro i g hg hi
  have v := h (-j+i) _ (hg.shift (-j)) (by rw [show 0-(-j+i)=j-i by omega];exact hi)
  change g*_ = _*g
  simpa only [map_mul, Shift.add,add_neg_cancel,Shift.t0] using congrArg ((JW.shift N).t j) v.eq

theorem Off.near (h : Off 0 m x) (hN : 1 < N) (hn : m+1 ≤ n) :
    (system hN).Near (-n:ℤ) (2*n) x := by
  intro i hi
  have a (j : ℤ) (hj : i ≤ j) (hk : j ≤ i+1) : m < rd N (0-j) := by
    rw [zero_sub,rd_neg]
    by_contra! t
    obtain ⟨l,hl,ha⟩ := rd_repr N j
    exact hi ⟨l-(j-i),by omega, by omega,
      by simpa only [sub_sub_cancel] using hl.sub_right (j-i)⟩
  have b := h i _ (siteB _) (a i (by omega) (by omega))
  have c := h i _ (siteC _) (a i (by omega) (by omega))
  have d := h (i+1) _ (siteB _) (a _ (by omega) (by omega))
  refine ⟨?_,?_,c⟩
  · change Commute (plusP (Z N i)) x
    rw [Z,test,add_zero]
    exact ((Commute.one_left _).add_left ((b.mul_left c).smul_left _)).smul_left _
  · exact ((Commute.one_left _).add_left
      ((d.mul_left c).smul_left (-Complex.I))).smul_left (1/2:ℝ)

end JW

end
end Theory.KitaevStrict
