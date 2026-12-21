import Kitaev.Stages.Sides

/-!
# Moving the center to separate the two fronts

When a translate crosses one end, move the test interval away from that
end until its radius reaches M. Its opposite boundary then contributes
only the finite-ring error.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Side

variable {N : ℕ} [NeZero N] {M m n r : ℕ} {A B q : ℝ} {i j σ : ℤ} {x y : Register N}


omit [NeZero N] in
theorem distance_dir (hN : 12*M ≤ N) (hu : σ = 1 ∨ σ = -1)
    (hj : Int.ModEq N j (σ*r)) (hr : r ≤ 3*M) {d : ℤ} (hd : d ≤ 2*(M:ℤ))
    (he : (M:ℤ)+n < r+d) : M+n < rd N (σ*d+j) := by
  obtain ⟨k,ek,ck⟩ := rd_repr N (σ*d+j)
  by_contra! bad
  have e : Int.ModEq N k (σ*d+σ*r) := ek.symm.trans (hj.add_left _)
  have lo : k < σ*d+σ*r+N := by rcases hu with rfl|rfl <;> simp only [one_mul,neg_mul] <;> omega
  have hi : σ*d+σ*r < k+N := by rcases hu with rfl|rfl <;> simp only [one_mul,neg_mul] <;> omega
  have z := mod_ident e lo hi
  rcases hu with rfl|rfl <;> simp only [one_mul,neg_mul] at z <;> omega

theorem edge_move (hq : 1/8 ≤ q) (hr : r ≤ m+n) (i : ℤ) (M : ℕ) :
    edge q M (i+M+1+n-r) =
      edge q m i * (expWeight hq).w (m+n-r+1) := by
  simp only [edge,expWeight,← exp_add]
  rw [Nat.cast_add,Nat.cast_sub hr]
  push_cast
  congr 1
  ring

theorem Has.signed (h : Has q M x A B) (hq : 1/8 ≤ q) (hu : σ = 1 ∨ σ = -1)
    (i : ℤ) (hi : 0 ≤ i) :
    tail M ((shift N).t (σ*i) x) ≤ A*edge q M i + 4*B*fence q M := by
  rcases hu with rfl|rfl
  · simpa using h.single hq hi
  have z : barrier q M A B M ((-1:ℤ)*i) = barrier q M A B M i := by
    simp only [neg_mul,one_mul,barrier,spread,neg_neg,add_comm (edge q M (-i))]
  apply ((h.shifted _ le_rfl _).trans_eq z).trans
  have v : edge q M (-i) ≤ fence q M := by
    have hp : 0 < q := by linarith
    unfold edge fence
    rw [edge,exp_le_exp]
    push_cast
    gcongr
    exact neg_nonpos.mpr (by exact_mod_cast hi)
  unfold barrier spread
  have hn := h.nonneg
  linarith [mul_le_mul_of_nonneg_left v hn,mul_le_mul_of_nonneg_right h.le (fence_pos q M).le,
    mul_nonneg (hn.trans h.le) (fence_pos q M).le]

theorem Has.offset (h : Has q M x A B) (hq : 1/8 ≤ q) (hu : σ = 1 ∨ σ = -1)
    (hr : r ≤ m+n) (i : ℤ) :
    tail M ((shift N).t (σ*max (i+M+1+n-r) 0) x) ≤
      side q M A B m i * (expWeight hq).w (m+n-r+1) := by
  have a := h.nonneg
  have b := a.trans h.le
  have f := (fence_pos q M).le
  have p := (expWeight hq).lo (m+n-r+1)
  rw [side,add_mul,mul_assoc,← edge_move hq hr]
  rcases le_total 0 (i+M+1+n-r) with v|v
  · rw [max_eq_left v]
    exact (h.signed hq hu _ v).trans (add_le_add le_rfl (le_mul_of_one_le_right (by positivity) p))
  rw [max_eq_right v,mul_zero]
  apply (h.shifted _ le_rfl 0).trans
  apply le_trans _ (le_add_of_nonneg_left (mul_nonneg a (edge_pos ..).le))
  apply le_trans _ (le_mul_of_one_le_right (by positivity) p)
  simp only [barrier,spread,neg_zero,fence]
  linarith [mul_le_mul_of_nonneg_right h.le (edge_pos q M 0).le]

theorem br_shifted (d : ℤ) (a : M+n < rd N (d+j))
    (hy : Off 0 n y) (ey : EvenOp y) :
    ‖br ((shift N).t i x) ((shift N).t j y)‖ ≤
      2*tail M ((shift N).t (d+i) x)*‖y‖ := by
  obtain ⟨z,hz,e⟩ := closest M ((shift N).t (d+i) x)
  have w := br_norm (((shift N).t (d+i) x)-z) ((shift N).t (d+j) y)
  rw [br_sub',br_eq (disjoint (hy.shift _) (ey.shift _) a z hz),sub_zero,Shift.norm_t,e] at w
  rw [← Shift.norm_t (shift N) d,br,map_sub,map_mul,map_mul,Shift.add,Shift.add]
  exact w

theorem Has.crosses (h : Has q M x A B) (hq : 1/8 ≤ q) (hN : 12*M ≤ N)
    (hm : m ≤ M) (hn : n ≤ 2*M) (hi : i.natAbs ≤ m)
    (hu : σ = 1 ∨ σ = -1) (hj : Int.ModEq N j (σ*r))
    (hr : r ≤ m+n) (hy : Off 0 n y) (ey : EvenOp y) :
    ‖br ((shift N).t i x) ((shift N).t j y)‖ ≤
      2*‖y‖ * (side q M A B m (σ*i) * (expWeight hq).w (m+n-r+1)) := by
  let k := σ*i
  have a : -↑m ≤ k ∧ k ≤ m := by
    unfold k
    rcases hu with rfl|rfl <;> simp only [one_mul,neg_mul] <;> omega
  by_cases z : (r:ℤ)-n ≤ k
  · rw [side,add_mul,mul_assoc A,← edge_move hq hr (σ*i) M]
    have p := h.nonneg
    have w : 1 ≤ edge q M (σ*i+M+1+n-r) := by
      have v : (r:ℝ)-n ≤ ↑(σ*i) := by exact_mod_cast z
      have hp : 0 < q := by linarith
      unfold edge
      rw [one_le_exp_iff]
      push_cast at v ⊢
      exact div_nonneg (by linarith) (by positivity)
    apply (br_norm ..).trans
    rw [Shift.norm_t,Shift.norm_t,mul_right_comm]
    have nf := (fence_pos q M).le
    have nb := p.trans h.le
    have nw := ((expWeight hq).pos (m+n-r+1)).le
    exact mul_le_mul_of_nonneg_left ((h.norm.trans (le_mul_of_one_le_right p w)).trans
      (le_add_of_nonneg_right (by positivity))) (by positivity)
  let d := max (↑M+1+(n:ℤ)-r) (-k)
  have b := distance_dir (n:=n) hN hu hj (by omega : r ≤ 3*M) (d:=d) (by unfold d;omega)
    (by unfold d;omega)
  have t : σ*d+i = σ*max (σ*i+M+1+n-r) 0 := by
    have u : max (σ*i+M+1+n-r) 0 = k+d := by change max (k+M+1+n-r) 0 = _; unfold d;omega
    rw [u,mul_add,mul_comm σ d,show σ*k = i by unfold k;rcases hu with rfl|rfl <;> ring]
    ring
  apply (br_shifted (σ*d) b hy ey).trans
  rw [t,mul_right_comm]
  exact mul_le_mul_of_nonneg_left (h.offset hq hu hr _) (by positivity)

end Side

end
end Theory.KitaevStrict.JW.Stages
