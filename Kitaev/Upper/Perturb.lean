import Kitaev.Upper.Evolution

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### A bounded perturbation density and the local supercharge -/

namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ} {i : ℤ} {g : Register N}

/-- The linear perturbation. The quadratic term in the path is scalar. -/
def V (N : ℕ) [NeZero N] :=
  (1-(p N).e 0)+(1-(q N).e 1)-(1/2:ℝ) • (1 : Register N)
def totalV (N : ℕ) [NeZero N] := (shift N).S (V N)

theorem h_form (s : ℝ) :
    h N s = h N 0 + s • V N + (s^2/2) • (1:Register N) := by
  rw [h_0]
  rfl

theorem H_form (s : ℝ) :
    H N s = H N 0 + s • totalV N + (s^2/2*N) • (1:Register N) := by
  rw [H,h_form,Shift.S_add,Shift.S_add,Shift.S_real,Shift.S_real,Shift.S_one,smul_smul]
  rfl

theorem H_deriv (s : ℝ) : HasDerivAt (H N)
    (totalV N + (s*N) • (1 : Register N)) s := by
  have a : HasDerivAt (fun v : ℝ => v^2/2*N) (s*N) s := by
    convert ((((hasDerivAt_id' s).pow 2).div_const (2:ℝ)).mul_const (N:ℝ)) using 1 <;> first | rfl | norm_num
  have t := (((hasDerivAt_id' s).smul_const (totalV N)).const_add (H N 0)).add
    (a.smul_const (1 : Register N))
  simp only [one_smul] at t
  rw [show (H N) = (fun v : ℝ => H N 0 + v • totalV N + (v^2/2*N) • (1:Register N)) from funext H_form]
  exact t

theorem continuous_H : Continuous (H N) :=
  continuous_iff_continuousAt.mpr fun t => (H_deriv t).continuousAt

theorem Vself : IsSelfAdjoint (V N) := by
  show star _ = _
  simp only [V, star_sub,star_add,star_one,ps ((p N).proj _),ps ((q N).proj _),
    star_smul,star_trivial]

theorem vself : IsSelfAdjoint (totalV N) := by
  show star _ = _
  rw [totalV,Shift.S_star,Vself.star_eq]

theorem p_comm {x : Register N} (b : Commute x (Z N 0)) :
    Commute x (1-(p N).e 0) :=
  negR (((Commute.one_right _).add_right b).smul_right (1/2:ℝ))

theorem q_comm {x : Register N} (b : Commute x (X N 1)) :
    Commute x (1-(q N).e 1) :=
  negR (((Commute.one_right _).add_right b).smul_right (1/2:ℝ))

theorem V_comm {x : Register N} (a : Commute x (Z N 0)) (b : Commute x (X N 1)) :
    Commute x (V N) :=
  ((p_comm a).add_right (q_comm b)).sub_right ((Commute.one_right _).smul_right _)

theorem h_comm {x : Register N} (a : Commute x (Z N 0)) (b : Commute x (X N 1)) (s : ℝ) :
    Commute x (h N s) := by
  rw [h_form,h_0]
  exact (((p_comm a).mul_right (q_comm b)).add_right ((V_comm a b).smul_right s)).add_right
    ((Commute.one_right _).smul_right _)

theorem PiX : Commute (parityOp N) (X N 1) := by
  apply Commute.symm
  exact (show Commute (B N (1+1)*C N 1) (parityOp N) from by
    show _*_=_*_
    rw [mul_assoc,PiC,mul_neg,← mul_assoc,PiB,neg_mul,neg_neg,mul_assoc]).smul_left (-Complex.I)

theorem PiV : EvenOp (V N) := V_comm (PiZ _) PiX
theorem Ph (s : ℝ) : EvenOp (h N s) := h_comm (PiZ _) PiX s

theorem far_site (hg : Site N i g) (hi : 2 < rd N (0-i)) :
    Commute g (Z N 0) ∧ Commute g (X N 1) := by
  rw [zero_sub,rd_neg] at hi
  have h (k : ℤ) (hk : k.natAbs ≤ 2) : ¬Int.ModEq N i k :=
    fun e => (not_le_of_gt hi) ((rd_le e).trans hk)
  rcases hg with rfl|rfl
  · exact ⟨B_test (h _ (by decide)) _,B_test (h _ (by decide)) _⟩
  · exact ⟨C_test (h _ (by decide)) _ _,C_test (h _ (by decide)) _ _⟩

theorem offV : Off 0 2 (V N) :=
  fun _ _ hg hi => V_comm (far_site hg hi).1 (far_site hg hi).2

theorem offh (s : ℝ) : Off 0 2 (h N s) :=
  fun _ _ hg hi => h_comm (far_site hg hi).1 (far_site hg hi).2 s

theorem offr (s : ℝ) : Off 0 2 (r N s 0 * parityOp N) := by
  intro i g hg hi
  have t : Commute g (a N s 0) := (p_comm (far_site hg hi).1).add_right
    ((Commute.one_right _).smul_right _)
  have e : g * B N (0+1) = -(B N (0+1)*g) := by
    rcases hg with rfl|rfl
    · rw [zero_sub,rd_neg] at hi
      exact BB (fun h => by have := rd_le h; omega)
    · exact CB ..
  have u : g*r N s 0 = -(r N s 0*g) := by
    rw [r,← mul_assoc,t.eq,mul_assoc,e,mul_neg,mul_assoc]
  exact comm_two u hg.anti

/-- Center a projection to halve its operator norm. -/
theorem centered {A : Type*} [CStarAlgebra A] {p : A} (hp : IsStarProjection p) :
    ‖p - (1/2:ℝ) • (1:A)‖ ≤ 1/2 := by
  have e : star (p - (1/2:ℝ) • (1:A)) * (p - (1/2:ℝ) • (1:A)) =
      (1/4:ℝ) • (1:A) := by
    rw [star_sub, ps hp,star_smul,star_trivial,star_one,sub_mul,mul_sub,
      mul_sub,pm hp,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,
      mul_smul_comm,mul_one]
    module
  have b := congrArg norm e
  rw [CStarRing.norm_star_mul_self,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)] at b
  nlinarith [pn (IsStarProjection.one A)]

theorem nV : ‖V N‖ ≤ 3/2 := by
  rw [V,add_sub_assoc]
  exact (norm_add_le ..).trans ((add_le_add (pn ((p N).proj 0).one_sub)
    (centered ((q N).proj 1).one_sub)).trans_eq (by norm_num))

theorem nh0 : ‖h N 0‖ ≤ 1 := by
  rw [h_0]
  exact (normL (pn ((p N).proj 0).one_sub) _).trans (pn ((q N).proj 1).one_sub)

theorem nh_diff (hs : s ∈ Icc 0 1) : ‖h N s - h N 0‖ ≤ 3*s := by
  rw [h_form,add_assoc,add_sub_cancel_left]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,norm_one,Real.norm_eq_abs,Real.norm_eq_abs, abs_of_nonneg hs.1,
    abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (nV (N := N)) hs.1,hs.1,hs.2]

theorem nh (hs : s ∈ Icc 0 1) : ‖h N s‖ ≤ 4 := by
  have q := norm_add_le (h N s-h N 0) (h N 0)
  rw [sub_add_cancel] at q
  linarith [nh_diff (N := N) hs,nh0 (N := N),hs.2]

theorem nr (hs : s ∈ Icc 0 1) : ‖r N s 0‖ ≤ 2 := by
  rw [r]
  apply (normR _ (siteB _).norm).trans
  rw [a]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_one,Real.norm_eq_abs,abs_of_nonneg hs.1]
  linarith [pn ((p N).proj 0).one_sub,hs.2]

theorem hself (hN : 2 < N) (s : ℝ) : IsSelfAdjoint (h N s) := by
  have g : IsSelfAdjoint (h N 0) := by
    rw [h_0]
    exact (((p N).proj 0).one_sub.mul ((q N).proj 1).one_sub (cmp hN)).isSelfAdjoint
  rw [h_form]
  exact (g.add ((IsSelfAdjoint.all s).smul Vself)).add
    ((IsSelfAdjoint.all _).smul (star_one (Register N)))

end JW

end
end Theory.KitaevStrict
