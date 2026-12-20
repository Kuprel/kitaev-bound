import Kitaev.Upper.Propagation

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### A volume-independent propagation estimate for the physical dynamics -/

namespace JW
variable {N : ℕ} [NeZero N] {x y g : Register N} {i j : ℤ} {m n : ℕ} {D : ℝ}

variable {s : ℝ}

theorem inside_h (s : ℝ) : Off 1 1 (h N s) := by
  intro j g hg hj
  have v (k : ℤ) (hk : ((1:ℤ)-k).natAbs ≤ 1) : ¬Int.ModEq N j k :=
    fun e => (not_le_of_gt hj) ((rd_le (e.sub_left 1)).trans hk)
  apply h_comm
  · rcases hg with rfl|rfl
    · exact B_test (v _ (by decide)) _
    · exact C_test (v _ (by decide)) _ _
  · rcases hg with rfl|rfl
    · exact B_test (v _ (by decide)) _
    · exact C_test (v _ (by decide)) _ _

theorem Hrate (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) : exponential.Rate (H N s) 17 := by
  let x := h N s - (1/2:ℝ) • (1:Register N)
  have a : ‖x‖ ≤ 17/32 := by
    have p : IsStarProjection (h N 0) := by
      rw [h_0]
      exact ((p N).proj 0).one_sub.mul ((q N).proj 1).one_sub (cmp hN)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (h N 0) _).trans
    linarith [nh_diff (N:=N) (s:=s) ⟨hs.1,hs.2.trans (by norm_num)⟩,
      hs.2,centered p]
  have off : Off 1 1 x := fun _ _ hg hi =>
    (inside_h _ _ _ hg hi).sub_right ((Commute.one_right _).smul_right _)
  have ev : EvenOp x := (show Commute _ _ from Ph s).sub_right ((Commute.one_right _).smul_right _)
  have sa : IsSelfAdjoint x := (hself hN _).sub ((IsSelfAdjoint.all _).smul (star_one _))
  let y := (shift N).t (-1) x
  have fy : Off 0 1 y := by
    intro j g hg hj
    have u := off (1+j) _ (hg.shift 1) (by rw [show (1:ℤ)-(1+j)=0-j by omega];exact hj)
    show g*y=y*g
    simpa only [y,map_mul,Shift.add,neg_add_cancel,Shift.t0] using congrArg ((shift N).t (-1)) u.eq
  have t := Weight.local_rate exponential fy (ev.shift (-1)) (sa.map _)
  have w : exponential.Rate ((shift N).S x) 17 := by
    unfold y at t
    rw [Shift.S_t,Shift.norm_t] at t
    apply t.mono
    change 8 * (↑(1:ℕ):ℝ) * 2^(1+1) * ‖x‖ ≤ 17
    push_cast
    linarith
  intro z D hz m
  obtain ⟨G,F,h,k,l,b,u⟩ := w z D hz m
  refine ⟨G,F,h,k,l,b,?_⟩
  unfold x at u
  rw [Shift.S_sub,Shift.S_real,Shift.S_one,br_sub',br_sub',
    br_eq (((Commute.one_left z).smul_left _).smul_left _),sub_zero,← br_sub'] at u
  exact u

theorem small_time (k : ℕ) {t : ℝ} (ht : 32*t ≤ k) :
    Real.exp (17*t) * (k:ℝ)^16 ≤ (256:ℝ)^16 * 2^k := by
  let a := (k:ℝ)/20
  have a0 : 0 ≤ a := by dsimp [a]; positivity
  have h : a^16 ≤ Real.exp a * (16:ℕ).factorial :=
    (div_le_iff₀ (by positivity : (0:ℝ) < (16:ℕ).factorial)).mp
      (Real.pow_div_factorial_le_exp a a0 16)
  have u : Real.exp (3/5) ≤ 2 := by
    have v : Real.exp (3/5)^5 ≤ 2^5 := by
      rw [← Real.exp_nat_mul,show (↑(5:ℕ):ℝ)*(3/5)=(↑(3:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 3).trans (by norm_num)
    exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by norm_num) v
  have m : Real.exp (17*t)*Real.exp a ≤ 2^k := by
    rw [← Real.exp_add]
    apply (Real.exp_le_exp.mpr (show 17*t+a ≤ (k:ℝ)*(3/5) by dsimp [a]; linarith [Nat.cast_nonneg (α:=ℝ) k])).trans
    rw [Real.exp_nat_mul]
    gcongr
  calc
    _ = Real.exp (17*t) * (20^16*a^16) := by unfold a;ring
    _ ≤ Real.exp (17*t) * (20^16*(Real.exp a * (16:ℕ).factorial)) := by gcongr
    _ = (20^16*(↑(16:ℕ).factorial:ℝ)) * (Real.exp (17*t)*Real.exp a) := by ring
    _ ≤ _ := by gcongr;norm_num [Nat.factorial]

theorem physical_tail (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (m : ℕ)
    {t r : ℝ} (ht : |t| ≤ r) (hr : 8 ≤ r) :
    tail m (evolve (H N s) t (V N)) * ((m:ℝ)+1)^16 ≤ 10*(32*r)^16 := by
  by_cases a : (m:ℝ)+1 ≤ 32*r
  · have n := tail_norm m (evolve (H N s) t (V N))
    rw [evolve_norm (Hself hN _)] at n
    have u := n.trans ((nV).trans (by norm_num : (3/2:ℝ) ≤ 10))
    exact mul_le_mul u (pow_le_pow_left₀ (by positivity) a _) (by positivity) (by norm_num)
  have e : exponential.Has (V N) 10 :=
    (Weight.of_off _ offV nV).mono (by change (3/2:ℝ)*2^2 ≤ 10; norm_num)
  have w := (propagate_both (J:=17) (by norm_num) (wave_path (Hself hN s))
    (fun _ => Hrate hN hs) e t).2 m
  change tail m (evolve (H N s) t (V N)) * 2^(m+1) ≤ 10*Real.exp (17*|t|) at w
  have z := small_time (m+1) (t:=|t|) (by push_cast;linarith)
  rw [Nat.cast_succ] at z
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(m+1))
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right w (by positivity)).trans
  rw [mul_assoc, mul_assoc (10:ℝ) _ ((2:ℝ)^_)]
  exact mul_le_mul_of_nonneg_left (z.trans (by gcongr;linarith)) (by norm_num)

end JW

end
end Theory.KitaevStrict
