import Kitaev.Stages.CloseEnds
import Kitaev.Stages.RightFront
import Kitaev.Stages.LeftFront
import Kitaev.Upper.Propagation

/-!
Both ends moving independently give an exponential rate 573/250 and a propagation speed of 39/10.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Half
variable {N : ℕ} [NeZero N] {s D : ℝ} {a b : ℤ} {x y z : Register N} {m w : ℕ}

set_option maxHeartbeats 680000 in
theorem inner_light (hn : 4 < N) (hs : s ∈ Icc 0 (1/620)) (hx : Off 0 (w+1) x)
    (nx : ‖x‖ ≤ D) (hm : 5 ≤ m) (t : ℝ) :
    tail (w+m) (evolve (H N s) t x) * (9/5)^(m+1) ≤
      21/8*D*Real.exp (573/250*|t|) := by
  have hN : 2 < N := by omega
  have hd := (norm_nonneg x).trans nx
  by_cases full : N ≤ 2*(w+m)+1
  · have h : Off 0 (w+m) (evolve (H N s) t x) := by
      intro i g hg hi
      rw [zero_sub,rd_neg] at hi
      obtain ⟨j,l,u,p⟩ := inside_full (N:=N) (a:=-(w:ℤ)-m) (i:=i)
      exact False.elim ((not_le_of_gt hi) ((rd_le p).trans (by omega)))
    have k := tail_le (x:=evolve (H N s) t x) h
    rw [sub_self,norm_zero] at k
    exact (mul_nonpos_of_nonpos_of_nonneg k (by positivity)).trans (by positivity)
  let d := m-4
  let a : ℤ := -(w:ℤ)-4-d
  let b : ℤ := (w:ℤ)+d+4
  let K := restricted N s a b
  have lo : a ≤ -((w:ℤ)-1)-2 := by dsimp [a]; omega
  have hi : ((w:ℤ)-1)+3 ≤ b := by dsimp [b]; omega
  have z : b+2 ≤ a+N := by dsimp [a,b,d];omega
  have y : Within a b x := (inside_one hx).mono lo hi
  have g : IsSelfAdjoint K := restricted_sa hN
  have ok (u : ℝ) : Within a b (evolve K u x) := restricted_here.flow y g u
  have c (u : ℝ) : ‖br (H N s-K) (evolve K u x)‖ ≤
      573/250*((21/8/(9/5)^5)*(D/(9/5)^d)*Real.exp (573/250*|u|)) := by
    rw [show K = restricted N s a b from rfl,near_pair (by omega) z (ok u)]
    apply (norm_add_le ..).trans
    have step := add_le_add (right_travel (b:=b) hn hs hx nx lo (by omega) (m:=d) (by dsimp [b];omega) u)
      (left_travel (a:=a) hn hs hx nx hi (by omega) (m:=d+1) (by dsimp [a];omega) u)
    apply step.trans
    rw [show D/(9/5)^(d+1) = 5/9*(D/(9/5)^d) by rw [pow_succ];ring]
    linarith only [show 0 ≤ D/(9/5)^d*exp (573/250*|u|) by positivity]
  have e := sweep g (Hself hN s) x (by positivity : 0 ≤ (21/8/(9/5)^5)*(D/(9/5)^d)) c t
  have r : Off 0 (w+m) (evolve K t x) := (ok t).off (by dsimp [a,d];omega) (by dsimp [b,d];omega)
  rw [norm_sub_rev] at e
  apply (mul_le_mul_of_nonneg_right ((tail_le r).trans e) (by positivity)).trans_eq
  rw [show m+1=d+5 by dsimp [d];omega,pow_add]
  field_simp


theorem block_light (hn : 4 < N) (hs : s ∈ Icc 0 (1/620)) (hx : Off 0 (w+2) x)
    (nx : ‖x‖ ≤ D) (hm : 6 ≤ m) (t : ℝ) :
    tail (w+m) (evolve (H N s) t x) * (9/5)^(m+1) ≤
      17/2*D*Real.exp (573/250*|t|) := by
  obtain ⟨i,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
  have v := inner_light (w:=w+1) (m:=i) hn hs hx nx (by omega) t
  rw [show w+1+i=w+(i+1) by omega] at v
  rw [pow_succ _ (i+1)]
  have d := (norm_nonneg x).trans nx
  linarith only [v, show 0 ≤ D*exp (573/250*|t|) by positivity]

theorem physical_light (hn : 4 < N) (hs : s ∈ Icc 0 (1/620)) (hx : Off 0 2 x)
    (nx : ‖x‖ ≤ D) (hm : 6 ≤ m) (t : ℝ) :
    tail m (evolve (H N s) t x) * (9/5)^(m+1) ≤
      17/2*D*Real.exp (573/250*|t|) := by
  simpa using block_light (w:=0) hn hs hx nx hm t

theorem rate_log : 191/325 ≤ log (9/5) := by
  rw [le_log_iff_exp_le (by norm_num)]
  apply le_trans (Real.exp_bound' (by norm_num) (by norm_num) (by decide : 0 < 8))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem front_exp (u : ℝ) : exp (573/250*|u|) ≤ (9/5)^⌈39/10 * |u|⌉₊ := by
  let k := ⌈39/10 * |u|⌉₊
  have a : 39/10 * |u| ≤ (k:ℝ) := Nat.le_ceil _
  have b := (le_log_iff_exp_le (by norm_num : (0:ℝ)<9/5)).mp rate_log
  apply (exp_le_exp.mpr (show 573/250*|u| ≤ (k:ℝ)*(191/325) by linarith)).trans
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) b k

end Half

end
end Theory.KitaevStrict.JW.Stages
