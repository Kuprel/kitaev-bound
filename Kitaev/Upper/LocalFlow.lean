import Kitaev.Upper.Centered
import Kitaev.Upper.Front
import Kitaev.Upper.WindowBounds

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Local approximations respecting the two symmetries -/

namespace JW
variable {N : ℕ} [NeZero N] {x y g : Register N} {i j : ℤ} {m n : ℕ} {D : ℝ}

theorem self_closest (hx : IsSelfAdjoint x) (m : ℕ) :
    ∃ y : Register N, Off 0 m y ∧ IsSelfAdjoint y ∧ ‖y-x‖ ≤ tail m x := by
  obtain ⟨z,hz,e⟩ := closest m x
  let y := (1/2:ℝ) • (z+star z)
  refine ⟨y,?_,?_,?_⟩
  · intro i g hg hi
    have c := hz i g hg hi
    have k := congrArg star c.eq
    rw [star_mul, star_mul,hg.sa] at k
    exact (c.add_right (show Commute g (star z) from k.symm)).smul_right _
  · rw [isSelfAdjoint_iff]
    dsimp [y]
    rw [star_smul,star_trivial,star_add,star_star,add_comm]
  · have f : y-x = (1/2:ℝ) • ((z-x)+star (z-x)) := by
      rw [star_sub,hx.star_eq];unfold y;module
    rw [f,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
    rw [norm_sub_rev] at e
    linarith [norm_add_le (z-x) (star (z-x)),norm_star (z-x)]

theorem even_closest (hx : IsSelfAdjoint x) (ex : EvenOp x) (m : ℕ) :
    ∃ y : Register N, Off 0 m y ∧ IsSelfAdjoint y ∧ EvenOp y ∧ ‖y-x‖ ≤ tail m x := by
  obtain ⟨z,hz,k,e⟩ := self_closest hx m
  refine ⟨avg (parityOp N) z, fun i g hg hi =>
    avg_preserve (Or.inr hg.anti) Pi_norm (hz _ _ hg hi),avg_sa Pi_self k,avg_comm Pi_sq z,?_⟩
  have a : parityOp N*x*parityOp N = x := by rw [ex.eq,mul_assoc,Pi_sq,mul_one]
  have t : avg (parityOp N) z - x = avg (parityOp N) (z-x) := by
    rw [avg,avg,mul_sub,sub_mul,a];module
  rw [t]
  exact (avg_norm Pi_norm _).trans e


/-! ### Applying linear maps to a spreading observable

Both applications use a cost that at most quadruples when a radius
grows by sixteen. The approximation error falls by a factor of at
least sixteen on the same step. No choice of approximants has to be
continuous in physical time.
-/

open Band Real

def front (u : ℝ) : ℕ := 51 + ⌈26/5 * |u|⌉₊

theorem front_lo (u : ℝ) : 51 ≤ front u := Nat.le_add_right ..

theorem front_hi (u : ℝ) : (front u:ℝ) ≤ 52 + 26/5 * |u| := by
  unfold front
  push_cast
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 26/5 * |u|)]

theorem front_exp (u : ℝ) : exp (18/5*|u|) ≤ 2^⌈26/5 * |u|⌉₊ := by
  let k := ⌈26/5 * |u|⌉₊
  have a : 26/5 * |u| ≤ (k:ℝ) := Nat.le_ceil _
  have b : exp (9/13) ≤ 2 :=
    (le_log_iff_exp_le (by norm_num)).mp (by linarith [log_two_gt_d9])
  apply (exp_le_exp.mpr (show 18/5*|u| ≤ (k:ℝ)*(9/13) by linarith)).trans
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) b k

theorem front_tail (hN : 2 < N) {s : ℝ} (hs : s ∈ Icc 0 (1/96))
    (u : ℝ) (k : ℕ) :
    tail (front u + 15*k) (evolve (H N s) u (residual N)) ≤
      (1/1000000)*(1/16:ℝ)^k := by
  have e := physical_light hN hs residual_off (residual_norm hN)
    (show 6 ≤ front u + 15*k by have := front_lo u;omega) u
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(front u + 15*k+1))
  apply e.trans
  apply (mul_le_mul_of_nonneg_left (front_exp u) (by norm_num : (0:ℝ) ≤ 512*(1/2))).trans
  rw [front,pow_succ,pow_add,pow_add,pow_mul]
  have p : 1 ≤ (1/16:ℝ)^k * (2^15:ℝ)^k := by
    rw [← mul_pow];exact one_le_pow₀ (by norm_num)
  have v := mul_le_mul_of_nonneg_right p
    (by positivity : 0 ≤ (2:ℝ)^⌈26/5 * |u|⌉₊)
  linarith [show (0:ℝ) ≤ 2^⌈26/5 * |u|⌉₊ by positivity]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Register N →L[ℝ] E} {c : ℕ → ℝ}

structure Probe (L : Register N →L[ℝ] E) (D : ℝ) (c : ℕ → ℝ) : Prop where
  pos : 0 ≤ D
  nn : ∀ n, 0 ≤ c n
  grow : ∀ n, 15 ≤ n → c (n+15) ≤ 4*c n
  bound : ∀ n (y : Register N), Off 0 n y → EvenOp y → IsSelfAdjoint y →
    ‖L y‖ ≤ 4*D*c n*‖y‖

theorem Probe.steps (p : Probe L D c) (hn : 15 ≤ n) (k : ℕ) :
    c (n+15*k) ≤ 4^k*c n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ',mul_assoc]
    exact (p.grow _ (by omega)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem Probe.localize {v ε : ℝ} (p : Probe L D c) (hε : 0 ≤ ε) (hn : 15 ≤ n)
    (hl : IsSelfAdjoint x) (he : EvenOp x) (hx : ‖x‖ ≤ v)
    (a : ∀ k : ℕ, tail (n+15*k) x ≤ ε*(1/16:ℝ)^k) :
    ‖L x‖ ≤ 4*D*c n*(v+7*ε) := by
  have hd := p.pos
  have hc := p.nn n
  have z (k : ℕ) (y : Register N) (hy : Off 0 (n+15*k) y) (ey : EvenOp y)
      (sy : IsSelfAdjoint y) (b : ‖y-x‖ ≤ ε*(1/16:ℝ)^k) :
      ‖L y‖ ≤ 4*D*c n*(v+7*ε-6*ε*(1/4:ℝ)^k) := by
    induction k generalizing y with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,pow_zero,mul_one] at hy b ⊢
      exact (p.bound _ y hy ey sy).trans (mul_le_mul_of_nonneg_left
        (by linarith [norm_le_norm_sub_add y x]) (by positivity))
    | succ k ih =>
      obtain ⟨v,hv,sv,ev,d⟩ := even_closest hl he (n+15*k)
      have dv := d.trans (a k)
      have f : ‖y-v‖ ≤ 17/16*ε*(1/16:ℝ)^k := by
        rw [pow_succ] at b
        linarith [norm_sub_le_norm_sub_add_norm_sub y x v,norm_sub_rev v x,norm_nonneg (y-x)]
      have g : ‖L (y-v)‖ ≤ 4*D*(4^(k+1)*c n)*(17/16*ε*(1/16:ℝ)^k) := by
        apply (p.bound _ _ (hy.sub (hv.mono (by omega)))
          (Commute.sub_right ey ev) (sy.sub sv)).trans
        exact mul_le_mul (mul_le_mul_of_nonneg_left (p.steps hn _) (by positivity))
          f (norm_nonneg _) (by positivity)
      rw [map_sub] at g
      apply (norm_le_norm_sub_add (L y) (L v)).trans
      apply (add_le_add g (ih v hv ev sv dv)).trans
      rw [pow_succ,pow_succ,show (1/4:ℝ)^k = 4^k*(1/16:ℝ)^k by rw [← mul_pow];norm_num]
      linarith [show 0 ≤ D*c n*ε*4^k*(1/16:ℝ)^k by positivity]
  apply (z N x (Off.full (by omega)) he hl (by rw [sub_self,norm_zero]; positivity)).trans
  linarith [show 0 ≤ D*c n*ε*(1/4:ℝ)^N by positivity]

theorem Probe.physical (p : Probe L D c) (hN : 2 < N) {s : ℝ}
    (hs : s ∈ Icc 0 (1/96)) (u : ℝ) :
    ‖L (evolve (H N s) u (residual N))‖ ≤ 2004/1000*D*c (front u) := by
  apply (p.localize (v:=1/2) (n:=front u) (ε:=1/7000) (by norm_num) (by have := front_lo u; omega)
    (evolve_sa (residual_sa hN) _ _)
    (evolve_comm (Hself hN _) (PiH hN _) residual_even _) ?_ ?_).trans_eq
  · ring
  · rw [evolve_norm (Hself hN _)]
    exact residual_norm hN
  · intro k
    exact (front_tail hN hs u k).trans (by gcongr; norm_num)

end JW
end
end Theory.KitaevStrict
