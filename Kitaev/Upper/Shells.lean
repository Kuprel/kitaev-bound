import Kitaev.Upper.CoreTime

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

open Band

/-- Units are chosen so that the generator is well approximated on a
window of radius reach.  The weight itself varies on a longer scale. -/
def scale : ℝ := 52*reach

theorem scale_pos : 0 < scale := by have := reach_pos;unfold scale;positivity

def weight : Weight where
  w d := (1+(d:ℝ)/scale)^14
  lo d := one_le_pow₀ (by have := scale_pos; simp; positivity)
  mono := by intro i j h;dsimp;have := scale_pos;gcongr
  mul a b := by
    have := scale_pos
    rw [← mul_pow,Nat.cast_add,add_div]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [show 0 ≤ (a:ℝ)/scale*(b/scale) by positivity]

theorem weight_le {m n : ℕ} (hn : 1 ≤ n) (hm : m ≤ n*reach) :
    weight.w m ≤ (53/52:ℝ)^14*(n:ℝ)^14 := by
  change (1+(m:ℝ)/scale)^14 ≤ _
  have := scale_pos
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have l : (m:ℝ) ≤ n*(reach:ℝ) := by exact_mod_cast hm
  have u : (1:ℝ) ≤ n := by exact_mod_cast hn
  have v : (m:ℝ)/scale ≤ (n:ℝ)/52 := by
    rw [div_le_iff₀ this,scale]
    linarith
  linarith

theorem shell_weight {n : ℕ} (hn : 1 ≤ n) :
    weight.w (2*n*reach + 2*n*reach) ≤ ((14/13:ℝ)*n)^14 := by
  have := scale_pos
  change (1+(↑(2*n*reach+2*n*reach):ℝ)/scale)^14 ≤ _
  apply pow_le_pow_left₀ (by positivity)
  have z : (↑(2*n*reach+2*n*reach):ℝ)/scale = (n:ℝ)/13 := by
    rw [div_eq_iff this.ne',scale]
    push_cast
    ring
  linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]

def speed := (12000:ℝ) * timeScale
theorem speed_pos : 0 < speed := by
  have := timeScale_pos;unfold speed;positivity

theorem shell_cost {n : ℕ} (hn : 1 ≤ n) :
    8*(↑(2*n*reach):ℝ)*weight.w (2*n*reach+2*n*reach)*(timeScale/500/(n:ℝ)^16)
    ≤ (1000/(n:ℝ)) * timeScale := by
  have := reach_pos;have := timeScale_pos
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (shell_weight hn) (by positivity)) (by positivity))
  push_cast
  field_simp
  norm_num [reach]

/-- Between radii 3200 and 6400 only the portion of the drive outside the
first half unit of rescaled time contributes appreciably. -/
theorem initial_rate {s : ℝ} (hN : 2 < N) (hs : s ∈ Icc 0 (1/96))
    {y : Register N} (hy : Off 0 reach y) (sy : IsSelfAdjoint y)
    (ey : EvenOp y) (ny : ‖y-reduced N s‖ ≤ timeScale/1000) :
    weight.Rate ((shift N).S y) (10000*timeScale) := by
  obtain ⟨x,hx,sx,ex,dx⟩ := even_closest (reduced_sa hN s) (reduced_even hN s) 3200
  obtain ⟨z,hz,sz,ez,dz⟩ := even_closest (reduced_sa hN s) (reduced_even hN s) 6400
  have ax := dx.trans (core_half hN hs)
  have az := dz.trans (core_one hN hs)
  have nx : ‖x‖ ≤ 238/1000*timeScale := by
    linarith [norm_le_norm_sub_add x (reduced N s),core_norm (N:=N) hN hs.1]
  have nz : ‖z-x‖ ≤ 33/1000*timeScale := by
    have k := norm_sub_le_norm_sub_add_norm_sub z (reduced N s) x
    rw [norm_sub_rev (reduced N s)] at k
    linarith
  have q : ‖y-z‖ ≤ 2/1000*timeScale := by
    have k := norm_sub_le_norm_sub_add_norm_sub y (reduced N s) z
    rw [norm_sub_rev (reduced N s)] at k
    linarith
  have a := Weight.local_rate weight hx ex sx
  have b := Weight.local_rate weight (hz.sub (hx.mono (by decide))) (Commute.sub_right ez ex) (sz.sub sx)
  have c := Weight.local_rate weight (hy.sub (hz.mono (by decide))) (Commute.sub_right ey ez) (sy.sub sz)
  have u := (a.add b).add c
  rw [Shift.S_sub,Shift.S_sub,add_sub_cancel,add_sub_cancel] at u
  apply u.mono
  apply (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left nx (mul_nonneg (by positivity) (weight.pos _).le))
    (mul_le_mul_of_nonneg_left nz (mul_nonneg (by positivity) (weight.pos _).le)))
    (mul_le_mul_of_nonneg_left q (mul_nonneg (by positivity) (weight.pos _).le))).trans
  norm_num [weight,scale,reach,timeScale]

theorem rate_approx {s : ℝ} (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (j : ℕ)
    {y : Register N} (hy : Off 0 (2^j*reach) y) (sy : IsSelfAdjoint y)
    (ey : EvenOp y) (ny : ‖y-reduced N s‖ ≤ timeScale/1000 / ((2:ℝ)^j)^16) :
    weight.Rate ((shift N).S y)
      ((12000-2000/(2:ℝ)^j) * timeScale) := by
  have := timeScale_pos
  have ps := reach_pos
  induction j generalizing y with
  | zero =>
    rw [pow_zero, one_mul] at hy
    rw [pow_zero,one_pow,div_one] at ny
    norm_num
    exact initial_rate hN hs hy sy ey ny
  | succ j ih =>
    let n := 2^j
    have hn : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
    obtain ⟨z,hz,sz,ez,d⟩ := even_closest
      (reduced_sa hN s) (reduced_even hN s) (n*reach)
    have e := reduced_tail hN hs (n*reach)
    have dz : ‖z-reduced N s‖ ≤ timeScale/1000 / ((2:ℝ)^j)^16 := by
      apply (d.trans e).trans
      rw [div_eq_mul_inv _ (((2:ℝ)^j)^16),← inv_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul,le_div_iff₀ (by positivity)]
      push_cast
      unfold n
      push_cast
      linarith
    have e0 := ih hz sz ez dz
    have u : ‖y-z‖ ≤ timeScale/500/(n:ℝ)^16 := by
      apply (norm_sub_le_norm_sub_add_norm_sub _ (reduced N s) _).trans
      rw [norm_sub_rev (reduced N s)]
      have ly : timeScale/1000/((2:ℝ)^(j+1))^16 ≤ timeScale/1000/((2:ℝ)^j)^16 := by
        gcongr <;> norm_num
      apply (add_le_add (ny.trans ly) dz).trans_eq
      unfold n;push_cast; ring
    rw [pow_succ'] at hy
    have e1 := Weight.local_rate weight (hy.sub (hz.mono (by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by omega) (by omega)))) (Commute.sub_right ey ez) (sy.sub sz)
    have b := e0.add (e1.mono ((mul_le_mul_of_nonneg_left u
      (mul_nonneg (by positivity) (weight.pos _).le)).trans (shell_cost hn)))
    rw [Shift.S_sub,add_sub_cancel] at b
    apply b.mono
    rw [pow_succ']
    push_cast
    exact le_of_eq (by ring)

theorem generator_rate {s : ℝ} (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) :
    weight.Rate (generator N s) speed := by
  rw [reduced_sum hN hs.1]
  have v : N ≤ 2^N*reach := Nat.lt_two_pow_self.le.trans
    (le_mul_of_one_le_right (Nat.zero_le _) reach_pos)
  have t := timeScale_pos
  apply (rate_approx hN hs N (Off.full v) (reduced_sa hN s)
    (reduced_even hN s) (by rw [sub_self, norm_zero]; positivity)).mono
  unfold speed
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) t.le

end JW



end
end Theory.KitaevStrict
