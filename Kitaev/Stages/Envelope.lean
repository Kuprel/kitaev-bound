import Kitaev.Stages.Centered
import Kitaev.Stages.Tiers
import Kitaev.Stages.LocalSquare

/-!
# Transport of the square root

We reserve 64 sites at the edge for a test distinguishing the vacua.
The symmetric estimate applies farther out than all three collars.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {u x : Register N} {a b J K U V d t : ℝ} {R B : ℕ}

structure Inside (u : Register N) (a b J K U V d : ℝ) (R B : ℕ) : Prop
    extends Reachable u a b J K U V (3*R+4096) B where
  enough : 2500 ≤ R
  upper : R ≤ 850000
  lo_d : 150 ≤ d
  hi_d : d ≤ 6500
  budget : ∃ C : ℝ, 104+B+585*(a*(C+(979/1000*J+(87/100*K)/a+U/a^3+V/a^15)/2)) ≤ R ∧
    d*(51/10^9+171/100*exp (-C)) ≤ 20/1000

structure Focus (L : Tier) (u : Register N) (a b J K U V d : ℝ) (R B : ℕ) : Prop
    extends Travel u a b J K U V where
  stop : b ≤ 1/620
  reserve : exposure b J ≤ 47/20000
  enough : 2500 ≤ R
  ample : 480*a+64 ≤ R
  upper : R ≤ 900000
  lo_d : 150 ≤ d
  hi_d : d ≤ 6500
  budget : ∃ C : ℝ, 104+B+585*(a*(C+(979/1000*J+(87/100*K)/a+U/a^3+V/a^15)/2)) ≤ R ∧
    d*(51/10^9+171/100*exp (-C)) ≤ 2*L.δ

namespace Inside

variable (p : Inside u a b J K U V d R B)
include p

theorem plenty : 28275*a ≤ (3:ℝ)*R+4096 := by
  have q := p.contains
  push_cast at q
  linarith [mul_nonneg p.pos.le p.spent,p.extra,Nat.cast_nonneg (α:=ℝ) B]

theorem ample : 480*a+64 ≤ R := by
  have h : (2500:ℝ) ≤ R := by exact_mod_cast p.enough
  linarith [p.plenty]

theorem core : Focus coreTier u a b J K U V d R B :=
  ⟨p.toTravel,p.stop,p.reserve,p.enough,p.ample,p.upper.trans (by decide),p.lo_d,p.hi_d,by
    rw [show 2*coreTier.δ = 20/1000 by change (2:ℝ)*(1/100) = _; norm_num]
    exact p.budget⟩

theorem spread {L : Tier} {q : ℝ} {n : ℕ} {v : ℝ}
    (h : R ≤ n) (e : (R:ℝ)+585*a*q ≤ n) (hn : n ≤ 900000)
    (hq : exp (-q) ≤ v) (hv : v ≤ 1)
    (small : 6500*(51/10^9)*(1-v) + 20/1000*v ≤ 2*L.δ) :
    Focus L u a b J K U V d n B := by
  have nh : (R:ℝ) ≤ n := by exact_mod_cast h
  refine ⟨p.toTravel,p.stop,p.reserve,p.enough.trans h,p.ample.trans nh,hn,p.lo_d,p.hi_d,?_⟩
  obtain ⟨C,hC,mC⟩ := p.budget
  refine ⟨C+q,by linarith only [hC,e],?_⟩
  have dv : 0 ≤ d := by linarith [p.lo_d]
  have vp := (exp_pos _).le.trans hq
  rw [neg_add,exp_add]
  apply le_trans _ small
  linarith only [mul_le_mul_of_nonneg_left hq (show 0 ≤ d*exp (-C) by positivity),
    mul_le_mul_of_nonneg_right p.hi_d (sub_nonneg.mpr hv),mul_le_mul_of_nonneg_right mC vp]

theorem middle : Focus midTier u a b J K U V d (mid R a) B := by
  obtain ⟨h,k,v,_,_⟩ := radii p.lo p.hi R
  have m := p.upper
  apply p.spread (q:=2) (v:=136/1000) (by omega) _ (by omega) _ (by norm_num) (by norm_num [mid_delta])
  · unfold mid
    push_cast
    linarith [Nat.le_ceil (1170*a)]
  · rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),show (2:ℝ)=↑(2:ℕ)*1 by norm_num,exp_nat_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 2) (by norm_num))
    norm_num

theorem edge : Focus rimTier u a b J K U V d (rim R a) B := by
  obtain ⟨h,k,v,_,_⟩ := radii p.lo p.hi R
  have m := p.upper
  apply p.spread (q:=5) (v:=68/10000) (by omega) _ (by omega) _ (by norm_num) (by norm_num [rim_delta])
  · unfold rim
    push_cast
    linarith [Nat.le_ceil (2925*a)]
  · rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),show (5:ℝ)=↑(5:ℕ)*1 by norm_num,exp_nat_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 5) (by norm_num))
    norm_num

end Inside

variable {L : Tier}

theorem Focus.short (p : Focus L u a b J K U V d R B) (cert : Burst.Bounds) (hn : 1073741824 ≤ N)
    {C : ℝ} (cost : 104+B+585*(a*(C+(979/1000*J+(87/100*K)/a+U/a^3+V/a^15)/2)) ≤ R)
    {n : ℕ} (h : (n:ℝ) ≤ 40+B+1560*a*|t|) (hx : Off 0 n x) (dx : ‖x‖ ≤ 8501/10000) :
    tail (R-65) (adj u x) ≤ 50/10^9 + 171/100*exp (-C)*exp (8/3*|t|) := by
  have hR := p.enough
  have ha := p.pos
  have hu := p.upper
  have ma : 480*a ≤ ↑(R-64:ℕ) := by
    rw [Nat.cast_sub (by omega : 64 ≤ R)];push_cast;linarith [p.ample]
  have g := p.toTravel.quick cert hn (m:=R-64) (by omega) ma (by omega) hx dx
  rw [Nat.sub_sub,show 64+1=65 by decide] at g
  have e : (n:ℝ)/(585*a) + (979/1000*J+(87/100*K)/a+U/a^3+V/a^15)/2 - ↑(R-64:ℕ)/(585*a) ≤ -C + 8/3*|t| := by
    rw [Nat.cast_sub (by omega : 64 ≤ R)]
    push_cast
    generalize 979/1000*J+(87/100*K)/a+U/a^3+V/a^15 = S at cost ⊢
    field_simp
    linarith only [h,cost,mul_nonneg ha.le (abs_nonneg t)]
  have v := exp_le_exp.mpr e
  rw [exp_add] at v
  apply g.trans
  linarith only [v,p.reserve,exp_pos ((n:ℝ)/(585*a) + (979/1000*J+(87/100*K)/a+U/a^3+V/a^15)/2 - ↑(R-64:ℕ)/(585*a))]

theorem short_width (v : ℝ) :
    17/2*(85/100)*exp (573/250*|v|) ≤
      1/10^9 * (9/5)^(⌊40+39/10*|v|⌋₊+1) := by
  let n := ⌊40+39/10*|v|⌋₊
  have f : 40+39/10*|v| ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have h : (17/2*(85/100)*10^9:ℝ) ≤ exp 23 := by
    rw [show (23:ℝ)=↑(23:ℕ)*1 by norm_num,exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 23)
    norm_num
  have e : 573/250*|v| + 23 ≤ ↑(n+1:ℕ)*log (9/5) := by
    push_cast
    linarith [abs_nonneg v,mul_le_mul_of_nonneg_left Half.rate_log
      (by positivity : 0 ≤ (n:ℝ)+1)]
  have w := exp_le_exp.mpr e
  rw [exp_add,exp_nat_mul (log (9/5)),exp_log (by norm_num : (0:ℝ) < 9/5)] at w
  have k := (mul_le_mul_of_nonneg_left h (exp_pos (573/250*|v|)).le).trans w
  change _ ≤ 1/10^9 * (9/5)^(n+1)
  linarith only [k]

theorem Focus.uncentered (p : Focus L u a b J K U V d R B) (cert : Burst.Bounds) (hn : 1073741824 ≤ N)
    (hx : Off 0 (B+2) x) (nx : ‖x‖ ≤ 85/100) (t : ℝ) :
    tail (R-65) (adj u (evolve (scaled N a b) (timeScale*t) x)) ≤ 2*L.δ/d*exp (8/3*|t|) := by
  have hN : 2 < N := by omega
  rw [scaled,evolve_scaled]
  let v := a*(timeScale*t)
  let n := ⌊40+39/10*|v|⌋₊
  have h : 6 ≤ n := Nat.le_floor (by push_cast;linarith [abs_nonneg v])
  obtain ⟨y,hy,dy⟩ := closest (B+n) (evolve (H N b) v x)
  have da : ‖evolve (H N b) v x-y‖ ≤ 1/10^9 := by
    rw [dy]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (9/5)^(n+1))
    apply (Half.block_light (by omega) ⟨p.start,p.stop⟩ hx nx h v).trans
    exact short_width v
  have ny : ‖y‖ ≤ 8501/10000 := by
    have l := (evolve_norm (Hself hN b) x v).le.trans nx
    rw [norm_sub_rev] at da
    exact (norm_le_norm_sub_add y _).trans ((add_le_add da l).trans (by norm_num))
  have hv : |v| = a*(400*|t|) := by
    rw [show v=a*(timeScale*t) from rfl,abs_mul,abs_of_pos p.pos,abs_mul,
      abs_of_pos timeScale_pos,timeScale]
  have he : (↑(B+n:ℕ):ℝ) ≤ 40+B+1560*a*|t| := by
    have u : (n:ℝ) ≤ 40+39/10*|v| := Nat.floor_le (by positivity)
    rw [hv] at u
    push_cast
    linarith
  have f := tail_compare (R-65) (adj u (evolve (H N b) v x)) (adj u y)
  rw [← adj_sub,adj_norm p.unit] at f
  apply (sub_le_iff_le_add.mp (f.trans da)).trans
  obtain ⟨C,hC,vC⟩ := p.budget
  apply (add_le_add le_rfl (p.short cert hn hC he hy ny)).trans
  have cd : 51/10^9+171/100*exp (-C) ≤ 2*L.δ/d := (le_div_iff₀' (by linarith [p.lo_d])).mpr vC
  apply le_trans _ (mul_le_mul_of_nonneg_right cd (exp_pos _).le)
  linarith [one_le_exp_iff.mpr (by positivity : 0 ≤ 8/3*|t|)]

theorem Focus.factor (p : Focus L u a b J K U V d R B) (cert : Burst.Bounds) (hn : 1073741824 ≤ N)
    (hx : Off 0 (B+2) x) (nx : ‖x‖ ≤ 85/100) (px : 0 ≤ x) (t : ℝ) :
    tail (R-65) (adj u (evolve (scaled N a b) (timeScale*t) x)) ≤ L.δ/d*exp (8/3*|t|) := by
  have zz := p.uncentered cert hn (centered_off hx _) (centered_norm px nx) t
  rw [centered_motion p.unit (scaled_sa (by omega) a b),mul_div_assoc 2 L.δ d] at zz
  linarith

end
end Theory.KitaevStrict.JW.Stages
