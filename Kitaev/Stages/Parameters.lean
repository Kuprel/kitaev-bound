import Kitaev.Stages.Positive
import Kitaev.Stages.Split
import Kitaev.Upper.Stability
import Kitaev.Upper.Invariance

/-!
# Certified data at the boundary between two stages

The budget and the relative lower bound are allowed to round outwards.
An admissible step depends only on real scalar inequalities.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

structure Node where
  s : ℝ
  a : ℝ
  J : ℝ
  K : ℝ
  U : ℝ
  V : ℝ
  k : ℝ

def origin : Node := ⟨0,411/1000,0,0,0,0,1⟩

def charge (B : TaperBlock) (d t : ℝ) := drift d t + d*penalty B*t + 1/10^14
def target : ℝ := 100002/10000*gap

structure Step (X Y : Node) (d h : ℝ) (R : ℕ) (B : TaperBlock) : Prop where
  dt : 0 ≤ h
  duration : h ≤ 1/1000000
  stop : Y.s ≤ 1/620
  time : X.s+h = Y.s
  scale : X.a ≤ Y.a
  cap : Y.a ≤ 10
  reserve : exposure Y.s Y.J ≤ 47/20000
  spent : X.J + baseCost Y.a h ≤ Y.J
  extra : X.K + extraCost Y.a h ≤ Y.K
  fifth : X.U + fifthCost Y.a h ≤ Y.U
  seventeenth : X.V + seventeenthCost Y.a h ≤ Y.V
  small : 2500 ≤ R
  large : R ≤ 850000
  broad : 100 + (↑(B.half+6:ℕ):ℝ) + 975*(Y.a*(29+Y.J)+Y.K) ≤ ↑(3*R+4096:ℕ)
  contains : ∃ C : ℝ, 104 + (↑(B.half+6:ℕ):ℝ) + 585*(Y.a*(C+(979/1000*Y.J+(87/100*Y.K)/Y.a+Y.U/Y.a^3+Y.V/Y.a^15)/2)) ≤ R ∧
    d*(51/10^9+171/100*exp (-C)) ≤ 20/1000
  lo : 210 ≤ d
  hi : d ≤ 6500
  pos : 0 ≤ Y.k
  mono : Y.k ≤ X.k
  enough : target ≤ Y.a*Y.k*(123874/1000000)
  pays : factor d h*Y.k + (33370/1000*R+2714+12280*Y.a)*charge B d h ≤ X.k

variable {N : ℕ} [NeZero N] {u : Register N} {a b c₀ c d t h J K U V : ℝ} {R : ℕ} {B : TaperBlock} {X Y : Node}

structure Ready (u : Register N) (X : Node) (c : ℝ) : Prop extends Travel u X.a X.s X.J X.K X.U X.V where
  nonneg : 0 ≤ c
  tiny : (N:ℝ)^2*c ≤ (1/2:ℝ)^49
  eigen : F u X.s * P N = c • P N
  lower : X.k • H N 0 ≤ F u X.s - c • (1:Register N)

theorem Ready.initial (hn : 1073741824 ≤ N) : Ready (1:Register N) origin 0 := by
  refine ⟨Travel.initial,le_rfl,by norm_num,?_,?_⟩
  · simp [F,origin,annihilate (show 2 < N by omega)]
  · simp [F,origin]

theorem Travel.pad {J' K' U' V' : ℝ} (p : Travel u a b J K U V)
    (hj : J ≤ J') (hk : K ≤ K') (hu : U ≤ U') (hv : V ≤ V') :
    Travel u a b J' K' U' V' := by
  refine ⟨p.toFrame,p.toScale,p.start,p.spent.trans hj,p.extra.trans hk,p.fifth.trans hu,p.seventeenth.trans hv,?_⟩
  intro mode q l w valid m hm x D M dx hx hc L A B hL v
  have hl := w.pos.trans_le w.lower
  have sum := mode.total_mono hj hk hu hv hl
  have le := mul_le_mul_of_nonneg_left (exp_le_exp.mpr sum)
    ((norm_nonneg _).trans hx.1)
  obtain ⟨z,dz,hz,a,e⟩ := p.estimates mode w valid hm dx hx (le.trans hc) hL v
  have b := v.nonneg
  have c := b.trans v.le
  refine ⟨z,dz,hz.mono le,a.mono ?_ ?_ ?_,e.trans (mul_le_mul_of_nonneg_left
    (exposure_mono le_rfl hj) (mul_nonneg (mode.loss_nn _) ((norm_nonneg _).trans dx)))⟩
  · gcongr
  · gcongr
  · have z' := mode.total_nn (p.spent.trans hj) (p.extra.trans hk) (p.fifth.trans hu) (p.seventeenth.trans hv) hl
    exact mul_le_mul v.le (exp_le_exp.mpr (by linarith)) (exp_pos _).le c

omit [NeZero N] in
theorem tiny_le (hn : 1073741824 ≤ N) (hc : 0 ≤ c) (ht : (N:ℝ)^2*c ≤ (1/2:ℝ)^49) :
    c ≤ 1/10^10 := by
  have a : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact (le_mul_of_one_le_left hc (one_le_pow₀ a)).trans (ht.trans (by norm_num))

theorem factor_pos (hd : 0 < d) (ht : 0 ≤ t) : 0 < factor d t := by unfold factor; positivity

theorem drift_le (hd : 0 < d) (ht : t ∈ Icc 0 h) : drift d t ≤ drift d h := by
  have h' := ht.1
  unfold drift curvature
  gcongr <;> exact ht.2

theorem charge_nn (hd : 0 < d) (hh : 0 ≤ h) : 0 ≤ charge B d h := by
  unfold charge drift curvature penalty
  positivity

theorem charge_low (B : TaperBlock) (hd : 0 < d) (hh : 0 ≤ h) :
    (1521/4000/d)*h ≤ charge B d h := by
  have f : (1521/4000/d)*h ≤ drift d h := by
    rw [drift,curvature,show 1521/4000/d*h = 1521/4000*(h/d) by ring]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      ((le_add_of_nonneg_right (sq_nonneg h)).trans (le_add_of_nonneg_right (by positivity)))
      (by positivity) (by positivity)
  exact f.trans ((le_add_of_nonneg_right (show 0 ≤ d*penalty B*h by unfold penalty;positivity)).trans
    (le_add_of_nonneg_right (by positivity)))

theorem charge_tail (hd : 0 < d) (hu : d ≤ 6500) (hh : 0 ≤ h) :
    d*(88/10^14)*h ≤ charge B d h / 10200 := by
  have z : d*(88/10^14)*10200 ≤ 1521/4000/d := by
    field_simp
    nlinarith
  linarith only [mul_le_mul_of_nonneg_right z hh,charge_low B hd hh]

namespace Step

variable (e : Step X Y d h R B)
include e

theorem d_pos : 0 < d := by linarith [e.lo]

theorem scaled_ok (p : Travel u X.a X.s X.J X.K X.U X.V) : Scale Y.a :=
  ⟨p.lo.trans e.scale,e.cap⟩

theorem stop_at (ht : t ∈ Icc 0 h) : X.s+t ≤ 1/620 := by
  linarith [e.time,ht.2,e.stop]

theorem reach (p : Travel u X.a X.s X.J X.K X.U X.V) (hn : 1073741824 ≤ N) (ht : t ∈ Icc 0 h) :
    Inside (along u Y.a X.s t) Y.a (X.s+t) Y.J Y.K Y.U Y.V d R (B.half+6) := by
  have k := p.advance (by omega) (e.scaled_ok p) e.scale ht.1
    (e.stop_at ht)
  have le : X.J + baseCost Y.a t ≤ Y.J := by
    apply le_trans _ e.spent
    have ha := (e.scaled_ok p).pos
    unfold baseCost transportJ
    gcongr
    exact ht.2
  have le' : X.K + extraCost Y.a t ≤ Y.K := by
    apply le_trans _ e.extra
    have ha := (e.scaled_ok p).pos
    unfold extraCost transportK
    gcongr
    exact ht.2
  have le'' : X.U + fifthCost Y.a t ≤ Y.U := by
    apply le_trans _ e.fifth
    have ha := (e.scaled_ok p).pos
    unfold fifthCost transportU
    gcongr
    exact ht.2
  have lev : X.V + seventeenthCost Y.a t ≤ Y.V := by
    apply le_trans _ e.seventeenth
    have ha := (e.scaled_ok p).pos
    unfold seventeenthCost transportV
    gcongr
    exact ht.2
  have low := e.small
  have high := e.large
  have ew : exposure (X.s+t) Y.J ≤ 47/20000 :=
    (exposure_mono (show X.s+t ≤ Y.s by linarith [ht.2,e.time]) le_rfl).trans e.reserve
  exact ⟨⟨k.pad le le' le'' lev,e.stop_at ht,ew,by omega,by omega,e.broad⟩,low,high,by linarith [e.lo],e.hi,e.contains⟩

theorem sample (hb : 0 ≤ X.s) (ht : t ∈ Icc 0 h) :
    Rotor.Allowed (X.s+t) (t+d⁻¹) (curvature d) :=
  sample_range hb ht.1 (e.stop_at ht) e.lo (ht.2.trans e.duration)

theorem factor_le (ht : t ∈ Icc 0 h) : factor d t ≤ factor d h :=
  add_le_add_right (mul_le_mul_of_nonneg_left ht.2 e.d_pos.le) _

theorem short_factor (hb : 0 ≤ X.s) (ht : t ∈ Icc 0 h) : factor d t ≤ 12 := by
  unfold factor
  linarith [e.stop_at ht,mul_le_mul_of_nonneg_right e.hi ht.1]

end Step

end
end Theory.KitaevStrict.JW.Stages
