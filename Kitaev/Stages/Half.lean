import Kitaev.Upper.Front

/-!
# Two cuts per site

Pair each full extension with the intermediate Hamiltonian which adds
the first Majorana. Its last term commutes with the preceding full
flow. We keep a separate bound on that short difference.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Half

variable {A : Type*} [CStarAlgebra A] {U V : ℕ → A} {x : A} {M d : ℕ} {D : ℝ}

/-- The moving-boundary estimate with the rate rescaled to 573/250. -/
theorem sweep {H K : A} (h : IsSelfAdjoint H) (k : IsSelfAdjoint K)
    (x : A) (hd : 0 ≤ D)
    (c : ∀ u, ‖br (K-H) (evolve H u x)‖ ≤ 573/250*(D*Real.exp (573/250*|u|))) (t : ℝ) :
    ‖evolve H t x - evolve K t x‖ ≤ D*Real.exp (573/250*|t|) := by
  have sc (B : A) (u : ℝ) : evolve ((300/191:ℝ) • B) u x = evolve B (300/191*u) x := by
    rw [evolve,evolve,wave,wave,smul_comm Complex.I (300/191:ℝ),smul_smul,mul_comm u]
  have b (u : ℝ) : ‖br ((300/191:ℝ) • K - (300/191:ℝ) • H) (evolve ((300/191:ℝ) • H) u x)‖ ≤
      18/5*(D*Real.exp (18/5*|u|)) := by
    rw [sc,← smul_sub,br,smul_mul_assoc,mul_smul_comm,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have v := c (300/191*u)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 300/191),show (573:ℝ)/250*(300/191*|u|)=18/5*|u| by ring] at v
    exact (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 300/191)).trans_eq (by ring)
  have z := Theory.KitaevStrict.drift ((IsSelfAdjoint.all _).smul h)
    ((IsSelfAdjoint.all _).smul k) x hd b (191/300*t)
  rw [sc,sc,show (300:ℝ)/191*(191/300*t)=t by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 191/300),
    show (18:ℝ)/5*(191/300*|t|)=573/250*|t| by ring] at z
  exact z

theorem start_pos {H K : A} {E : ℝ} (h : IsSelfAdjoint H) (k : IsSelfAdjoint K)
    (x : A) {t : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ E)
    (c : ∀ u, ‖br (K-H) (evolve H u x)‖ ≤ D + 573/250*(E*Real.exp (573/250*|u|))) :
    ‖evolve H t x - evolve K t x‖ ≤ D*t + E*Real.exp (573/250*t) := by
  let f (u : ℝ) := adj (wave K u) (evolve H u x)
  let d (u : ℝ) := adj (wave K u) (Complex.I • br (H-K) (evolve H u x))
  have a (u : ℝ) : HasDerivAt f (d u) u := by
    have z := (wave_path k).derivative (evolve_deriv h x u)
    rw [br_rev K (evolve H u x), ← smul_add, ← sub_eq_add_neg, ← br_sub'] at z
    exact z
  have b (u : ℝ) (hu : u ∈ Ico 0 t) : ‖d u‖ ≤ D + 573/250*(E*Real.exp (573/250*u)) := by
    dsimp only [d]
    rw [adj_norm (wave_unit k _),norm_smul,Complex.norm_I,one_mul,
      show H-K=-(K-H) by abel,show br (-(K-H)) (evolve H u x) = -br (K-H) (evolve H u x)
        by rw [br,br,neg_mul,mul_neg];abel,norm_neg]
    simpa only [abs_of_nonneg hu.1] using c u
  have df (u : ℝ) : HasDerivAt (fun u => D*u + E*Real.exp (573/250*u))
      (D + 573/250*(E*Real.exp (573/250*u))) u := by
    convert ((hasDerivAt_id' u).const_mul D).add (((((hasDerivAt_id' u).const_mul (573/250:ℝ))).exp).const_mul E) using 1 <;>
      first | rfl | ring
  have dd (u : ℝ) : HasDerivAt (fun u => f u - f 0) (d u) u := (a u).sub_const _
  have z := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun u => f u - f 0) (f' := d)
    (B := fun u => D*u + E*Real.exp (573/250*u)) (B' := fun u => D + 573/250*(E*Real.exp (573/250*u)))
    (fun u _ => (dd u).continuousAt.continuousWithinAt)
    (fun u _ => (dd u).hasDerivWithinAt) (by simpa using hd)
    df b (right_mem_Icc.mpr ht)
  dsimp only [f] at z
  rw [wave_zero,evolve_zero,adj_id] at z
  rw [← adj_norm (wave_unit k t),adj_sub,show evolve K t x = adj (star (wave K t)) x from rfl,
    adj_cancel (wave_unit k t)]
  exact z


theorem start {H K : A} {E : ℝ} (h : IsSelfAdjoint H) (k : IsSelfAdjoint K) (x : A)
    (hd : 0 ≤ E)
    (c : ∀ u, ‖br (K-H) (evolve H u x)‖ ≤ D + 573/250*(E*Real.exp (573/250*|u|))) (t : ℝ) :
    ‖evolve H t x - evolve K t x‖ ≤ D*|t| + E*Real.exp (573/250*|t|) := by
  rcases le_total 0 t with a|a
  · rw [abs_of_nonneg a]; exact start_pos h k x a hd c
  have w (H : A) (v : ℝ) : evolve (-H) v x = evolve H (-v) x := by simp [evolve,wave]
  have e (u : ℝ) : ‖br ((-K)-(-H)) (evolve (-H) u x)‖ ≤ D + 573/250*(E*Real.exp (573/250*|u|)) := by
    have y := c (-u)
    rw [w,show -K- -H= -(K-H) by abel,
      show br (-(K-H)) (evolve H (-u) x) = -br (K-H) (evolve H (-u) x)
        by rw [br,br,neg_mul,mul_neg];abel,norm_neg]
    rwa [abs_neg] at y
  have v := start_pos h.neg k.neg x (neg_nonneg.mpr a) hd e
  rw [w,w,neg_neg] at v
  rwa [abs_of_nonpos a]

/-- The first neighboring cut sees one new triple and the short displacement. -/
theorem launch_bound {H K : A} {E : ℝ} (h : IsSelfAdjoint H) (k : IsSelfAdjoint K)
    (x : A) (hd : 0 ≤ D) (he : 0 ≤ E)
    (c : ∀ u, ‖br (K-H) (evolve H u x)‖ ≤ D + E * Real.exp (573/250*|u|)) (t : ℝ) :
    ‖evolve H t x - evolve K t x‖ ≤ (5/31*D+E/(573/250))*Real.exp (573/250*|t|) := by
  have e (u : ℝ) : ‖br (K-H) (evolve H u x)‖ ≤
      D + 573/250*(E/(573/250)*Real.exp (573/250*|u|)) := by linarith [c u]
  apply (start h k x (by positivity) e t).trans
  have m := mul_le_mul_of_nonneg_right (add_one_le_exp (573/250*|t|-1)) (exp_pos 1).le
  rw [← exp_add,sub_add_cancel] at m
  have w : |t| ≤ 5/31*exp (573/250*|t|) := by
    linarith only [m,abs_nonneg t,mul_le_mul_of_nonneg_left exp_one_gt_d9.le (abs_nonneg t)]
  linarith only [mul_le_mul_of_nonneg_left w hd]

/-- A constant flux gives a linear estimate at the two starting cuts. -/
theorem start_bound {H K : A} (h : IsSelfAdjoint H) (k : IsSelfAdjoint K)
    (x : A) (hd : 0 ≤ D) (c : ∀ u, ‖br (K-H) (evolve H u x)‖ ≤ D) (t : ℝ) :
    ‖evolve H t x - evolve K t x‖ ≤ 5/31*D*Real.exp (573/250*|t|) := by
  let f (u : ℝ) := adj (wave K u) (evolve H u x)
  let d (u : ℝ) := adj (wave K u) (Complex.I • br (H-K) (evolve H u x))
  have a (u : ℝ) : HasDerivAt f (d u) u := by
    have z := (wave_path k).derivative (evolve_deriv h x u)
    rw [br_rev K (evolve H u x), ← smul_add, ← sub_eq_add_neg, ← br_sub'] at z
    exact z
  have b (u : ℝ) (_ : u ∈ (Set.univ : Set ℝ)) : ‖d u‖ ≤ D := by
    dsimp only [d]
    rw [adj_norm (wave_unit k _),norm_smul,Complex.norm_I,one_mul,
      show H-K=-(K-H) by abel,show br (-(K-H)) (evolve H u x) = -br (K-H) (evolve H u x)
        by rw [br,br,neg_mul,mul_neg];abel,norm_neg]
    exact c u
  have z := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=f)
    (fun u _ => (a u).hasDerivWithinAt) b (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ 0) (Set.mem_univ t)
  dsimp only [f] at z
  rw [wave_zero,evolve_zero,adj_id,sub_zero,Real.norm_eq_abs] at z
  rw [← adj_norm (wave_unit k t),adj_sub,show evolve K t x = adj (star (wave K t)) x from rfl,
    adj_cancel (wave_unit k t)]
  apply z.trans
  have m := mul_le_mul_of_nonneg_right (add_one_le_exp (573/250*|t|-1)) (exp_pos 1).le
  rw [← exp_add,sub_add_cancel] at m
  have w : |t| ≤ 5/31*exp (573/250*|t|) := by
    linarith only [m,abs_nonneg t,mul_le_mul_of_nonneg_left exp_one_gt_d9.le (abs_nonneg t)]
  linarith only [mul_le_mul_of_nonneg_left w hd]

def cost (D : ℝ) (d : ℕ) : ℝ := 19/100*(D/(9/5)^d)

def distAt (x H K : A) (t : ℝ) := ‖evolve H t x - evolve K t x‖
def fluxAt (x H K : A) (t : ℝ) := ‖br (K-H) (evolve H t x)‖

/-- The layer from U to V carries a nearest-neighbor term and a triple.
The layer from V to the next U consists of one nearest-neighbor term. -/
structure Track (x : A) (U V : ℕ → A) (M : ℕ) : Prop where
  selfU : ∀ d, IsSelfAdjoint (U d)
  selfV : ∀ d, IsSelfAdjoint (V d)
  tip : ∀ d, d ≤ M → ∀ t (y : A),
    ‖br (U (d+1)-V d) y‖ ≤ 311/620*‖evolve (U d) t x-y‖
  step : ∀ d, d+2 ≤ M → ∀ t, fluxAt x (U (d+2)) (V (d+2)) t ≤
      311/620*distAt x (V (d+1)) (U (d+2)) t + 1/2*distAt x (U d) (U (d+2)) t
  pair : ∀ d, d+2 ≤ M → ∀ t, fluxAt x (U (d+2)) (U (d+2+2)) t ≤
      311/620*distAt x (V (d+1)) (U (d+2)) t +
      42352/100000*distAt x (U d) (U (d+2)) t +
      113/1000*distAt x (U d) (U (d+1)) t +
      347/1000*distAt x (U (d+1)) (U (d+2)) t
  second : 1 ≤ M → ∀ t,
    fluxAt x (U 1) (V 1) t ≤ 1/2*‖x‖ + 311/620*distAt x (V 0) (U 1) t ∧
    fluxAt x (U 1) (U 3) t ≤ 1/2*‖x‖ + 311/620*distAt x (V 0) (U 1) t +
      1/2*distAt x (U 0) (U 1) t
  start : ∀ d, d ≤ M → ∀ t,
    fluxAt x (U d) (V d) t ≤ 621/620*‖x‖ ∧
    fluxAt x (U d) (U (d+2)) t ≤ 931/620*‖x‖

structure Span (x : A) (U V : ℕ → A) (D : ℝ) (d : ℕ) : Prop where
  mid : ∀ t, distAt x (U d) (V d) t ≤ cost D d*exp (573/250*|t|)
  one : ∀ t, distAt x (U d) (U (d+1)) t ≤ cost D d*exp (573/250*|t|)
  two : ∀ t, distAt x (U d) (U (d+2)) t ≤
    517/400*cost D d*exp (573/250*|t|)
  tip : ∀ t, distAt x (V d) (U (d+1)) t ≤
    219/1000*cost D d*exp (573/250*|t|)

namespace Track

variable (p : Track x U V M) (hx : ‖x‖ ≤ D)
include p

theorem flux_one (hd : d ≤ M) (t : ℝ) :
    fluxAt x (U d) (U (d+1)) t ≤ fluxAt x (U d) (V d) t := by
  have e := p.tip d hd t (evolve (U d) t x)
  rw [sub_self,norm_zero,mul_zero,norm_le_zero_iff] at e
  rw [fluxAt,show U (d+1)-U d = V d-U d+(U (d+1)-V d) by abel,br_add',e,add_zero]
  exact le_rfl

include hx

theorem at_two (hd : d+2 ≤ M) (a : Span x U V D d) (b : Span x U V D (d+1)) (t : ℝ) :
    fluxAt x (U (d+2)) (V (d+2)) t ≤ 573/250*(cost D (d+2)*exp (573/250*|t|)) ∧
    fluxAt x (U (d+2)) (U (d+2+2)) t ≤
      573/250*(517/400*cost D (d+2)*exp (573/250*|t|)) := by
  have hd' := (norm_nonneg x).trans hx
  have nf : 0 ≤ cost D (d+2)*exp (573/250*|t|) := by unfold cost;positivity
  have f : cost D (d+1) = 9/5 * cost D (d+2) := by
    rw [cost,cost,pow_succ _ (d+1)];ring
  have g : cost D d = 81/25 * cost D (d+2) := by
    rw [cost,cost,pow_add];ring
  have j := a.two t
  have k := b.tip t
  have l := b.one t
  rw [g] at j
  rw [f] at k l
  have v := p.step d hd t
  have z : fluxAt x (U (d+2)) (V (d+2)) t ≤
      573/250*(cost D (d+2)*exp (573/250*|t|)) := by linarith only [nf,v,j,k]
  refine ⟨z, (p.pair d hd t).trans ?_⟩
  have w := a.one t
  rw [g] at w
  linarith only [w,j,k,l,nf]

theorem span (hd : d ≤ M) : Span x U V D d := by
  have nn := (norm_nonneg x).trans hx
  induction d using Nat.strong_induction_on
  rename_i d ih
  have nc : 0 ≤ cost D d := by unfold cost;positivity
  suffices h : (∀ t, distAt x (U d) (V d) t ≤ cost D d*exp (573/250*|t|)) ∧
      (∀ t, distAt x (U d) (U (d+1)) t ≤ cost D d*exp (573/250*|t|)) ∧
      (∀ t, distAt x (U d) (U (d+2)) t ≤ 517/400*cost D d*exp (573/250*|t|)) by
    refine ⟨h.1,h.2.1,h.2.2,fun t => sweep (p.selfV d) (p.selfU (d+1)) x
      (by positivity) ?_ t⟩
    intro u
    apply (p.tip d hd u _).trans
    apply (mul_le_mul_of_nonneg_left (h.1 u) (by norm_num : (0:ℝ) ≤ 311/620)).trans
    linarith [show 0 ≤ cost D d * exp (573/250*|u|) by positivity]
  by_cases hn : d = 0
  · have f : 19/100*D ≤ cost D d := by simp [hn,cost]
    have e : 5/31*(621/620*‖x‖) ≤ cost D d := by linarith
    have e' : 5/31*(931/620*‖x‖) ≤ 517/400*cost D d := by linarith
    refine ⟨fun t => ?_,fun t => ?_,fun t => ?_⟩
    · exact (start_bound (p.selfU _) (p.selfV _) x (by positivity)
        (fun u => (p.start d hd u).1) t).trans (mul_le_mul_of_nonneg_right e (exp_pos _).le)
    · exact (start_bound (p.selfU _) (p.selfU (d+1)) x (by positivity)
        (fun u => (p.flux_one hd u).trans (p.start d hd u).1) t).trans
        (mul_le_mul_of_nonneg_right e (exp_pos _).le)
    · exact (start_bound (p.selfU _) (p.selfU (d+2)) x (by positivity)
        (fun u => (p.start d hd u).2) t).trans (mul_le_mul_of_nonneg_right e' (exp_pos _).le)
  by_cases e : d = 1
  · subst d
    have f := ih 0 (by decide) (by omega)
    have a (u : ℝ) : fluxAt x (U 1) (V 1) u ≤
        1/2*D + (21/1000*D)*exp (573/250*|u|) := by
      have v := f.tip u
      simp only [cost,pow_zero,div_one] at v
      linarith only [v,hx,(p.second hd u).1,show 0 ≤ D*exp (573/250*|u|) by positivity]
    have b (u : ℝ) : fluxAt x (U 1) (U 3) u ≤
        1/2*D + (116/1000*D)*exp (573/250*|u|) := by
      have v := f.tip u
      have w := f.one u
      simp only [cost,pow_zero,div_one] at v w
      linarith only [v,w,hx,(p.second hd u).2,show 0 ≤ D*exp (573/250*|u|) by positivity]
    have g : 5/31*(1/2*D)+(21/1000*D)/(573/250) ≤ cost D 1 := by unfold cost;norm_num;linarith
    have q : 5/31*(1/2*D)+(116/1000*D)/(573/250) ≤ 517/400*cost D 1 := by unfold cost;norm_num;linarith
    refine ⟨fun t => ?_,fun t => ?_,fun t => ?_⟩
    · exact (launch_bound (p.selfU _) (p.selfV _) x (by positivity) (by positivity)
        a t).trans (mul_le_mul_of_nonneg_right g (exp_pos _).le)
    · exact (launch_bound (p.selfU _) (p.selfU _) x (by positivity) (by positivity)
        (fun u => (p.flux_one hd u).trans (a u)) t).trans (mul_le_mul_of_nonneg_right g (exp_pos _).le)
    · exact (launch_bound (p.selfU _) (p.selfU _) x (by positivity) (by positivity)
        b t).trans (mul_le_mul_of_nonneg_right q (exp_pos _).le)
  obtain ⟨i,rfl⟩ : ∃ i, d = i+2 := ⟨d-2,by omega⟩
  have r := p.at_two hx hd (ih i (by omega) (by omega)) (ih (i+1) (by omega) (by omega))
  have m (u : ℝ) : fluxAt x (U (i+2)) (V (i+2)) u ≤
      573/250*(cost D (i+2)*exp (573/250*|u|)) := by
    linarith [(r u).1,show 0 ≤ cost D (i+2)*exp (573/250*|u|) by positivity]
  exact ⟨sweep (p.selfU _) (p.selfV _) x nc m,
    sweep (p.selfU _) (p.selfU _) x nc (fun u => (p.flux_one hd u).trans (m u)),
    sweep (p.selfU _) (p.selfU _) x (by positivity) (fun u => (r u).2)⟩

end Track

end Half

end
end Theory.KitaevStrict.JW.Stages
