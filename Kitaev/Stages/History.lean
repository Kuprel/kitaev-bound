import Kitaev.Stages.Flow
import Kitaev.Stages.Choice

/-!
# Composing the propagation estimates

The short evolution in each stage is applied backwards before moving
through the earlier stages. Its weighted bound is multiplied by the
exponential of its cost, while errors from the discarded times add.
All bounds hold in every admissible weight for a later stage.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {u x : Register N} {a a₀ b t q l r D M J K U V : ℝ} {m : ℕ}

/-- The accumulated scale is bounded by completing the square in the base cost. -/
def exposure (b J : ℝ) := 3*b/4+J/115000

theorem exposure_mono {b b' J J' : ℝ} (e : b ≤ b') (h : J ≤ J') :
    exposure b J ≤ exposure b' J' := by unfold exposure;linarith

theorem exposure_next (b J a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    a*t + exposure b J ≤ exposure (b+t) (J+baseCost a t) := by
  unfold exposure baseCost transportJ
  linarith [mul_nonneg (sq_nonneg (73840*a-112017)) ht]

def loss (D q t : ℝ) := Choice.long.lossRate q*D*t

theorem Window.old (w : Window a q l) (h : Scale a₀) (k : a₀ ≤ a) : Window a₀ q l :=
  ⟨h,w.unit,k.trans w.lower,w.upper⟩

/-- All admissible weights at every later scale are tracked. -/
structure Travel (u : Register N) (a b J K U V : ℝ) : Prop extends Frame u, Scale a where
  start : 0 ≤ b
  spent : 0 ≤ J
  extra : 0 ≤ K
  fifth : 0 ≤ U
  seventeenth : 0 ≤ V
  estimates : ∀ (c : Choice) {q l : ℝ} (w : Window a q l), c.valid q → ∀ {m : ℕ}, (m:ℝ) ≤ 1800000*q^2 →
    ∀ {x : Register N} {D M : ℝ}, ‖x‖ ≤ D → (expWeight (c.allowed w)).Has x M →
    M * exp (c.total J K U V l) ≤ D * (expWeight (c.allowed w)).w m →
    ∀ {L : ℕ} {A B : ℝ}, 12*L ≤ N → Side.Has (c.length l q) L x A B →
    ∃ z, ‖z‖ ≤ D ∧ (expWeight (c.allowed w)).Has z (M * exp (c.total J K U V l)) ∧
      Side.Has (c.length l q) L z (A*exp ((c.total J K U V l)/2)) (B*exp (2*(c.total J K U V l))) ∧
      ‖adj u x - z‖ ≤ c.lossRate q*D*exposure b J

theorem Travel.initial : Travel (1:Register N) (411/1000) 0 0 0 0 0 := by
  refine ⟨Frame.initial,⟨le_rfl,by norm_num⟩,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,?_⟩
  intro c q l w valid m hm x D M dx hx _ L A B _ s
  exact ⟨x,dx,by simpa [c.zero] using hx,by simpa [c.zero] using s,by simp [exposure]⟩

theorem cutEstimate (c : Choice) (hN : 18 < N) (w : Window a q l) (valid : c.valid q) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hs : b+t ≤ 1/640) (hm : (m:ℝ) ≤ 1800000*q^2) (dx : ‖x‖ ≤ D)
    (hx : (expWeight (c.allowed w)).Has x M)
    (hc : M * exp (c.rate a l*t) ≤ D * (expWeight (c.allowed w)).w m) :
    (expWeight (c.allowed w)).Has (adj (cutFlow N a b (c.cutoff q) t) x) (M * exp (c.rate a l*t)) ∧
    ‖adj (flow N a b t) x - adj (cutFlow N a b (c.cutoff q) t) x‖ ≤ c.lossRate q*D*a*t := by
  have e := evolution (by omega : 2 < N) a b
  have f := cutEvolution (by omega : 2 < N) a b (c.cutoff q)
  have rate (z : ℝ) (hz : z ∈ Icc 0 t) :
      (expWeight (c.allowed w)).Rate (cutGen N a b (c.cutoff q) z) (c.rate a l) :=
    c.rate_control hN w valid ⟨add_nonneg hb hz.1,by linarith [hz.2]⟩
  have ha := w.pos
  have hl := ha.trans_le w.lower
  have hj : 0 ≤ c.rate a l := c.rate_nn ha hl
  refine ⟨propagate_adjoint hj f rate hx ht,?_⟩
  have v (z : ℝ) (hz : z ∈ Icc 0 t) :
      ‖br (-pathGen N a b (t-z) - -cutGen N a b (c.cutoff q) (t-z))
        (adj (star (cutFlow N a b (c.cutoff q) (t-z) * star (cutFlow N a b (c.cutoff q) t))) x)‖ ≤
        c.lossRate q*D*a := by
    rw [neg_sub_neg,br_sub',norm_sub_rev,← br_sub']
    apply c.error_control hN w valid ⟨by linarith [hz.2],by linarith [hz.1]⟩ hm
    · rw [adj_norm (adj_star_mem ((f.reverse t).unit z))]
      exact dx
    have a' := propagate hj (f.reverse t) (W:=expWeight (c.allowed w))
      (fun y hy => (rate (t-y) ⟨by linarith [hy.2,hz.2],by linarith [hy.1]⟩).neg)
      hx hz.1
    have hM := (norm_nonneg _).trans hx.1
    exact a'.mono ((mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2 hj)) hM).trans hc)
  simpa only [sub_self,e.init,f.init,one_mul,star_star] using compare_evolutions
    (e.reverse t) (f.reverse t) x ht v

theorem cut_sides (c : Choice) {L : ℕ} {A B : ℝ} (hN : 18 < N) (w : Window a q l) (valid : c.valid q) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hs : b+t ≤ 1/640) (hL : 12*L ≤ N) (v : Side.Has (c.length l q) L x A B) :
    Side.Has (c.length l q) L (adj (cutFlow N a b (c.cutoff q) t) x)
      (A*exp ((c.rate a l*t)/2)) (B*exp (2*(c.rate a l*t))) := by
  have hp := w.pos
  have hl := hp.trans_le w.lower
  have hj : 0 ≤ c.rate a l := c.rate_nn hp hl
  have d := Side.backward (c.allowed w) hj (cutEvolution (by omega : 2 < N) a b (c.cutoff q))
    (fun z hz => c.sides_control hL hN w valid ⟨add_nonneg hb hz.1,by linarith [hz.2]⟩) v ht
  rwa [mul_div_right_comm,← mul_assoc (2:ℝ) _ t]

theorem Travel.advance (p : Travel u a₀ b J K U V) (hN : 18 < N) (ha : Scale a) (ka : a₀ ≤ a)
    (ht : 0 ≤ t) (hs : b+t ≤ 1/640) :
    Travel (along u a b t) a (b+t) (J+baseCost a t) (K+extraCost a t) (U+fifthCost a t) (V+seventeenthCost a t) := by
  have hp := ha.pos
  refine ⟨p.along_frame (by omega) _ _ _,ha,add_nonneg p.start ht,
    add_nonneg p.spent (by unfold baseCost transportJ;positivity),
    add_nonneg p.extra (by unfold extraCost transportK;positivity),
    add_nonneg p.fifth (by unfold fifthCost transportU;positivity),
    add_nonneg p.seventeenth (by unfold seventeenthCost transportV;positivity),?_⟩
  intro c q l w valid m hm x D M dx hx hc L A B hL side
  rw [c.advance] at hc ⊢
  rw [exp_add,← mul_assoc] at hc ⊢
  have hl := hp.trans_le w.lower
  have nn := c.total_nn p.spent p.extra p.fifth p.seventeenth hl
  have hM := (norm_nonneg _).trans hx.1
  have h := (le_mul_of_one_le_right (by positivity : 0 ≤ M * exp (c.rate a l*t))
    (one_le_exp_iff.mpr (by positivity))).trans hc
  obtain ⟨hv,he⟩ := cutEstimate c hN w valid p.start ht hs hm dx hx h
  have ku := (cutEvolution (by omega : 2 < N) a b (c.cutoff q)).unit t
  obtain ⟨z,dz,hz,hzSide,hz'⟩ := p.estimates c (w.old p.toScale ka) valid hm
    ((adj_norm ku _).le.trans dx) hv hc hL (cut_sides c hN w valid p.start ht hs hL side)
  refine ⟨z,dz,hz,?_,?_⟩
  · rw [add_div,exp_add,mul_add,exp_add,← mul_assoc,← mul_assoc]
    exact hzSide
  rw [along,← adj_comp]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (adj u (adj (cutFlow N a b (c.cutoff q) t) x)) _).trans
  rw [← adj_sub,adj_norm p.unit]
  have hd := (norm_nonneg _).trans dx
  apply (add_le_add he hz').trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (exposure_next b J a ht)
    (mul_nonneg (c.loss_nn q) hd))
  exact le_of_eq (by ring)

theorem Travel.tail (p : Travel u a b J K U V) (hq : 1 ≤ q) (hm : (m:ℝ) ≤ 1800000*q^2)
    (mp : 1 ≤ m) {n : ℕ} (hx : Off 0 n x) (dx : ‖x‖ ≤ D) :
    JW.tail (m-1) (adj u x) ≤ loss D q (exposure b J) +
      D*exp ((n:ℝ)/(780*(a*q)) + (J+K/a) - (m:ℝ)/(780*(a*q))) := by
  have w : Window a q a := ⟨p.toScale,hq,le_rfl,p.hi⟩
  let W := expWeight w.allowed
  have hd := (norm_nonneg _).trans dx
  rw [show 780*(a*q) = 1300*width a q by unfold width;ring,exp_sub,exp_add,← mul_div_assoc,← mul_assoc]
  change _ ≤ loss D q (exposure b J) + D*W.w n*exp (J+K/a)/W.w m
  by_cases h : D*W.w n*exp (J+K/a) ≤ D*W.w m
  · obtain ⟨z,_,hz,_,he⟩ := p.estimates .long w trivial hm dx (Weight.of_off W hx dx) h
      (by omega : 12*0 ≤ N) (Side.Has.of_off w.allowed hx dx 0)
    have h' := hz.2 (m-1)
    rw [Nat.sub_add_cancel mp] at h'
    exact (sub_le_iff_le_add.mp (tail_compare (m-1) _ z)).trans
      (add_le_add he ((le_div_iff₀ (W.pos _)).mpr h'))
  have h' := le_of_not_ge h
  apply (tail_norm ..).trans
  rw [adj_norm p.unit]
  exact (dx.trans ((le_div_iff₀ (W.pos _)).mpr h')).trans
    (le_add_of_nonneg_left (by have := p.start;have := p.spent; unfold loss Choice.lossRate exposure; positivity))

end
end Theory.KitaevStrict.JW.Stages
