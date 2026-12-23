import Kitaev.Upper.EndTerms

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval


/-! ### A differential estimate for a moving boundary -/

section
variable {A : Type*} [CStarAlgebra A] {H K : A} {D : ℝ}

theorem br_smul' (g : ℝ) (x y : A) : br (g • x) y = g • br x y := by
  rw [br,br,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem br_scale {g : ℝ} (hg : 0 ≤ g) (x y : A) : ‖br (g • x) y‖ = g*‖br x y‖ := by
  rw [br_smul',norm_smul,Real.norm_eq_abs,abs_of_nonneg hg]

theorem drift_pos (h : IsSelfAdjoint H) (k : IsSelfAdjoint K)
    (x : A) {t : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ D)
    (c : ∀ u, ‖br (K-H) (evolve H u x)‖ ≤ 18/5*(D*Real.exp (18/5*|u|))) :
    ‖evolve H t x - evolve K t x‖ ≤ D*Real.exp (18/5*t) := by
  let f (u : ℝ) := adj (wave K u) (evolve H u x)
  let d (u : ℝ) := adj (wave K u) (Complex.I • br (H-K) (evolve H u x))
  have a (u : ℝ) : HasDerivAt f (d u) u := by
    have z := (wave_path k).derivative (evolve_deriv h x u)
    rw [br_rev K (evolve H u x), ← smul_add, ← sub_eq_add_neg, ← br_sub'] at z
    exact z
  have b (u : ℝ) (hu : u ∈ Ico 0 t) : ‖d u‖ ≤ 18/5*(D*Real.exp (18/5*u)) := by
    dsimp only [d]
    rw [adj_norm (wave_unit k _),norm_smul,Complex.norm_I,one_mul,
      show H-K=-(K-H) by abel,show br (-(K-H)) (evolve H u x) = -br (K-H) (evolve H u x)
        by rw [br,br,neg_mul,mul_neg];abel,norm_neg]
    simpa only [abs_of_nonneg hu.1] using c u
  have df (u : ℝ) : HasDerivAt (fun u => D*Real.exp (18/5*u))
      (18/5*(D*Real.exp (18/5*u))) u := by
    convert ((((hasDerivAt_id' u).const_mul (18/5:ℝ))).exp).const_mul D using 1 <;>
      first | rfl | ring
  have dd (u : ℝ) : HasDerivAt (fun u => f u - f 0) (d u) u := (a u).sub_const _
  have z := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun u => f u - f 0) (f' := d)
    (B := fun u => D*Real.exp (18/5*u)) (B' := fun u => 18/5*(D*Real.exp (18/5*u)))
    (fun u _ => (dd u).continuousAt.continuousWithinAt)
    (fun u _ => (dd u).hasDerivWithinAt) (by simpa using hd)
    df b (right_mem_Icc.mpr ht)
  dsimp only [f] at z
  rw [wave_zero,evolve_zero,adj_id] at z
  rw [← adj_norm (wave_unit k t),adj_sub,show evolve K t x = adj (star (wave K t)) x from rfl,
    adj_cancel (wave_unit k t)]
  exact z


theorem drift (h : IsSelfAdjoint H) (k : IsSelfAdjoint K) (x : A)
    (hd : 0 ≤ D)
    (c : ∀ u, ‖br (K-H) (evolve H u x)‖ ≤ 18/5*(D*Real.exp (18/5*|u|))) (t : ℝ) :
    ‖evolve H t x - evolve K t x‖ ≤ D*Real.exp (18/5*|t|) := by
  rcases le_total 0 t with a|a
  · rw [abs_of_nonneg a]; exact drift_pos h k x a hd c
  have w (H : A) (v : ℝ) : evolve (-H) v x = evolve H (-v) x := by simp [evolve,wave]
  have e (u : ℝ) : ‖br ((-K)-(-H)) (evolve (-H) u x)‖ ≤ 18/5*(D*Real.exp (18/5*|u|)) := by
    have y := c (-u)
    rw [w,show -K- -H= -(K-H) by abel,
      show br (-(K-H)) (evolve H (-u) x) = -br (K-H) (evolve H (-u) x)
        by rw [br,br,neg_mul,mul_neg];abel,norm_neg]
    rwa [abs_neg] at y
  have v := drift_pos h.neg k.neg x (neg_nonneg.mpr a) hd e
  rw [w,w,neg_neg] at v
  rwa [abs_of_nonpos a]

/-- Consecutive truncations of an interval can differ by one or two sites. -/
def Jump (x : A) (K : ℕ → A) (d k : ℕ) (t : ℝ) :=
  ‖evolve (K d) t x - evolve (K (d+k)) t x‖

def jumpFactor (k : ℕ) : ℝ := if k = 1 then 1 else 32/25

def CostAt (D : ℝ) (d : ℕ) : ℝ := 4*D/2^d

theorem path_bound {K : ℕ → A} {x : A} {M : ℕ} (hx : ‖x‖ ≤ D)
    (sa : ∀ d, IsSelfAdjoint (K d))
    (v : ∀ d, d+2 ≤ M → ∀ k, (k=1 ∨ k=2) → ∀ t,
      ‖br (K (d+2+k)-K (d+2)) (evolve (K (d+2)) t x)‖ ≤
      JW.nearFlux k*Jump x K (d+1) 1 t + 1/2*Jump x K d 2 t)
    {d k : ℕ} (hd : d ≤ M) (hk : k=1 ∨ k=2) (t : ℝ) :
    Jump x K d k t ≤ jumpFactor k * CostAt D d * Real.exp (18/5*|t|) := by
  have nn := (norm_nonneg x).trans hx
  induction d using Nat.strong_induction_on generalizing k t
  rename_i d ih
  have p : 1 ≤ jumpFactor k := by unfold jumpFactor; split <;> norm_num
  have pk : 0 < jumpFactor k := by linarith
  rcases d with _|_|d
  · have b := norm_sub_le (evolve (K 0) t x) (evolve (K (0+k)) t x)
    rw [evolve_norm (sa _),evolve_norm (sa _)] at b
    apply b.trans
    apply le_trans _ (le_mul_of_one_le_right (by unfold CostAt; positivity)
      (Real.one_le_exp_iff.mpr (by positivity)))
    unfold CostAt
    norm_num
    nlinarith
  · have b := norm_sub_le (evolve (K 1) t x) (evolve (K (1+k)) t x)
    rw [evolve_norm (sa _),evolve_norm (sa _)] at b
    apply b.trans
    apply le_trans _ (le_mul_of_one_le_right (by unfold CostAt; positivity)
      (Real.one_le_exp_iff.mpr (by positivity)))
    unfold CostAt
    norm_num
    nlinarith
  apply drift (sa _) (sa _) x (by unfold CostAt;positivity) _ t
  intro u
  have r := ih (d+1) (by omega) (show d+1 ≤ M by omega) (Or.inl rfl) u
  have l := ih d (by omega) (show d ≤ M by omega) (Or.inr rfl) u
  apply (v d hd k hk u).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left r (by unfold JW.nearFlux; split <;> norm_num))
    (mul_le_mul_of_nonneg_left l (by norm_num))).trans
  have f : CostAt D (d+1) = 2 * CostAt D (d+2) := by
    rw [CostAt,CostAt,pow_succ _ (d+1)];ring
  have g : CostAt D d = 4 * CostAt D (d+2) := by
    rw [CostAt,CostAt,pow_add];ring
  rw [f,g]
  have nn' : 0 ≤ CostAt D (d+2)*Real.exp (18/5*|u|) := by unfold CostAt;positivity
  unfold jumpFactor JW.nearFlux
  rcases hk with rfl|rfl <;> norm_num <;> linarith

end

section
variable {A : Type*} [CStarAlgebra A] {D : ℝ}

theorem flux_bound {K : ℕ → A} {x : A} {m : ℕ} (hx : ‖x‖ ≤ D)
    (sa : ∀ d, IsSelfAdjoint (K d))
    (v : ∀ d, d+2 ≤ m+2 → ∀ k, (k=1 ∨ k=2) → ∀ t,
      ‖br (K (d+2+k)-K (d+2)) (evolve (K (d+2)) t x)‖ ≤
      JW.nearFlux k*Jump x K (d+1) 1 t + 1/2*Jump x K d 2 t)
    (t : ℝ) :
    ‖br (K (m+2+2)-K (m+2)) (evolve (K (m+2)) t x)‖ ≤
      18/5 * (2*(D/2^m)*Real.exp (18/5*|t|)) := by
  have r := path_bound hx sa v (show m+1 ≤ m+2 by omega) (Or.inl rfl) t
  have l := path_bound hx sa v (show m ≤ m+2 by omega) (Or.inr rfl) t
  apply (v m le_rfl 2 (Or.inr rfl) t).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left r (by unfold JW.nearFlux; split <;> norm_num))
    (mul_le_mul_of_nonneg_left l (by norm_num))).trans
  have f : CostAt D (m+1) = 2 * (D/2^m) := by rw [CostAt,pow_succ];ring
  have g : CostAt D m = 4 * (D/2^m) := by rw [CostAt];ring
  rw [f,g]
  have := (norm_nonneg _).trans hx
  norm_num [jumpFactor,JW.nearFlux]
  linarith [show 0 ≤ (D/2^m)*Real.exp (18/5*|t|) by positivity]

end

namespace JW
variable {N : ℕ} [NeZero N] {s g D : ℝ} {a b : ℤ} {x : Register N} {m : ℕ}

theorem right_travel (hN : 2 < N) (hg : Slow N s g) (hx : Off 0 2 x)
    (nx : ‖x‖ ≤ D) (lo : a ≤ -2) (hi : b+2 ≤ a+N) (hb : b=m+5) (t : ℝ) :
    ‖br (g • restricted N s a (b+2)-g • restricted N s a b) (evolve (g • restricted N s a b) t x)‖ ≤
      18/5 * (2*(D/2^m)*Real.exp (18/5*|t|)) := by
  let K (d : ℕ) := g • restricted N s a (3+d)
  have sa (d : ℕ) : IsSelfAdjoint (K d) := .smul (.all g) (restricted_sa hN)
  have l (d : ℕ) (u : ℝ) : Within a (3+d) (evolve (K d) u x) :=
    (restricted_here.real g).flow (hx.base.mono lo (by omega)) (sa d) u
  rw [show b+2=3+↑(m+2+2:ℕ) by omega,show b=3+↑(m+2:ℕ) by omega]
  apply flux_bound (K:=K) nx sa _ t
  intro d hd k hk u
  have z := right_flux hg (by omega : a+2 ≤ 3+↑(d+2:ℕ)) (by omega) (l (d+2) u)
    ((l (d+1) u).mono le_rfl (by omega)) ((l d u).mono le_rfl (by omega)) hk
  rw [show 3+↑(d+2:ℕ)+(k:ℤ)=3+↑(d+2+k:ℕ) by omega, ← br_scale hg.nonneg, smul_sub] at z
  exact z

theorem left_travel (hN : 2 < N) (hg : Slow N s g) (hx : Off 0 2 x)
    (nx : ‖x‖ ≤ D) (lo : 3 ≤ b) (hi : b ≤ a-2+N) (ha : a = -4-(m:ℤ)) (t : ℝ) :
    ‖br (g • restricted N s (a-2) b-g • restricted N s a b) (evolve (g • restricted N s a b) t x)‖ ≤
      18/5 * (2*(D/2^m)*Real.exp (18/5*|t|)) := by
  let K (d : ℕ) := g • restricted N s (-2-d) b
  have sa (d : ℕ) : IsSelfAdjoint (K d) := .smul (.all g) (restricted_sa hN)
  have l (d : ℕ) (u : ℝ) : Within (-2-d : ℤ) b (evolve (K d) u x) :=
    (restricted_here.real g).flow (hx.base.mono (by omega) lo) (sa d) u
  rw [show a-2= -2-↑(m+2+2:ℕ) by omega,show a= -2-↑(m+2:ℕ) by omega]
  apply flux_bound (K:=K) nx sa _ t
  intro d hd k hk u
  have z := left_flux hg (by omega : -2-↑(d+2:ℕ)+2 ≤ b) (by omega) (l (d+2) u)
    ((l (d+1) u).mono (by omega) le_rfl) ((l d u).mono (by omega) le_rfl) hk
  rw [show -2-↑(d+2:ℕ)-(k:ℤ)= -2-↑(d+2+k:ℕ) by omega, ← br_scale hg.nonneg, smul_sub] at z
  exact z

/-- Independent estimates at the two ends prevent the velocity from
doubling when the observable has a left and a right boundary. -/
theorem light_cone (hN : 2 < N) (hg : Slow N s g) (hx : Off 0 2 x)
    (nx : ‖x‖ ≤ D) (hm : 6 ≤ m) (t : ℝ) :
    tail m (evolve (g • H N s) t x) * 2^(m+1) ≤
      512*D*Real.exp (18/5*|t|) := by
  have hd := (norm_nonneg x).trans nx
  by_cases w : N ≤ 2*m+1
  · have h : Off 0 m (evolve (g • H N s) t x) := by
      intro i g hg hi
      rw [zero_sub,rd_neg] at hi
      obtain ⟨j,l,u,p⟩ := inside_full (N:=N) (a:=-(m:ℤ)) (i:=i)
      exact False.elim ((not_le_of_gt hi) ((rd_le p).trans (by omega)))
    have k := tail_le (x:=evolve (g • H N s) t x) h
    rw [sub_self,norm_zero] at k
    exact (mul_nonpos_of_nonpos_of_nonneg k (by positivity)).trans (by positivity)
  let d := m-6
  let a : ℤ := -4-d
  let b : ℤ := d+5
  let K := g • restricted N s a b
  have lo : a ≤ -2 := by dsimp [a]; omega
  have hi : 3 ≤ b := by dsimp [b]; omega
  have z : b+4 ≤ a+N := by dsimp [a,b,d];omega
  have y : Within a b x := hx.base.mono lo hi
  have q : IsSelfAdjoint K := .smul (.all g) (restricted_sa hN)
  have ok (u : ℝ) : Within a b (evolve K u x) := (restricted_here.real g).flow y q u
  have c (u : ℝ) : ‖br (g • H N s-K) (evolve K u x)‖ ≤
      18/5*(4*D/2^d*Real.exp (18/5*|u|)) := by
    have e : br (g • H N s-K) (evolve K u x) =
        br (g • restricted N s a (b+2)-g • restricted N s a b) (evolve K u x) +
        br (g • restricted N s (a-2) b-g • restricted N s a b) (evolve K u x) := by
      rw [show K = g • restricted N s a b from rfl, ← smul_sub, ← smul_sub, ← smul_sub,
        br_smul', br_smul', br_smul', boundary_pair (by omega) z (ok u), smul_add]
    rw [e]
    apply (norm_add_le ..).trans
    apply (add_le_add (right_travel hN hg hx nx lo (by omega) (m:=d) rfl u)
      (left_travel hN hg hx nx hi (by omega) (m:=d) rfl u)).trans_eq
    ring
  have e := drift q (.smul (.all g) (Hself hN s)) x (by positivity : 0 ≤ 4*D/2^d) c t
  have r : Off 0 m (evolve K t x) := (ok t).off (by dsimp [a,d];omega) (by dsimp [b,d];omega)
  rw [norm_sub_rev] at e
  apply (mul_le_mul_of_nonneg_right ((tail_le r).trans e) (by positivity)).trans_eq
  rw [show m+1=d+7 by dsimp [d];omega,pow_add]
  field_simp
  ring

theorem physical_light (hN : 2 < N) (hs : s ∈ Icc 0 (1/96)) (hx : Off 0 2 x)
    (nx : ‖x‖ ≤ D) (hm : 6 ≤ m) (t : ℝ) :
    tail m (evolve (H N s) t x) * 2^(m+1) ≤
      512*D*Real.exp (18/5*|t|) := by
  have h := light_cone hN (Slow.unit hs) hx nx hm t
  rwa [one_smul] at h

end JW

end
end Theory.KitaevStrict
