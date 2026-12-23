import Mathlib

/-!
# The signed ground eigenvalue stays negative

`D e n` in `Cube.lean` is the signed charge on `n` bits at `e = 1/α - 2`, defined one site
at a time. If `D e n ^ 2` is bounded below by `κ > e^2/4` at every size, then its positive
ground vector has eigenvalue in `[-1,0)` at every size.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Theory.KitaevCut
open Matrix Set
noncomputable section

/-! ## Nonnegative eigenvectors -/
section Positive
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Neg (M : Matrix ι ι ℝ) : Prop := ∀ x y, x ≠ y → M x y ≤ 0

def Conn (M : Matrix ι ι ℝ) : Prop :=
  ∀ S : Set ι, S.Nonempty → (∀ x ∈ S, ∀ y, M x y ≠ 0 → y ∈ S) → S = univ

theorem pos_of_nonneg {M : Matrix ι ι ℝ} (hn : Neg M) (hc : Conn M) {u : ι → ℝ} {E : ℝ}
    (h0 : ∀ x, 0 ≤ u x) (hu : u ≠ 0) (he : M *ᵥ u = E • u) (x : ι) : 0 < u x := by
  by_contra hx
  have hx : u x = 0 := le_antisymm (not_lt.mp hx) (h0 x)
  have hS : {x | u x = 0} = univ := by
    refine hc _ ⟨x, hx⟩ fun a ha b hb => ?_
    have ha : u a = 0 := ha
    have s : ∑ y, M a y * u y = 0 := by
      have := congrFun he a
      simpa [mulVec, dotProduct, ha] using this
    have np : ∀ y ∈ Finset.univ, M a y * u y ≤ 0 := fun y _ => by
      by_cases h : a = y
      · rw [← h, ha, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hn a y h) (h0 y)
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos np).mp s b (Finset.mem_univ _))).resolve_left hb
  exact hu (funext fun y => (hS ▸ mem_univ y : y ∈ {x | u x = 0}))

/-- The quadratic form of the square. -/
def q (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := (A *ᵥ v) ⬝ᵥ (A *ᵥ v)

theorem q_eq {A : Matrix ι ι ℝ} (h : Aᵀ = A) (v : ι → ℝ) : q A v = v ⬝ᵥ ((A*A) *ᵥ v) := by
  rw [q, ← mulVec_mulVec, dotProduct_mulVec v, ← mulVec_transpose, h]

theorem symm_dot {A : Matrix ι ι ℝ} (h : Aᵀ = A) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h]

theorem q_abs {A : Matrix ι ι ℝ} (h : Aᵀ = A) (hn : Neg (A*A)) (v : ι → ℝ) :
    q A (fun x => |v x|) ≤ q A v := by
  rw [q_eq h, q_eq h]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    have := abs_mul_abs_self (v x)
    exact (show |v x| * ((A*A) x x * |v x|) = v x * ((A*A) x x * v x) by linear_combination (A*A) x x * this).le
  · have h1 := hn x y hxy
    have h2 : v x * v y ≤ |v x| * |v y| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith

/-- `u` is a unit nonnegative ground vector, and `s` its signed eigenvalue. -/
structure Good (A : Matrix ι ι ℝ) (u : ι → ℝ) (s : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ u x
  unit : u ⬝ᵥ u = 1
  eig : A *ᵥ u = s • u
  least : ∀ v, s^2 * (v ⬝ᵥ v) ≤ q A v

theorem Good.ne {A : Matrix ι ι ℝ} {u : ι → ℝ} {s : ℝ} (h : Good A u s) : u ≠ 0 := by
  rintro rfl
  simpa using h.unit

theorem Good.sq {A : Matrix ι ι ℝ} {u : ι → ℝ} {s : ℝ} (h : Good A u s) :
    (A*A) *ᵥ u = (s^2) • u := by
  rw [← mulVec_mulVec, h.eig, mulVec_smul, h.eig, smul_smul, pow_two]

theorem Good.pos {A : Matrix ι ι ℝ} {u : ι → ℝ} {s : ℝ} (h : Good A u s)
    (hn : Neg (A*A)) (hc : Conn (A*A)) (x : ι) : 0 < u x :=
  pos_of_nonneg hn hc h.nonneg h.ne h.sq x

theorem dot_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_self_eq_zero' {v : ι → ℝ} (h : v ⬝ᵥ v = 0) : v = 0 := dotProduct_self_eq_zero.mp h

theorem q_smul (A : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) : q A (c • v) = c^2 * q A v := by
  simp only [q, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

theorem continuous_q (A : Matrix ι ι ℝ) : Continuous (q A) := by
  unfold q dotProduct mulVec dotProduct; fun_prop

theorem sphere_compact : IsCompact {v : ι → ℝ | v ⬝ᵥ v = 1} := by
  refine (isCompact_Icc (a := fun _ : ι => (-1:ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const) fun v hv => ?_
  have h (x : ι) : v x * v x ≤ 1 := by
    rw [← (hv : v ⬝ᵥ v = 1)]
    exact Finset.single_le_sum (f := fun x => v x * v x) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ x)
  exact ⟨fun x => by have := h x; show -1 ≤ v x; nlinarith, fun x => by have := h x; show v x ≤ 1; nlinarith⟩

/-- A connected square with nonpositive off-diagonal entries has a good vector. -/
theorem exists_good [Nonempty ι] {A : Matrix ι ι ℝ} (h : Aᵀ = A) (hn : Neg (A*A)) (hc : Conn (A*A)) :
    ∃ u s, Good A u s := by
  classical
  have ne : {v : ι → ℝ | v ⬝ᵥ v = 1}.Nonempty :=
    ⟨Pi.single (Classical.arbitrary ι) 1, by simp⟩
  obtain ⟨v, hv, hm⟩ := sphere_compact.exists_isMinOn ne (continuous_q A).continuousOn
  let u : ι → ℝ := fun x => |v x|
  have hu : u ⬝ᵥ u = 1 := by
    rw [← (hv : v ⬝ᵥ v = 1)]; exact Finset.sum_congr rfl fun x _ => abs_mul_abs_self _
  let E := q A u
  have low (w : ι → ℝ) : E * (w ⬝ᵥ w) ≤ q A w := by
    rcases eq_or_lt_of_le (dot_self_nonneg w) with hw | hw
    · rw [← hw, mul_zero]; exact dot_self_nonneg _
    · let r := (√(w ⬝ᵥ w))⁻¹
      have hr : r^2 * (w ⬝ᵥ w) = 1 := by
        simp only [r, inv_pow, Real.sq_sqrt hw.le]; exact inv_mul_cancel₀ hw.ne'
      have h1 : (r • w) ⬝ᵥ (r • w) = 1 := by
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hr]; ring
      have h2 : E ≤ r^2 * q A w := by
        rw [← q_smul]; exact (q_abs h hn v).trans (hm h1)
      calc E * (w ⬝ᵥ w) ≤ r^2 * q A w * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_right h2 hw.le
        _ = q A w * (r^2 * (w ⬝ᵥ w)) := by ring
        _ = q A w := by rw [hr, mul_one]
  have sy : (A*A)ᵀ = A*A := by rw [transpose_mul, h]
  -- the minimizer solves the eigenvalue equation
  have ev : (A*A) *ᵥ u = E • u := by
    let z := (A*A) *ᵥ u - E • u
    have cross (t : ℝ) : 0 ≤ 2*t*(z ⬝ᵥ z) + t^2 * (q A z - E * (z ⬝ᵥ z)) := by
      have hl := low (u + t • z)
      have e1 : q A (u + t • z) = E + 2*t*(z ⬝ᵥ ((A*A) *ᵥ u)) + t^2 * q A z := by
        rw [q_eq h, q_eq h z, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
          dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, symm_dot sy u z,
          dotProduct_comm _ z, ← q_eq h u]
        simp only [smul_eq_mul]; ring
      have e2 : (u + t • z) ⬝ᵥ (u + t • z) = 1 + 2*t*(z ⬝ᵥ u) + t^2*(z ⬝ᵥ z) := by
        rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, dotProduct_smul,
          smul_dotProduct, smul_dotProduct, hu, dotProduct_comm u z]
        simp only [smul_eq_mul]; ring
      have e3 : z ⬝ᵥ z = z ⬝ᵥ ((A*A) *ᵥ u) - E * (z ⬝ᵥ u) := by
        conv_lhs => rw [show z ⬝ᵥ z = z ⬝ᵥ ((A*A) *ᵥ u - E • u) from rfl]
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rw [e1, e2] at hl
      rw [e3] at hl ⊢
      nlinarith
    have hz : z ⬝ᵥ z = 0 := by
      by_contra hne
      have hp : 0 < z ⬝ᵥ z := lt_of_le_of_ne (dot_self_nonneg z) (Ne.symm hne)
      let k := |q A z - E * (z ⬝ᵥ z)| + 1
      have hk : 0 < k := by positivity
      have hk' : q A z - E * (z ⬝ᵥ z) ≤ k := (le_abs_self _).trans (by simp [k])
      have := cross (-(z ⬝ᵥ z)/k)
      have e : 2*(-(z ⬝ᵥ z)/k)*(z ⬝ᵥ z) + (-(z ⬝ᵥ z)/k)^2 * k = -((z ⬝ᵥ z)^2/k) := by field_simp; ring
      have h3 : (-(z ⬝ᵥ z)/k)^2 * (q A z - E * (z ⬝ᵥ z)) ≤ (-(z ⬝ᵥ z)/k)^2 * k :=
        mul_le_mul_of_nonneg_left hk' (sq_nonneg _)
      have h4 : 0 < (z ⬝ᵥ z)^2/k := by positivity
      linarith
    exact sub_eq_zero.mp (dot_self_eq_zero' hz)
  have hu0 : u ≠ 0 := by rintro h0; rw [h0] at hu; simp at hu
  have hp := pos_of_nonneg hn hc (fun x => abs_nonneg (v x)) hu0 ev
  -- uniqueness turns A u into a multiple of u
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image Finset.univ (fun x => (A *ᵥ u) x / u x) Finset.univ_nonempty
  let s := (A *ᵥ u) x / u x
  have hw : A *ᵥ u - s • u = 0 := by
    by_contra hne
    refine absurd (pos_of_nonneg hn hc (E := E) (fun y => ?_) hne ?_ x) ?_
    · have := (le_div_iff₀ (hp y)).mp (hx y (Finset.mem_univ _))
      simpa [s] using this
    · rw [mulVec_sub, mulVec_smul, ev, ← mulVec_mulVec, mulVec_mulVec u A A, ev, mulVec_smul, smul_sub, smul_comm]
    · have : (A *ᵥ u) x - s * u x = 0 := by
        simp only [s]; rw [div_mul_cancel₀ _ (hp x).ne', sub_self]
      simp [this]
  have hA : A *ᵥ u = s • u := sub_eq_zero.mp hw
  refine ⟨u, s, fun x => abs_nonneg _, hu, hA, fun w => ?_⟩
  have : E = s^2 := by
    show q A u = _
    rw [q, hA, dotProduct_smul, smul_dotProduct, hu]; simp [pow_two]
  rw [← this]; exact low w

/-- Two nonnegative eigenvectors, one of them strictly positive, share the eigenvalue. -/
theorem eig_unique {A : Matrix ι ι ℝ} (h : Aᵀ = A) {u v : ι → ℝ} {s t : ℝ}
    (hu : ∀ x, 0 < u x) (hv : ∀ x, 0 ≤ v x) (hv0 : v ≠ 0)
    (eu : A *ᵥ u = s • u) (ev : A *ᵥ v = t • v) : s = t := by
  have e := symm_dot h v u
  rw [eu, ev, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at e
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hv0
  have hp : 0 < v ⬝ᵥ u := Finset.sum_pos' (fun y _ => mul_nonneg (hv y) (hu y).le)
    ⟨x, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hv x) (Ne.symm hx)) (hu x)⟩
  exact mul_right_cancel₀ hp.ne' e

end Positive
/-! ## The sign along a path without zeros -/
section Path
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Good.value {A : Matrix ι ι ℝ} {u : ι → ℝ} {s : ℝ} (h : Good A u s) : u ⬝ᵥ (A *ᵥ u) = s := by
  rw [h.eig, dotProduct_smul, h.unit, smul_eq_mul, mul_one]

/-- Pairs of a parameter and a good vector whose eigenvalue has the sign `r`. -/
def zone (A : ℝ → Matrix ι ι ℝ) (r : ℝ) : Set (ℝ × (ι → ℝ)) :=
  {p | p.1 ∈ Icc (0:ℝ) 1 ∧ Good (A p.1) p.2 (p.2 ⬝ᵥ (A p.1 *ᵥ p.2)) ∧ 0 ≤ r * (p.2 ⬝ᵥ (A p.1 *ᵥ p.2))}

theorem zone_compact {A : ℝ → Matrix ι ι ℝ} (hA : Continuous A) (r : ℝ) : IsCompact (zone A r) := by
  have c1 : Continuous fun p : ℝ × (ι → ℝ) => A p.1 *ᵥ p.2 :=
    (hA.comp continuous_fst).matrix_mulVec continuous_snd
  have c2 : Continuous fun p : ℝ × (ι → ℝ) => p.2 ⬝ᵥ (A p.1 *ᵥ p.2) := by
    unfold dotProduct
    exact continuous_finsetSum _ fun x _ =>
      ((continuous_apply x).comp continuous_snd).mul ((continuous_apply x).comp c1)
  have c3 (v : ι → ℝ) : Continuous fun p : ℝ × (ι → ℝ) => q (A p.1) v := by
    have c : Continuous fun p : ℝ × (ι → ℝ) => A p.1 *ᵥ v :=
      (hA.comp continuous_fst).matrix_mulVec continuous_const
    unfold q dotProduct
    exact continuous_finsetSum _ fun x _ => ((continuous_apply x).comp c).mul ((continuous_apply x).comp c)
  have e : zone A r = (Icc (0:ℝ) 1 ×ˢ {v : ι → ℝ | v ⬝ᵥ v = 1}) ∩
      ((⋂ x, {p | 0 ≤ p.2 x}) ∩ {p | A p.1 *ᵥ p.2 = (p.2 ⬝ᵥ (A p.1 *ᵥ p.2)) • p.2} ∩
        (⋂ v, {p | (p.2 ⬝ᵥ (A p.1 *ᵥ p.2))^2 * (v ⬝ᵥ v) ≤ q (A p.1) v}) ∩
        {p | 0 ≤ r * (p.2 ⬝ᵥ (A p.1 *ᵥ p.2))}) := by
    ext p
    simp only [zone, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iInter]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b.unit⟩, ⟨⟨b.nonneg, b.eig⟩, b.least⟩, c⟩,
      fun ⟨⟨a, b⟩, ⟨⟨c, d⟩, f⟩, g⟩ => ⟨a, ⟨c, b, d, f⟩, g⟩⟩
  rw [e]
  refine (isCompact_Icc.prod sphere_compact).inter_right (((?_ : IsClosed _).inter ?_ |>.inter ?_).inter ?_)
  · exact isClosed_iInter fun x => isClosed_le continuous_const ((continuous_apply x).comp continuous_snd)
  · exact isClosed_eq c1 (c2.smul continuous_snd)
  · exact isClosed_iInter fun v => isClosed_le ((c2.pow 2).mul continuous_const) (c3 v)
  · exact isClosed_le continuous_const (continuous_const.mul c2)

theorem sign_path {A : ℝ → Matrix ι ι ℝ} (hA : Continuous A)
    (good : ∀ t ∈ Icc (0:ℝ) 1, ∃ u s, Good (A t) u s)
    (uniq : ∀ t ∈ Icc (0:ℝ) 1, ∀ u s v r, Good (A t) u s → Good (A t) v r → s = r)
    (nz : ∀ t ∈ Icc (0:ℝ) 1, ∀ u s, Good (A t) u s → s ≠ 0)
    (h0 : ∃ u s, Good (A 0) u s ∧ s < 0) : ∃ u s, Good (A 1) u s ∧ s < 0 := by
  by_contra hno
  have mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {u : ι → ℝ} {s : ℝ} (h : Good (A t) u s) {r : ℝ}
      (hr : 0 ≤ r * s) : t ∈ Prod.fst '' zone A r :=
    ⟨(t,u), ⟨ht, by simpa only [h.value] using h, by simpa only [h.value] using hr⟩, rfl⟩
  have key := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := (0:ℝ)) (b := 1))
    (Prod.fst '' zone A (-1)) (Prod.fst '' zone A 1)
    ((zone_compact hA _).image continuous_fst).isClosed ((zone_compact hA _).image continuous_fst).isClosed
    (fun t ht => by
      obtain ⟨u, s, h⟩ := good t ht
      rcases le_total s 0 with hs | hs
      · exact Or.inl (mem ht h (by linarith))
      · exact Or.inr (mem ht h (by linarith)))
    (by
      obtain ⟨u, s, h, hs⟩ := h0
      exact ⟨0, by simp, mem (by simp) h (by linarith)⟩)
    (by
      obtain ⟨u, s, h⟩ := good 1 (by simp)
      have hs : 0 ≤ s := not_lt.mp fun hlt => hno ⟨u, s, h, hlt⟩
      exact ⟨1, by simp, mem (by simp) h (by linarith)⟩)
  obtain ⟨t, ht, ⟨⟨t1, u⟩, ⟨-, hu, hs⟩, rfl⟩, ⟨⟨t2, v⟩, ⟨-, hv, hr⟩, e⟩⟩ := key
  simp only at e hu hv hs hr ht
  subst e
  have := uniq _ ht _ _ _ _ hu hv
  exact nz _ ht _ _ hu (by linarith)

end Path
end
end Theory.KitaevCut
