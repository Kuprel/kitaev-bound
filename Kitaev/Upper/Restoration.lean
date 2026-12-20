import Kitaev.Upper.Continuation

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Band
namespace JW
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### Return to the exact Hamiltonian and ground predicate of U6 -/

theorem make_ground {α E : ℝ} {w : Register N} (nw : w ≠ 0)
    (ps : 0 ≤ hamiltonian N α - E • (1 : Register N))
    (act : hamiltonian N α * w = E • w) : ground N α E := by
  have z : ∃ j, w.col j ≠ 0 := by
    by_contra! h
    apply nw
    ext i j
    exact congrFun (h j) i
  obtain ⟨j,hj⟩ := z
  refine ⟨by rw [Complex.coe_smul]; exact nonneg_iff_posSemidef.mp ps,w.col j,hj,?_⟩
  rw [Complex.coe_smul]
  funext i
  exact congrArg (fun x : Register N => x i j) act

theorem exact_ground (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize)
    {α : ℝ} (e : 2*(1+s)*α = 1) : ground N α ((2*α)^2 * level N s) := by
  have h : 2 < N := by omega
  have t := (path h).unit s
  have w : U N s * P N ≠ 0 := by
    intro a
    have k := congrArg (star (U N s) * ·) a
    rw [← mul_assoc,t.1,one_mul,mul_zero] at k
    exact P_ne k
  apply make_ground w
  · have z : 0 ≤ moved N s - level N s • (1:Register N) :=
      (smul_nonneg (by have := gap_pos;positivity)
        (proj (show 1 < N by omega)).one_sub.nonneg).trans (gap_above hN hs)
    have v : 0 ≤ adj (star (U N s)) (moved N s - level N s • (1:Register N)) :=
      star_left_conjugate_nonneg z _
    rw [adj_sub,moved,adj_cancel' t,adj_smul,adj_fixed (adj_star_mem t) (Commute.one_left _)] at v
    rw [ham_rescale h _ _ e,← smul_smul,← smul_sub]
    exact smul_nonneg (by positivity) v
  · have k := congrArg (U N s * ·) (exact_level hN hs)
    rw [moved,adj,← mul_assoc,← mul_assoc,← mul_assoc,t.2,one_mul,mul_smul_comm,mul_assoc] at k
    rw [ham_rescale h _ _ e,smul_mul_assoc,k,smul_smul]

end JW

/-- The width used in the statement of the theorem. -/
def epsilonWidth : ℝ := 1/10^6

/-- Left endpoint of the interval stated in the paper. -/
def upper : ℝ := 1/2 - epsilonWidth

theorem upper_pos : 0 < upper := by norm_num [upper,epsilonWidth]
theorem upper_lt : upper < 1/2 := by norm_num [upper,epsilonWidth]
theorem upper_exact : upper = 1/2 - 1/10^6 := rfl
theorem upper_decimal : upper = 0.499999 := by norm_num [upper,epsilonWidth]

/-- The proof continues to a coupling strictly smaller than the stated endpoint. -/
def pathLeft : ℝ := 1/(2*(1+JW.stepSize))

theorem path_exact : pathLeft = 1/2 - epsilonWidth/(1-epsilonWidth) := by
  norm_num [pathLeft,JW.stepSize,epsilonWidth]

theorem path_pos : 0 < pathLeft := by norm_num [pathLeft,JW.stepSize]

theorem path_lt_upper : pathLeft < upper := by
  norm_num [pathLeft,JW.stepSize,upper,epsilonWidth]

theorem path_lt_half : pathLeft < 1/2 := path_lt_upper.trans upper_lt

variable {α : ℝ}
theorem path_mem (ha : α ∈ Icc pathLeft (1/2:ℝ)) : α ∈ Icc 0 (1/2:ℝ) :=
  ⟨path_pos.le.trans ha.1,ha.2⟩

theorem path_parametrization (ha : α ∈ Icc pathLeft (1/2:ℝ)) :
    ∃ s ∈ Icc 0 JW.stepSize, 2*(1+s)*α = 1 := by
  have p := lt_of_lt_of_le path_pos ha.1
  have a := (div_le_iff₀ (by have := JW.step_pos; positivity)).mp ha.1
  refine ⟨(1-2*α)/(2*α),⟨div_nonneg (by linarith [ha.2]) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩,?_⟩
  field_simp
  ring

/-- On the entire interval the unscaled ring energy decays at least quadratically. -/
theorem path_rate {N : ℕ} [NeZero N] (hN : 1073741824 ≤ N)
    (ha : α ∈ Icc pathLeft (1/2:ℝ)) {E : ℝ} (g : ground N α E) :
    0 ≤ E ∧ (N:ℝ)^2 * E ≤ (1/2:ℝ)^49 := by
  obtain ⟨s,hs,e⟩ := path_parametrization ha
  rw [ground_unique g (JW.exact_ground hN hs e)]
  refine ⟨mul_nonneg (sq_nonneg _) JW.level_nonneg,?_⟩
  have t : (2*α)^2 ≤ 1 := pow_le_one₀ (by linarith [(path_mem ha).1]) (by linarith [ha.2])
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left JW.level_nonneg t)
    (sq_nonneg _)).trans (JW.level_rate hN hs)

/-- Zero limiting density for every α in a nontrivial left neighborhood of 1/2. -/
theorem path_zero (ha : α ∈ Icc pathLeft (1/2:ℝ)) : densityE α = 0 := by
  have v : Tendsto (fun n : ℕ => (1:ℝ) / ((n+3:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
  refine le_antisymm (le_of_tendsto_of_tendsto (ring_limit (path_mem ha)) v ?_)
    (density_nonneg (path_mem ha))
  filter_upwards [eventually_ge_atTop 1073741824] with n hn
  obtain ⟨e,h⟩ := path_rate (by omega) ha (ring_ground α n)
  have k : (1:ℝ) ≤ ((n+3:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+3 by omega)
  exact div_le_div_of_nonneg_right
    ((le_mul_of_one_le_left e (one_le_pow₀ k)).trans
      (h.trans (by norm_num))) (by positivity)

/-- The limiting statement directly for any target ground-energy sequence. -/
theorem path_restoration (ha : α ∈ Icc pathLeft (1/2:ℝ)) {E : ℕ → ℝ}
    (g : ∀ n, ground (n+3) α (E n)) :
    Tendsto (fun n => E n / ((n+3:ℕ):ℝ)) atTop (𝓝 0) := by
  have h : E = ringE α := funext fun n => ground_unique (g n) (ring_ground _ _)
  rw [h,← path_zero ha]
  exact ring_limit (path_mem ha)

/-- Restrict the extended path to the interval in the theorem. -/
theorem in_path (ha : α ∈ Icc upper (1/2:ℝ)) : α ∈ Icc pathLeft (1/2:ℝ) :=
  ⟨path_lt_upper.le.trans ha.1,ha.2⟩

theorem upper_mem (ha : α ∈ Icc upper (1/2:ℝ)) : α ∈ Icc 0 (1/2:ℝ) :=
  path_mem (in_path ha)

theorem parametrization (ha : α ∈ Icc upper (1/2:ℝ)) :
    ∃ s ∈ Icc 0 JW.stepSize, 2*(1+s)*α = 1 :=
  path_parametrization (in_path ha)

theorem ring_rate {N : ℕ} [NeZero N] (hN : 1073741824 ≤ N)
    (ha : α ∈ Icc upper (1/2:ℝ)) {E : ℝ} (g : ground N α E) :
    0 ≤ E ∧ (N:ℝ)^2 * E ≤ (1/2:ℝ)^49 :=
  path_rate hN (in_path ha) g

theorem zero_interval (ha : α ∈ Icc upper (1/2:ℝ)) : densityE α = 0 :=
  path_zero (in_path ha)

theorem restoration (ha : α ∈ Icc upper (1/2:ℝ)) {E : ℕ → ℝ}
    (g : ∀ n, ground (n+3) α (E n)) :
    Tendsto (fun n => E n / ((n+3:ℕ):ℝ)) atTop (𝓝 0) :=
  path_restoration (in_path ha) g

/-- A zero strictly to the left of the displayed cutoff. -/
theorem zero_before_upper :
    ∃ α : ℝ, 0 ≤ α ∧ α < 1/2 - 1/10^6 ∧ densityE α = 0 :=
  ⟨pathLeft,path_pos.le,path_lt_upper,path_zero ⟨le_rfl,path_lt_half.le⟩⟩

theorem first_zero_le :
    ∃ a : ℝ, π/(π+4) ≤ a ∧ a ≤ upper ∧ densityE a = 0 ∧
      ∀ α : ℝ, 0 ≤ α → α < a → 0 < densityE α := by
  obtain ⟨a,h,_,z,p⟩ := first_zero
  exact ⟨a,h,le_of_not_gt (fun t => (p upper upper_pos.le t).ne'
    (zero_interval ⟨le_rfl,upper_lt.le⟩)),z,p⟩


end
end Theory.KitaevStrict
