import Kitaev.Upper.Average
import Kitaev.SpinGap
import Kitaev.Goldstone.Bound

/-!
# The ground energy is exponentially small where the chain is gapped

Two charge densities on opposite sides of the ring nearly anticommute for
all times shorter than the time a signal needs to travel between them.
Averaged over a Gaussian time, their product in the ground space is twice
the energy divided by the square of the length.
-/

set_option autoImplicit false

namespace Theory.KitaevPauli
open Matrix Set ManyBitPauli KitaevStrict KitaevLimit KitaevBound Goldstone MeasureTheory
  ProbabilityTheory UnsolvedTargets.Kitaev
open scoped NNReal Fin.CommRing ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ} [NeZero N] {α E δ : ℝ} {D y : Register N} {m : ℕ}

private theorem parameter (hα : α ∈ Ioo (0:ℝ) (1/2)) : ∃ s : ℝ, 0 ≤ s ∧ 2*(1+s)*α = 1 := by
  refine ⟨(1-2*α)/(2*α), div_nonneg (by linarith [hα.2]) (by linarith [hα.1]), ?_⟩
  have := hα.1
  field_simp
  ring

/-- In physical units the light cone has the same slope at every coupling. -/
theorem slow {s : ℝ} (hα : α ∈ Ioo (0:ℝ) (1/2)) (hs : 0 ≤ s) (e : 2*(1+s)*α = 1) :
    JW.Slow N s ((2*α)^2) where
  nonneg := sq_nonneg _
  le_one := pow_le_one₀ (by linarith [hα.1]) (by linarith [hα.2])
  bond i := by
    rw [JW.bond, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by linarith), ← mul_assoc]
    have h : (2*α)^2*(1/4+s/2) = α*(1-α) := by linear_combination α * e
    rw [h]
    exact (mul_le_of_le_one_right (mul_nonneg hα.1.le (by linarith [hα.2])) (JW.x_unit _)).trans
      (by nlinarith [sq_nonneg (α-1/2)])

theorem density_norm (hα : α ∈ Ioo (0:ℝ) (1/2)) (i : Fin N) : ‖density α i‖ ≤ 1 := by
  have b1 : ‖b (i+1)‖ ≤ 1 := by
    have := (JW.siteB (N := N) ((i+1 : Fin N).val : ℤ)).norm
    rwa [JW.B, Int.cast_natCast, Fin.cast_val_eq_self] at this
  rw [density]
  apply (normR _ b1).trans
  rw [coeff]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, norm_smul, norm_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by linarith [hα.2]), abs_of_pos hα.1]
  nlinarith [JW.z_unit (N := N) i.val, hα.1]

/-- A density outside the support of a local observable commutes with it. -/
theorem density_far (hy : JW.Off 0 m y) {k : ℕ} (hk : k+1 < N) (h : m < rd N k)
    (h' : m < rd N (k+1 : ℕ)) (α : ℝ) : Commute (density α (k : Fin N)) y := by
  have v (l : ℕ) (g : m < rd N l) (t : Register N) (ht : JW.Site N l t) : Commute t y :=
    hy l t ht (by rw [zero_sub, rd_neg]; exact g)
  have e : ((k : Fin N) + 1) = ((k+1 : ℕ) : Fin N) := by push_cast; rfl
  have w : ((k : Fin N).val : ℤ) = k := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have z : Commute (JW.Z N k) y := by
    rw [JW.Z, JW.test, add_zero]
    exact ((v k h _ (JW.siteB _)).mul_left (v k h _ (JW.siteC _))).smul_left _
  have q : Commute (b ((k+1 : ℕ) : Fin N)) y := by
    have := v (k+1) h' _ (JW.siteB _)
    rwa [JW.B, Int.cast_natCast] at this
  rw [density, coeff, e, w]
  exact (((Commute.one_left _).smul_left _).sub_left (z.smul_left _)).mul_left q

omit [NeZero N] in
/-- Two sites on the far side of the ring. -/
theorem opposite (hN : 15 ≤ N) :
    (N-3)/2 < rd N ((N-3)/2+1 : ℕ) ∧ (N-3)/2 < rd N ((N-3)/2+1+1 : ℕ) := by
  constructor
  all_goals
    by_contra! t
    obtain ⟨j, hj, hd⟩ := rd_repr N _
    rw [← hd] at t
    exact mod_ne (by omega) (by omega) hj.symm

/-- The time evolution is slow to connect opposite sides of the ring. -/
theorem anticommutator (hN : 15 ≤ N) (hα : α ∈ Ioo (0:ℝ) (1/2)) (t : ℝ) :
    let A := density α (((N-3)/2+1 : ℕ) : Fin N)
    let X := evolve (hamiltonian N α) t (density α 0)
    ‖X * A + A * X‖ ≤ 512*Real.exp (18/5*|t|)/2^((N-3)/2) := by
  intro A X
  have hn : 2 < N := by omega
  obtain ⟨s, hs, e⟩ := parameter hα
  let u := JW.parityOp N
  let H := hamiltonian N α
  have ham : H = (2*α)^2 • JW.H N s := JW.ham_rescale hn s α e
  have sa : IsSelfAdjoint H := by rw [ham]; exact .smul (.all _) (JW.Hself hn s)
  have pc : Commute u H := by rw [ham]; exact (JW.PiH hn s).smul_right _
  have uu : u * u = 1 := JW.Pi_sq
  have d0 : density α (0 : Fin N) = (2*α) • JW.r N s 0 := by
    rw [← density_rescale e, Fin.val_zero, Nat.cast_zero]
  have off : JW.Off 0 2 (density α 0 * u) := by
    rw [d0, smul_mul_assoc]
    exact fun i g hg hi => (JW.offr s i g hg hi).smul_right _
  have lc := JW.light_cone hn (slow hα hs e) off ((normR _ JW.Pi_norm).trans (density_norm hα 0))
    (show 6 ≤ (N-3)/2 by omega) t
  rw [← ham] at lc
  have split : evolve H t (density α 0 * u) = X * u := by
    have w := adj_star_mem (wave_unit sa t)
    rw [evolve, adj_mul w, adj_fixed w (show Commute u (star (wave H t)) by
      rw [wave_star sa]; exact wave_comm pc _)]
    rfl
  rw [split] at lc
  obtain ⟨y, hy, d⟩ := JW.closest ((N-3)/2) (X * u)
  have far : Commute A y := density_far hy (by omega) (opposite hN).1 (opposite hN).2 α
  have anti : A * u = -(u * A) := by
    have c : Commute (coeff α (((N-3)/2+1 : ℕ) : Fin N)) u := by
      rw [coeff]
      exact ((Commute.one_left _).smul_left _).sub_left ((JW.PiZ _).symm.smul_left _)
    have p := JW.PiB (N := N) ((((N-3)/2+1 : ℕ) : Fin N) + 1 : Fin N).val
    rw [JW.B, Int.cast_natCast, Fin.cast_val_eq_self] at p
    change density _ _ * u = -(u * density _ _)
    rw [density, mul_assoc, show b _ * u = -(u * b _) from p, mul_neg, ← mul_assoc, c.eq, mul_assoc]
  have eq : X * A + A * X = -(br (X * u - y) A * u) := by
    have a : br (X * u - y) A = X * (u * A) - A * X * u - (y * A - A * y) := by
      rw [br]; noncomm_ring
    have b : u * A = -(A * u) := by rw [anti, neg_neg]
    rw [a, far.eq, sub_self, sub_zero, b, mul_neg, sub_mul, neg_mul, ← mul_assoc,
      mul_assoc _ u u, mul_assoc _ u u, uu, mul_one, mul_one]
    abel
  rw [eq, norm_neg]
  apply (normR _ JW.Pi_norm).trans
  apply (br_norm ..).trans
  rw [d, le_div_iff₀ (by positivity)]
  rw [pow_succ] at lc
  have q : 0 ≤ JW.tail ((N-3)/2) (X * u) := by rw [← d]; exact norm_nonneg _
  have r := mul_le_mul_of_nonneg_left (density_norm hα (((N-3)/2+1 : ℕ) : Fin N)) q
  have := mul_le_mul_of_nonneg_right r (show (0:ℝ) ≤ 2^((N-3)/2) by positivity)
  linarith

/-- In the ground space every density acts as the charge divided by the length. -/
theorem corner_square (hN : 4 ≤ N) (hα : α ∈ Ioo (0:ℝ) (1/2)) (hE : ground N α E) (hδ : 0 < δ)
    (hd : GroundDoublet (hamiltonian N α) D E δ) (i j : Fin N) :
    D * density α i * D * (D * density α j * D) = (2*E/N^2) • D := by
  have same (i : Fin N) : D * density α i * D = D * density α 0 * D := by
    rw [← density_shift hα.1 i, Ring.translated_corner (by omega) hα hE hd]
  let Q := charge N α
  have qh : Commute Q (hamiltonian N α) := ((Commute.refl Q).pow_right 2).smul_right _
  have q : D * (Q * D) = Q * D := by
    apply hd.absorb hδ
    rw [← mul_assoc, ← qh.eq, mul_assoc, hd.energy, mul_smul_comm]
  have sum : D * Q * D = (N : ℝ) • (D * density α 0 * D) := by
    rw [show Q = ∑ i, density α i from (density_sum hα.1).symm, Finset.mul_sum, Finset.sum_mul]
    simp_rw [same]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  have sq : D * Q * D * (D * Q * D) = (2*E) • D := by
    have h2 : Q * Q = (2:ℝ) • hamiltonian N α := by
      rw [hamiltonian, ← Complex.coe_smul, smul_smul, pow_two]
      norm_num [Q]
    rw [mul_assoc D Q D, q, mul_assoc Q D, q, ← mul_assoc, h2, smul_mul_assoc, hd.energy, smul_smul]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [same i, same j]
  rw [sum, smul_mul_smul_comm] at sq
  have := congrArg (fun M : Register N => ((N:ℝ)*N)⁻¹ • M) sq
  rw [smul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero hn hn), one_smul] at this
  rw [this]
  congr 1
  field_simp

private theorem gauss (v : ℝ≥0) (a : ℝ) :
    Integrable (fun t => Real.exp (a*t)) (gaussianReal 0 v) ∧
      ∫ t, Real.exp (a*t) ∂gaussianReal 0 v = Real.exp (v*a^2/2) := by
  refine ⟨integrable_exp_mul_gaussianReal a, ?_⟩
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) a
  simpa [mgf] using h

/-- A gap `δ` above the two ground states makes their energy exponentially small. -/
theorem energy_of_gap (hN : 15 ≤ N) (hα : α ∈ Ioo (0:ℝ) (1/2)) (hE : sumGround N α E)
    (hδ : 0 < δ) (h : Separated N α δ) :
    E ≤ 130*N^2*(2:ℝ)^(-(((N-3)/2 : ℕ)*δ/(36/5+δ)) : ℝ) := by
  have n : 2 < N := by omega
  have dim := (finite_doublet n hα hE).2
  have sep := h E hE
  rw [spinSum_eq n] at dim sep
  have g := (sumGround_iff n α E).mp hE
  obtain ⟨D, hd⟩ := GroundDoublet.of_eigenvalues (Ring.psd n α).isHermitian hδ dim sep
  have m0 : (0:ℝ) ≤ ((N-3)/2 : ℕ) := Nat.cast_nonneg _
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let T := ((N-3)/2 : ℕ)*Real.log 2/(18/5+δ/2)
  have hT : 0 ≤ T := by positivity
  let v : ℝ≥0 := ⟨T/δ, by positivity⟩
  let c := 512*Real.exp (18/5*T)/2^((N-3)/2)
  let b (t : ℝ) := c + 2*Real.exp (-(δ*T))*(Real.exp (δ*t)+Real.exp (-δ*t))
  let e := Real.exp (-(δ*T/2))
  obtain ⟨i1, f1⟩ := gauss v δ
  obtain ⟨i2, f2⟩ := gauss v (-δ)
  have i3 : Integrable (fun t => 2*Real.exp (-(δ*T))*(Real.exp (δ*t)+Real.exp (-δ*t)))
      (gaussianReal 0 v) := (i1.add i2).const_mul _
  have hb : Integrable b (gaussianReal 0 v) := (integrable_const c).add i3
  have hv : (v:ℝ)*δ^2/2 = δ*T/2 := by
    change T/δ*δ^2/2 = _
    field_simp
  have int : ∫ t, b t ∂gaussianReal 0 v = c + 4*e := by
    have r : Real.exp (-(δ*T))*Real.exp (δ*T/2) = e := by
      rw [← Real.exp_add]
      congr 1
      ring
    change ∫ t, c + 2*Real.exp (-(δ*T))*(Real.exp (δ*t)+Real.exp (-δ*t)) ∂gaussianReal 0 v = _
    rw [integral_add (integrable_const c) i3, integral_const, integral_const_mul,
      integral_add i1 i2, f1, f2, neg_sq, hv]
    simp only [probReal_univ, one_smul]
    linear_combination 4*r
  have cut : c = 512*e := by
    have p : (2:ℝ)^((N-3)/2) = Real.exp (((N-3)/2 : ℕ)*Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
    change 512*Real.exp (18/5*T)/2^((N-3)/2) = 512*Real.exp (-(δ*T/2))
    rw [p, mul_div_assoc, ← Real.exp_sub]
    congr 2
    have : T*(18/5+δ/2) = ((N-3)/2 : ℕ)*Real.log 2 := div_mul_cancel₀ _ (by positivity)
    linear_combination this
  let k := (((N-3)/2+1 : ℕ) : Fin N)
  have bound (t : ℝ) : ‖evolve (hamiltonian N α) t (density α 0) * density α k +
      density α k * evolve (hamiltonian N α) t (density α 0)‖ ≤ b t := by
    have pos : 0 ≤ 2*Real.exp (-(δ*T))*(Real.exp (δ*t)+Real.exp (-δ*t)) := by positivity
    rcases le_or_gt |t| T with w | w
    · apply (anticommutator hN hα t).trans
      apply le_trans _ (le_add_of_nonneg_right pos)
      apply div_le_div_of_nonneg_right _ (by positivity)
      gcongr
    · have big : 1 ≤ Real.exp (-(δ*T))*(Real.exp (δ*t)+Real.exp (-δ*t)) := by
        have u : Real.exp (δ*|t|) ≤ Real.exp (δ*t)+Real.exp (-δ*t) := by
          rcases abs_cases t with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [q]
          · exact le_add_of_nonneg_right (Real.exp_nonneg _)
          · rw [mul_neg, ← neg_mul]
            exact le_add_of_nonneg_left (Real.exp_nonneg _)
        apply le_trans _ (mul_le_mul_of_nonneg_left u (Real.exp_nonneg _))
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith
      have nX : ‖evolve (hamiltonian N α) t (density α 0)‖ ≤ 1 :=
        (evolve_norm hd.selfAdjoint _ _).trans_le (density_norm hα 0)
      have nA := density_norm hα k
      have r1 := (norm_mul_le (evolve (hamiltonian N α) t (density α 0)) (density α k)).trans
        (mul_le_one₀ nX (norm_nonneg _) nA)
      have r2 := (norm_mul_le (density α k) (evolve (hamiltonian N α) t (density α 0))).trans
        (mul_le_one₀ nA (norm_nonneg _) nX)
      have c0 : 0 ≤ c := by positivity
      apply (norm_add_le ..).trans
      change _ ≤ c + 2*Real.exp (-(δ*T))*(Real.exp (δ*t)+Real.exp (-δ*t))
      linarith
  have tp := hd.two_point hδ ((density_local (by omega) hα.1).self 0) (density_norm hα 0)
    (density_norm hα k) (corner_square (by omega) hα g hδ hd 0 k)
    (corner_square (by omega) hα g hδ hd k 0) v hb bound
  rw [int, hv, cut] at tp
  have ex : e = (2:ℝ)^(-(((N-3)/2 : ℕ)*δ/(36/5+δ)) : ℝ) := by
    rw [Real.rpow_def_of_pos two_pos]
    change Real.exp (-(δ*(((N-3)/2 : ℕ)*Real.log 2/(18/5+δ/2))/2)) = _
    congr 1
    field_simp
    ring
  rw [← ex]
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  change 2*(2*E/N^2) ≤ 512*e + 4*e + 2*e at tp
  have e0 : 0 < e := Real.exp_pos _
  have : E = N^2/4*(2*(2*E/N^2)) := by field_simp; ring
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left tp (show 0 ≤ (N:ℝ)^2/4 by positivity),
    mul_pos (pow_pos hn 2) e0]

private theorem growth {x : ℝ} (hx : 2^30 ≤ x) : 132*x^2 ≤ (2:ℝ)^(x/8700) := by
  have l2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have y0 : 10000 ≤ x/104400 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have lo : x/104400 ≤ Real.exp (Real.log 2*(x/69600)) :=
    le_trans (by nlinarith) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have eq : (2:ℝ)^(x/8700) = Real.exp (Real.log 2*(x/69600))^8 := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [eq]
  apply le_trans _ (pow_le_pow_left₀ (by linarith) lo 8)
  have six := pow_le_pow_left₀ (by norm_num) y0 6
  have : 132*x^2 = (132*104400^2)*(x/104400)^2 := by ring
  rw [this, show (x/104400)^8 = (x/104400)^6*(x/104400)^2 by ring]
  exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) six) (sq_nonneg _)

/-- On the interval with a proved gap the two ground states are
exponentially close to zero energy. -/
theorem exponential_energy (hN : 2^30 ≤ N) (ha : α ∈ Icc (1/2 - 1/9999 : ℝ) (1/2))
    (hE : sumGround N α E) : 0 ≤ E ∧ E ≤ (2:ℝ)^(-(N:ℝ)/300) := by
  obtain ⟨⟨e0, -⟩, -, gap⟩ := (restored_and_gapped ha).2 N hN E hE
  refine ⟨e0, ?_⟩
  rcases ha.2.eq_or_lt with rfl | lt
  · have z := ground_unique ((sumGround_iff (by omega) _ _).mp hE) (ground_half (by omega))
    rw [z]
    positivity
  have hα : α ∈ Ioo (0:ℝ) (1/2) := ⟨lt_of_lt_of_le (by norm_num) ha.1, lt⟩
  have sep : Separated N α 0.051 := by
    intro E' hE' L ne ev
    obtain rfl := ground_unique ((sumGround_iff (by omega) _ _).mp hE')
      ((sumGround_iff (by omega) _ _).mp hE)
    exact (gap L ne ev).le
  apply (energy_of_gap (by omega) hα hE (by norm_num) sep).trans
  have hn : (2^30:ℝ) ≤ N := by exact_mod_cast hN
  have hm : ((N:ℝ)-4)/2 ≤ ((N-3)/2 : ℕ) := by
    have : N ≤ 2*((N-3)/2)+4 := by omega
    have : (N:ℝ) ≤ 2*((N-3)/2 : ℕ)+4 := by exact_mod_cast this
    linarith
  have p : (2:ℝ)^(-(((N-3)/2 : ℕ)*0.051/(36/5+0.051)) : ℝ) ≤ (2:ℝ)^(-((N:ℝ)-4)/290) := by
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    norm_num
    linarith
  have q : (2:ℝ)^(-((N:ℝ)-4)/290) = (2:ℝ)^((4:ℝ)/290)*(2:ℝ)^(-(N:ℝ)/290) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have r : (2:ℝ)^((4:ℝ)/290) ≤ 1.015 := by
    rw [Real.rpow_def_of_pos two_pos]
    have l2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have := Real.exp_bound' (x := Real.log 2*(4/290)) (by positivity) (by linarith) (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ] at this
    nlinarith [Real.log_pos one_lt_two]
  have s : (2:ℝ)^(-(N:ℝ)/300) = (2:ℝ)^((N:ℝ)/8700)*(2:ℝ)^(-(N:ℝ)/290) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have w : 0 < (2:ℝ)^(-(N:ℝ)/290) := by positivity
  rw [q] at p
  rw [s]
  calc _ ≤ 130*(N:ℝ)^2*(1.015*(2:ℝ)^(-(N:ℝ)/290)) := by
        apply mul_le_mul_of_nonneg_left (p.trans _) (by positivity)
        exact mul_le_mul_of_nonneg_right r w.le
    _ ≤ 132*(N:ℝ)^2*(2:ℝ)^(-(N:ℝ)/290) := by nlinarith [mul_pos (pow_pos (by linarith : (0:ℝ) < N) 2) w]
    _ ≤ _ := mul_le_mul_of_nonneg_right (growth hn) w.le

end
end Theory.KitaevPauli
