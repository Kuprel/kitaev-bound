import Kitaev.Gap.Refl
import Kitaev.PeriodicDoublet

/-! A count that changes little under a flip has almost the same mean in an eigenvector `v` and in
its partner `Q v`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Theory.KitaevGap.Ring
open Matrix Theory Theory.ManyBitPauli UnsolvedTargets.Kitaev KitaevBound KitaevLimit KitaevPauli
    KitaevPauli.Ring
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {N : ℕ}

/-- Squared norm, and the same with a weight. -/
def sq (v : Bits N → ℂ) : ℝ := ∑ x, ‖v x‖^2
def wsq (n : Bits N → ℝ) (v : Bits N → ℂ) : ℝ := ∑ x, n x * ‖v x‖^2

theorem sq_nonneg' (v : Bits N → ℂ) : 0 ≤ sq v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dot_self (v : Bits N → ℂ) : star v ⬝ᵥ v = (sq v : ℂ) := by
  rw [sq]; push_cast
  exact Finset.sum_congr rfl fun x _ => by rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul']

theorem dot_diag (n : Bits N → ℝ) (v : Bits N → ℂ) :
    star v ⬝ᵥ (diagonal (fun x => (n x : ℂ)) *ᵥ v) = (wsq n v : ℂ) := by
  rw [wsq]; push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, RCLike.star_def, mul_left_comm, Complex.conj_mul']

theorem dot_le {t : ℝ} (ht : 0 < t) (w y : Bits N → ℂ) :
    |(star w ⬝ᵥ y).re| ≤ (t*sq w + sq y/t)/2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have : (t*sq w + sq y/t)/2 = ∑ x, (t*‖w x‖^2 + ‖y x‖^2/t)/2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, sq, sq]
  rw [this]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Pi.star_apply, norm_mul, norm_star]
  have h : 0 ≤ (t*‖w x‖ - ‖y x‖)^2/t := div_nonneg (sq_nonneg _) ht.le
  have e : (t*‖w x‖ - ‖y x‖)^2/t = t*‖w x‖^2 - 2*(‖w x‖*‖y x‖) + ‖y x‖^2/t := by field_simp; ring
  linarith

/-- Double commutator with a diagonal matrix. -/
def dd (n : Bits N → ℝ) (M : Register N) : Register N :=
  let D := diagonal fun x => (n x : ℂ)
  M*(D*D) - (D*M*D + D*M*D) + D*D*M

theorem dd_row {n : Bits N → ℝ} {M : Register N} {κ : Type} [Fintype κ] {x : Bits N} {d : ℂ}
    {m : κ → ℂ} {p : κ → Bits N}
    (h : ∀ u : Bits N → ℂ, (M *ᵥ u) x = d * u x + ∑ k, m k * u (p k)) (u : Bits N → ℂ) :
    (dd n M *ᵥ u) x = ∑ k, m k * ((n (p k) - n x)^2 : ℝ) * u (p k) := by
  simp only [dd, add_mulVec, sub_mulVec, ← mulVec_mulVec, Pi.add_apply, Pi.sub_apply,
      mulVec_diagonal, h]
  have e : ∀ f : κ → ℂ, (n x : ℂ) * ∑ k, f k = ∑ k, (n x : ℂ) * f k := fun f => Finset.mul_sum _ _ _
  simp only [mul_add, e]
  have : ∑ k, m k * ((n (p k) - n x)^2 : ℝ) * u (p k) = ∑ k,
      m k * ((n (p k) : ℂ) * ((n (p k) : ℂ) * u (p k))) -
      (∑ k, (n x : ℂ) * (m k * ((n (p k) : ℂ) * u (p k))) + ∑ k,
          (n x : ℂ) * (m k * ((n (p k) : ℂ) * u (p k)))) +
      ∑ k, (n x : ℂ) * ((n x : ℂ) * (m k * u (p k))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [this]; ring

/-- Size of a double commutator, given its rows where `w` lives. -/
theorem dd_le {n : Bits N → ℝ} {M : Register N} {κ : Type} [Fintype κ] {d : Bits N → ℂ}
    {m : Bits N → κ → ℂ} {p : κ → Bits N → Bits N}
    {w u : Bits N → ℂ} {B D : ℝ} (_ : 0 ≤ D)
    (h : ∀ x, w x ≠ 0 → ∀ u : Bits N → ℂ, (M *ᵥ u) x = d x * u x + ∑ k, m x k * u (p k x))
    (pp : ∀ k, Function.Involutive (p k))
    (hm : ∀ x k, ‖m x k‖ ≤ B) (hn : ∀ k x, |n (p k x) - n x| ≤ D) :
    |(star w ⬝ᵥ (dd n M *ᵥ u)).re| ≤ Fintype.card κ * (B*D^2*((sq w + sq u)/2)) := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have t : ∀ x, ‖star w x * (dd n M *ᵥ u) x‖ ≤ ∑ k, B*D^2*((‖w x‖^2 + ‖u (p k x)‖^2)/2) :=
    fun x => by
    by_cases hx : w x = 0
    · rw [Pi.star_apply, hx, star_zero, zero_mul, norm_zero]
      refine Finset.sum_nonneg fun k _ => ?_
      have := (norm_nonneg _).trans (hm x k); positivity
    rw [dd_row (h x hx), norm_mul, Pi.star_apply, norm_star]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have B0 := (norm_nonneg _).trans (hm x k)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have e : (n (p k x) - n x)^2 ≤ D^2 := sq_le_sq' (abs_le.1 (hn k x)).1 (abs_le.1 (hn k x)).2
    have a := mul_le_mul (hm x k) e (sq_nonneg _) B0
    have c : ‖w x‖*‖u (p k x)‖ ≤ (‖w x‖^2 + ‖u (p k x)‖^2)/2 := by
      nlinarith [sq_nonneg (‖w x‖ - ‖u (p k x)‖)]
    calc ‖w x‖*(‖m x k‖*(n (p k x) - n x)^2*‖u (p k x)‖)
        = ‖m x k‖*(n (p k x) - n x)^2*(‖w x‖*‖u (p k x)‖) := by ring
      _ ≤ _ := mul_le_mul a c (by positivity) (by positivity)
  refine (Finset.sum_le_sum fun x _ => t x).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  have e : ∀ k : κ, ∑ x, B*D^2*((‖w x‖^2 + ‖u (p k x)‖^2)/2) = B*D^2*((sq w + sq u)/2) :=
    fun k => by
    have e1 : ∑ x, ‖u (p k x)‖^2 = ∑ x, ‖u x‖^2 :=
      Fintype.sum_bijective (p k) (pp k).bijective _ _ fun _ => rfl
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, sq, sq, e1]
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The commutator of `Q` with a count, squared. -/
theorem comm_sq (Q D : Register N) (h : Qᴴ = Q) (hD : Dᴴ = D) :
    ((Q*D - D*Q)ᴴ * (Q*D - D*Q)) + ((Q*D - D*Q)ᴴ * (Q*D - D*Q)) =
      ((Q*(D*D) - (D*Q*D + D*Q*D) + D*D*Q)*Q + Q*(Q*(D*D) - (D*Q*D + D*Q*D) + D*D*Q)) -
      (Q*Q*(D*D) - (D*(Q*Q)*D + D*(Q*Q)*D) + D*D*(Q*Q)) := by
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, h, hD]
  noncomm_ring

/-! ### Rows of the charge and of the Hamiltonian -/

variable [NeZero N]

theorem norm_z (a : Fin 2) : ‖((z a : ℝ) : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; unfold z; split <;> norm_num

theorem charge_row (α : ℝ) (x : Bits N) (u : Bits N → ℂ) : (charge N α *ᵥ u) x = 0 * u x +
    ∑ i, (((1-(α:ℂ)) + (α:ℂ) * ↑(z (x i))) * ∏ j ∈ Finset.Iio (i+1), (z (x j) : ℂ)) * u
    (Ring.flip (i+1) x) := by
  rw [charge_action, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun i _ => by rw [b_action, mul_assoc]

theorem charge_coef {α : ℝ} (hα : α ∈ Set.Ioc (0:ℝ) (1/2)) (x : Bits N) (i : Fin N) :
    ‖((1-(α:ℂ)) + (α:ℂ) * ↑(z (x i))) * ∏ j ∈ Finset.Iio (i+1), (z (x j) : ℂ)‖ ≤ 1 := by
  rw [norm_mul, norm_prod, Finset.prod_congr rfl fun j _ => norm_z (x j), Finset.prod_const_one,
      mul_one,
    show (1-(α:ℂ)) + (α:ℂ) * ↑(z (x i)) = ((1-α+α*z (x i) : ℝ):ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have := hα.1; have := hα.2
  unfold z; split <;> constructor <;> linarith

omit [NeZero N] in
theorem flip_invol (i : Fin N) :
    Function.Involutive (Ring.flip i : Bits N → Bits N) := fun x => flip_twice i x

theorem flip_flip (i j : Fin N) (x : Bits N) :
    Ring.flip i (Ring.flip j x) = Ring.flip j (Ring.flip i x) := by
  funext k; simp only [Ring.flip]; split <;> split <;> rfl

theorem pair_invol (i : Fin N) : Function.Involutive (pairFlip i : Bits N → Bits N) := fun x => by
  rw [pairFlip, pairFlip, flip_flip i (i+1), flip_twice, flip_twice]

/-- Rows of the Hamiltonian in the negative sector. -/
theorem ham_row {α : ℝ} (hα : α ∈ Set.Ioc (0:ℝ) (1/2)) (hN : 2 < N) {x : Bits N} (hx : negative x)
    (u : Bits N → ℂ) :
    (hamiltonian N α *ᵥ u) x = ((ringRule hα hN 0).diag x : ℂ) * u x +
      ∑ j, (-(((ringRule hα hN 0).weight x j * gauge x * gauge (pairFlip (j+1) x) : ℝ):ℂ)) * u
      (pairFlip (j+1) x) := by
  have r := (ringRule hα hN 0).row hx u
  have l : (gauge x : ℂ) * ((hamiltonian N α - ((0:ℝ):ℂ) • 1) *ᵥ u) x
      = gauge x * (hamiltonian N α *ᵥ u) x := by
    rw [Complex.ofReal_zero, zero_smul, sub_zero]
  replace r := l.symm.trans r
  have g : (gauge x : ℂ) * gauge x = 1 := by exact_mod_cast gauge_sq x
  have := congrArg ((gauge x : ℂ) * ·) r
  simp only [← mul_assoc, g, one_mul, mul_sub] at this
  rw [this, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  · rw [mul_right_comm (gauge x : ℂ), g, one_mul]
  · exact Finset.sum_congr rfl fun j _ => by push_cast; ring

theorem ham_coef {α : ℝ} (hα : α ∈ Set.Ioc (0:ℝ) (1/2)) (hN : 2 < N) (x : Bits N) (j : Fin N) :
    ‖(-(((ringRule hα hN 0).weight x j * gauge x * gauge (pairFlip (j+1) x) : ℝ):ℂ))‖ ≤ 1/2 := by
  have g : ∀ y : Bits N, |gauge y| = 1 := fun y => by
    have := gauge_sq y
    rcases mul_self_eq_one_iff.1 this with h | h <;> rw [h] <;> norm_num
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, g, g, mul_one, mul_one]
  show |α*(1-α+α*z (x j))| ≤ 1/2
  have := hα.1; have := hα.2
  rw [abs_le]
  unfold z; split <;> constructor <;> nlinarith

/-- **Transfer.** `n` changes by at most `r` under a flip, `v` is an eigenvector in the negative
sector. -/
theorem transfer {α L r t : ℝ} (hα : α ∈ Set.Ioc (0:ℝ) (1/2)) (hN : 2 < N) {n : Bits N → ℝ}
    (hn : ∀ i x, |n (Ring.flip i x) - n x| ≤ r)
    {v : Bits N → ℂ} (hv : hamiltonian N α *ᵥ v = (L:ℂ) • v) (hs : ∀ x, ¬ negative x → v x = 0)
    (hL : 2*L ≤ 1) (ht : 0 < t) :
    sq (charge N α *ᵥ v) = 2*L*sq v ∧
    wsq n (charge N α *ᵥ v) ≤ 2*L*wsq n v + (t*(2*L*sq v) + 3*N*r^2*sq v/t)/2 := by
  have r0 : 0 ≤ r := (abs_nonneg _).trans (hn 0 fun _ => 0)
  set Q := charge N α with hQ
  set D : Register N := diagonal fun x => (n x : ℂ) with hD
  have hq : Qᴴ = Q := charge_herm (by omega) α
  have hd : Dᴴ = D := by
    rw [hD, diagonal_conjTranspose]; congr 1; funext x; exact Complex.conj_ofReal _
  have qq : Q*Q = (2:ℂ) • hamiltonian N α := by rw [hamiltonian, smul_smul, pow_two, ← hQ]; norm_num
  have qv : Q *ᵥ (Q *ᵥ v) = ((2*L:ℝ):ℂ) • v := by
    rw [mulVec_mulVec, qq, smul_mulVec, hv, smul_smul]; push_cast; rfl
  have ad : ∀ a c : Bits N → ℂ, star (Q *ᵥ a) ⬝ᵥ c = star a ⬝ᵥ (Q *ᵥ c) := fun a c => by
    rw [star_mulVec, hq, ← dotProduct_mulVec]
  have s1 : sq (Q *ᵥ v) = 2*L*sq v := by
    have h := dot_self (Q *ᵥ v)
    rw [ad, qv, dotProduct_smul, dot_self, smul_eq_mul] at h
    exact_mod_cast h.symm
  refine ⟨s1, ?_⟩
  set o := (Q*D - D*Q) *ᵥ v with ho
  -- the commutator is small
  have so : sq o ≤ 3*N*r^2*sq v := by
    have a1 : ((star o ⬝ᵥ o).re : ℝ) = sq o := by rw [dot_self, Complex.ofReal_re]
    have a2 : star o ⬝ᵥ o = star v ⬝ᵥ (((Q*D - D*Q)ᴴ * (Q*D - D*Q)) *ᵥ v) := by
      rw [ho, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    have a3 := congrArg (fun M : Register N => (star v ⬝ᵥ (M *ᵥ v)).re) (comm_sq Q D hq hd)
    beta_reduce at a3
    have pd : ∀ M, dd n M = M*(D*D) - (D*M*D + D*M*D) + D*D*M := fun M => rfl
    rw [← pd, ← pd, add_mulVec, dotProduct_add, Complex.add_re, ← a2, a1, sub_mulVec, add_mulVec,
        dotProduct_sub, dotProduct_add,
      Complex.sub_re, Complex.add_re] at a3
    -- both orders of `Q` and its double commutator
    have pH : (dd n Q)ᴴ = dd n Q := by
      rw [pd, conjTranspose_add, conjTranspose_sub, conjTranspose_add]
      simp only [conjTranspose_mul, hq, hd]
      simp only [mul_assoc]; abel
    have b1 : (star v ⬝ᵥ ((dd n Q * Q) *ᵥ v)).re = (star (Q *ᵥ v) ⬝ᵥ (dd n Q *ᵥ v)).re := by
      have : star v ⬝ᵥ ((dd n Q * Q) *ᵥ v) = star (star (Q *ᵥ v) ⬝ᵥ (dd n Q *ᵥ v)) := by
        rw [star_dotProduct, ← mulVec_mulVec, star_mulVec, pH, ← dotProduct_mulVec]
      rw [this]; exact Complex.conj_re _
    have b2 : star v ⬝ᵥ ((Q * dd n Q) *ᵥ v) = star (Q *ᵥ v) ⬝ᵥ (dd n Q *ᵥ v) := by
      rw [ad, mulVec_mulVec]
    have c1 := dd_le (n := n) (M := Q) (w := Q *ᵥ v) (u := v) (B := 1) r0
        (fun x _ u => charge_row α x u) (fun k => flip_invol (k+1))
      (fun x k => charge_coef hα x k) (fun k x => hn (k+1) x)
    have two : ∀ (k : Fin N) (x : Bits N), |n (pairFlip k x) - n x| ≤ 2*r := fun k x => by
      have h1 := hn (k+1) (Ring.flip k x)
      have h2 := hn k x
      rw [pairFlip]
      calc _ ≤ |n (Ring.flip (k+1) (Ring.flip k x)) - n (Ring.flip k x)| + |n (Ring.flip k x)
          - n x| := by
            have := abs_add_le (n (Ring.flip (k+1) (Ring.flip k x)) - n (Ring.flip k x))
                (n (Ring.flip k x) - n x)
            rwa [sub_add_sub_cancel] at this
        _ ≤ _ := by linarith
    have c2 := dd_le (n := n) (M := hamiltonian N α) (w := v) (u := v) (B := 1/2) (D := 2*r)
        (by linarith)
      (fun x hx u => ham_row hα hN (by by_contra c; exact hx (hs x c)) u)
          (fun k => pair_invol (k+1))
      (fun x k => ham_coef hα hN x k) (fun k x => two (k+1) x)
    have b3 : (star v ⬝ᵥ (dd n (Q*Q) *ᵥ v)).re = 2*(star v ⬝ᵥ (dd n (hamiltonian N α) *ᵥ v)).re :=
      by
      have : dd n (Q*Q) = (2:ℂ) • dd n (hamiltonian N α) := by
        rw [qq, pd, pd]; simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_add]
      rw [this, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]; simp
    rw [b1, b2, b3] at a3
    rw [Fintype.card_fin] at c1 c2
    rw [s1] at c1
    have S0 := sq_nonneg' v
    have d1 := (abs_le.1 c1).2
    have d2 := (abs_le.1 c2).1
    have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
    have e1 : (N:ℝ)*(1*r^2*((2*L*sq v + sq v)/2)) ≤ N*(r^2*sq v) := by
      refine mul_le_mul_of_nonneg_left ?_ N0
      have : (2*L*sq v + sq v)/2 ≤ sq v := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg r)]
    have e2 : (N:ℝ)*(1/2*(2*r)^2*((sq v + sq v)/2)) = 2*(N*(r^2*sq v)) := by ring
    rw [e2] at d2
    nlinarith
  -- the two means
  have m : star (Q *ᵥ v) ⬝ᵥ (D *ᵥ (Q *ᵥ v)) = ((2*L*wsq n v : ℝ):ℂ) - star (Q *ᵥ v) ⬝ᵥ o := by
    have e : D *ᵥ (Q *ᵥ v) = Q *ᵥ (D *ᵥ v) - o := by
      rw [ho, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; abel
    have e2 : star (Q *ᵥ v) ⬝ᵥ (Q *ᵥ (D *ᵥ v)) = ((2*L*wsq n v : ℝ):ℂ) := by
      rw [← ad, qv, star_smul, smul_dotProduct, dot_diag, RCLike.star_def, Complex.conj_ofReal]
      push_cast; rfl
    rw [e, dotProduct_sub, e2]
  rw [dot_diag] at m
  have m := congrArg Complex.re m
  rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at m
  have q := (abs_le.1 (dot_le ht (Q *ᵥ v) o)).1
  rw [s1] at q
  have : sq o/t ≤ 3*N*r^2*sq v/t := div_le_div_of_nonneg_right so ht.le
  linarith

end
end Theory.KitaevGap.Ring
