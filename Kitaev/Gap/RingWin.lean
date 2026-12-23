import Kitaev.Gap.RingB
import Kitaev.Gap.Trans
import Kitaev.Gap.Count

/-! No eigenvalue of a long ring lies between `K/N` and a fixed number. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Ring
open Matrix Theory Theory.ManyBitPauli UnsolvedTargets.Kitaev KitaevBound KitaevLimit KitaevStrict
    KitaevPauli KitaevPauli.Ring
open scoped Fin.CommRing ComplexOrder
noncomputable section

variable {N : ℕ} [NeZero N]

/-! ### The eigenvalue equation for real functions -/

/-- The function in the gauge with positive flips. -/
def gg (v : Bits N → ℂ) (x : Bits N) : ℂ := gauge x * v x
def fre (v : Bits N → ℂ) (x : Bits N) : ℝ := (gg v x).re
def fim (v : Bits N → ℂ) (x : Bits N) : ℝ := (gg v x).im

theorem gauge_one (x : Bits N) : |gauge x| = 1 := by
  rcases mul_self_eq_one_iff.1 (gauge_sq x) with h | h <;> rw [h] <;> norm_num

theorem split_norm (v : Bits N → ℂ) (x : Bits N) : fre v x^2 + fim v x^2 = ‖v x‖^2 := by
  have : ‖gg v x‖ = ‖v x‖ := by
    rw [gg, norm_mul, Complex.norm_real, Real.norm_eq_abs, gauge_one, one_mul]
  rw [← this, fre, fim, Complex.sq_norm, Complex.normSq_apply]; ring

theorem split_sum (n : Bits N → ℝ) (v : Bits N → ℂ) :
    ∑ x, n x * fre v x^2 + ∑ x, n x * fim v x^2 = wsq n v := by
  rw [wsq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [← split_norm, mul_add]

theorem split_one (v : Bits N → ℂ) : ∑ x, fre v x^2 + ∑ x, fim v x^2 = sq v := by
  rw [sq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => split_norm v x

/-- The Hamiltonian in units of `α²/2`. -/
theorem ham_Fr {α : ℝ} (hα : α ∈ Set.Ioc (0:ℝ) (1/2)) (hN : 2 < N) {x : Bits N} (hx : negative x)
    (u : Bits N → ℂ) :
    (gauge x : ℂ) * (hamiltonian N α *ᵥ u) x = ((α^2/2 : ℝ) : ℂ) * ∑ i,
    (((1/α-1 - Ls x i)^2 : ℝ) * gg u x - ((2*(1/α-1 - Ls x i) : ℝ) : ℂ) * gg u (pairFlip (i+1) x))
    := by
  have r := (ringRule hα hN 0).row hx u
  have l : (gauge x : ℂ) * ((hamiltonian N α - ((0:ℝ):ℂ) • 1) *ᵥ u) x
      = gauge x * (hamiltonian N α *ᵥ u) x := by
    rw [Complex.ofReal_zero, zero_smul, sub_zero]
  rw [← l, r]
  have a0 : α ≠ 0 := hα.1.ne'
  have d : (ringRule hα hN 0).diag x = ∑ i, α^2/2 * (1/α-1 - Ls x i)^2 := by
    show (∑ j, (((1-α)^2+α^2)/2 + α*(1-α)*z (x j))) - 0 = _
    rw [sub_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := z_sq (x i)
    rw [Ls]
    field_simp
    linear_combination (-α^2) * this
  have w : ∀ j, (ringRule hα hN 0).weight x j = α^2/2 * (2*(1/α-1 - Ls x j)) := by
    intro j
    show α*(1-α+α*z (x j)) = _
    rw [Ls]; field_simp; ring
  rw [d, Finset.mul_sum]
  simp only [w, mul_sub, Finset.sum_sub_distrib]
  rw [Complex.ofReal_sum, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [gg]; push_cast; ring
  · exact Finset.sum_congr rfl fun i _ => by rw [gg]; push_cast; ring

theorem Fr_eigen {α L : ℝ} (hα : α ∈ Set.Ioc (0:ℝ) (1/2)) (hN : 2 < N) {v : Bits N → ℂ}
    (hv : hamiltonian N α *ᵥ v = (L:ℂ) • v)
    (hs : ∀ x, ¬ negative x → v x = 0) (x : Bits N) :
    Fr (1/α-1) (fre v) x = 2*L/α^2 * fre v x ∧ Fr (1/α-1) (fim v) x = 2*L/α^2 * fim v x := by
  have a0 : 0 < α := hα.1
  by_cases hx : negative x
  · have h := ham_Fr hα hN hx v
    rw [hv, Pi.smul_apply, smul_eq_mul, mul_left_comm] at h
    have k : ∑ i, (((1/α-1 - Ls x i)^2 : ℝ) * gg v x - ((2*(1/α-1 - Ls x i) : ℝ) : ℂ) * gg v
        (pairFlip (i+1) x)) = ((2*L/α^2 : ℝ) : ℂ) * gg v x := by
      have c : ((α^2/2 : ℝ) : ℂ) ≠ 0 := by rw [Ne, Complex.ofReal_eq_zero]; positivity
      refine mul_left_cancel₀ c ?_
      rw [← h, gg, ← mul_assoc (((α^2/2 : ℝ) : ℂ)), ← Complex.ofReal_mul, show α^2/2*(2*L/α^2)
          = L by field_simp]
    constructor
    · have := congrArg Complex.re k
      rw [Complex.re_sum, Complex.re_ofReal_mul] at this
      rw [Fr, fre, ← this]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; rfl
    · have := congrArg Complex.im k
      rw [Complex.im_sum, Complex.im_ofReal_mul] at this
      rw [Fr, fim, ← this]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]; rfl
  · have z0 : gg v x = 0 := by rw [gg, hs x hx, mul_zero]
    have z1 : ∀ i, gg v (pairFlip i x) = 0 := fun i => by
      rw [gg, hs _ fun h => hx (by simpa only [negative, parity_pair] using h), mul_zero]
    constructor
    · rw [Fr, fre, z0]; simp only [fre, z1]; simp
    · rw [Fr, fim, z0]; simp only [fim, z1]; simp

/-- **The inequality for the runs in an eigenvector.** -/
theorem runs_eigen {α L c C νq dν : ℝ} {r N₀ : ℕ} (hr : 1 ≤ r) (hN : r+2 ≤ N) (h2 : 2 < N)
    (hN₀ : N₀ ≤ N) (hα : α ∈ Set.Ioc (0:ℝ) (1/2))
    (ch : ChainLow (1/α-2) c) (no : NoiseLow (1/α-2) r N₀ C νq dν)
    {v : Bits N → ℂ} (hv : hamiltonian N α *ᵥ v = (L:ℂ) • v) (hs : ∀ x, ¬ negative x → v x = 0) :
    (c + ((r:ℝ)-1)*(1/α-2)^2 - dν - 2*L/α^2) * wsq (cnt r) v ≤ (νq * N + C * (2*L/α^2)) * sq v := by
  have e : (1:ℝ)+(1/α-2) = 1/α-1 := by ring
  have s1 : ∀ x, ¬ negative x → fre v x = 0 := fun x hx => by
    rw [fre, gg, hs x hx, mul_zero, Complex.zero_re]
  have s2 : ∀ x, ¬ negative x → fim v x = 0 := fun x hx => by
    rw [fim, gg, hs x hx, mul_zero, Complex.zero_im]
  have a := runs_low hr hN h2 hN₀ ch no s1 (lam := 2*L/α^2) fun x => by
    rw [e]; exact (Fr_eigen hα h2 hv hs x).1
  have b := runs_low hr hN h2 hN₀ ch no s2 (lam := 2*L/α^2) fun x => by
    rw [e]; exact (Fr_eigen hα h2 hv hs x).2
  rw [← split_sum, ← split_one, mul_add, mul_add]
  exact add_le_add a b

/-! ### Runs of bonds and the reflection -/

theorem Z_row (i : ℤ) (u : Bits N → ℂ) (x : Bits N) :
    (JW.Z N i *ᵥ u) x = (Ls x (i : Fin N) : ℂ) * u x := by
  rw [site_reflection, neg_mulVec, Pi.neg_apply, z_action, Ls]; push_cast; ring

/-- The matrices of a run of empty sites that ends at `i` and of a run of bonds from `k` on. -/
def Am (N : ℕ) [NeZero N] : ℕ → ℤ → Register N
  | 0, _ => 1
  | r+1, i => ((1/2:ℝ) • (1 + JW.Z N (i-r))) * Am N r i
def Bm (N : ℕ) [NeZero N] : ℕ → ℤ → Register N
  | 0, _ => 1
  | r+1, k => ((1/2:ℝ) • (1 + JW.X N (k+r))) * Bm N r k

theorem refl_Am (r : ℕ) (i : ℤ) : (refl N).val * Am N r i = Bm N r (-1-i) * (refl N).val := by
  induction r with
  | zero => rw [Am, Bm, mul_one, one_mul]
  | succ r ih =>
    rw [Am, Bm, ← mul_assoc, mul_smul_comm, mul_add, mul_one, refl_Z, show -1-(i-(r:ℤ))
        = -1-i+r by ring, mul_assoc _ (Bm N r _), ← ih, ← mul_assoc]
    congr 1
    rw [smul_mul_assoc, add_mul, one_mul]

theorem Am_row (r : ℕ) (i : ℤ) (u : Bits N → ℂ) (x : Bits N) :
    (Am N r i *ᵥ u) x = ((if ∀ p < r, x ((i : Fin N) - (p : Fin N)) = 1 then 1 else 0 : ℝ) : ℂ) * u
    x := by
  induction r with
  | zero => rw [Am, one_mulVec, if_pos fun p hp => absurd hp (Nat.not_lt_zero p)]; simp
  | succ r ih =>
    rw [Am, ← mulVec_mulVec, smul_mulVec, Pi.smul_apply, add_mulVec, one_mulVec, Pi.add_apply,
        Z_row, ih, Ls]
    have e : ((i - (r:ℤ) : ℤ) : Fin N) = (i : Fin N) - (r : Fin N) := by push_cast; ring
    rw [e]
    have o : x ((i : Fin N) - (r : Fin N)) = 0 ∨ x ((i : Fin N) - (r : Fin N)) = 1 := by omega
    have q : (∀ p < r+1, x ((i : Fin N) - (p : Fin N)) = 1) ↔
        (∀ p < r, x ((i : Fin N) - (p : Fin N)) = 1) ∧ x ((i : Fin N) - (r : Fin N)) = 1 := by
      constructor
      · exact fun h => ⟨fun p hp => h p (by omega), h r (by omega)⟩
      · rintro ⟨h1, h2⟩ p hp
        rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h | rfl
        · exact h1 p h
        · exact h2
    by_cases c : ∀ p < r, x ((i : Fin N) - (p : Fin N)) = 1
    · rcases o with o | o
      · rw [if_pos c, if_neg fun h => by rw [(q.1 h).2] at o; exact absurd o (by decide), o, z,
            if_pos rfl]
        simp
      · rw [if_pos c, if_pos (q.2 ⟨c, o⟩), o, z, if_neg (by decide)]
        rw [Complex.real_smul]; push_cast; ring
    · rw [if_neg c, if_neg fun h => c (q.1 h).1]; simp

theorem Bm_row (r : ℕ) (k : ℤ) (u : Bits N → ℂ) {x : Bits N} (hx : negative x) :
    (gauge x : ℂ) * (Bm N r k *ᵥ u) x = av r (k : Fin N) (gg u) x := by
  induction r generalizing x with
  | zero => rw [Bm, one_mulVec]; rfl
  | succ r ih =>
    have e : ((k + (r:ℤ) : ℤ) : Fin N) = (k : Fin N) + (r : Fin N) := by push_cast; ring
    have hp : negative (pairFlip ((k : Fin N) + (r : Fin N)) x) := by
      simpa only [negative, parity_pair] using hx
    rw [Bm, ← mulVec_mulVec, smul_mulVec, Pi.smul_apply, add_mulVec, one_mulVec, Pi.add_apply,
        bond_reflection, e, Complex.real_smul,
      mul_left_comm, mul_add, bond_action _ _ hx, ih hx, ih hp, av]
    push_cast; ring

theorem av_parts (r : ℕ) (i : Fin N) (F : Bits N → ℂ) (x : Bits N) :
    (av r i F x).re = av r i (fun y => (F y).re) x ∧ (av r i F x).im
    = av r i (fun y => (F y).im) x := by
  induction r generalizing x with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    simp only [av]
    have h : ∀ a : ℂ, (a/2).re = a.re/2 ∧ (a/2).im = a.im/2 := fun a => by
      rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num]
      exact ⟨Complex.div_ofReal_re _ _, Complex.div_ofReal_im _ _⟩
    exact ⟨by rw [(h _).1, Complex.add_re, (ih _).1, (ih _).1],
        by rw [(h _).2, Complex.add_im, (ih _).2, (ih _).2]⟩

/-- The number of runs of bonds in a complex vector. -/
theorem bonds_split {r : ℕ} (k : ℤ) {v : Bits N → ℂ} (hs : ∀ x, ¬ negative x → v x = 0) :
    (star v ⬝ᵥ (Bm N r k *ᵥ v)).re = ∑ x, fre v x * av r (k : Fin N) (fre v) x + ∑ x,
    fim v x * av r (k : Fin N) (fim v) x := by
  rw [dotProduct, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : negative x
  · have g : (gauge x : ℂ) * gauge x = 1 := by exact_mod_cast gauge_sq x
    have a : star v x * (Bm N r k *ᵥ v) x = star (gg v x) * av r (k : Fin N) (gg v) x := by
      rw [← Bm_row r k v hx, gg, Pi.star_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
      linear_combination (-(starRingEnd ℂ) (v x) * (Bm N r k *ᵥ v) x) * g
    have b := av_parts r (k : Fin N) (gg v) x
    rw [a, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, b.1, b.2]
    show (gg v x).re * _ - -(gg v x).im * _ = _
    rw [neg_mul, sub_neg_eq_add]; rfl
  · have z0 : gg v x = 0 := by rw [gg, hs x hx, mul_zero]
    rw [Pi.star_apply, hs x hx, star_zero, zero_mul, fre, fim, z0]; simp

theorem reindex {M : Type} [AddCommMonoid M] (r : ℕ) (h : Fin N → M) :
    ∑ i : Fin N, h (i - (r : Fin N)) = ∑ i, h i :=
  Equiv.sum_comp (Equiv.subRight (r : Fin N)) h

/-- The runs of empty sites in `u` are the runs of bonds in its mirror image. -/
theorem mirror (r : ℕ) (hr : 1 ≤ r) (u : Bits N → ℂ) (hs : ∀ x, ¬ negative x →
    ((refl N).val *ᵥ u) x = 0) :
    wsq (cnt r) u = Bf r (fre ((refl N).val *ᵥ u)) + Bf r (fim ((refl N).val *ᵥ u)) := by
  have hR : (refl N).valᴴ * (refl N).val = 1 := (Unitary.mem_iff.1 (refl N).2).1
  have a : ∀ i : Fin N, star ((refl N).val *ᵥ u) ⬝ᵥ (Bm N r (-1-(i.val:ℤ)) *ᵥ ((refl N).val *ᵥ u))
      = star u ⬝ᵥ (Am N r i.val *ᵥ u) := by
    intro i
    rw [mulVec_mulVec, ← refl_Am, ← mulVec_mulVec, star_mulVec, ← dotProduct_mulVec,
        mulVec_mulVec _ (refl N).valᴴ, hR, one_mulVec]
  have b : ∀ i : Fin N, (star u ⬝ᵥ (Am N r i.val *ᵥ u)).re = ∑ x,
      run r (i - ((r-1 : ℕ) : Fin N)) x * ‖u x‖^2 := by
    intro i
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have q : (∀ p < r, x (((i.val : ℤ) : Fin N) - (p : Fin N)) = 1) ↔
        ∀ p < r, x (i - ((r-1 : ℕ) : Fin N) + (p : Fin N)) = 1 := by
      have t : ∀ p < r, i - ((r-1 : ℕ) : Fin N) + ((r-1-p : ℕ) : Fin N) = i - (p : Fin N) :=
        fun p hp => by
        have : ((r-1 : ℕ) : Fin N) = ((r-1-p : ℕ) : Fin N) + (p : Fin N) := by
          rw [← Nat.cast_add]; congr 1; omega
        rw [this]; ring
      rw [Int.cast_natCast, Fin.cast_val_eq_self]
      constructor
      · intro h p hp
        have := h (r-1-p) (by omega)
        rwa [← t _ (by omega), show r-1-(r-1-p) = p by omega] at this
      · intro h p hp
        rw [← t p hp]; exact h _ (by omega)
    rw [Am_row, run, if_congr q rfl rfl, Pi.star_apply, RCLike.star_def, mul_left_comm,
        Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have c : ∀ i : Fin N, ((-1-(i.val:ℤ) : ℤ) : Fin N) = -1 - i := fun i => by push_cast; rfl
  have d := fun i : Fin N => bonds_split (r := r) (-1-(i.val:ℤ)) hs
  simp only [a, b, c] at d
  have s : ∀ h : Fin N → ℝ, ∑ i, h (-1-i) = ∑ i, h i :=
    fun h => Equiv.sum_comp (Equiv.subLeft (-1 : Fin N)) h
  have t := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => d i
  rw [reindex (r-1) fun i => ∑ x, run r i x * ‖u x‖^2, s fun k => ∑ x,
      fre ((refl N).val *ᵥ u) x * av r k (fre ((refl N).val *ᵥ u)) x + ∑ x,
      fim ((refl N).val *ᵥ u) x * av r k (fim ((refl N).val *ᵥ u)) x,
    Finset.sum_add_distrib] at t
  rw [Bf, Bf, ← t, wsq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [cnt, Finset.sum_mul]

end
end Theory.KitaevGap.Ring
