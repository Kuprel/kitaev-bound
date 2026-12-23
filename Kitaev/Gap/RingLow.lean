import Kitaev.Gap.RingCut

/-! What the certificates give on a ring, and the inequality for a function that satisfies the
eigenvalue equation. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Ring
open Finset Theory.ManyBitPauli KitaevPauli KitaevPauli.Ring
open KitaevGap.Window (En hh sl Up Dn chain emb E_ext sum_ext' two_lt sl_le)
open scoped Fin.CommRing
noncomputable section

/-- All chains between empty runs with an odd number of particles have energy at least `c`. -/
def ChainLow (e c : ℝ) : Prop :=
  ∀ n, 2 ≤ n → ∀ φ : ℕ → ℝ, Up φ → Dn n φ → c * ∑ x ∈ range (2^n), φ x^2 ≤ En (1+e) n φ

/-- The changes of the runs are bounded by the energy, the length and the number of runs. -/
def NoiseLow (e : ℝ) (r N₀ : ℕ) (C νq dν : ℝ) :
    Prop := ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ f : Bits N → ℝ,
  Noi (1+e) r f ≤ C * EF (1+e) f + νq * (N * ∑ x, f x^2) + dν * ∑ x, cnt r x * f x^2

theorem ext_eq {n : ℕ} (hn : 2 ≤ n) {φ : ℕ → ℝ} (u : Up φ) (d : Dn n φ) {z : ℕ} (hz : z < 2^n) :
    KitaevGap.Window.ext (fun x : Fin (2^(n-2)) => φ (emb n x)) z = φ z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e1 : 2+m-1 = m+1 := by omega
  have e2 : 2+m-2 = m := by omega
  rw [KitaevGap.Window.ext]
  by_cases h : z % 2 = 0 ∧ 2^(2+m-1) ≤ z ∧ (z-2^(2+m-1))/2 < 2^(2+m-2)
  · rw [dif_pos h]
    show φ (emb (2+m) ((z-2^(2+m-1))/2)) = φ z
    congr 1
    rw [emb]
    obtain ⟨h1, h2, -⟩ := h
    rw [e1, pow_succ] at *
    omega
  · rw [dif_neg h]
    symm
    by_cases h1 : z % 2 = 1
    · exact u z h1
    · refine d z ?_
      by_contra c
      refine h ⟨by omega, by omega, ?_⟩
      rw [e1, e2, pow_succ] at *
      rw [show 2+m = m+1+1 by ring, pow_succ, pow_succ] at hz
      omega

theorem En_congr {n : ℕ} (hn : 2 ≤ n) {g : ℝ} {φ ψ : ℕ → ℝ} (h : ∀ x < 2^n, φ x = ψ x) :
    En g n φ = En g n ψ := by
  rw [En, En]
  congr 1
  · refine sum_congr rfl fun k hk => sum_congr rfl fun x hx => ?_
    have hx := mem_range.1 hx
    rw [h x hx, h _ (Nat.xor_lt_two_pow hx (two_lt (by have := mem_range.1 hk; omega)))]
  · exact sum_congr rfl fun x hx => by rw [h x (mem_range.1 hx)]

/-- From nonnegative functions on the free spins to all functions. -/
theorem chainLow_of {e c : ℝ} (hg : 1 ≤ 1+e) (H : ∀ n, 2 ≤ n → ∀ ψ : Fin (2^(n-2)) →
    ℝ, (∀ x, 0 ≤ ψ x) → c * ∑ x, ψ x^2 ≤ (chain (1+e) hg n).E ψ) :
    ChainLow e c := by
  intro n hn φ u d
  set ψ : Fin (2^(n-2)) → ℝ := fun x => φ (emb n x) with hψ
  have a := H n hn (fun x => |ψ x|) fun x => abs_nonneg _
  simp only [sq_abs] at a
  have b : (chain (1+e) hg n).E (fun x => |ψ x|) ≤ (chain (1+e) hg n).E ψ := by
    rw [KitaevCut.Form.E, KitaevCut.Form.E]
    simp only [sq_abs]
    refine sub_le_sub_left (sum_le_sum fun k _ => sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left ?_ ((chain (1+e) hg n).w_nonneg k x)) _
    rw [← abs_mul]; exact le_abs_self _
  have q := a.trans b
  rw [E_ext hn, sum_ext' hn, En_congr hn fun x hx => ext_eq hn u d hx, sum_congr rfl fun x hx =>
      by rw [ext_eq hn u d (mem_range.1 hx)]] at q
  exact q

variable {N : ℕ} [NeZero N]

/-- **The inequality for the runs.** -/
theorem runs_low {e c C νq dν lam : ℝ} {r N₀ : ℕ} (hr : 1 ≤ r) (hN : r+2 ≤ N) (h2 : 2 < N)
    (hN₀ : N₀ ≤ N) (ch : ChainLow e c) (no : NoiseLow e r N₀ C νq dν)
    {f : Bits N → ℝ} (hf : ∀ x, ¬ negative x → f x = 0) (ev : ∀ x, Fr (1+e) f x = lam * f x) :
    (c + ((r:ℝ)-1)*e^2 - dν - lam) * ∑ x, cnt r x * f x^2 ≤ (νq * N + C * lam) * ∑ x, f x^2 := by
  have a := cut_all h2 (1+e) r f
  have b : ∑ j : Fin N, (((r:ℝ)-1)*e^2 + c) * ∑ x, run r j x * f x^2 ≤ ∑ j, EF (1+e) fun x =>
      run r j x * f x := by
    refine sum_le_sum fun j _ => ?_
    have := ch (N-r+1) (by omega) (chi r j f) chi_up chi_dn
    rw [chi_sum (by omega) hf] at this
    rw [EF_cut hr hN (1+e) hf, show 1+e-1 = e by ring]
    linarith
  have s : ∑ j : Fin N, ∑ x, run r j x * f x^2 = ∑ x, cnt r x * f x^2 := by
    rw [sum_comm]; exact sum_congr rfl fun x _ => by rw [cnt, sum_mul]
  rw [← mul_sum, s, a] at b
  have d : ∑ x, cnt r x * (f x * Fr (1+e) f x) = lam * ∑ x, cnt r x * f x^2 := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [ev]; ring
  have E : EF (1+e) f = lam * ∑ x, f x^2 := by
    rw [EF_row, mul_sum]; exact sum_congr rfl fun x _ => by rw [ev]; ring
  have n := no N hN₀ f
  rw [E] at n
  rw [d] at b
  linarith

/-! ### Averages over the flips of a run of bonds -/

/-- The projection on `J_i = … = J_{i+r-1} = 1`. -/
def av {K : Type} [Field K] : ℕ → Fin N → (Bits N → K) → Bits N → K
  | 0, _, f => f
  | r+1, i, f => fun x => (av r i f x + av r i f (pairFlip (i + (r : Fin N)) x))/2

/-- The number of runs of bonds, as a form. -/
def Bf (r : ℕ) (f : Bits N → ℝ) : ℝ := ∑ i, ∑ x, f x * av r i f x

/-- There are many runs of empty sites or many runs of bonds. -/
def TwoLow (e : ℝ) (r N₀ : ℕ) (C₀ θ : ℝ) : Prop := ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ f : Bits N → ℝ,
  θ * (N * ∑ x, f x^2) ≤ C₀ * EF (1+e) f + ∑ x, cnt r x * f x^2 + Bf r f

/-! ### Couplings in between -/

theorem EF_mix (e₁ e₂ t : ℝ) (f : Bits N → ℝ) :
    (1-t) * EF (1+e₁) f + t * EF (1+e₂) f = EF (1+((1-t)*e₁+t*e₂)) f
    + t*(1-t)*(e₁-e₂)^2 * (N * ∑ x, f x^2) := by
  have c : (N:ℝ) * ∑ x, f x^2 = ∑ i : Fin N, ∑ x, f x^2 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [c, EF, EF, EF, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem Noi_mix (e₁ e₂ t : ℝ) (r : ℕ) (f : Bits N → ℝ) :
    (1-t) * Noi (1+e₁) r f + t * Noi (1+e₂) r f = Noi (1+((1-t)*e₁+t*e₂)) r f := by
  rw [Noi, Noi, Noi, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem NoiseLow.mix {e₁ e₂ t C νq dν ν : ℝ} {r N₀ : ℕ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hC : 0 ≤ C)
    (hν : νq + C*(e₁-e₂)^2/4 ≤ ν)
    (a : NoiseLow e₁ r N₀ C νq dν) (b : NoiseLow e₂ r N₀ C νq dν) :
    NoiseLow ((1-t)*e₁+t*e₂) r N₀ C ν dν := by
  intro N _ hN f
  have a := mul_le_mul_of_nonneg_left (a N hN f) (sub_nonneg.2 h1)
  have b := mul_le_mul_of_nonneg_left (b N hN f) h0
  have m := EF_mix e₁ e₂ t f
  have n := Noi_mix e₁ e₂ t r f
  have S : 0 ≤ (N:ℝ) * ∑ x, f x^2 := by
    have := sum_nonneg fun x (_ : x ∈ (univ : Finset (Bits N))) => sq_nonneg (f x); positivity
  have q : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have w : C*(t*(1-t)*(e₁-e₂)^2) * (N * ∑ x, f x^2) ≤ (ν-νq) * (N * ∑ x, f x^2) := by
    refine mul_le_mul_of_nonneg_right ?_ S
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q (sq_nonneg (e₁-e₂))) hC
    linarith
  have m' : C * _ = C * _ := congrArg (C * ·) m
  linarith

theorem TwoLow.mix {e₁ e₂ t C θ θ' : ℝ} {r N₀ : ℕ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hC : 0 ≤ C)
    (hθ : θ' + C*(e₁-e₂)^2/4 ≤ θ)
    (a : TwoLow e₁ r N₀ C θ) (b : TwoLow e₂ r N₀ C θ) : TwoLow ((1-t)*e₁+t*e₂) r N₀ C θ' := by
  intro N _ hN f
  have a := mul_le_mul_of_nonneg_left (a N hN f) (sub_nonneg.2 h1)
  have b := mul_le_mul_of_nonneg_left (b N hN f) h0
  have m := EF_mix e₁ e₂ t f
  have S : 0 ≤ (N:ℝ) * ∑ x, f x^2 := by
    have := sum_nonneg fun x (_ : x ∈ (univ : Finset (Bits N))) => sq_nonneg (f x); positivity
  have q : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have w : C*(t*(1-t)*(e₁-e₂)^2) * (N * ∑ x, f x^2) ≤ (θ-θ') * (N * ∑ x, f x^2) := by
    refine mul_le_mul_of_nonneg_right ?_ S
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q (sq_nonneg (e₁-e₂))) hC
    linarith
  have m' : C * _ = C * _ := congrArg (C * ·) m
  linarith

end
end Theory.KitaevGap.Ring
