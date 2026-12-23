import Kitaev.Cut.Chain
import Kitaev.Cut.Step

/-! The chain with `n` bits as a `Form`, and the way back to the signed charge. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

theorem sl_sq (x k : ℕ) : sl x k = 1 ∨ sl x k = -1 := by
  rw [sl, sgnb]; split_ifs <;> simp

theorem sl_le (x k : ℕ) : sl x k ≤ 1 := by
  rcases sl_sq x k with h | h
  · exact h.le
  · rw [h]; norm_num

/-- Bond `k` does not move a bit below `k`. -/
theorem msk_bit {n k i : ℕ} (h : i < k) : (msk n k).testBit i = false := by
  rw [msk, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  simp [Nat.not_le.2 h]

theorem msk_bit' {n k i : ℕ} (h : k+1 < i) : (msk n k).testBit i = false := by
  rw [msk, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  have : (3:ℕ).testBit (i-k) = false := Nat.testBit_lt_two_pow (by
    calc 3 < 2^2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega))
  simp [this]

theorem sl_flip (n x k : ℕ) : sl (x ^^^ msk n k) k = sl x k := by
  rw [sl, sl]
  rcases k with _ | k
  · rfl
  · rw [if_neg (by omega), if_neg (by omega), sgnb, sgnb, Nat.testBit_xor, msk_bit (by omega), Bool.xor_false]

/-- The chain as a quadratic form with flips. -/
def chain (g : ℝ) (hg : 1 ≤ g) (n : ℕ) : Form (Fin (2^n)) (Fin (n+1)) where
  d x := 1 + ∑ k ∈ range (n+1), (g - sl x k)^2
  σ k x := ⟨x ^^^ msk n k, Nat.xor_lt_two_pow x.2 (msk_lt n k)⟩
  w k x := 2*(g - sl x k)
  inv k x := by ext; simp
  w_nonneg k x := by have := sl_le x k; linarith
  w_inv k x := by show 2*(g - sl (x ^^^ msk n k) k) = _; rw [sl_flip]

variable {g : ℝ} {hg : 1 ≤ g} {n : ℕ}

theorem E_chain (φ : ℕ → ℝ) : (chain g hg n).E (fun x => φ x) = En g n φ := by
  have a : ∑ x : Fin (2^n), (1 + ∑ k ∈ range (n+1), (g - sl x k)^2) * φ x^2 =
      ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range (n+1), ∑ x ∈ range (2^n), (g - sl x k)^2 * φ x^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun x => (1 + ∑ k ∈ range (n+1), (g - sl x k)^2) * φ x^2), sum_comm, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [add_mul, one_mul, sum_mul]
  have b : ∑ k : Fin (n+1), ∑ x : Fin (2^n), 2*(g - sl x k) * (φ x * φ (x ^^^ msk n k)) =
      ∑ k ∈ range (n+1), ∑ x ∈ range (2^n), 2*(g - sl x k) * (φ x * φ (x ^^^ msk n k)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ x ∈ range (2^n), 2*(g - sl x k) * (φ x * φ (x ^^^ msk n k)))]
    exact sum_congr rfl fun k _ => Fin.sum_univ_eq_sum_range (fun x => 2*(g - sl x k) * (φ x * φ (x ^^^ msk n k))) _
  show ∑ x : Fin (2^n), (1 + ∑ k ∈ range (n+1), (g - sl x k)^2) * φ x^2 -
    ∑ k : Fin (n+1), ∑ x : Fin (2^n), 2*(g - sl x k) * (φ x * φ (x ^^^ msk n k)) = _
  rw [a, b, En, add_sub_assoc, ← sum_sub_distrib]
  simp only [hh, sum_sub_distrib]

/-- Extension by zero. -/
def ext (ψ : Fin (2^n) → ℝ) (x : ℕ) : ℝ := if h : x < 2^n then ψ ⟨x,h⟩ else 0
theorem ext_eq (ψ : Fin (2^n) → ℝ) : (fun x : Fin (2^n) => ext ψ x) = ψ := by
  funext x; rw [ext, dif_pos x.2]
theorem E_ext (ψ : Fin (2^n) → ℝ) : (chain g hg n).E ψ = En g n (ext ψ) := by rw [← E_chain (hg := hg), ext_eq]

theorem wd_inj : ∀ (n : ℕ) (x y : ℕ), x < 2^n → y < 2^n → wd n x = wd n y → x = y
  | 0, x, y, hx, hy, _ => by rw [pow_zero] at hx hy; omega
  | n+1, x, y, hx, hy, h => by
    rw [pow_succ] at hx hy
    obtain ⟨b, z, rfl, hb⟩ : ∃ b z, x = b+2*z ∧ b < 2 := ⟨x%2, x/2, by omega, by omega⟩
    obtain ⟨c, t, rfl, hc⟩ : ∃ b z, y = b+2*z ∧ b < 2 := ⟨y%2, y/2, by omega, by omega⟩
    interval_cases b <;> interval_cases c
    · rw [wd_0, wd_0] at h
      rw [wd_inj n z t (by omega) (by omega) (Sum.inl.inj h)]
    · rw [wd_0, wd_1] at h; cases h
    · rw [wd_1, wd_0] at h; cases h
    · rw [wd_1, wd_1] at h
      rw [wd_inj n z t (by omega) (by omega) (Sum.inr.inj h)]

/-- A bound for nonnegative vectors on the chain is a bound for the charge. -/
theorem low_of_chain {e κ : ℝ} (he : 0 < e) (h : ∀ ψ : Fin (2^n) → ℝ, (∀ x, 0 ≤ ψ x) →
    κ * ∑ x, ψ x^2 ≤ (chain (1+e) (by linarith) n).E ψ) (v : Cube n → ℝ) :
    κ * (v ⬝ᵥ v) ≤ q (D e n) v := by
  have hs := site he n
  refine le_trans ?_ (q_abs hs.dsym hs.neg v)
  rw [q_chain he, ← E_chain (hg := by linarith)]
  refine le_trans (le_of_eq ?_) (h (fun x => |v (wd n x)|) fun _ => abs_nonneg _)
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun x => |v (wd n x)|^2), dot_wd]
  exact sum_congr rfl fun x _ => by rw [sq_abs, pow_two]

theorem chain_pos {e : ℝ} (he : 0 < e) (ψ : Fin (2^n) → ℝ) : 0 ≤ (chain (1+e) (by linarith) n).E ψ := by
  -- every vector on words comes from a vector on configurations
  obtain ⟨v, hv⟩ : ∃ v : Cube n → ℝ, ∀ x < 2^n, v (wd n x) = ext ψ x := by
    classical
    refine ⟨fun c => if h : ∃ x, x < 2^n ∧ wd n x = c then ext ψ h.choose else 0, fun x hx => ?_⟩
    have h : ∃ y, y < 2^n ∧ wd n y = wd n x := ⟨x, hx, rfl⟩
    simp only [dif_pos h]
    rw [wd_inj n _ _ h.choose_spec.1 hx h.choose_spec.2]
  have q0 : 0 ≤ q (D e n) v := dot_self_nonneg _
  rw [q_chain he, ← E_chain (hg := by linarith)] at q0
  have : (fun x : Fin (2^n) => v (wd n x)) = ψ := by
    rw [← ext_eq ψ]; funext x; exact hv x x.2
  rwa [this] at q0

end
end Theory.KitaevCut.Window
