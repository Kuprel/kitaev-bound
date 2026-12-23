import Kitaev.Cut.RampSum

/-! The flat part of the cut certificate closed at the end of the chain. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section
variable {a b : ℕ}

/-- The last two bonds in a window with `h+1` sites at the end of the chain. -/
def last (g : ℝ) (h : ℕ) : Mat := fun x y =>
  ((if x = y then (g - sgnb x (h-1))^2 else 0) - (if y = x ^^^ (2^h) then 2*(g - sgnb x (h-1)) else 0)) +
  (if x = y then (g - sgnb x h)^2 - 2*(g - sgnb x h) else 0)

theorem Q_last {g : ℝ} {n h : ℕ} (h1 : 1 ≤ h) (hn : h+1 ≤ n) (φ : ℕ → ℝ) :
    Q n (n-(h+1)) (h+1) (last g h) φ = hh g n (n-1) φ + hh g n n φ := by
  have m1 : msk n (n-1) = (2^h) <<< (n-(h+1)) := by
    rw [msk, Nat.shiftLeft_eq, Nat.shiftLeft_eq, ← pow_add, show h+(n-(h+1)) = n-1 by omega]
    have : 2^n = 2*2^(n-1) := by rw [← pow_succ']; congr 1; omega
    have p : 0 < 2^(n-1) := by positivity
    rw [this, show 3*2^(n-1) = 2^(n-1) + 2*2^(n-1) by ring, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have m2 : msk n n = 0 := by rw [msk, Nat.shiftLeft_eq, Nat.mul_mod_left]
  rw [hh, hh, ← sum_add_distrib, split3 (show (n-(h+1))+(h+1) ≤ n by omega), Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  have hu := mem_range.1 hu
  have hx := mem_range.1 hx
  have t : 2^h < 2^(h+1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have s1 : sl (u+2^(n-(h+1))*(x+2^(h+1)*v)) (n-1) = sgnb x (h-1) := by
    rw [sl, if_neg (by omega), sgnb, sgnb, show n-1-1 = (n-(h+1))+(h-1) by omega, bit_mid hu hx (by omega)]
  have s2 : sl (u+2^(n-(h+1))*(x+2^(h+1)*v)) n = sgnb x h := by
    rw [sl, if_neg (by omega), sgnb, sgnb, show n-1 = (n-(h+1))+h by omega, bit_mid hu hx (by omega)]
  rw [s1, s2, m1, m2, xor_mid hu hx t, Nat.xor_zero]
  simp only [last, add_mul, sub_mul, ite_mul, zero_mul, sum_add_distrib, sum_sub_distrib]
  rw [sum_ite_eq, sum_ite_eq, sum_ite_eq', if_pos (mem_range.2 hx), if_pos (mem_range.2 hx), if_pos (mem_range.2 (Nat.xor_lt_two_pow hx t))]
  ring

/-- Closing matrices for a hard right end. -/
structure HardCert {h K kc a b : ℕ} {e E d0 c : ℝ} {dr : ℕ → ℝ} (C : RampCert h K kc a b e E d0 c dr) (c' : ℝ) where
  X : ℕ → Mat
  X0 : X K = fun _ _ => 0
  right : Psd (h+1) fun x y => c' * one x y + last (1+e) h x y - C.S 0 x y - X 0 x y
  lev : ∀ k < K, Psd (h+1+k+1) fun x y => lft (X k) x y + C.P 0 k x y - X (k+1) x y
  short : ∀ k < K, Psd (h+1+k) fun x y => C.CL k x y + X k x y

/-- **Hard right end**, for every chain with at least `h+1` sites. -/
theorem HardCert.low {h K kc : ℕ} {e E d0 c c' : ℝ} {dr : ℕ → ℝ} {C : RampCert h K kc a b e E d0 c dr} (X : HardCert C c')
    (h2 : 2 ≤ h) {n : ℕ} (hn : h+1 ≤ n) (φ : ℕ → ℝ) :
    ∑ x ∈ range (2^n), (-c' - d0*(n-(h+1))) * φ x^2 ≤ En (1+e) n φ := by
  set N2 := ∑ x ∈ range (2^n), φ x^2 with hN2
  have sw := sweep (n := n) (nb := h+1) (K := K) (m₁ := n-(h+1)) (o := 0) (by omega)
    (S := fun _ => C.S 0) (H := fun _ => bond (1+e) h) (X := fun _ x y => d0 * one x y)
    (P := fun _ => C.P 0) (R := fun _ => C.R 0) (Z := fun _ _ _ _ => 0)
    (CL := C.CL) (CR := X.X) (D := fun x y => c' * one x y + last (1+e) h x y) (start := N2 + ∑ k ∈ range h, hh (1+e) n k φ)
    (by
      rcases Nat.lt_or_ge (n-(h+1)) K with q | q
      · exact Or.inr ⟨q, X.short _ q⟩
      · exact Or.inl q) φ (fun _ => C.P0 0) (fun _ => C.R0 0) C.L0 X.X0 (fun _ _ _ => C.flatB)
    (fun _ _ _ k hk => Psd_congr' (C.flatL k hk) fun x y => by ring)
    (by
      have l := Q_nonneg (n := n) (lo := 0) (φ := φ) C.left
      rw [Q_sub (M := fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) + ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y + C.S 0 x y),
        Q_add (M := fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) + ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y), left_end h2 (by omega)] at l
      linarith)
    C.levL X.right X.lev
  rw [Q_add (M := fun x y => c' * one x y), Q_smul, Q_one (by omega), ← hN2, zero_add, Q_last (by omega) (by omega)] at sw
  have f : ∑ m ∈ Icc 1 (n-(h+1)), (Q n (0+m-1) (h+1+1) (bond (1+e) h) φ + Q n (0+m-1) (h+1+1) (fun x y => d0 * one x y) φ +
      ∑ k ∈ range (min K (m-1)), Q n (0+m-2-k) (h+1+k+2) (fun _ _ => 0) φ) =
      ∑ i ∈ range (n-(h+1)), hh (1+e) n (h+i) φ + ((n:ℝ)-(h+1))*(d0*N2) := by
    rw [RampCert.sum_Icc_range, show ((n:ℝ)-(h+1))*(d0*N2) = ∑ i ∈ range (n-(h+1)), d0*N2 by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hn]; push_cast; ring, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [Q_smul, Q_one (by omega), sum_eq_zero fun k _ => Q_zero, add_zero, Q_bond (1+e) (by omega) (by omega) (by omega),
      ← hh_eq (by omega) (by omega), show 0+(i+1)-1+h = h+i by omega]
  rw [f] at sw
  have g : En (1+e) n φ = N2 + ∑ k ∈ range h, hh (1+e) n k φ + ∑ i ∈ range (n-(h+1)), hh (1+e) n (h+i) φ + (hh (1+e) n (n-1) φ + hh (1+e) n n φ) := by
    rw [En, ← hN2, sum_range_succ, show n = (h+(n-(h+1)))+1 by omega, sum_range_succ, sum_range_add]
    rw [show h+(n-(h+1))+1 = n by omega, show h+(n-(h+1)) = n-1 by omega]; ring
  rw [← mul_sum, ← hN2, g]
  linarith

end
end Theory.KitaevCut.Window
