import Kitaev.Gap.RampSum

/-! The flat part of the cut certificate closed at the end of the chain. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Window
open Finset KitaevCut.Window
open KitaevCut.Window.RampCert (sum_Icc_range)
noncomputable section
variable {a b : ℕ}

/-- The last two signs in a window with `h+2` spins at the end of the chain. -/
def last (g : ℝ) (h : ℕ) :
    Mat := fun x y => if x = y then (g - ss x h)^2 + (g - ss x (h+1))^2 else 0

theorem Q_last {g : ℝ} {n h : ℕ} (h1 : 1 ≤ h) (hn : h+3 ≤ n) {φ : ℕ → ℝ} (u : Dn n φ) :
    Q n (n-(h+2)) (h+2) (last g h) φ = hh g n (n-2) φ + ∑ x ∈ range (2^n),
    (g - sl x (n-1))^2 * φ x^2 := by
  have dead : hh g n (n-2) φ = ∑ x ∈ range (2^n), (g - sl x (n-2))^2 * φ x^2 := by
    refine hh_dead φ fun x hx f => u _ ?_
    have l : 2^(n-1) ≤ x := by by_contra c; exact f (u x (by omega))
    have p : 2^n = 2^(n-1)*2 := by rw [← pow_succ]; congr 1; omega
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le l
    have hy : y < 2^(n-1) := by omega
    rw [two_shl, show n-2+1 = n-1 by omega]
    have := xor_high (a := n-1) (k := n-2) (u := y) (y := 1) hy (by omega)
    rw [two_shl, show n-2+1 = n-1 by omega, Nat.sub_self, pow_zero, Nat.xor_self, mul_zero,
        add_zero, mul_one, add_comm y] at this
    rw [this]; exact hy
  rw [dead, ← sum_add_distrib, split3 (show (n-(h+2))+(h+2) ≤ n by omega), Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  have hu := mem_range.1 hu
  have hx := mem_range.1 hx
  have s1 : sl (u+2^(n-(h+2))*(x+2^(h+2)*v)) (n-2) = ss x h := by
    rw [sl, if_neg (by omega), show n-2 = (n-(h+2))+h by omega, ss_mid hu hx h1 (by omega)]
  have s2 : sl (u+2^(n-(h+2))*(x+2^(h+2)*v)) (n-1) = ss x (h+1) := by
    rw [sl, if_neg (by omega), show n-1 = (n-(h+2))+(h+1) by omega,
        ss_mid hu hx (by omega) (by omega)]
  rw [s1, s2]
  simp only [last, ite_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_range.2 hx)]
  ring

/-- Closing matrices for a hard right end. They only see words with last bit 1. -/
structure HardCert {h K kc a b : ℕ} {e E d0 c : ℝ} {dr : ℕ → ℝ}
    (C : RampCert h K kc a b e E d0 c dr) (c' : ℝ) where
  X : ℕ → Mat
  right : Psd (h+1) (dn1 (h+1) fun x y => c' * one x y + last (1+e) h x y - C.S 0 x y - X 0 x y)
  lev : ∀ k, Psd (h+2+k) (dn1 (h+2+k) fun x y => lft (X k) x y + C.P 0 k x y - X (k+1) x y)
  short : ∀ k, Psd (h+k) (ud (h+k) fun x y => C.CL k x y + X k x y)

/-- **Hard right end**, for every chain with at least `h+3` spins. -/
theorem HardCert.low {h K kc : ℕ} {e E d0 c c' : ℝ} {dr : ℕ → ℝ}
    {C : RampCert h K kc a b e E d0 c dr} (X : HardCert C c')
    (h2 : 2 ≤ h) {n : ℕ} (hn : h+3 ≤ n) {φ : ℕ → ℝ} (u : Up φ) (d : Dn n φ) :
    ∑ x ∈ range (2^n), (-c' - d0*(n-(h+2))) * φ x^2 ≤ En (1+e) n φ := by
  set N2 := ∑ x ∈ range (2^n), φ x^2 with hN2
  obtain ⟨m₁, rfl⟩ : ∃ m, n = h+2+m := ⟨n-(h+2), by omega⟩
  have sw := sweep (n := h+2+m₁) (nb := h+2) (m₁ := m₁) (o := 0) (by omega)
    (S := fun _ => C.S 0) (H := fun _ x y => bond (1+e) h x y + d0 * one x y)
    (P := fun _ => C.P 0) (R := fun _ => C.R 0) (Z := fun _ _ _ _ => 0)
    (CL := C.CL) (CR := X.X) (D := fun x y => c' * one x y + last (1+e) h x y)
        (start := ∑ k ∈ range h, hh (1+e) (h+2+m₁) k φ) φ
    (fun _ _ _ => C.flatB)
    (fun _ _ k hk => Psd_congr' (C.flatL k) fun x y => by ring)
    (C.start_le h2 (by omega) u)
    (fun k _ => Q_up (C.levL k 0 (by norm_num) (Or.inl rfl)) u)
    (Q_dn (w := h+1) (by omega) X.right d)
    (fun k hk => Q_dn (w := h+2+k) (by omega) (X.lev k) d)
    (by
      have := Q_up_dn (n := h+2+m₁) (w := h+m₁) (by ring) (X.short m₁) u d
      rwa [show h+m₁+2 = h+2+m₁ by ring] at this)
  rw [Q_add (M := fun x y => c' * one x y), Q_smul, Q_one (by omega), ← hN2, zero_add] at sw
  have ql := Q_last (g := 1+e) (n := h+2+m₁) (h := h) (by omega) (by omega) d
  rw [show h+2+m₁-(h+2) = m₁ by omega] at ql
  rw [ql] at sw
  have f : ∑ m ∈ Icc 1 m₁, (Q (h+2+m₁) (0+m-1) (h+2+1) (fun x y => bond (1+e) h x y + d0 * one x y)
      φ +
      ∑ k ∈ range (m-1), Q (h+2+m₁) (0+m-2-k) (h+2+k+2) (fun _ _ => 0) φ) =
      ∑ i ∈ range m₁, hh (1+e) (h+2+m₁) (h+i) φ + (m₁:ℝ)*(d0*N2) := by
    rw [sum_Icc_range, show (m₁:ℝ)*(d0*N2) = ∑ i ∈ range m₁,
        d0*N2 by rw [sum_const, card_range, nsmul_eq_mul], ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [Q_add (M := bond (1+e) h) (M' := fun x y => d0 * one x y), Q_smul, Q_one (by omega),
        sum_eq_zero fun k _ => Q_zero, add_zero,
      Q_bond (1+e) (by omega) (by omega) (by omega), show 0+(i+1)-1+h = h+i by omega]
  rw [f] at sw
  have g : En (1+e) (h+2+m₁) φ = ∑ k ∈ range h, hh (1+e) (h+2+m₁) k φ + ∑ i ∈ range m₁,
      hh (1+e) (h+2+m₁) (h+i) φ +
      (hh (1+e) (h+2+m₁) (h+2+m₁-2) φ + ∑ x ∈ range (2^(h+2+m₁)), (1+e - sl x (h+2+m₁-1))^2 * φ x^2)
          := by
    rw [En, show h+2+m₁-1 = (h+m₁)+1 by omega, sum_range_succ, sum_range_add, show h+2+m₁-2
        = h+m₁ by omega]
    ring
  rw [← mul_sum, ← hN2, g]
  push_cast
  linarith

end
end Theory.KitaevGap.Window
