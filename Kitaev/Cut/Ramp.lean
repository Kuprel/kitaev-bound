import Kitaev.Cut.RampAct

/-! The cut certificate on a chain: flat windows, then a ramp in two pieces with `a` and `b` windows,
and a soft end averaged over the ramp. All matrices here act on words. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

theorem Q_congr {n lo w : ℕ} {M M' : Mat} (h : ∀ x y, M x y = M' x y) (φ : ℕ → ℝ) : Q n lo w M φ = Q n lo w M' φ := by
  rw [show M = M' from funext fun x => funext fun y => h x y]

theorem Psd_congr' {w : ℕ} {M M' : Mat} (p : Psd w M) (h : ∀ x y, M' x y = M x y) : Psd w M' := by
  rwa [show M' = M from funext fun x => funext fun y => h x y]

theorem Psd_mix {w : ℕ} {A B M : Mat} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hA : Psd w A) (hB : Psd w B)
    (h : ∀ x y, M x y = s * A x y + t * B x y) : Psd w M := fun f => by
  have a := mul_nonneg hs (hA f)
  have b := mul_nonneg ht (hB f)
  refine (add_nonneg a b).trans (le_of_eq ?_)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by rw [h]; ring

/-- Constant up to `m₀`, linear on two pieces of lengths `a` and `b`. -/
def lin (m₀ a b : ℕ) (A : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ≤ m₀ then A 0 else if m ≤ m₀+a then (1-((m:ℝ)-m₀)/a) * A 0 + ((m:ℝ)-m₀)/a * A 1
  else (1-((m:ℝ)-m₀-a)/b) * A 1 + ((m:ℝ)-m₀-a)/b * A 2

variable {m₀ a b : ℕ}
theorem lin_0 {A : ℕ → ℝ} {m : ℕ} (h : m ≤ m₀) : lin m₀ a b A m = A 0 := if_pos h
theorem lin_1 {A : ℕ → ℝ} {m : ℕ} (h0 : m₀ ≤ m) (h : m ≤ m₀+a) (ha : 0 < a) :
    lin m₀ a b A m = (1-((m:ℝ)-m₀)/a) * A 0 + ((m:ℝ)-m₀)/a * A 1 := by
  rcases Nat.eq_or_lt_of_le h0 with e | e
  · rw [lin_0 e.ge, ← e]; simp
  · rw [lin, if_neg (by omega), if_pos h]
theorem lin_2 {A : ℕ → ℝ} {m : ℕ} (h0 : m₀+a ≤ m) (ha : 0 < a) :
    lin m₀ a b A m = (1-((m:ℝ)-m₀-a)/b) * A 1 + ((m:ℝ)-m₀-a)/b * A 2 := by
  rcases Nat.eq_or_lt_of_le h0 with e | e
  · have : (a:ℝ) ≠ 0 := by positivity
    rw [lin_1 (by omega) e.ge ha, ← e]; push_cast; simp [this]
  · rw [lin, if_neg (by omega), if_neg (by omega)]

/-- The data of the certificate. `kc`: the level whose windows have the length of a run. Knots `0, 1, 2` of the ramp,
pieces `s = 0, 1`; `σ = 0, 1` is the left or right end of a piece. -/
structure RampCert (h K kc a b : ℕ) (e E d0 c : ℝ) (dr : ℕ → ℝ) where
  S : ℕ → Mat
  Λ : ℕ → Mat
  P : ℕ → ℕ → Mat
  R : ℕ → ℕ → Mat
  CL : ℕ → Mat
  CR : ℕ → Mat
  sΛ : ∀ q, ∀ u < 2^h, ∀ w < 2^h, Λ q u w = Λ q w u
  P0 : ∀ q, P q K = fun _ _ => 0
  R0 : ∀ q, R q K = fun _ _ => 0
  L0 : CL K = fun _ _ => 0
  C0 : CR K = fun _ _ => 0
  flatB : Psd (h+2) fun x y => bond (1+e) h x y + d0 * one x y + lft (S 0) x y - rgt (h+1) (S 0) x y - P 0 0 x y - R 0 0 x y
  flatL : ∀ k < K, Psd (h+1+k+2) fun x y => rgt (h+1+k+1) (P 0 k) x y + lft (R 0 k) x y - P 0 (k+1) x y - R 0 (k+1) x y
  segB : ∀ s < 2, ∀ σ < 2, Psd (h+2) fun x y =>
    (1 - ((s+σ:ℕ) * a - (if s+σ = 2 then (a:ℝ)-b else 0))/((a:ℝ)+b) + 1/((a:ℝ)+b)) * bond (1+e) h x y +
    1/((a:ℝ)+b) * (2 * LJ h (Λ (s+σ)) x y - L2 h (Λ (s+σ)) x y) +
    ((if σ = 0 then d0 else dr s) - (1+E)/((a:ℝ)+b)) * one x y + lft (S (s+σ)) x y - rgt (h+1) (S (s+σ)) x y +
    1/(if s = 0 then (a:ℝ) else b) * (rgt (h+1) (S (s+1)) x y - rgt (h+1) (S s) x y) - P (s+σ) 0 x y - R (s+σ) 0 x y
  segL : ∀ s < 2, ∀ σ < 2, ∀ k < K, Psd (h+1+k+2) fun x y =>
    (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) + rgt (h+1+k+1) (P (s+σ) k) x y -
    1/(if s = 0 then (a:ℝ) else b) * (rgt (h+1+k+1) (P (s+1) k) x y - rgt (h+1+k+1) (P s k) x y) +
    lft (R (s+σ) k) x y - P (s+σ) (k+1) x y - R (s+σ) (k+1) x y
  left : Psd (h+1) fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) +
    ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y + S 0 x y - CL 0 x y
  levL : ∀ k < K, Psd (h+1+k+1) fun x y => rgt (h+1+k) (CL k) x y + R 0 k x y - CL (k+1) x y
  right : Psd (h+1) fun x y => c * one x y - S 2 x y - CR 0 x y
  levR : ∀ k < K, Psd (h+1+k+1) fun x y => lft (CR k) x y + P 2 k x y - CR (k+1) x y

theorem rgt_mix (w : ℕ) (A B : Mat) (s t : ℝ) (x y : ℕ) :
    rgt w (fun x y => s * A x y + t * B x y) x y = s * rgt w A x y + t * rgt w B x y := by
  simp only [rgt]; split_ifs <;> ring
theorem lft_mix (A B : Mat) (s t : ℝ) (x y : ℕ) :
    lft (fun x y => s * A x y + t * B x y) x y = s * lft A x y + t * lft B x y := by
  simp only [lft]; split_ifs <;> ring

/-- The left end of a chain. -/
theorem left_end {e : ℝ} {n h : ℕ} (hh2 : 2 ≤ h) (hn : h+1 ≤ n) (φ : ℕ → ℝ) :
    Q n 0 (h+1) (fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) + ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y) φ =
      ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range h, hh (1+e) n k φ := by
  have q1 : ∀ j, j+1 ≤ h → Q n 0 (h+1) (fun x y => ∑ i ∈ Icc 1 j, bond (1+e) i x y) φ = ∑ k ∈ Icc 1 j, hh (1+e) n k φ := by
    intro j
    induction j with
    | zero => intro _; simp only [show Icc 1 0 = (∅ : Finset ℕ) from rfl, sum_empty]; exact Q_zero
    | succ j ih =>
      intro hj
      rw [sum_Icc_succ_top (by omega), ← ih (by omega), Q_congr (fun x y => sum_Icc_succ_top (show 1 ≤ j+1 by omega) _), Q_add,
        Q_bond (1+e) (by omega) (by omega) (by omega), zero_add, ← hh_eq (by omega) (by omega)]
  have q2 : Q n 0 (h+1) (fun x y => if y = x ^^^ 3 then 1 else 0) φ = ∑ x ∈ range (2^n), φ x * φ (x ^^^ msk n 0) := by
    rw [split3 (show 0+(h+1) ≤ n by omega), Q]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
    have hu := mem_range.1 hu
    have hx := mem_range.1 hx
    have t : (3:ℕ) < 2^(h+1) := by simpa using three_lt (i := 0) (w := h+1) (by omega)
    have t' : (3:ℕ) < 2^n := by simpa using three_lt (i := 0) (w := n) (by omega)
    have m : msk n 0 = 3 <<< 0 := by rw [msk, Nat.mod_eq_of_lt (by simpa using t')]
    rw [m, xor_mid hu hx t]
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq']
    rw [if_pos (mem_range.2 (Nat.xor_lt_two_pow hx t))]
  have e1 : ∀ x y, (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then (1:ℝ) else 0) + ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y =
      (fun x y => (fun x y => (1+e^2) * one x y) x y - (fun x y => 2*e * (fun x y => if y = x ^^^ 3 then (1:ℝ) else 0) x y) x y) x y +
        (fun x y => ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y) x y := fun x y => rfl
  rw [Q_congr e1, Q_add, Q_sub, Q_smul, Q_smul, q1 _ (by omega), q2, Q_one (by omega)]
  have e2 : ∑ k ∈ range h, hh (1+e) n k φ = hh (1+e) n 0 φ + ∑ k ∈ Icc 1 (h-1), hh (1+e) n k φ := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), show Icc 1 (h-1) = Ico (0+1) h by ext; simp; omega]
  rw [e2, hh]
  have e3 : ∀ x, sl x 0 = 1 := fun x => if_pos rfl
  simp only [e3, sum_sub_distrib, mul_assoc, ← mul_sum]
  ring

namespace RampCert
variable {h K kc : ℕ} {e E d0 c : ℝ} {dr : ℕ → ℝ}

/-- One of the four interpolated statements for a window on piece `s`. -/
theorem weight {m : ℕ} {a : ℕ} (ha : 0 < a) (h0 : m₀ + 1 ≤ m) (h1 : m ≤ m₀+a) : 0 ≤ 1-((m:ℝ)-m₀)/a ∧ 0 ≤ ((m:ℝ)-m₀)/a := by
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  have h0 : (m₀:ℝ)+1 ≤ m := by exact_mod_cast h0
  have h1 : (m:ℝ) ≤ m₀+a := by exact_mod_cast h1
  refine ⟨?_, div_nonneg (by linarith) a0.le⟩
  rw [sub_nonneg, div_le_one a0]; linarith

/-- What the certificate pays with at window `m`, beyond the flat part. -/
def pay (C : RampCert h K kc a b e E d0 c dr) (m₀ m : ℕ) : Mat := fun x y => if m ≤ m₀ then 0 else
  (1/((a:ℝ)+b) - ((m:ℝ)-m₀)/((a:ℝ)+b)) * bond (1+e) h x y +
    1/((a:ℝ)+b) * lin m₀ a b (fun q => 2 * LJ h (C.Λ q) x y - L2 h (C.Λ q) x y) m +
    ((if m ≤ m₀+a then (1-((m:ℝ)-m₀)/a) * d0 + ((m:ℝ)-m₀)/a * dr 0 else (1-((m:ℝ)-m₀-a)/b) * d0 + ((m:ℝ)-m₀-a)/b * dr 1) -
      d0 - (1+E)/((a:ℝ)+b)) * one x y

theorem bot (C : RampCert h K kc a b e E d0 c dr) (ha : 0 < a) (hb : 0 < b) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ m₀+a+b) :
    Psd (h+1+1) fun x y => (bond (1+e) h x y + d0 * one x y) + C.pay m₀ m x y + lft (fun x y => lin m₀ a b (fun q => C.S q x y) m) x y -
      rgt (h+1) (fun x y => lin m₀ a b (fun q => C.S q x y) (m-1)) x y - lin m₀ a b (fun q => C.P q 0 x y) m - lin m₀ a b (fun q => C.R q 0 x y) m := by
  have a0 : (a:ℝ) ≠ 0 := by positivity
  have b0 : (b:ℝ) ≠ 0 := by positivity
  have ab : (a:ℝ)+b ≠ 0 := by positivity
  rcases Nat.lt_or_ge m₀ m with c0 | c0
  · have cm : ((m-1:ℕ):ℝ) = m-1 := by rw [Nat.cast_sub h1]; norm_num
    rcases Nat.lt_or_ge (m₀+a) m with c1 | c1
    · -- second piece
      obtain ⟨w0, w1⟩ := weight (m₀ := m₀+a) hb c1 (by omega)
      push_cast at w0 w1
      rw [← sub_sub] at w0 w1
      refine Psd_mix w0 w1 (C.segB 1 (by norm_num) 0 (by norm_num)) (C.segB 1 (by norm_num) 1 (by norm_num)) fun x y => ?_
      have eS : (fun x y => lin m₀ a b (fun q => C.S q x y) m) = fun x y => (1-((m:ℝ)-m₀-a)/b) * C.S 1 x y + ((m:ℝ)-m₀-a)/b * C.S 2 x y :=
        funext fun x => funext fun y => lin_2 c1.le ha
      have eS' : (fun x y => lin m₀ a b (fun q => C.S q x y) (m-1)) = fun x y => (1-(((m-1:ℕ):ℝ)-m₀-a)/b) * C.S 1 x y + (((m-1:ℕ):ℝ)-m₀-a)/b * C.S 2 x y :=
        funext fun x => funext fun y => lin_2 (by omega) ha
      rw [eS, eS', rgt_mix, lft_mix, lin_2 c1.le ha, lin_2 c1.le ha, pay, if_neg (by omega), lin_2 c1.le ha, if_neg (by omega), cm]
      norm_num
      field_simp
      ring
    · obtain ⟨w0, w1⟩ := weight ha c0 c1
      refine Psd_mix w0 w1 (C.segB 0 (by norm_num) 0 (by norm_num)) (C.segB 0 (by norm_num) 1 (by norm_num)) fun x y => ?_
      have eS : (fun x y => lin m₀ a b (fun q => C.S q x y) m) = fun x y => (1-((m:ℝ)-m₀)/a) * C.S 0 x y + ((m:ℝ)-m₀)/a * C.S 1 x y :=
        funext fun x => funext fun y => lin_1 c0.le c1 ha
      have eS' : (fun x y => lin m₀ a b (fun q => C.S q x y) (m-1)) = fun x y => (1-(((m-1:ℕ):ℝ)-m₀)/a) * C.S 0 x y + (((m-1:ℕ):ℝ)-m₀)/a * C.S 1 x y :=
        funext fun x => funext fun y => lin_1 (by omega) (by omega) ha
      rw [eS, eS', rgt_mix, lft_mix, lin_1 c0.le c1 ha, lin_1 c0.le c1 ha, pay, if_neg (by omega), lin_1 c0.le c1 ha, if_pos c1, cm]
      norm_num
      field_simp
      ring
  · refine Psd_congr' (C.flatB) fun x y => ?_
    have eS : ∀ m' ≤ m₀, (fun x y => lin m₀ a b (fun q => C.S q x y) m') = C.S 0 := fun m' h' => funext fun x => funext fun y => lin_0 h'
    rw [eS m c0, eS (m-1) (by omega), lin_0 c0, lin_0 c0, pay, if_pos c0]
    ring

end RampCert
end
end Theory.KitaevCut.Window
