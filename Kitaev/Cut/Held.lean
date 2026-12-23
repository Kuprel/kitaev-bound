import Kitaev.Cut.Pairs

/-! What the tables use from the certificates at a coupling `e`, with the constants fixed once and for all, and how
certificates with better constants give it. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut
open Finset hiding val ext
open Window
noncomputable section

/-! ### The constants behind the tables -/
def nuq : ℚ := 292850779035/17592186044416
def dnu : ℚ := 1218630609157/17592186044416
def c12 : ℚ := 90020801946512/17592186044416
def CQ : ℚ := 419068087026104/17592186044416
/-- The constant part of the noise. -/
def cQ : ℚ := nuq + c12 + c12 + 9*nuq

theorem nuq0 : (0:ℝ) ≤ nuq := by simp only [nuq]; norm_num
theorem dnu0 : (0:ℝ) ≤ dnu := by simp only [dnu]; norm_num
theorem CQ0 : (0:ℝ) ≤ CQ := by simp only [CQ]; norm_num
theorem cQ0 : (0:ℝ) ≤ cQ := by simp only [cQ, nuq, c12]; norm_num

/-- What the tables need from the cut certificate: `w₁` for the first pair, `w₂` behind a cut. -/
structure HeldW (e E w₁ w₂ d0 : ℝ) : Prop where
  first : ∀ {s B M : ℕ}, 35 ≤ s → s ≤ 881 → 1 ≤ B → s+847*B+16 = M → ∀ φ : ℕ → ℝ,
    ∑ x ∈ range (2^M), (E*(1 - blk s B 0 x) - w₁) * φ x^2 ≤ En (1+e) M φ
  cut : ∀ {s B M : ℕ}, 1 ≤ s → s+847*B+16 = M → ∀ {b : ℕ}, b < B → ∀ {i : ℕ}, i < 800 → ∀ {φ : ℕ → ℝ},
    (∀ x, emp (s+847*b+i) 12 x = 0 → φ x = 0) →
    ∑ x ∈ range (2^M), (E*(1 - blk s B ((b+1 : ℕ):ℤ) x) - w₂ - d0*(800-((i:ℝ)+1))) * φ x^2 ≤ En (1+e) M φ
  short : ∀ {n : ℕ}, 6 ≤ n → n ≤ 1000 → ∀ φ : ℕ → ℝ, 1/1000 * ∑ x ∈ range (2^n), φ x^2 ≤ En (1+e) n φ

/-- What the tables need from the noise certificate. -/
structure HeldN (e : ℝ) (he : 0 < e) : Prop where
  nB : ∀ {s B M : ℕ}, 4 ≤ s → s+847*B+16 = M → ∀ {b : ℕ}, b < B →
    (chain (1+e) (by linarith) M).Noise
      (fun k x => ∑ i : Fin 800, |emp (s+847*b+i) 12 x - emp (s+847*b+i) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)|)
      (fun x => 800*((nuq:ℝ) + dnu*blk s B b x) + cQ) CQ
  nC : ∀ {s B M : ℕ}, 4 ≤ s → s+847*B+16 = M → ∀ (j : ℕ) (i : ℤ),
    (chain (1+e) (by linarith) M).Noise ((chain (1+e) (by linarith) M).var fun x => con s B j i x)
      (fun x => κκ nuq dnu cQ j (con s B j i x)) (13/(800*2^j)^2*CQ)

/-- A function that is linear in both variables of a rectangle is nonnegative if it is at the corners. -/
theorem corners {u v V p q r : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ V) (h00 : 0 ≤ r) (h10 : 0 ≤ r+p) (h01 : 0 ≤ r+q*V) (h11 : 0 ≤ r+p+q*V) :
    0 ≤ r + p*u + q*v := by
  have k : 0 ≤ q*v ∨ q*V ≤ q*v := by
    rcases le_total 0 q with h | h
    · exact Or.inl (mul_nonneg h v0)
    · exact Or.inr (mul_le_mul_of_nonpos_left v1 h)
  have m : 0 ≤ p*u ∨ p ≤ p*u := by
    rcases le_total 0 p with h | h
    · exact Or.inl (mul_nonneg h u0)
    · exact Or.inr (by nlinarith)
  rcases k with k | k <;> rcases m with m | m <;> linarith

section
variable {K : ℕ} {e E c c' d : ℝ} {dr : ℕ → ℝ} (C : RampCert 5 K 5 600 200 e E d c dr) (X : HardCert C c')

include C X in
/-- **A cut certificate with better constants.** -/
theorem HeldW.of {E₀ w₁ w₂ d₀ : ℝ} (h5 : 5 ≤ K) (h40 : K ≤ 40) (he : 0 < e) (hE : 0 ≤ E) (hd : 0 ≤ d)
    (f1 : ww c d dr + 886*d ≤ w₁) (f2 : E₀ - w₁ ≤ E - (ww c d dr + 886*d))
    (g1 : ww c d dr + 41*d - 12*e^2 + 799*d ≤ w₂ + 799*d₀) (g2 : ww c d dr + 41*d - 12*e^2 ≤ w₂)
    (g3 : E₀ - (w₂ + 799*d₀) ≤ E - (ww c d dr + 41*d - 12*e^2 + 799*d)) (g4 : E₀ - w₂ ≤ E - (ww c d dr + 41*d - 12*e^2))
    (hh : E + 5*d + 12*e^2 ≤ ww c d dr - c') (hs : 1/1000 ≤ -c' - 1000*d) : HeldW e E₀ w₁ w₂ d₀ where
  first {s B M} h1 h2 h3 h4 φ := by
    refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (first_pair C h5 h40 he hE hd h1 h2 h3 h4 φ)
    have m := blk_mem (s := s) (B := B) 0 x
    have := corners (u := 1 - blk s B 0 x) (v := 0) (V := 0) (p := E - E₀) (q := 0) (r := w₁ - (ww c d dr + 886*d)) (by linarith [m.2]) (by linarith [m.1])
      le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  cut {s B M} h1 h2 b hb i hi φ h0 := by
    refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (cut_pair C X h5 h40 he hE hd h1 h2 hh hb hi h0)
    have m := blk_mem (s := s) (B := B) ((b+1 : ℕ):ℤ) x
    have i1 : (i:ℝ) + 1 ≤ 800 := by exact_mod_cast hi
    have := corners (u := 1 - blk s B ((b+1 : ℕ):ℤ) x) (v := 800 - ((i:ℝ)+1)) (V := 799) (p := E - E₀) (q := d₀ - d) (r := w₂ - (ww c d dr + 41*d - 12*e^2))
      (by linarith [m.2]) (by linarith [m.1]) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  short h6 hn φ := short_chain C X hd hs h6 hn φ
end

/-- **A noise certificate with better constants.** -/
theorem HeldN.of {K : ℕ} {e ν δ c0 c1 c2 : ℝ} (N : NoiseCert 3 1 4 K 9 12 2 e CQ ν δ c0 c1 c2) (hK : K ≤ 39) (he : 0 < e) (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hc : 0 ≤ c0+c1+c2)
    (n1 : ν ≤ nuq) (n2 : ν + δ ≤ nuq + dnu) (n3 : c0+c1+c2+9*ν ≤ cQ) : HeldN e he where
  nB {s B M} h1 h2 b hb := fun ψ hψ => by
    refine (blk_noise N hK he CQ0 h1 h2 hb ψ hψ).trans (add_le_add (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) le_rfl)
    have m := blk_mem (s := s) (B := B) (b:ℤ) x
    have := corners (u := blk s B b x) (v := 0) (V := 0) (p := dnu - δ) (q := 0) (r := nuq - ν) m.1 m.2 le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  nC {s B M} h1 h2 j i := fun ψ hψ => by
    refine (con_noise N hK he CQ0 hν hδ hc h1 h2 j i ψ hψ).trans (add_le_add (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) le_rfl)
    have m := con_mem (s := s) (B := B) j i x
    have := corners (u := con s B j i x) (v := 0) (V := 0) (p := dnu - δ) (q := 0) (r := nuq - ν) m.1 m.2 le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [κκ]
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) n3) (by positivity)

end
end Theory.KitaevCut
