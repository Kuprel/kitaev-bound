import Kitaev.Gap.Pairs
import Kitaev.Cut.Held

/-! What the tables use from the certificates at a coupling `e`, with the constants fixed once and
for all, and how
certificates with better constants give it. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap
open Finset hiding val ext
open Window
open KitaevCut (corners)
open KitaevCut.Window (emp)
noncomputable section

/-! ### The constants behind the tables -/
def nuq : ℚ := 83/10000
def dnu : ℚ := 752/10000
def CQ : ℚ := 24
/-- The constant part of the noise. -/
def cQ : ℚ := 1045/100

theorem nuq0 : (0:ℝ) ≤ nuq := by simp only [nuq]; norm_num
theorem dnu0 : (0:ℝ) ≤ dnu := by simp only [dnu]; norm_num
theorem CQ0 : (0:ℝ) ≤ CQ := by simp only [CQ]; norm_num
theorem cQ0 : (0:ℝ) ≤ cQ := by simp only [cQ]; norm_num

/-- What the tables need from the cut certificate: `w₁` for the first pair, `w₂` behind a cut, `κ₀`
for short chains. -/
structure HeldW (e E w₁ w₂ d0 κ₀ : ℝ) : Prop where
  first : ∀ {s B M : ℕ}, 10 ≤ s → s ≤ 830 → 1 ≤ B → s+821*B+16 = M → ∀ φ : ℕ → ℝ, Up φ →
    ∑ x ∈ range (2^M), (E*(1 - blk s B 0 x) - w₁) * φ x^2 ≤ En (1+e) M φ
  cut : ∀ {s B M : ℕ}, 1 ≤ s → s+821*B+16 = M → ∀ {b : ℕ}, b < B → ∀ {i : ℕ}, i < 800 →
      ∀ {φ : ℕ → ℝ}, Dn M φ →
    (∀ x, emp (s+821*b+i) 13 x = 0 → φ x = 0) →
    ∑ x ∈ range (2^M), (E*(1 - blk s B ((b+1 : ℕ):ℤ) x) - w₂ - d0*(800-((i:ℝ)+1))) * φ x^2
        ≤ En (1+e) M φ
  short : ∀ {n : ℕ}, 8 ≤ n → n ≤ 1000 → ∀ φ : ℕ → ℝ, Up φ → Dn n φ →
      κ₀ * ∑ x ∈ range (2^n), φ x^2 ≤ En (1+e) n φ

/-- What the tables need from the noise certificate. -/
structure HeldN (e : ℝ) (he : 0 < e) : Prop where
  nB : ∀ {s B M : ℕ}, 4 ≤ s → s+821*B+16 = M → ∀ {b : ℕ}, b < B →
    (chain (1+e) (by linarith) M).Noise
      (fun k x => ∑ i : Fin 800, |emp (s+821*b+i) 13 (emb M x)
          - emp (s+821*b+i) 13 (emb M ((chain (1+e) (by linarith) M).σ k x))|)
      (fun x => 800*((nuq:ℝ) + dnu*blk s B b (emb M x)) + cQ) CQ
  nC : ∀ {s B M : ℕ}, 4 ≤ s → s+821*B+16 = M → ∀ (j : ℕ) (i : ℤ),
    (chain (1+e) (by linarith) M).Noise ((chain (1+e) (by linarith) M).var fun x =>
        con s B j i (emb M x))
      (fun x => κκ nuq dnu cQ j (con s B j i (emb M x))) (13/(800*2^j)^2*CQ)

theorem En_nonneg {e : ℝ} (he : 0 ≤ e) {n : ℕ} (hn : 1 ≤ n) (φ : ℕ → ℝ) : 0 ≤ En (1+e) n φ :=
  (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)).trans (En_pos he hn _)

section
variable {K : ℕ} {e E c c' d : ℝ} {dr : ℕ → ℝ} (C : RampCert 5 K 5 600 200 e E d c dr)
    (X : HardCert C c')

include C X in
/-- **A cut certificate for the tables.** Energies of chains are not negative, so a certificate with
a larger `E` may be scaled down by `θ`. -/
theorem HeldW.of {E₀ w₁ w₂ d₀ κ₀ θ : ℝ} (h15 : K ≤ 15) (he : 0 < e) (hE : 0 ≤ E) (hd : 0 ≤ d)
    (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (hθ : E₀ = θ*E)
    (f1 : θ*(ww c d dr + 835*d) ≤ w₁) (g1 : θ*(ww c d dr + 814*d - 12*e^2) ≤ w₂ + 799*d₀)
    (g2 : θ*(ww c d dr + 15*d - 12*e^2) ≤ w₂)
    (hh : E + 4*d ≤ ww c d dr - c') (hs : κ₀ ≤ -c' - 1000*d) : HeldW e E₀ w₁ w₂ d₀ κ₀ where
  first {s B M} h1 h2 h3 h4 φ u := by
    have k := mul_le_mul_of_nonneg_left (first_pair C h15 hE hd h1 h2 h3 h4 u) t0
    refine le_trans (le_trans ?_ k) (mul_le_of_le_one_left (En_nonneg he.le (by omega) _) t1)
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [hθ]; linarith
  cut {s B M} h1 h2 b hb i hi φ dn h0 := by
    have k := mul_le_mul_of_nonneg_left (cut_pair C X h15 he.le hE hd h1 h2 hh hb hi dn h0) t0
    refine le_trans (le_trans ?_ k) (mul_le_of_le_one_left (En_nonneg he.le (by omega) _) t1)
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have i1 : (i:ℝ) + 1 ≤ 800 := by exact_mod_cast hi
    have := corners (u := 0) (v := 800 - ((i:ℝ)+1)) (V := 799) (p := 0) (q := d₀ - θ*d)
        (r := w₂ - θ*(ww c d dr + 15*d - 12*e^2))
      le_rfl (by norm_num) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith)
          (by linarith) (by linarith) (by linarith)
    rw [hθ]; linarith
  short h8 hn φ u dn := short_chain C X hd hs h8 hn u dn
end

/-- **A noise certificate with better constants.** -/
theorem HeldN.of {K p : ℕ} {e ν δ c0 c1 c2 : ℝ} (N : NoiseCert 4 K 9 13 p e CQ ν δ c0 c1 c2)
    (hK : K ≤ 40) (he : 0 < e) (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hc : 0 ≤ c0+c1+c2)
    (n1 : ν ≤ nuq) (n2 : ν + δ ≤ nuq + dnu) (n3 : c0+c1+c2+9*ν ≤ cQ) : HeldN e he where
  nB {s B M} h1 h2 b hb := fun ψ hψ => by
    refine (blk_noise N hK he CQ0 h1 h2 hb ψ hψ).trans (add_le_add
        (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) le_rfl)
    have m := blk_mem (s := s) (B := B) (b:ℤ) (emb M x)
    have := corners (u := blk s B b (emb M x)) (v := 0) (V := 0) (p := dnu - δ) (q := 0)
        (r := nuq - ν) m.1 m.2 le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  nC {s B M} h1 h2 j i := fun ψ hψ => by
    refine (con_noise N hK he CQ0 hν hδ hc h1 h2 j i ψ hψ).trans
        (add_le_add (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) le_rfl)
    have m := con_mem (s := s) (B := B) j i (emb M x)
    have := corners (u := con s B j i (emb M x)) (v := 0) (V := 0) (p := dnu - δ) (q := 0)
        (r := nuq - ν) m.1 m.2 le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [κκ]
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (by linarith)
        (by positivity)) n3) (by positivity)

end
end Theory.KitaevGap
