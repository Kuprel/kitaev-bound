import Kitaev.Gap.Held
import Kitaev.Cut.Ramp0
import Kitaev.Cut.PackSound
import Kitaev.Cut.Step

/-! The table of the base step: neighboring blocks of 800 runs. Row constants are checked over the
rationals,
the 40000 entries over the integers. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.BaseTab
open Finset hiding val ext
open Window
open KitaevCut (Ramp0.Par Ramp0.cs Ramp0.sn cell cell_le le_cell cell_lt)
open KitaevCut.Pack KitaevCut
open KitaevCut.Window (emp)

/-! ### The decision and the row constants over `ℚ` -/
def clQ (p : ℕ) : ℚ := max (1/1000) (min (1003119/3119000) ((p:ℚ)/200))
def XQ (p : ℕ) : ℚ := 3119/1000*(clQ p - 1/1000)
def UQ (p : ℕ) : ℚ := 1937/1000*max ((p:ℚ)/200 - 11/1000) 0
def x1Q : ℚ := 3119/1000*(1/1000 - 1/1000)
def sQ (p : ℕ) : ℚ := 2*(XQ p - x1Q)*(1 + XQ p*x1Q)/((1 + XQ p*XQ p)*(1 + x1Q*x1Q))
def muQ : ℚ := 2935793/500000000
def lQ : ℚ := 3119/1000
def luQ : ℚ := 1937/1000
def rhQ : ℚ := 13/640000
def kQ (p : ℕ) : ℚ := 800*(nuq + dnu*(((p:ℚ)+1)/200)) + cQ
def locQ (p : ℕ) : ℚ := kQ p*(rhQ*(4*(lQ*lQ)/((1 + XQ p*XQ p)*(1 + XQ p*XQ p)))
    + muQ/(1 + UQ p*UQ p) +
  rhQ*(rhQ*CQ*(4*(lQ*lQ))*(2*(lQ*lQ)) + CQ*muQ*(2*(luQ*luQ))))
def facQ : ℚ := 1 + rhQ*CQ*(4*(lQ*lQ))*(1 + 2*(lQ*lQ)*(rhQ*CQ)) + CQ*muQ*(1 + 2*(luQ*luQ)*(rhQ*CQ))

/-- `A`, `B`: lower and upper bound of the weight in row `p`, `L`: upper bound of the noise loss;
unit `2^-40`. -/
def rowOK (A B L : Code) (p : ℕ) : Bool :=
  decide ((A p : ℚ) ≤ 1099511627776*(sQ p*sQ p)) && (decide
      (1099511627776*(sQ (p+1)*sQ (p+1)) ≤ (B p : ℚ)) &&
  (decide (1099511627776*locQ p ≤ (L p : ℚ)) && decide (sQ (p+1)*sQ (p+1)
      ≤ muQ/(1 + UQ (p+1)*UQ (p+1))*((max (4*p) 1 : ℕ):ℚ))))

/-- One entry. -/
def cellOK (VC A B L : Code) (v0 v1 v2 fa p q : ℕ) : Bool :=
  let v : ℤ := (v0:ℤ) + (p:ℤ)*(v2:ℤ) - (q:ℤ)*(v1:ℤ)
  let t : ℤ := (dig (VC q) p : ℤ) - 65536
  let h : ℤ := t*(cond (Nat.ble (dig (VC q) p) 65536) 1099511627776 (fa:ℤ))*8388608
      + (L p : ℤ)*1099511627776
  decide (h ≤ (A p : ℤ)*v) && decide (h ≤ (B p : ℤ)*v)

noncomputable section

def P : Ramp0.Par where
  a₀ := 1/1000
  a₁ := 1/1000
  a₂ := 1003119/3119000
  l := 3119/1000
  tu := 11/1000
  lu := 1937/1000
  mu := 2935793/500000000
  h01 := by norm_num
  h0 := by norm_num
  h12 := by norm_num
  hl := by norm_num
  hu := by norm_num
  hm := by norm_num
  top := by norm_num [Ramp0.cs]

theorem cX (p : ℕ) : ((XQ p : ℚ):ℝ) = P.X ((p:ℝ)/200) := by
  simp only [XQ, clQ, Ramp0.Par.X, Ramp0.Par.cl, P]; push_cast; ring
theorem cU (p : ℕ) : ((UQ p : ℚ):ℝ) = P.U ((p:ℝ)/200) := by
  simp only [UQ, Ramp0.Par.U, P]; push_cast; ring
theorem cx1 : ((x1Q : ℚ):ℝ) = P.x₁ := by
  simp only [x1Q, Ramp0.Par.x₁, P]; norm_num
theorem cs' (p : ℕ) : ((sQ p : ℚ):ℝ) = P.s ((p:ℝ)/200) := by
  rw [Ramp0.Par.s, Ramp0.sn, ← cX, ← cx1, sQ]; push_cast; ring

/-- Facts about row `p` in real numbers. -/
structure RowR (A B L : Code) (p : ℕ) : Prop where
  a : (A p : ℝ)/2^40 ≤ P.s ((p:ℝ)/200)^2
  b : P.s (((p:ℝ)+1)/200)^2 ≤ (B p : ℝ)/2^40
  l : ((kQ p : ℚ):ℝ)*(13/800^2*(4*P.l^2/(1+P.X ((p:ℝ)/200)^2)^2) + P.mu/(1+P.U ((p:ℝ)/200)^2) +
    13/800^2*(13/800^2*(CQ:ℝ)*(4*P.l^2)*(2*P.l^2) + (CQ:ℝ)*P.mu*(2*P.lu^2))) ≤ (L p : ℝ)/2^40
  m : P.s (((p:ℝ)+1)/200)^2 ≤ P.mu/(1+P.U (((p:ℝ)+1)/200)^2)*((max (4*p) 1 : ℕ):ℝ)

theorem row_of {A B L : Code} {p : ℕ} (h : rowOK A B L p = true) : RowR A B L p := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h1 : ((A p : ℚ):ℝ) ≤ ((1099511627776*(sQ p*sQ p) : ℚ):ℝ) := by exact_mod_cast h1
  have h2 : ((1099511627776*(sQ (p+1)*sQ (p+1)) : ℚ):ℝ) ≤ ((B p : ℚ):ℝ) := by exact_mod_cast h2
  have h3 : ((1099511627776*locQ p : ℚ):ℝ) ≤ ((L p : ℚ):ℝ) := by exact_mod_cast h3
  have h4 :
      ((sQ (p+1)*sQ (p+1) : ℚ):ℝ) ≤ ((muQ/(1 + UQ (p+1)*UQ (p+1))*((max (4*p) 1 : ℕ):ℚ) : ℚ):ℝ) :=
    by exact_mod_cast h4
  have hm : ((muQ : ℚ):ℝ) = P.mu := by simp only [muQ, P]; norm_num
  have hl : ((lQ : ℚ):ℝ) = P.l := by simp only [lQ, P]; norm_num
  have hlu : ((luQ : ℚ):ℝ) = P.lu := by simp only [luQ, P]; norm_num
  have hr : ((rhQ : ℚ):ℝ) = 13/800^2 := by simp only [rhQ]; norm_num
  rw [Rat.cast_mul, Rat.cast_mul, cs', Rat.cast_natCast] at h1 h2
  rw [Rat.cast_mul, cs', Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
      cU, hm, Rat.cast_one] at h4
  rw [Rat.cast_mul, Rat.cast_natCast, locQ, Rat.cast_mul (kQ p)] at h3
  simp only [Nat.cast_add, Nat.cast_one] at h2 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]; push_cast at h1; linarith
  · rw [le_div_iff₀ (by positivity)]; push_cast at h2; linarith
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h3
    push_cast
    rw [cX, cU, hm, hl, hlu, hr]
    ring
  · rw [pow_two, pow_two (P.U _)]; exact h4

/-- The loss is largest at the right end for the noise and at the left end for the envelopes. -/
theorem loss_le {y : ℝ} {p : ℕ} (h0 : (p:ℝ)/200 ≤ y) (h1 : y ≤ ((p:ℝ)+1)/200) :
    (800*((nuq:ℝ) + dnu*y) + cQ) * (13/800^2*(2*P.l*P.f 0 y)^2 + (√P.mu*P.g 0 y)^2 +
      13/800^2*(13/800^2*(CQ:ℝ)*(2*P.l)^2*(2*P.l^2) + (CQ:ℝ)*(√P.mu)^2*(2*P.lu^2))) ≤
    ((kQ p : ℚ):ℝ)*(13/800^2*(4*P.l^2/(1+P.X ((p:ℝ)/200)^2)^2) + P.mu/(1+P.U ((p:ℝ)/200)^2) +
      13/800^2*(13/800^2*(CQ:ℝ)*(4*P.l^2)*(2*P.l^2) + (CQ:ℝ)*P.mu*(2*P.lu^2))) := by
  have y0 : 0 ≤ y := le_trans (by positivity) h0
  have n0 := nuq0
  have d0 := dnu0
  have c0 := cQ0
  have C0 := CQ0
  have mu0 := P.hm
  rw [P.f_sq, P.g_sq, Real.sq_sqrt mu0, show (2*P.l)^2 = 4*P.l^2 by ring]
  have X0 : 0 ≤ P.X ((p:ℝ)/200) := P.x0.trans (P.X_ge _)
  have Xm := pow_le_pow_left₀ X0 (P.X_mono h0) 2
  have Um := pow_le_pow_left₀ (P.U0 _) (P.U_mono h0) 2
  have k : 800*((nuq:ℝ) + dnu*y) + cQ ≤ ((kQ p : ℚ):ℝ) := by
    rw [kQ]; push_cast
    have := mul_le_mul_of_nonneg_left h1 d0
    linarith
  refine mul_le_mul k (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_)
      le_rfl) (by positivity) (le_trans (by positivity) k)
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  · exact div_le_div_of_nonneg_left mu0 (by positivity) (by linarith)

theorem e2 {A B L : Code} (h : ∀ p < 200, RowR A B L p) (y : ℝ) (h1 : 1 ≤ y*((800:ℕ):ℝ))
    (h2 : y ≤ 1) :
    P.s y^2 ≤ (√P.mu*P.g 0 y)^2*(y*((800:ℕ):ℝ)) := by
  push_cast at h1 ⊢
  have y0 : 0 ≤ y := by linarith
  have c1 := cell_le (N := 200) y0
  have c2 := le_cell (N := 200) (by norm_num) h2
  have m := (h _ (cell_lt (N := 200) (by norm_num) y)).m
  set p := cell 200 y
  push_cast at c1 c2 m
  have s1 := pow_le_pow_left₀ (P.s0 _) (P.s_mono (show y ≤ ((p:ℝ)+1)/200 by linarith)) 2
  refine s1.trans (m.trans ?_)
  rw [P.g_sq]
  have Um := pow_le_pow_left₀ (P.U0 _) (P.U_mono (show y ≤ ((p:ℝ)+1)/200 by linarith)) 2
  refine mul_le_mul (div_le_div_of_nonneg_left P.hm (by positivity) (by linarith))
      (max_le ?_ (by linarith)) (by positivity) (div_nonneg P.hm (by positivity))
  linarith

/-- An entry against the bound of the base step. -/
theorem cell_sound {VC A B L : Code} {v0 v1 v2 fa p q : ℕ}
    (h : cellOK VC A B L v0 v1 v2 fa p q = true) {σ v ℓ G : ℝ}
    (hA : (A p : ℝ)/2^40 ≤ σ) (hB : σ ≤ (B p : ℝ)/2^40) (hv : ((v0:ℝ) + p*v2 - q*v1)/2^40 ≤ v)
    (hσ : 0 ≤ σ) (hℓ : ℓ ≤ (L p : ℝ)/2^40)
    (hG : 1 ≤ G) (hG' : G ≤ (fa:ℝ)/2^40) : val (dig (VC q) p) * G ≤ σ*v - ℓ := by
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  set t := dig (VC q) p
  have h1 := (Int.cast_le (R := ℝ)).2 h1
  have h2 := (Int.cast_le (R := ℝ)).2 h2
  push_cast at h1 h2
  set w : ℝ := (v0:ℝ) + p*v2 - q*v1
  have key :
      val t * G ≤ ((t:ℝ)-65536)*(((cond (Nat.ble t 65536) 1099511627776 (fa:ℤ) : ℤ):ℝ))*8388608/2^80
      := by
    rcases Nat.lt_or_ge 65536 t with c | c
    · rw [show Nat.ble t 65536 = false from Bool.eq_false_iff.2 fun e =>
          absurd (Nat.le_of_ble_eq_true e) (by omega), cond_false]
      have c : (65536:ℝ) < t := by exact_mod_cast c
      have := mul_le_mul_of_nonneg_left hG' (show 0 ≤ ((t:ℝ)-65536)/131072 by linarith)
      rw [val]; refine this.trans (le_of_eq ?_); push_cast; ring
    · rw [show Nat.ble t 65536 = true from Nat.ble_eq_true_of_le c, cond_true]
      have c : (t:ℝ) ≤ 65536 := by exact_mod_cast c
      have := mul_le_mul_of_nonpos_left hG (show ((t:ℝ)-65536)/131072 ≤ 0 by linarith)
      rw [val]; refine this.trans (le_of_eq ?_); push_cast; ring
  have s : min ((A p : ℝ)*w) ((B p : ℝ)*w) / 2^80 ≤ σ*v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hσ)
    rcases le_total 0 w with c | c
    · have := mul_le_mul_of_nonneg_right hA (show 0 ≤ w/2^40 by positivity)
      refine le_trans ?_ this
      rw [show (A p : ℝ)/2^40*(w/2^40) = (A p : ℝ)*w/2^80 by ring]
      exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    · have := mul_le_mul_of_nonpos_right hB (show w/2^40
          ≤ 0 by rw [div_le_iff₀ (by positivity)]; linarith)
      refine le_trans ?_ this
      rw [show (B p : ℝ)/2^40*(w/2^40) = (B p : ℝ)*w/2^80 by ring]
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  have m := le_min h1 h2
  have m := div_le_div_of_nonneg_right m (show (0:ℝ) ≤ 2^80 by positivity)
  have e : (((t:ℝ)-65536)*(((cond (Nat.ble t 65536) 1099511627776 (fa:ℤ) : ℤ):ℝ))*8388608
      + (L p : ℝ)*1099511627776)/2^80 =
      ((t:ℝ)-65536)*(((cond (Nat.ble t 65536) 1099511627776 (fa:ℤ) : ℤ):ℝ))*8388608/2^80
          + (L p : ℝ)/2^40 := by ring
  rw [e] at m
  linarith

section
variable {s B M : ℕ} {e E w₁ w₂ d0 κ₀ : ℝ} {he : 0 < e} (HW : HeldW e E w₁ w₂ d0 κ₀)
    (HN : HeldN e he)

include HW HN in
/-- **All pairs of neighboring blocks**, also outside the chain. -/
theorem pairs (hE : 0 ≤ E) (hd : 0 ≤ d0) (hs : 10 ≤ s) (hs' : s ≤ 830) (hB : 1 ≤ B)
    (hM : s+821*B+16 = M)
    {VC A T L : Code} {v0 v1 v2 v3 fa : ℕ}
    (hv0 : (v0:ℝ)/2^40 ≤ E*(199/200) - w₂ - 800*d0 + d0/2) (hv1 : E/200 ≤ (v1:ℝ)/2^40)
    (hv2 : (v2:ℝ)/2^40 ≤ 2*d0) (hv3 : (v3:ℝ)/2^40 ≤ E*(199/200) - w₁)
    (hf : decide (1099511627776*facQ ≤ (fa:ℚ)) = true) (hr : ∀ p < 200, rowOK A T L p = true)
    (hc : ∀ p < 200, ∀ q < 200, cellOK VC A T L v0 v1 v2 fa p q = true)
    (h00 : dig (VC 0) 0 ≤ 65536) (h99 : dig (VC 199) 199 ≤ 65536)
    (h1 : ∀ q < 200, (dig (VC q) 199)*8388608 + q*v1 ≤ v3 + 65536*8388608) (k : ℤ) :
    (chain (1+e) (by linarith) M).Low fun x => val (dig (VC (cell 200 (blk s B (k+1) (emb M x))))
    (cell 200 (blk s B k (emb M x)))) := by
  intro ψ hψ
  have M2 : 2 ≤ M := by omega
  have E0 : 0 ≤ (chain (1+e) (by linarith) M).E ψ := chain_pos he.le M2 ψ
  have cell1 : cell 200 1 = 199 := by norm_num [cell]
  have cell0 : cell 200 0 = 0 := by simp [cell]
  have neg : ∀ {t : ℕ}, t ≤ 65536 → val t ≤ 0 := fun {t} h => by
    have : (t:ℝ) ≤ 65536 := by exact_mod_cast h
    rw [val]; linarith
  rcases lt_or_ge k 0 with hk | hk
  · have bk : ∀ x, blk s B k x = 1 := fun x => by rw [blk, if_pos hk]
    rcases lt_or_ge (k+1) 0 with hk1 | hk1
    · refine le_trans (sum_nonpos fun x _ => ?_) E0
      beta_reduce
      rw [bk, show blk s B (k+1) (emb M x) = 1 by rw [blk, if_pos hk1], cell1]
      exact mul_nonpos_of_nonpos_of_nonneg (neg h99) (sq_nonneg _)
    · have := HW.first hs hs' hB hM (ext ψ) (ext_up ψ)
      rw [E_ext M2]
      refine le_trans ?_ this
      rw [← sum_ext M2 (fun x => E*(1 - blk s B 0 x) - w₁)]
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      beta_reduce
      rw [bk, cell1, show k+1 = 0 by omega]
      have m := blk_mem (s := s) (B := B) 0 (emb M x)
      have q1 := le_cell (N := 200) (by norm_num) m.2
      have q2 := h1 _ (cell_lt (N := 200) (by norm_num) (blk s B 0 (emb M x)))
      set z := blk s B 0 (emb M x)
      set q := cell 200 z
      have q2 : ((dig (VC q) 199 : ℕ):ℝ)*8388608 + q*v1 ≤ v3 + 65536*8388608 := by exact_mod_cast q2
      push_cast at q1
      have q3 := mul_le_mul_of_nonneg_left q1 hE
      have q4 := mul_le_mul_of_nonneg_right hv1 (Nat.cast_nonneg (α := ℝ) q)
      rw [val]
      have : (((dig (VC q) 199 : ℕ):ℝ) - 65536)/131072 = (((dig (VC q) 199 : ℕ):ℝ)*8388608
          - 65536*8388608)/2^40 := by ring
      rw [this]
      have : (((dig (VC q) 199 : ℕ):ℝ)*8388608 - 65536*8388608)/2^40 ≤ (v3:ℝ)/2^40 - q*v1/2^40 := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
  rcases lt_or_ge k B with hk2 | hk2
  · obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have hb : b < B := by exact_mod_cast hk2
    have rr := fun p hp => row_of (hr p hp)
    have fc : ((facQ : ℚ):ℝ) ≤ (fa:ℝ)/2^40 := by
      have h : ((1099511627776*facQ : ℚ):ℝ) ≤ ((fa:ℚ):ℝ) := by exact_mod_cast of_decide_eq_true hf
      rw [le_div_iff₀ (by positivity)]; push_cast at h; linarith
    have C0 := CQ0
    have mu0 := P.hm
    have base := (chain (1+e) (by linarith) M).base (n := 800) (by norm_num) (chain_pos he.le M2)
      (A := fun i x => emp (s+821*b+i) 13 (emb M x)) (fun i x => emp01 _ _ _)
      (a := fun x => blk s B b (emb M x))
      (V := fun x => E*(1 - blk s B ((b+1 : ℕ):ℤ) (emb M x)) - w₂)
      (fun x => by
        rw [blk_nat hb, ← Fin.sum_univ_eq_sum_range (fun j => emp (s+821*b+j) 13 (emb M x))]
        norm_num)
      (κ := fun x => 800*((nuq:ℝ) + dnu*blk s B b (emb M x)) + cQ) (C := (CQ:ℝ)) (δ := d0) (ρ := 13)
      C0 hd (by norm_num)
      (fun i φ hφ h0 => by
        rw [E_ext M2]
        refine le_trans (le_of_eq ?_) (HW.cut (by omega) hM hb i.2 (φ := ext φ) (ext_dn φ) fun x hx
            => ?_)
        · rw [← sum_ext M2 (fun x => E*(1 - blk s B ((b+1 : ℕ):ℤ) x) - w₂ - d0*(800-(((i:ℕ):ℝ)+1)))]
          exact sum_congr rfl fun x _ => by push_cast; ring
        · by_contra f
          obtain ⟨y, rfl⟩ := ext_supp M2 f
          rw [ext_emb M2] at f
          exact f (h0 y hx))
      (HN.nB (by omega) hM hb) (fun k x => by simp only [emb_σ]; exact blk_few s b k _)
      (s := P.s) (c := P.c) (fun y => Ramp0.circ _ _) P.s0 P.s00 P.f 0 P.g 0 (L₁ := 2*P.l^2)
          (L₂ := 2*P.lu^2) (m₁ := 2*P.l) (m₂ := √P.mu)
      (by positivity) (by positivity) (mul_nonneg (by norm_num) P.hl) (Real.sqrt_nonneg _) P.f_nn
          P.g_nn P.f1 P.g1 P.f2 P.g2 (fun y z _ _ => P.e1 y z)
      (e2 rr) (ψ := ψ) hψ
    set G : ℝ := 1 + 13/((800:ℕ):ℝ)^2*(CQ:ℝ)*(2*P.l)^2*(1+2*P.l^2*(13/((800:ℕ):ℝ)^2*(CQ:ℝ)))
        + (CQ:ℝ)*(√P.mu)^2*(1+2*P.lu^2*(13/((800:ℕ):ℝ)^2*(CQ:ℝ))) with hG
    have G1 : 1 ≤ G := by rw [hG, add_assoc]; exact le_add_of_nonneg_right (by positivity)
    have G2 : G ≤ (fa:ℝ)/2^40 := by
      refine le_trans (le_of_eq ?_) fc
      rw [hG, Real.sq_sqrt mu0]
      simp only [facQ, rhQ, lQ, luQ, muQ, P]; push_cast; ring
    have pt : ∀ x : Fin (2^(M-2)), val (dig (VC (cell 200 (blk s B ((b:ℤ)+1) (emb M x))))
        (cell 200 (blk s B b (emb M x)))) * G ≤
        P.s (blk s B b (emb M x))^2 * (E*(1 - blk s B ((b+1 : ℕ):ℤ) (emb M x)) - w₂
            - d0*(((800:ℕ):ℝ) - (blk s B b (emb M x)*((800:ℕ):ℝ)+1)/2)) -
        (800*((nuq:ℝ) + dnu*blk s B b (emb M x)) + cQ) * (13/((800:ℕ):ℝ)^2*(2*P.l*P.f 0
            (blk s B b (emb M x)))^2 + (√P.mu*P.g 0 (blk s B b (emb M x)))^2 +
          13/((800:ℕ):ℝ)^2*(13/((800:ℕ):ℝ)^2*(CQ:ℝ)*(2*P.l)^2*(2*P.l^2)
              + (CQ:ℝ)*(√P.mu)^2*(2*P.lu^2))) := by
      intro x
      have m := blk_mem (s := s) (B := B) b (emb M x)
      have m' := blk_mem (s := s) (B := B) ((b:ℤ)+1) (emb M x)
      rw [show ((b+1 : ℕ):ℤ) = (b:ℤ)+1 by push_cast; rfl]
      have p1 := cell_le (N := 200) m.1
      have p2 := le_cell (N := 200) (by norm_num) m.2
      have q2 := le_cell (N := 200) (by norm_num) m'.2
      have hp := cell_lt (N := 200) (by norm_num) (blk s B b (emb M x))
      have hq := cell_lt (N := 200) (by norm_num) (blk s B ((b:ℤ)+1) (emb M x))
      set y := blk s B b (emb M x)
      set z := blk s B ((b:ℤ)+1) (emb M x)
      set p := cell 200 y
      set q := cell 200 z
      push_cast at p1 p2 q2 ⊢
      have y1 : (p:ℝ)/200 ≤ y := by linarith
      have y2 : y ≤ ((p:ℝ)+1)/200 := by linarith
      have R := rr p hp
      refine cell_sound (hc p hp q hq) (R.a.trans (pow_le_pow_left₀ (P.s0 _) (P.s_mono y1) 2))
          ((pow_le_pow_left₀ (P.s0 _) (P.s_mono y2) 2).trans R.b)
        ?_ (sq_nonneg _) ((loss_le y1 y2).trans R.l) G1 G2
      have a1 := mul_le_mul_of_nonneg_left q2 hE
      have a2 := mul_le_mul_of_nonneg_left p1 hd
      have a3 := mul_le_mul_of_nonneg_right hv1 (Nat.cast_nonneg (α := ℝ) q)
      have a4 := mul_le_mul_of_nonneg_right hv2 (Nat.cast_nonneg (α := ℝ) p)
      rw [show ((v0:ℝ) + p*v2 - q*v1)/2^40 = (v0:ℝ)/2^40 + (v2:ℝ)/2^40*p - (v1:ℝ)/2^40*q by ring]
      linarith
    have sum := sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin (2^(M-2))))) =>
        mul_le_mul_of_nonneg_right (pt x) (sq_nonneg (ψ x))
    have tot := sum.trans base
    have e : ∑ x : Fin (2^(M-2)), val (dig (VC (cell 200 (blk s B ((b:ℤ)+1) (emb M x))))
        (cell 200 (blk s B b (emb M x)))) * G * ψ x^2 =
        G * ∑ x : Fin (2^(M-2)), val (dig (VC (cell 200 (blk s B ((b:ℤ)+1) (emb M x))))
            (cell 200 (blk s B b (emb M x)))) * ψ x^2 := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [e] at tot
    exact le_of_mul_le_mul_left tot (by linarith)
  · refine le_trans (sum_nonpos fun x _ => ?_) E0
    beta_reduce
    rw [show blk s B k (emb M x) = 0 by rw [blk, if_neg (by omega), if_neg (by omega)],
        show blk s B (k+1) (emb M x) = 0 by rw [blk, if_neg (by omega), if_neg (by omega)], cell0]
    exact mul_nonpos_of_nonpos_of_nonneg (neg h00) (sq_nonneg _)
end
end
end Theory.KitaevGap.BaseTab
