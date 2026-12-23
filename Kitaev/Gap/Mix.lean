import Kitaev.Gap.Noise
import Kitaev.Cut.MixN

/-! Averaging certificates. The bond term is convex in the coupling, with an exactly known loss, and
the
squared soft terms have the good sign. So certificates at `e₁` and `e₂` give one at every coupling
between them. -/

set_option autoImplicit false
namespace Theory.KitaevGap.Window
open Finset KitaevCut.Window
noncomputable section

/-- The bond term is convex in the coupling. -/
theorem bond_mix (a b t : ℝ) (i x y : ℕ) : bond (1+((1-t)*a+t*b)) i x y =
    (1-t) * bond (1+a) i x y + t * bond (1+b) i x y - t*(1-t)*(b-a)^2 * one x y := by
  simp only [bond, one]
  split_ifs <;> ring

theorem last_mix (a b t : ℝ) (h x y : ℕ) : last (1+((1-t)*a+t*b)) h x y =
    (1-t) * last (1+a) h x y + t * last (1+b) h x y - 2*(t*(1-t)*(b-a)^2) * one x y := by
  simp only [last, one]
  split_ifs <;> ring

theorem Psd_L2 (h j : ℕ) (Λ : Mat) : Psd (h+j) (L2 h j Λ) := fun f => by
  have e : ∑ x ∈ range (2^(h+j)), ∑ y ∈ range (2^(h+j)), L2 h j Λ x y * (f x * f y) =
      ∑ z ∈ range (2^(h+j)), (∑ x ∈ range (2^(h+j)), rgt h Λ z x * f x)^2 := by
    simp only [pow_two, sum_mul_sum]
    simp only [L2, sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]; exact sum_nonneg fun _ _ => sq_nonneg _

/-- The squared soft term is convex. -/
theorem L2_mix (h j : ℕ) (A B : Mat) (t : ℝ) (x y : ℕ) :
    L2 h j (fun x y => (1-t) * A x y + t * B x y) x y =
    (1-t) * L2 h j A x y + t * L2 h j B x y - t*(1-t) * L2 h j (fun x y => 1 * A x y + (-1) * B x y)
    x y := by
  simp only [L2, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by simp only [rgt_mix]; ring

theorem one_up (x y : ℕ) : one (2*x) (2*y) = one x y := by
  simp only [one]; by_cases h : x = y
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]
theorem one_dn (w x y : ℕ) : one (x+2^w) (y+2^w) = one x y := by
  simp only [one]; by_cases h : x = y
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem Keep.mix {a : ℕ} {A B : Mat} (hA : Keep a A) (hB : Keep a B) (s t : ℝ) :
    Keep a fun x y => s * A x y + t * B x y :=
  fun u hu w hw h => by beta_reduce; rw [hA u hu w hw h, hB u hu w hw h]; ring

variable {h K kc a b : ℕ} {e₁ e₂ E₁ E₂ d₁ d₂ c₁ c₂ : ℝ} {r₁ r₂ : ℕ → ℝ}

/-- **Averaging two cut certificates.** The price is `D` per site, of order `(e₂-e₁)²/4`. -/
def RampCert.mix (A : RampCert h K kc a b e₁ E₁ d₁ c₁ r₁) (B : RampCert h K kc a b e₂ E₂ d₂ c₂ r₂)
    (h1 : 1 ≤ h) (ha : 0 < a) (hb : 0 < b)
    {t D : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hD : t*(1-t)*(e₂-e₁)^2*(1+1/((a:ℝ)+b)) ≤ D) :
    RampCert h K kc a b ((1-t)*e₁+t*e₂) ((1-t)*E₁+t*E₂) ((1-t)*d₁+t*d₂+D) ((1-t)*c₁+t*c₂+h*D)
    (fun s => (1-t)*r₁ s+t*r₂ s+D) where
  S q x y := (1-t) * A.S q x y + t * B.S q x y + h*D * one x y
  Λ q x y := (1-t) * A.Λ q x y + t * B.Λ q x y
  P q k x y := (1-t) * A.P q k x y + t * B.P q k x y
  R q k x y := (1-t) * A.R q k x y + t * B.R q k x y
  CL k x y := (1-t) * A.CL k x y + t * B.CL k x y
  CR k x y := (1-t) * A.CR k x y + t * B.CR k x y
  sΛ q u hu w hw := by rw [A.sΛ q u hu w hw, B.sΛ q u hu w hw]
  kΛ q := (A.kΛ q).mix (B.kΛ q) _ _
  flatB := by
    have ab : (0:ℝ) < (a:ℝ)+b := by positivity
    have d0 : 0 ≤ t*(1-t)*(e₂-e₁)^2 := mul_nonneg (mul_nonneg t0 (by linarith)) (sq_nonneg _)
    have : 0 ≤ t*(1-t)*(e₂-e₁)^2 * (1/((a:ℝ)+b)) := by positivity
    refine Psd_mix4 (s := 1-t) (t := t) (m := D - t*(1-t)*(e₂-e₁)^2) (r := 0) (by linarith) t0
        (by linarith) le_rfl A.flatB B.flatB (Psd_one _) fun x y => ?_
    rw [bond_mix, lft3, rgt3]; ring
  flatL k := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.flatL k) (B.flatL k) fun x y => ?_
    rw [rgt_mix, lft_mix]; ring
  segB s hs σ hσ := by
    have ab : (0:ℝ) < (a:ℝ)+b := by positivity
    have δ0 : 0 ≤ t*(1-t)*(e₂-e₁)^2 := mul_nonneg (mul_nonneg t0 (by linarith)) (sq_nonneg _)
    set co : ℝ := 1 - ((s+σ:ℕ) * a - (if s+σ = 2 then (a:ℝ)-b else 0))/((a:ℝ)+b)
        + 1/((a:ℝ)+b) with hco
    have cb : co ≤ 1+1/((a:ℝ)+b) := by
      have : 0 ≤ ((s+σ:ℕ) * a - (if s+σ = 2 then (a:ℝ)-b else 0))/((a:ℝ)+b) := by
        refine div_nonneg ?_ ab.le
        split_ifs with q
        · rw [q]; push_cast; linarith
        · rw [sub_zero]; positivity
      rw [hco]; linarith
    have hm : 0 ≤ D - co*(t*(1-t)*(e₂-e₁)^2) := by
      have := mul_le_mul_of_nonneg_left cb δ0
      linarith
    refine Psd_mix4 (s := 1-t) (t := t) (m := D - co*(t*(1-t)*(e₂-e₁)^2))
        (r := 1/((a:ℝ)+b)*(t*(1-t))) (by linarith) t0 hm
      (mul_nonneg (by positivity) (mul_nonneg t0 (by linarith))) (A.segB s hs σ hσ)
          (B.segB s hs σ hσ) (Psd_L2 (h+1) 2 fun x y => 1 * A.Λ (s+σ) x y + (-1) * B.Λ (s+σ) x y)
          fun x y => ?_
    rw [bond_mix, L2_mix, lft3, rgt3, rgt3, rgt3]
    simp only [LJ, rgt_mix, ← hco]
    split_ifs <;> ring
  segL s hs σ hσ k := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.segL s hs σ hσ k) (B.segL s hs σ hσ k) fun x y =>
        ?_
    rw [rgt_mix, rgt_mix, rgt_mix, lft_mix]; split_ifs <;> ring
  left := by
    have δ0 : 0 ≤ t*(1-t)*(e₂-e₁)^2 := mul_nonneg (mul_nonneg t0 (by linarith)) (sq_nonneg _)
    have ab : (0:ℝ) < (a:ℝ)+b := by positivity
    have : 0 ≤ t*(1-t)*(e₂-e₁)^2 * (1/((a:ℝ)+b)) := by positivity
    refine Psd_mix4 (s := 1-t) (t := t) (m := h*(D - t*(1-t)*(e₂-e₁)^2)) (r := 0) (by linarith) t0
        (mul_nonneg (by positivity) (by linarith)) le_rfl
      A.left B.left (Psd_one _) fun x y => ?_
    simp only [up0]
    have s : ∑ i ∈ Icc 1 (h-1), bond (1+((1-t)*e₁+t*e₂)) i (2*x) (2*y) = (1-t) * ∑ i ∈ Icc 1 (h-1),
        bond (1+e₁) i (2*x) (2*y) +
        t * ∑ i ∈ Icc 1 (h-1), bond (1+e₂) i (2*x) (2*y) - (h-1)*(t*(1-t)*(e₂-e₁)^2 * one x y) := by
      simp only [bond_mix, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc,
          nsmul_eq_mul, one_up]
      rw [show h-1+1-1 = h-1 by omega, Nat.cast_sub h1]; push_cast; ring
    rw [s, one_up]; ring
  levL k q hq hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levL k q hq hk) (B.levL k q hq hk) fun x y => ?_
    simp only [up0]
    rw [rgt_mix]; ring
  right := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 A.right B.right fun x y => ?_
    ring
  levR k := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levR k) (B.levR k) fun x y => ?_
    rw [lft_mix]; ring
  meet k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.meet k hk) (B.meet k hk) fun x y => ?_
    simp only [up0]; ring

/-- The same for the hard right end. -/
def HardCert.mix {A : RampCert h K kc a b e₁ E₁ d₁ c₁ r₁} {B : RampCert h K kc a b e₂ E₂ d₂ c₂ r₂}
    {q₁ q₂ : ℝ} (X : HardCert A q₁) (Y : HardCert B q₂)
    (h1 : 1 ≤ h) (ha : 0 < a) (hb : 0 < b) {t D : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (hD : t*(1-t)*(e₂-e₁)^2*(1+1/((a:ℝ)+b)) ≤ D) :
    HardCert (A.mix B h1 ha hb t0 t1 hD) ((1-t)*q₁+t*q₂+(h+2)*D) where
  X k x y := (1-t) * X.X k x y + t * Y.X k x y
  right := by
    have δ0 : 0 ≤ t*(1-t)*(e₂-e₁)^2 := mul_nonneg (mul_nonneg t0 (by linarith)) (sq_nonneg _)
    have ab : (0:ℝ) < (a:ℝ)+b := by positivity
    have : 0 ≤ t*(1-t)*(e₂-e₁)^2 * (1/((a:ℝ)+b)) := by positivity
    refine Psd_mix4 (s := 1-t) (t := t) (m := 2*(D - t*(1-t)*(e₂-e₁)^2)) (r := 0) (by linarith) t0
        (by linarith) le_rfl X.right Y.right (Psd_one _) fun x y => ?_
    simp only [dn1]
    show _ + last _ h _ _ - ((1-t) * A.S 0 _ _ + t * B.S 0 _ _ + h*D * one _ _) - _ = _
    rw [last_mix, one_dn]; ring
  lev k := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (X.lev k) (Y.lev k) fun x y => ?_
    simp only [dn1]
    show lft _ _ _ + ((1-t) * A.P 0 k _ _ + t * B.P 0 k _ _) - _ = _
    rw [lft_mix]; ring
  short k := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (X.short k) (Y.short k) fun x y => ?_
    simp only [ud]
    show ((1-t) * A.CL k _ _ + t * B.CL k _ _) + _ = _
    ring

/-! ### Noise -/

theorem touch_mix (a b t : ℝ) (r x y : ℕ) :
    touch (1+((1-t)*a+t*b)) r x y = (1-t) * touch (1+a) r x y + t * touch (1+b) r x y := by
  simp only [touch, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

theorem Psd_sq3 (Λ : Mat) : Psd 3 (sq3 Λ) := fun f => by
  have e : ∑ x ∈ range (2^3), ∑ y ∈ range (2^3), sq3 Λ x y * (f x * f y) = ∑ z ∈ range (2^3),
      (∑ x ∈ range (2^3), Λ z x * f x)^2 := by
    simp only [pow_two, sum_mul_sum]
    simp only [sq3, sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]; exact sum_nonneg fun _ _ => sq_nonneg _

theorem sq3_mix (A B : Mat) (t : ℝ) (x y : ℕ) : sq3 (fun x y => (1-t) * A x y + t * B x y) x y =
    (1-t) * sq3 A x y + t * sq3 B x y - t*(1-t) * sq3 (fun x y => 1 * A x y + (-1) * B x y) x y :=
  by
  simp only [sq3, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by ring

theorem bonds_mix (a b t : ℝ) (i j x y : ℕ) : ∑ k ∈ Icc i j, bond (1+((1-t)*a+t*b)) k x y =
    (1-t) * ∑ k ∈ Icc i j, bond (1+a) k x y + t * ∑ k ∈ Icc i j,
    bond (1+b) k x y - ((j+1-i : ℕ):ℝ)*(t*(1-t)*(b-a)^2 * one x y) := by
  simp only [bond_mix, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc,
      nsmul_eq_mul]
  ring

variable {kr r p : ℕ} {C n₁ n₂ m₁ m₂ : ℝ} {k₁ k₂ : Fin 3 → ℝ}

/-- **Averaging two noise certificates.** -/
def NoiseCert.mix (A : NoiseCert h K kr r p e₁ C n₁ m₁ (k₁ 0) (k₁ 1) (k₁ 2))
    (B : NoiseCert h K kr r p e₂ C n₂ m₂ (k₂ 0) (k₂ 1) (k₂ 2))
    {t D : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hC : 0 ≤ C) (hD : C*(t*(1-t)*(e₂-e₁)^2) ≤ D) :
    NoiseCert h K kr r p ((1-t)*e₁+t*e₂) C ((1-t)*n₁+t*n₂+D) ((1-t)*m₁+t*m₂)
      ((1-t)*k₁ 0+t*k₂ 0+(h-1:ℕ)*D) ((1-t)*k₁ 1+t*k₂ 1+2*D) ((1-t)*k₁ 2+t*k₂ 2+4*D) where
  S x y := (1-t) * A.S x y + t * B.S x y + (-((h-1-p:ℕ)*D)) * one x y
  P k x y := (1-t) * A.P k x y + t * B.P k x y
  R k x y := (1-t) * A.R k x y + t * B.R k x y
  CL k x y := (1-t) * A.CL k x y + t * B.CL k x y
  CR k x y := (1-t) * A.CR k x y + t * B.CR k x y
  SL x y := (1-t) * A.SL x y + t * B.SL x y
  SR x y := (1-t) * A.SR x y + t * B.SR x y
  Λl x y := (1-t) * A.Λl x y + t * B.Λl x y
  Λr x y := (1-t) * A.Λr x y + t * B.Λr x y
  T x y := (1-t) * A.T x y + t * B.T x y
  wid := A.wid
  hp := A.hp
  hk := A.hk
  bot := by
    refine Psd_mix4 (s := 1-t) (t := t) (m := D - C*(t*(1-t)*(e₂-e₁)^2)) (r := 0) (by linarith) t0
        (by linarith) le_rfl A.bot B.bot (Psd_one _) fun x y => ?_
    rw [bond_mix, lft3, rgt3]; ring
  tch x hx y hy := by
    rw [touch_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (A.tch x hx y hy) (by linarith))
        (mul_le_mul_of_nonneg_left (B.tch x hx y hy) t0)
  lev k := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.lev k) (B.lev k) fun x y => ?_
    rw [rgt_mix, lft_mix]; split_ifs <;> ring
  levL k := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levL k) (B.levL k) fun x y => ?_
    rw [rgt_mix]; ring
  levR k := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levR k) (B.levR k) fun x y => ?_
    rw [lft_mix]; ring
  meet k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.meet k hk) (B.meet k hk) fun x y => ?_
    ring
  sl i hi j hj := by rw [A.sl i hi j hj, B.sl i hi j hj]
  sr i hi j hj := by rw [A.sr i hi j hj, B.sr i hi j hj]
  kr' := A.kr'.mix B.kr' _ _
  left := by
    have hp := A.hp
    refine Psd_mix4 (s := 1-t) (t := t) (m := p*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := 0) (by linarith)
        t0 (mul_nonneg (by positivity) (by linarith)) le_rfl
      A.left B.left (Psd_one _) fun x y => ?_
    rw [bonds_mix]
    have : ((h-1:ℕ):ℝ) = ((h-1-p:ℕ):ℝ) + p := by rw [← Nat.cast_add]; congr 1; omega
    rw [this, show p+1-1 = p by omega]; ring
  right := by
    refine Psd_mix4 (s := 1-t) (t := t) (m := (h-1-p:ℕ)*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := 0)
        (by linarith) t0 (mul_nonneg (by positivity) (by linarith)) le_rfl
      A.right B.right (Psd_one _) fun x y => ?_
    rw [bonds_mix, show h-1+1-(p+1) = h-1-p by omega]; ring
  softL := by
    have hp := A.hp
    have g : Psd (h+2+2) (rgt 5 (lfts 2 (sq3 fun x y => 1 * A.Λl x y + (-1) * B.Λl x y))) := by
      have := Psd_rgt (Psd_lfts (Psd_sq3 fun x y => 1 * A.Λl x y + (-1) * B.Λl x y) 2) (h-1)
      rwa [show 2+3+(h-1) = h+2+2 by omega] at this
    refine Psd_mix4 (s := 1-t) (t := t) (m := 2*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := C*(t*(1-t)))
        (by linarith) t0 (by linarith) (mul_nonneg hC (mul_nonneg t0 (by linarith)))
      A.softL B.softL g fun x y => ?_
    rw [bonds_mix, lfts_mix, show 2+1-1 = 2 by norm_num]
    have g1 : rgt 5 (sg1 fun x y => (1-t) * A.Λl x y + t * B.Λl x y) x y
        = (1-t) * rgt 5 (sg1 A.Λl) x y + t * rgt 5 (sg1 B.Λl) x y := by
      simp only [rgt, sg1, lfts_mix]; split_ifs <;> ring
    have g2 : rgt 5 (lfts 2 (sq3 fun x y => (1-t) * A.Λl x y + t * B.Λl x y)) x y =
        (1-t) * rgt 5 (lfts 2 (sq3 A.Λl)) x y + t * rgt 5 (lfts 2 (sq3 B.Λl)) x y
            - t*(1-t) * rgt 5 (lfts 2 (sq3 fun x y => 1 * A.Λl x y + (-1) * B.Λl x y)) x y := by
      simp only [rgt, lfts, sq3_mix]; split_ifs <;> ring
    rw [g1, g2]; push_cast; ring
  softR := by
    have g : Psd (h+2+3) (lfts h (L2 (3+1) (0+1) fun x y => 1 * A.Λr x y + (-1) * B.Λr x y)) := by
      have := Psd_lfts (Psd_L2 (3+1) (0+1) fun x y => 1 * A.Λr x y + (-1) * B.Λr x y) h
      rwa [show h+(3+1+(0+1)) = h+2+3 by omega] at this
    refine Psd_mix4 (s := 1-t) (t := t) (m := 4*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := C*(t*(1-t)))
        (by linarith) t0 (by linarith) (mul_nonneg hC (mul_nonneg t0 (by linarith)))
      A.softR B.softR g fun x y => ?_
    rw [bonds_mix, rgt_mix, show h+3+1-h = 4 by omega]
    have g1 : lfts h (LJ (3+1) fun x y => (1-t) * A.Λr x y + t * B.Λr x y) x y
        = (1-t) * lfts h (LJ (3+1) A.Λr) x y + t * lfts h (LJ (3+1) B.Λr) x y := by
      simp only [lfts, LJ, rgt_mix]; split_ifs <;> ring
    have g2 : lfts h (L2 (3+1) (0+1) fun x y => (1-t) * A.Λr x y + t * B.Λr x y) x y =
        (1-t) * lfts h (L2 (3+1) (0+1) A.Λr) x y + t * lfts h (L2 (3+1) (0+1) B.Λr) x y
            - t*(1-t) * lfts h (L2 (3+1) (0+1) fun x y => 1 * A.Λr x y + (-1) * B.Λr x y) x y := by
      simp only [lfts, L2_mix]; split_ifs <;> ring
    rw [g1, g2]; push_cast; ring

end
end Theory.KitaevGap.Window
