import Kitaev.Cut.Mix
import Kitaev.Cut.Noise

/-! Averaging two noise certificates with the same constant `C`. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

theorem Psd_rgt {w : ℕ} {M : Mat} (p : Psd w M) (j : ℕ) : Psd (w+j) (rgt w M) := fun f => by
  have e : ∑ x ∈ range (2^(w+j)), ∑ y ∈ range (2^(w+j)), rgt w M x y * (f x * f y) =
      ∑ v ∈ range (2^j), ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), M x y * (f (x+2^w*v) * f (y+2^w*v)) := by
    rw [split_pow, sum_comm]
    refine sum_congr rfl fun v hv => sum_congr rfl fun x hx => ?_
    rw [split_pow, sum_comm, sum_eq_single_of_mem v hv]
    · refine sum_congr rfl fun y hy => ?_
      have hx := mem_range.1 hx
      have hy := mem_range.1 hy
      rw [rgt, (low_div hx).1, (low_div hx).2, (low_div hy).1, (low_div hy).2, if_pos rfl]
    · intro u _ hu
      refine sum_eq_zero fun y hy => ?_
      rw [rgt, (low_div (mem_range.1 hx)).2, (low_div (mem_range.1 hy)).2, if_neg (Ne.symm hu), zero_mul]
  rw [e]; exact sum_nonneg fun v _ => p fun x => f (x+2^w*v)

theorem Psd_lfts {w : ℕ} {M : Mat} (p : Psd w M) (j : ℕ) : Psd (j+w) (lfts j M) := fun f => by
  have e : ∑ x ∈ range (2^(j+w)), ∑ y ∈ range (2^(j+w)), lfts j M x y * (f x * f y) =
      ∑ u ∈ range (2^j), ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), M x y * (f (u+2^j*x) * f (u+2^j*y)) := by
    rw [split_pow]
    refine sum_congr rfl fun u hu => sum_congr rfl fun x _ => ?_
    rw [split_pow, sum_eq_single_of_mem u hu]
    · refine sum_congr rfl fun y _ => ?_
      have hu := mem_range.1 hu
      rw [lfts, (low_div hu).1, (low_div hu).2, (low_div hu).1, (low_div hu).2, if_pos rfl]
    · intro v hv hu'
      refine sum_eq_zero fun y _ => ?_
      rw [lfts, (low_div (mem_range.1 hu)).1, (low_div (mem_range.1 hv)).1, if_neg (Ne.symm hu'), zero_mul]
  rw [e]; exact sum_nonneg fun u _ => p fun x => f (u+2^j*x)

theorem lfts_mix (j : ℕ) (A B : Mat) (s t : ℝ) (x y : ℕ) :
    lfts j (fun x y => s * A x y + t * B x y) x y = s * lfts j A x y + t * lfts j B x y := by
  simp only [lfts]; split_ifs <;> ring

theorem touch_mix (a b t : ℝ) (r x y : ℕ) : touch (1+((1-t)*a+t*b)) r x y = (1-t) * touch (1+a) r x y + t * touch (1+b) r x y := by
  simp only [touch, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

theorem Lw_mix (A B : Mat) (s t : ℝ) (x y : ℕ) : Lw (fun x y => s * A x y + t * B x y) x y = s * Lw A x y + t * Lw B x y := by
  simp only [Lw, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> ring

/-- The square of the left soft term. -/
def Gl (Λ : Mat) : Mat := fun x y => ∑ z ∈ range (2^4), Lw Λ z x * Lw Λ z y

theorem Psd_Gl (Λ : Mat) : Psd 4 (Gl Λ) := fun f => by
  have e : ∑ x ∈ range (2^4), ∑ y ∈ range (2^4), Gl Λ x y * (f x * f y) = ∑ z ∈ range (2^4), (∑ x ∈ range (2^4), Lw Λ z x * f x)^2 := by
    simp only [pow_two, sum_mul_sum]
    simp only [Gl, sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [e]; exact sum_nonneg fun _ _ => sq_nonneg _

theorem Gl_mix (A B : Mat) (t : ℝ) (x y : ℕ) : Gl (fun x y => (1-t) * A x y + t * B x y) x y =
    (1-t) * Gl A x y + t * Gl B x y - t*(1-t) * Gl (fun x y => 1 * A x y + (-1) * B x y) x y := by
  simp only [Gl, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun z _ => by simp only [Lw_mix]; ring

theorem bonds_mix (a b t : ℝ) (i j x y : ℕ) : ∑ k ∈ Icc i j, bond (1+((1-t)*a+t*b)) k x y =
    (1-t) * ∑ k ∈ Icc i j, bond (1+a) k x y + t * ∑ k ∈ Icc i j, bond (1+b) k x y - ((j+1-i : ℕ):ℝ)*(t*(1-t)*(b-a)^2 * one x y) := by
  simp only [bond_mix, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]
  ring

variable {l q h K kr r p : ℕ} {e₁ e₂ C n₁ n₂ m₁ m₂ : ℝ} {c₁ c₂ : Fin 3 → ℝ}

/-- **Averaging two noise certificates.** -/
def NoiseCert.mix (A : NoiseCert l q h K kr r p e₁ C n₁ m₁ (c₁ 0) (c₁ 1) (c₁ 2)) (B : NoiseCert l q h K kr r p e₂ C n₂ m₂ (c₂ 0) (c₂ 1) (c₂ 2))
    {t D : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hC : 0 ≤ C) (hD : C*(t*(1-t)*(e₂-e₁)^2) ≤ D) :
    NoiseCert l q h K kr r p ((1-t)*e₁+t*e₂) C ((1-t)*n₁+t*n₂+D) ((1-t)*m₁+t*m₂)
      ((1-t)*c₁ 0+t*c₂ 0+(h-1:ℕ)*D) ((1-t)*c₁ 1+t*c₂ 1+2*D) ((1-t)*c₁ 2+t*c₂ 2+4*D) where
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
  hl := A.hl
  l3 := A.l3
  wid := A.wid
  hp := A.hp
  hk := A.hk
  P0 := by simp only [A.P0, B.P0]; funext x y; ring
  R0 := by simp only [A.R0, B.R0]; funext x y; ring
  L0 := by simp only [A.L0, B.L0]; funext x y; ring
  C0 := by simp only [A.C0, B.C0]; funext x y; ring
  bot := by
    refine Psd_mix4 (s := 1-t) (t := t) (m := D - C*(t*(1-t)*(e₂-e₁)^2)) (r := 0) (by linarith) t0 (by linarith) le_rfl A.bot B.bot (Psd_one _) fun x y => ?_
    rw [bond_mix, lft3, rgt3]; ring
  tch x hx y hy := by
    rw [touch_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left (A.tch x hx y hy) (by linarith)) (mul_le_mul_of_nonneg_left (B.tch x hx y hy) t0)
  lev k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.lev k hk) (B.lev k hk) fun x y => ?_
    rw [rgt_mix, lft_mix]; split_ifs <;> ring
  levL k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levL k hk) (B.levL k hk) fun x y => ?_
    rw [rgt_mix]; ring
  levR k hk := by
    refine Psd_mix (by linarith : 0 ≤ 1-t) t0 (A.levR k hk) (B.levR k hk) fun x y => ?_
    rw [lft_mix]; ring
  sl i hi j hj := by rw [A.sl i hi j hj, B.sl i hi j hj]
  sr i hi j hj := by rw [A.sr i hi j hj, B.sr i hi j hj]
  left := by
    have hp := A.hp
    refine Psd_mix4 (s := 1-t) (t := t) (m := p*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := 0) (by linarith) t0 (mul_nonneg (by positivity) (by linarith)) le_rfl
      A.left B.left (Psd_one _) fun x y => ?_
    rw [bonds_mix, rgt_mix]
    have : ((h-1:ℕ):ℝ) = ((h-1-p:ℕ):ℝ) + p := by rw [← Nat.cast_add]; congr 1; omega
    rw [this, show p+1-1 = p by omega]; ring
  right := by
    refine Psd_mix4 (s := 1-t) (t := t) (m := (h-1-p:ℕ)*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := 0) (by linarith) t0 (mul_nonneg (by positivity) (by linarith)) le_rfl
      A.right B.right (Psd_one _) fun x y => ?_
    rw [bonds_mix, lfts_mix, show h-1+1-(p+1) = h-1-p by omega]; ring
  softL := by
    have l3 := A.l3
    have g : Psd (l+1+2) (rgt 4 (Gl fun x y => 1 * A.Λl x y + (-1) * B.Λl x y)) := by
      have := Psd_rgt (Psd_Gl fun x y => 1 * A.Λl x y + (-1) * B.Λl x y) (l-1)
      rwa [show 4+(l-1) = l+1+2 by omega] at this
    refine Psd_mix4 (s := 1-t) (t := t) (m := 2*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := C*(t*(1-t))) (by linarith) t0 (by linarith) (mul_nonneg hC (mul_nonneg t0 (by linarith)))
      A.softL B.softL g fun x y => ?_
    rw [bonds_mix, lfts_mix, show 2+1-1 = 2 by norm_num]
    have g1 : rgt 4 (fun x y => sgnb x 0 * Lw (fun x y => (1-t) * A.Λl x y + t * B.Λl x y) x y) x y =
        (1-t) * rgt 4 (fun x y => sgnb x 0 * Lw A.Λl x y) x y + t * rgt 4 (fun x y => sgnb x 0 * Lw B.Λl x y) x y := by
      simp only [rgt, Lw_mix]; split_ifs <;> ring
    have g2 : rgt 4 (Gl fun x y => (1-t) * A.Λl x y + t * B.Λl x y) x y =
        (1-t) * rgt 4 (Gl A.Λl) x y + t * rgt 4 (Gl B.Λl) x y - t*(1-t) * rgt 4 (Gl fun x y => 1 * A.Λl x y + (-1) * B.Λl x y) x y := by
      simp only [rgt, Gl_mix]; split_ifs <;> ring
    show C * _ + _ + C * (2 * _ - rgt 4 (Gl fun x y => (1-t) * A.Λl x y + t * B.Λl x y) x y) - _ = (1-t) * (C * _ + _ + C * (2 * _ - rgt 4 (Gl A.Λl) x y) - _) +
      t * (C * _ + _ + C * (2 * _ - rgt 4 (Gl B.Λl) x y) - _) + _ + _
    rw [g1, g2]; push_cast; ring
  softR := by
    have g : Psd (l+1+4) (lfts l (L2 3 fun x y => 1 * A.Λr x y + (-1) * B.Λr x y)) := by
      have := Psd_lfts (Psd_L2 3 fun x y => 1 * A.Λr x y + (-1) * B.Λr x y) l
      rwa [show l+(3+2) = l+1+4 by omega] at this
    refine Psd_mix4 (s := 1-t) (t := t) (m := 4*(D - C*(t*(1-t)*(e₂-e₁)^2))) (r := C*(t*(1-t))) (by linarith) t0 (by linarith) (mul_nonneg hC (mul_nonneg t0 (by linarith)))
      A.softR B.softR g fun x y => ?_
    rw [bonds_mix, rgt_mix, show l+3+1-l = 4 by omega]
    have g1 : lfts l (LJ 3 fun x y => (1-t) * A.Λr x y + t * B.Λr x y) x y = (1-t) * lfts l (LJ 3 A.Λr) x y + t * lfts l (LJ 3 B.Λr) x y := by
      simp only [lfts, LJ, rgt_mix]; split_ifs <;> ring
    have g2 : lfts l (L2 3 fun x y => (1-t) * A.Λr x y + t * B.Λr x y) x y =
        (1-t) * lfts l (L2 3 A.Λr) x y + t * lfts l (L2 3 B.Λr) x y - t*(1-t) * lfts l (L2 3 fun x y => 1 * A.Λr x y + (-1) * B.Λr x y) x y := by
      simp only [lfts, L2_mix]; split_ifs <;> ring
    rw [g1, g2]; push_cast; ring

end
end Theory.KitaevCut.Window

