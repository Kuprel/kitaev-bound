import Kitaev.Gap.Held
import Kitaev.Gap.Mix

/-! From certificates at two couplings to the tables' assumptions at every coupling between them. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap
open Finset hiding val ext
open Window
noncomputable section

/-- The quadratic that decides about the couplings between two nodes. -/
theorem quad_ok {t x₁ x₂ y₁ y₂ κ : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (h1 : y₁^2 ≤ x₁) (h2 : y₂^2 ≤ x₂)
    (h : κ ≤ (y₁+y₂)^2) :
    t*(1-t)*κ ≤ (1-t)*x₁ + t*x₂ := by
  have a := mul_le_mul_of_nonneg_left h (mul_nonneg t0 (sub_nonneg.2 t1))
  have b := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 t1)
  have c := mul_le_mul_of_nonneg_left h2 t0
  nlinarith [sq_nonneg ((1-t)*y₁ - t*y₂)]

/-- The numbers of a cut certificate as rationals. -/
structure Num where
  (E c d r0 r1 c' : ℚ)
namespace Num
def ww (a : Num) : ℚ := a.c + (a.d*599/2 + a.r0*601/2 + (a.d*199/2 + a.r1*201/2))
/-- What is left of a bound `w` at a node. -/
def room (a : Num) (E₀ w q g e : ℚ) : ℚ := w*a.E - E₀*(a.ww + q*a.d - g*e^2)
/-- The conditions on two neighboring nodes; `y` are roots from below. -/
def OK (a b : Num) (e₁ e₂ E₀ w₁ w₂ d₀ κ₀ : ℚ) (y : Fin 3 → Fin 2 → ℚ) : Prop :=
  0 ≤ a.d ∧ 0 ≤ b.d ∧ E₀ ≤ a.E ∧ E₀ ≤ b.E ∧ 0 < E₀ ∧ a.E + 4*a.d ≤ a.ww - a.c' ∧
      b.E + 4*b.d ≤ b.ww - b.c' ∧
  κ₀ + 253*(e₂-e₁)^2 ≤ -a.c' - 1000*a.d ∧ κ₀ + 253*(e₂-e₁)^2 ≤ -b.c' - 1000*b.d ∧
  (∀ i, 0 ≤ y i 0 ∧ 0 ≤ y i 1) ∧
  (y 0 0)^2 ≤ a.room E₀ w₁ 835 0 e₁ ∧ (y 0 1)^2 ≤ b.room E₀ w₁ 835 0 e₂ ∧
      E₀*(e₂-e₁)^2*(1640*801/800) ≤ (y 0 0 + y 0 1)^2 ∧
  (y 1 0)^2 ≤ a.room E₀ (w₂+799*d₀) 814 12 e₁ ∧ (y 1 1)^2 ≤ b.room E₀ (w₂+799*d₀) 814 12 e₂ ∧
      E₀*(e₂-e₁)^2*(1619*801/800+12) ≤ (y 1 0 + y 1 1)^2 ∧
  (y 2 0)^2 ≤ a.room E₀ w₂ 15 12 e₁ ∧ (y 2 1)^2 ≤ b.room E₀ w₂ 15 12 e₂ ∧
      E₀*(e₂-e₁)^2*(820*801/800+12) ≤ (y 2 0 + y 2 1)^2
instance (a b : Num) (e₁ e₂ E₀ w₁ w₂ d₀ κ₀ : ℚ) (y : Fin 3 → Fin 2 → ℚ) :
    Decidable (OK a b e₁ e₂ E₀ w₁ w₂ d₀ κ₀ y) := by unfold OK; infer_instance
end Num

set_option maxHeartbeats 1000000 in
/-- **Cut certificates between two nodes.** -/
theorem HeldW.between {K : ℕ} {e₁ e₂ E₀ w₁ w₂ d₀ κ₀ : ℚ} {a b : Num} {r₁ r₂ : ℕ → ℝ}
    (A : RampCert 5 K 5 600 200 (e₁:ℝ) (a.E:ℝ) (a.d:ℝ) (a.c:ℝ) r₁) (X : HardCert A (a.c':ℝ))
    (ra : r₁ 0 = a.r0 ∧ r₁ 1 = a.r1)
    (B : RampCert 5 K 5 600 200 (e₂:ℝ) (b.E:ℝ) (b.d:ℝ) (b.c:ℝ) r₂) (Y : HardCert B (b.c':ℝ))
    (rb : r₂ 0 = b.r0 ∧ r₂ 1 = b.r1)
    (h15 : K ≤ 15) {y : Fin 3 → Fin 2 → ℚ} (ok : Num.OK a b e₁ e₂ E₀ w₁ w₂ d₀ κ₀ y)
    {e : ℝ} (he : 0 < e) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (ht : e = (1-t)*e₁+t*e₂) :
    HeldW e E₀ w₁ w₂ d₀ κ₀ := by
  subst ht
  obtain ⟨da, db, Ea, Eb, E0, ha, hb, ka, kb, yy, f1, f2, f3, g1, g2, g3, k1, k2, k3⟩ := ok
  have da : (0:ℝ) ≤ a.d := by exact_mod_cast da
  have db : (0:ℝ) ≤ b.d := by exact_mod_cast db
  have Ea : (E₀:ℝ) ≤ a.E := by exact_mod_cast Ea
  have Eb : (E₀:ℝ) ≤ b.E := by exact_mod_cast Eb
  have E0 : (0:ℝ) < E₀ := by exact_mod_cast E0
  have T : 0 ≤ 1-t := by linarith
  set D : ℝ := t*(1-t)*((e₂:ℝ)-e₁)^2*(1+1/(((600:ℕ):ℝ)+((200:ℕ):ℝ))) with hD
  have DD : D = t*(1-t)*(((e₂:ℝ)-e₁)^2*(801/800)) := by rw [hD]; push_cast; ring
  have D0 : 0 ≤ D := by rw [DD]; positivity
  have tt : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have D4 : 1007*D ≤ 253*((e₂:ℝ)-e₁)^2 := by
    rw [DD]; nlinarith [mul_le_mul_of_nonneg_right tt (sq_nonneg ((e₂:ℝ)-e₁))]
  have S : ∀ {q g w x₁ x₂ y₁ y₂ : ℝ}, x₁ = w*a.E - E₀*(((a.ww : ℚ):ℝ) + q*a.d - g*(e₁:ℝ)^2) →
      x₂ = w*b.E - E₀*(((b.ww : ℚ):ℝ) + q*b.d - g*(e₂:ℝ)^2) →
      y₁^2 ≤ x₁ → y₂^2 ≤ x₂ → E₀*((e₂:ℝ)-e₁)^2*((805+q)*801/800+g) ≤ (y₁+y₂)^2 →
      E₀*((1-t)*((a.ww : ℚ):ℝ) + t*((b.ww : ℚ):ℝ) + 805*D + q*((1-t)*a.d + t*b.d + D)
          - g*((1-t)*e₁+t*e₂)^2) ≤ w*((1-t)*a.E+t*b.E) := by
    intro q g w x₁ x₂ y₁ y₂ h1 h2 l1 l2 h
    have := quad_ok t0 t1 l1 l2 h
    rw [DD]; subst h1; subst h2
    linarith
  have wa : ((a.ww : ℚ):ℝ) = ww a.c a.d r₁ := by rw [Num.ww, ww, ra.1, ra.2]; push_cast; ring
  have wb : ((b.ww : ℚ):ℝ) = ww b.c b.d r₂ := by rw [Num.ww, ww, rb.1, rb.2]; push_cast; ring
  set E' : ℝ := (1-t)*a.E+t*b.E with hE'
  have EE : (E₀:ℝ) ≤ E' := by
    have := mul_le_mul_of_nonneg_left Ea T; have := mul_le_mul_of_nonneg_left Eb t0; linarith
  have E1 : 0 < E' := by linarith
  have W : ww ((1-t)*a.c+t*b.c+((5:ℕ):ℝ)*D) ((1-t)*a.d+t*b.d+D) (fun s => (1-t)*r₁ s+t*r₂ s+D)
      = (1-t)*((a.ww : ℚ):ℝ) + t*((b.ww : ℚ):ℝ) + 805*D := by
    rw [wa, wb, ww, ww, ww]; push_cast; ring
  have dd : 0 ≤ (1-t)*(a.d:ℝ)+t*b.d+D := by positivity
  have th : ∀ {x w : ℝ}, E₀*x ≤ w*E' → (E₀:ℝ)/E'*x ≤ w := fun h => by
    rw [div_mul_eq_mul_div, div_le_iff₀ E1]; exact h
  have rat : ∀ {x y : ℚ}, x ≤ y → (x:ℝ) ≤ y := fun h => by exact_mod_cast h
  have ha := rat ha; have hb := rat hb; have ka := rat ka; have kb := rat kb
  have f1 := rat f1
  have f2 := rat f2
  have f3 := rat f3
  have g1 := rat g1
  have g2 := rat g2; have g3 := rat g3; have k1 := rat k1; have k2 := rat k2; have k3 := rat k3
  push_cast at ha hb ka kb f1 f2 f3 g1 g2 g3 k1 k2 k3
  refine HeldW.of (A.mix B (by norm_num) (by norm_num) (by norm_num) t0 t1 (D := D)
      (le_of_eq hD.symm)) (X.mix Y (by norm_num) (by norm_num) (by norm_num) t0 t1 (D := D)
      (le_of_eq hD.symm)) (θ := E₀/E') h15 he E1.le dd (div_nonneg E0.le E1.le)
      ((div_le_one E1).2 EE)
    (div_mul_cancel₀ _ E1.ne').symm ?_ ?_ ?_ ?_ ?_
  · rw [W]; refine th ?_
    have := S (q := 835) (g := 0) (w :=
      w₁) rfl rfl (f1.trans (le_of_eq (by rw [Num.room]; push_cast; ring)))
        (f2.trans (le_of_eq (by rw [Num.room]; push_cast; ring))) (le_trans (le_of_eq (by ring)) f3)
    linarith
  · rw [W]; refine th ?_
    have := S (q := 814) (g := 12) (w := w₂+799*d₀) rfl rfl
        (g1.trans (le_of_eq (by rw [Num.room]; push_cast; ring)))
        (g2.trans (le_of_eq (by rw [Num.room]; push_cast; ring))) (le_trans (le_of_eq (by ring)) g3)
    linarith
  · rw [W]; refine th ?_
    have := S (q := 15) (g := 12) (w :=
      w₂) rfl rfl (k1.trans (le_of_eq (by rw [Num.room]; push_cast; ring)))
        (k2.trans (le_of_eq (by rw [Num.room]; push_cast; ring))) (le_trans (le_of_eq (by ring)) k3)
    linarith
  · rw [W]
    have := mul_le_mul_of_nonneg_left ha T; have := mul_le_mul_of_nonneg_left hb t0
    push_cast; linarith
  · have h1 := mul_le_mul_of_nonneg_left ka T; have h2 := mul_le_mul_of_nonneg_left kb t0
    push_cast; linarith

/-- The numbers of a noise certificate as rationals; `s` is the sum of the three constants. -/
structure NumN where
  (ν δ : ℚ)
  k : Fin 3 → ℚ
/-- The conditions on two neighboring nodes; `y` are roots from below. -/
def NumN.OK (a b : NumN) (e₁ e₂ : ℚ) (y : Fin 3 → Fin 2 → ℚ) : Prop :=
  0 ≤ a.ν ∧ 0 ≤ b.ν ∧ 0 ≤ a.δ ∧ 0 ≤ b.δ ∧ 0 ≤ a.k 0+a.k 1+a.k 2 ∧ 0 ≤ b.k 0+b.k 1+b.k 2 ∧
  (y 0 0)^2 ≤ nuq - a.ν ∧ (y 0 1)^2 ≤ nuq - b.ν ∧ 24*(e₂-e₁)^2 ≤ (y 0 0 + y 0 1)^2 ∧
  (y 1 0)^2 ≤ nuq + dnu - (a.ν + a.δ) ∧ (y 1 1)^2 ≤ nuq + dnu - (b.ν + b.δ) ∧
      24*(e₂-e₁)^2 ≤ (y 1 0 + y 1 1)^2 ∧
  (y 2 0)^2 ≤ cQ - (a.k 0+a.k 1+a.k 2+9*a.ν) ∧ (y 2 1)^2 ≤ cQ - (b.k 0+b.k 1+b.k 2+9*b.ν) ∧
      432*(e₂-e₁)^2 ≤ (y 2 0 + y 2 1)^2
instance (a b : NumN) (e₁ e₂ : ℚ) (y : Fin 3 → Fin 2 → ℚ) : Decidable (NumN.OK a b e₁ e₂ y) := by
  unfold NumN.OK; infer_instance

set_option maxHeartbeats 1000000 in
/-- **Noise certificates between two nodes.** -/
theorem HeldN.between {K p : ℕ} {e₁ e₂ : ℚ} {a b : NumN}
    (A : NoiseCert 4 K 9 13 p (e₁:ℝ) 24 (a.ν:ℝ) (a.δ:ℝ) ((a.k 0:ℚ):ℝ) ((a.k 1:ℚ):ℝ) ((a.k 2:ℚ):ℝ))
    (B : NoiseCert 4 K 9 13 p (e₂:ℝ) 24 (b.ν:ℝ) (b.δ:ℝ) ((b.k 0:ℚ):ℝ) ((b.k 1:ℚ):ℝ) ((b.k 2:ℚ):ℝ))
    (hK : K ≤ 40) {y : Fin 3 → Fin 2 → ℚ} (ok : NumN.OK a b e₁ e₂ y)
    {e : ℝ} (he : 0 < e) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (ht : e = (1-t)*e₁+t*e₂) :
    HeldN e he := by
  subst ht
  obtain ⟨a1, b1, a2, b2, a3, b3, f1, f2, f3, g1, g2, g3, k1, k2, k3⟩ := ok
  have rat : ∀ {x y : ℚ}, x ≤ y → (x:ℝ) ≤ y := fun h => by exact_mod_cast h
  have a1 := rat a1
  have b1 := rat b1; have a2 := rat a2; have b2 := rat b2; have a3 := rat a3; have b3 := rat b3
  have f1 := rat f1
  have f2 := rat f2
  have f3 := rat f3
  have g1 := rat g1
  have g2 := rat g2; have g3 := rat g3; have k1 := rat k1; have k2 := rat k2; have k3 := rat k3
  push_cast at a1 b1 a2 b2 a3 b3 f1 f2 f3 g1 g2 g3 k1 k2 k3
  have T : 0 ≤ 1-t := by linarith
  set D : ℝ := 24*(t*(1-t)*((e₂:ℝ)-e₁)^2) with hD
  have D0 : 0 ≤ D := by positivity
  have C24 : ((CQ:ℚ):ℝ) = 24 := by rw [CQ]; norm_num
  have q1 := quad_ok t0 t1 f1 f2 f3
  have q2 := quad_ok t0 t1 g1 g2 g3
  have q3 := quad_ok t0 t1 k1 k2 k3
  have M := NoiseCert.mix (k₁ := fun i => ((a.k i:ℚ):ℝ)) (k₂ := fun i => ((b.k i:ℚ):ℝ)) A B t0 t1
      (by norm_num) (D := D) le_rfl
  rw [← C24] at M
  refine HeldN.of M hK he (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · have := mul_nonneg T a3; have := mul_nonneg t0 b3
    push_cast; linarith
  · linarith
  · linarith
  · push_cast; linarith

end
end Theory.KitaevGap
