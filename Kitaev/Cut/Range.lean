import Kitaev.Cut.Held
import Kitaev.Cut.Pad
import Kitaev.Cut.RawN

/-! Certificates at a few couplings give what the tables need at every coupling between them. All conditions are
inequalities between rational numbers. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut
open Window Cert
noncomputable section

/-- The average of two margins covers a loss `L t (1-t)`. -/
theorem quad {A B L t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (h : 0 ≤ A ∧ 0 ≤ B ∧ (L ≤ A+B ∨ (L-A-B)^2 ≤ 4*(A*B))) : L*(t*(1-t)) ≤ (1-t)*A + t*B := by
  obtain ⟨A0, B0, h⟩ := h
  have u0 : 0 ≤ 1-t := by linarith
  have s : 0 ≤ t*(1-t) := mul_nonneg t0 u0
  have a : 0 ≤ A*(1-t)^2 := mul_nonneg A0 (sq_nonneg _)
  have b : 0 ≤ B*t^2 := mul_nonneg B0 (sq_nonneg _)
  have k : (L-A-B)*(t*(1-t)) ≤ A*(1-t)^2 + B*t^2 := by
    rcases h with h | h
    · nlinarith
    · refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by linarith))
      have := mul_le_mul_of_nonneg_right h (sq_nonneg (t*(1-t)))
      nlinarith [sq_nonneg (A*(1-t)^2 - B*t^2)]
  linarith [show (1-t)*A + t*B = A*(1-t)^2 + B*t^2 + (A+B)*(t*(1-t)) by ring, show L*(t*(1-t)) = (L-A-B)*(t*(1-t)) + (A+B)*(t*(1-t)) by ring]

/-! ### The cut certificate -/

/-- The constants of a cut certificate. -/
structure NumW where
  (e E d c q : ℚ)
  dr : ℕ → ℚ

/-- There is a cut certificate with these constants. -/
def NodeW (n : NumW) : Prop := ∃ C : RampCert 5 40 5 600 200 (n.e:ℝ) n.E n.d n.c (fun s => (n.dr s:ℝ)), Nonempty (HardCert C n.q)

def _root_.Theory.KitaevCut.Cert.RawW.num (r : RawW) : NumW :=
  ⟨(r.u:ℚ)/(4*r.q), r.E/2^44, r.d0/2^44, r.c/2^44, r.c'/2^44, fun s => r.dr s/2^44⟩

theorem NodeW.of {r : RawW} (G : r.Good) (h : r.K ≤ 40) : NodeW r.num := by
  have e1 : ((r.num.e : ℚ):ℝ) = r.ε := by simp only [RawW.num, RawW.ε]; push_cast; rfl
  have e2 : ((r.num.E : ℚ):ℝ) = r.E/2^44 := by simp only [RawW.num]; push_cast; rfl
  have e3 : ((r.num.d : ℚ):ℝ) = r.d0/2^44 := by simp only [RawW.num]; push_cast; rfl
  have e4 : ((r.num.c : ℚ):ℝ) = r.c/2^44 := by simp only [RawW.num]; push_cast; rfl
  have e5 : ((r.num.q : ℚ):ℝ) = r.c'/2^44 := by simp only [RawW.num]; push_cast; rfl
  have e6 : (fun s => ((r.num.dr s : ℚ):ℝ)) = fun s => (r.dr s:ℝ)/2^44 := by funext s; simp only [RawW.num]; push_cast; rfl
  rw [NodeW, e1, e2, e3, e4, e5, e6]
  exact ⟨(RawW.small G).ramp.pad G.K5 h, ⟨(RawW.small G).hardC.pad G.K5 h⟩⟩

/-! The constants behind the tables, those of the certificate at `31/500`. -/
def E₀ : ℚ := 10614283303665/17592186044416
def d₀ : ℚ := 1402378945/17592186044416
def w₀ : ℚ := 3804338459275/35184372088832
def w₁ : ℚ := w₀ + 886*d₀
def w₂ : ℚ := w₀ + 41*d₀ - 12*(31/500)^2

namespace NumW
variable (n : NumW)
def w : ℚ := n.c + (n.d*599/2 + n.dr 0*601/2 + (n.d*199/2 + n.dr 1*201/2))
def m1 : ℚ := w₁ - (n.w + 886*n.d)
def m2 : ℚ := w₂ + 799*d₀ - (n.w + 840*n.d - 12*n.e^2)
def m3 : ℚ := w₂ - (n.w + 41*n.d - 12*n.e^2)
def m4 : ℚ := -n.q - 1000*n.d - 1/1000
def m5 : ℚ := n.w - n.q - n.E - 5*n.d - 12*n.e^2
end NumW

def quadOK (A B L : ℚ) : Prop := 0 ≤ A ∧ 0 ≤ B ∧ (L ≤ A+B ∨ (L-A-B)^2 ≤ 4*(A*B))
instance (A B L : ℚ) : Decidable (quadOK A B L) := by unfold quadOK; infer_instance
theorem quadOK.real {A B L : ℚ} (h : quadOK A B L) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : (L:ℝ)*(t*(1-t)) ≤ (1-t)*A + t*B := by
  obtain ⟨h1, h2, h3⟩ := h
  refine quad t0 t1 ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩
  rcases h3 with h3 | h3
  · left; exact_mod_cast h3
  · right; exact_mod_cast h3

/-- Neighbouring certificates are close enough. -/
def PairW (a b : NumW) : Prop :=
  (b.e < a.e ∧ 0 ≤ a.E ∧ 0 ≤ b.E ∧ 0 ≤ a.d ∧ 0 ≤ b.d ∧ 0 ≤ a.m5 ∧ 0 ≤ b.m5) ∧
  (quadOK a.m1 b.m1 (1691*(801/800)*(b.e-a.e)^2) ∧ quadOK (a.E-E₀+a.m1) (b.E-E₀+b.m1) (1691*(801/800)*(b.e-a.e)^2)) ∧
  (quadOK a.m2 b.m2 ((1645*(801/800)+12)*(b.e-a.e)^2) ∧ quadOK (a.E-E₀+a.m2) (b.E-E₀+b.m2) ((1645*(801/800)+12)*(b.e-a.e)^2)) ∧
  (quadOK a.m3 b.m3 ((846*(801/800)+12)*(b.e-a.e)^2) ∧ quadOK (a.E-E₀+a.m3) (b.E-E₀+b.m3) ((846*(801/800)+12)*(b.e-a.e)^2)) ∧
  quadOK a.m4 b.m4 (1007*(801/800)*(b.e-a.e)^2)
instance (a b : NumW) : Decidable (PairW a b) := by unfold PairW; infer_instance

/-- The weight of the second certificate. -/
theorem weight {a b e : ℝ} (h : b < a) (h1 : b ≤ e) (h2 : e ≤ a) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*a + t*b = e := by
  have : 0 < a-b := by linarith
  refine ⟨(a-e)/(a-b), div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith), ?_⟩
  field_simp; ring

set_option maxHeartbeats 1600000 in
theorem NodeW.between {a b : NumW} (A : NodeW a) (B : NodeW b) (h : PairW a b) {e : ℝ} (he : 0 < e) (h1 : (b.e:ℝ) ≤ e) (h2 : e ≤ a.e) :
    HeldW e E₀ w₁ w₂ d₀ := by
  obtain ⟨⟨k0, k1, k2, k3, k4, k5, k6⟩, ⟨q1, q2⟩, ⟨q3, q4⟩, ⟨q5, q6⟩, q7⟩ := h
  obtain ⟨t, t0, t1, rfl⟩ := weight (by exact_mod_cast k0 : (b.e:ℝ) < a.e) h1 h2
  obtain ⟨CA, ⟨XA⟩⟩ := A
  obtain ⟨CB, ⟨XB⟩⟩ := B
  have u0 : 0 ≤ 1-t := by linarith
  have s : 0 ≤ t*(1-t) := mul_nonneg t0 u0
  have q1 := q1.real t0 t1
  have q2 := q2.real t0 t1
  have q3 := q3.real t0 t1
  have q4 := q4.real t0 t1
  have q5 := q5.real t0 t1
  have q6 := q6.real t0 t1
  have q7 := q7.real t0 t1
  have k1 : (0:ℝ) ≤ a.E := by exact_mod_cast k1
  have k2 : (0:ℝ) ≤ b.E := by exact_mod_cast k2
  have k3 : (0:ℝ) ≤ a.d := by exact_mod_cast k3
  have k4 : (0:ℝ) ≤ b.d := by exact_mod_cast k4
  have k5 : (0:ℝ) ≤ a.m5 := by exact_mod_cast k5
  have k6 : (0:ℝ) ≤ b.m5 := by exact_mod_cast k6
  have g0 : (0:ℝ) ≤ t*(1-t)*((b.e:ℝ)-a.e)^2 := mul_nonneg s (sq_nonneg _)
  have k7 := add_nonneg (mul_nonneg u0 k5) (mul_nonneg t0 k6)
  simp only [NumW.m1, NumW.m2, NumW.m3, NumW.m4, NumW.m5, NumW.w] at q1 q2 q3 q4 q5 q6 q7 k7
  push_cast at q1 q2 q3 q4 q5 q6 q7 k7
  refine HeldW.of (CA.mix CB (by norm_num) (by norm_num) (by norm_num) t0 t1 (D := t*(1-t)*((b.e:ℝ)-a.e)^2*(801/800)) (by norm_num))
    (XA.mix XB (by norm_num) (by norm_num) (by norm_num) t0 t1 (by norm_num)) (by norm_num) le_rfl he (add_nonneg (mul_nonneg u0 k1) (mul_nonneg t0 k2))
    (add_nonneg (add_nonneg (mul_nonneg u0 k3) (mul_nonneg t0 k4)) (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals (try simp only [ww]); push_cast; linarith

/-! ### The noise certificate -/

/-- The constants of a noise certificate. -/
structure NumN where
  (e n m c0 c1 c2 : ℚ)

/-- There is a noise certificate with these constants. -/
def NodeN (z : NumN) : Prop := Nonempty (NoiseCert 3 1 4 39 9 12 2 (z.e:ℝ) CQ z.n z.m z.c0 z.c1 z.c2)

def _root_.Theory.KitaevCut.Cert.RawN.num (r : RawN) : NumN := ⟨(r.u:ℚ)/r.D, r.νq/2^44, r.dν/2^44, r.νq/2^44, r.c1/2^44, r.c2/2^44⟩

theorem NodeN.of {r : RawN} (G : r.Good) (h : r.K ≤ 39) (hC : (r.C:ℚ)/2^44 = CQ) : NodeN r.num := by
  have e1 : ((r.num.e : ℚ):ℝ) = r.ε := by simp only [RawN.num, RawN.ε]; push_cast; rfl
  have e2 : ((r.num.n : ℚ):ℝ) = r.νq/2^44 := by simp only [RawN.num]; push_cast; rfl
  have e3 : ((r.num.m : ℚ):ℝ) = r.dν/2^44 := by simp only [RawN.num]; push_cast; rfl
  have e4 : ((r.num.c0 : ℚ):ℝ) = r.νq/2^44 := by simp only [RawN.num]; push_cast; rfl
  have e5 : ((r.num.c1 : ℚ):ℝ) = r.c1/2^44 := by simp only [RawN.num]; push_cast; rfl
  have e6 : ((r.num.c2 : ℚ):ℝ) = r.c2/2^44 := by simp only [RawN.num]; push_cast; rfl
  have e7 : ((CQ : ℚ):ℝ) = r.C/2^44 := by rw [← hC]; push_cast; rfl
  rw [NodeN, e1, e2, e3, e4, e5, e6, e7]
  exact ⟨(RawN.small G).cert.pad h⟩

namespace NumN
variable (z : NumN)
def m1 : ℚ := nuq - z.n
def m2 : ℚ := nuq + dnu - (z.n + z.m)
def m3 : ℚ := cQ - (z.c0 + z.c1 + z.c2 + 9*z.n)
end NumN

def PairN (a b : NumN) : Prop :=
  (b.e < a.e ∧ 0 ≤ a.n ∧ 0 ≤ b.n ∧ 0 ≤ a.m ∧ 0 ≤ b.m ∧ 0 ≤ a.c0+a.c1+a.c2 ∧ 0 ≤ b.c0+b.c1+b.c2) ∧
  quadOK a.m1 b.m1 (CQ*(b.e-a.e)^2) ∧ quadOK a.m2 b.m2 (CQ*(b.e-a.e)^2) ∧ quadOK a.m3 b.m3 (18*CQ*(b.e-a.e)^2)
instance (a b : NumN) : Decidable (PairN a b) := by unfold PairN; infer_instance

theorem NodeN.between {a b : NumN} (A : NodeN a) (B : NodeN b) (h : PairN a b) {e : ℝ} (he : 0 < e) (h1 : (b.e:ℝ) ≤ e) (h2 : e ≤ a.e) : HeldN e he := by
  obtain ⟨⟨k0, k1, k2, k3, k4, k5, k6⟩, q1, q2, q3⟩ := h
  obtain ⟨t, t0, t1, rfl⟩ := weight (by exact_mod_cast k0 : (b.e:ℝ) < a.e) h1 h2
  obtain ⟨A⟩ := A
  obtain ⟨B⟩ := B
  have u0 : 0 ≤ 1-t := by linarith
  have s : 0 ≤ t*(1-t) := mul_nonneg t0 u0
  have q1 := q1.real t0 t1
  have q2 := q2.real t0 t1
  have q3 := q3.real t0 t1
  have k1 : (0:ℝ) ≤ a.n := by exact_mod_cast k1
  have k2 : (0:ℝ) ≤ b.n := by exact_mod_cast k2
  have k3 : (0:ℝ) ≤ a.m := by exact_mod_cast k3
  have k4 : (0:ℝ) ≤ b.m := by exact_mod_cast k4
  have k5 : (0:ℝ) ≤ a.c0+a.c1+a.c2 := by exact_mod_cast k5
  have k6 : (0:ℝ) ≤ b.c0+b.c1+b.c2 := by exact_mod_cast k6
  have g0 : (0:ℝ) ≤ CQ*(t*(1-t)*((b.e:ℝ)-a.e)^2) := mul_nonneg CQ0 (mul_nonneg s (sq_nonneg _))
  have k7 := add_nonneg (mul_nonneg u0 k5) (mul_nonneg t0 k6)
  simp only [NumN.m1, NumN.m2, NumN.m3] at q1 q2 q3
  push_cast at q1 q2 q3
  have A' : NoiseCert 3 1 4 39 9 12 2 (a.e:ℝ) CQ a.n a.m ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 0) ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 1) ((![a.c0, a.c1, a.c2] : Fin 3 → ℝ) 2) := A
  have B' : NoiseCert 3 1 4 39 9 12 2 (b.e:ℝ) CQ b.n b.m ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 0) ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 1) ((![b.c0, b.c1, b.c2] : Fin 3 → ℝ) 2) := B
  refine HeldN.of (NoiseCert.mix (D := CQ*(t*(1-t)*((b.e:ℝ)-a.e)^2)) A' B' t0 t1 CQ0 le_rfl) le_rfl he
    (add_nonneg (add_nonneg (mul_nonneg u0 k1) (mul_nonneg t0 k2)) g0) (add_nonneg (mul_nonneg u0 k3) (mul_nonneg t0 k4)) ?_ ?_ ?_ ?_
  all_goals (try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]); push_cast; linarith

end
end Theory.KitaevCut
