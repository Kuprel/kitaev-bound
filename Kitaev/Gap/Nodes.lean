import Kitaev.Gap.Between
import Kitaev.Gap.LRawW
import Kitaev.Gap.LCertN

/-! Two neighboring certificates from the kernel tests give what the tables use at every coupling
between them. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.LCert
open Window

noncomputable section

/-- The numbers and the coupling of a raw energy certificate. -/
def RawW.num (r : RawW) : Num :=
  ⟨r.E/2^44, r.c/2^44, r.d0/2^44, r.dr 0/2^44, r.dr 1/2^44, r.c'/2^44⟩
def RawW.e (r : RawW) : ℚ := r.u/r.D
/-- The numbers and the coupling of a raw noise certificate. -/
def RawN.num (r : RawN) : NumN :=
  ⟨r.νq/2^44, r.dν/2^44, fun i => if i = 0 then r.c0/2^44 else if i
    = 1 then r.c1/2^44 else r.c2/2^44⟩
def RawN.e (r : RawN) : ℚ := r.u/r.D

/-- A coupling between two others as an average. -/
theorem avg {a b e : ℝ} (h : a < b) (h1 : a ≤ e) (h2 : e ≤ b) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ e = (1-t)*a+t*b := by
  have p : 0 < b-a := sub_pos.2 h
  refine ⟨(e-a)/(b-a), div_nonneg (by linarith) p.le, (div_le_one p).2 (by linarith), ?_⟩
  field_simp; ring

theorem heldW {K₁ K₂ : ℕ} {e₁ e₂ E₀ w₁ w₂ d₀ κ₀ : ℚ} {a b : Num}
    {x₁ E₁ d₁ c₁ c₁' x₂ E₂ d₂ c₂ c₂' : ℝ} {r₁ r₂ : ℕ → ℝ}
    (A : RampCert 5 K₁ 5 600 200 x₁ E₁ d₁ c₁ r₁) (X : HardCert A c₁')
    (B : RampCert 5 K₂ 5 600 200 x₂ E₂ d₂ c₂ r₂) (Y : HardCert B c₂')
    (k₁ : K₁ = 15) (k₂ : K₂ = 15) (h₁ : x₁ = e₁ ∧ E₁ = a.E ∧ d₁ = a.d ∧ c₁ = a.c ∧ c₁' = a.c' ∧
    r₁ 0 = a.r0 ∧ r₁ 1 = a.r1)
    (h₂ : x₂ = e₂ ∧ E₂ = b.E ∧ d₂ = b.d ∧ c₂ = b.c ∧ c₂' = b.c' ∧ r₂ 0 = b.r0 ∧ r₂ 1 = b.r1)
    {y : Fin 3 → Fin 2 → ℚ} (h : e₁ < e₂) (ok : Num.OK a b e₁ e₂ E₀ w₁ w₂ d₀ κ₀ y) {e : ℝ}
    (he : 0 < e) (l1 : (e₁:ℝ) ≤ e) (l2 : e ≤ (e₂:ℝ)) : HeldW e E₀ w₁ w₂ d₀ κ₀ := by
  subst k₁; subst k₂
  obtain ⟨rfl, rfl, rfl, rfl, rfl, ra⟩ := h₁
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rb⟩ := h₂
  obtain ⟨t, t0, t1, ht⟩ := avg (by exact_mod_cast h) l1 l2
  exact HeldW.between A X ra B Y rb le_rfl ok he t0 t1 ht

theorem RawW.num_eq (r : RawW) :
    r.ε = (r.e:ℝ) ∧ (r.E:ℝ)/2^44 = (r.num.E:ℝ) ∧ (r.d0:ℝ)/2^44 = (r.num.d:ℝ) ∧
    (r.c:ℝ)/2^44 = (r.num.c:ℝ) ∧ (r.c':ℝ)/2^44 = (r.num.c':ℝ) ∧
    (r.dr 0:ℝ)/2^44 = (r.num.r0:ℝ) ∧ (r.dr 1:ℝ)/2^44 = (r.num.r1:ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [RawW.ε, RawW.e, RawW.num] <;> push_cast <;> rfl

/-- **Energy certificates at every coupling between two nodes.** -/
theorem RawW.Good.between {r s : RawW} (G : r.Good) (H : s.Good) (k₁ : r.K = 15) (k₂ : s.K = 15)
    {E₀ w₁ w₂ d₀ κ₀ : ℚ} {y : Fin 3 → Fin 2 → ℚ}
    (ok : r.e < s.e ∧ Num.OK r.num s.num r.e s.e E₀ w₁ w₂ d₀ κ₀ y) {e : ℝ} (he : 0 < e)
    (l1 : (r.e:ℝ) ≤ e) (l2 : e ≤ (s.e:ℝ)) : HeldW e E₀ w₁ w₂ d₀ κ₀ :=
  heldW G.small.ramp G.small.hardC H.small.ramp H.small.hardC k₁ k₂ r.num_eq s.num_eq ok.1 ok.2 he
      l1 l2

theorem heldN {K₁ K₂ : ℕ} {e₁ e₂ : ℚ} {a b : NumN} {x₁ ν₁ δ₁ c₁ c₁' c₁'' x₂ ν₂ δ₂ c₂ c₂' c₂'' : ℝ}
    (A : NoiseCert 4 K₁ 9 13 2 x₁ 24 ν₁ δ₁ c₁ c₁' c₁'') (B : NoiseCert 4 K₂ 9 13 2 x₂ 24 ν₂ δ₂ c₂
    c₂' c₂'')
    (k₁ : K₁ = 24) (k₂ : K₂ = 24) (h₁ : x₁ = e₁ ∧ ν₁ = a.ν ∧ δ₁ = a.δ ∧ c₁ = ((a.k 0:ℚ):ℝ) ∧
    c₁' = ((a.k 1:ℚ):ℝ) ∧ c₁'' = ((a.k 2:ℚ):ℝ))
    (h₂ : x₂ = e₂ ∧ ν₂ = b.ν ∧ δ₂ = b.δ ∧ c₂ = ((b.k 0:ℚ):ℝ) ∧ c₂' = ((b.k 1:ℚ):ℝ) ∧
    c₂'' = ((b.k 2:ℚ):ℝ))
    {y : Fin 3 → Fin 2 → ℚ} (h : e₁ < e₂) (ok : NumN.OK a b e₁ e₂ y) {e : ℝ} (he : 0 < e)
    (l1 : (e₁:ℝ) ≤ e) (l2 : e ≤ (e₂:ℝ)) : HeldN e he := by
  subst k₁; subst k₂
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h₁
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h₂
  obtain ⟨t, t0, t1, ht⟩ := avg (by exact_mod_cast h) l1 l2
  exact HeldN.between A B (by norm_num) ok he t0 t1 ht

theorem RawN.num_eq (r : RawN) :
    r.ε = (r.e:ℝ) ∧ (r.νq:ℝ)/2^44 = (r.num.ν:ℝ) ∧ (r.dν:ℝ)/2^44 = (r.num.δ:ℝ) ∧
    (r.c0:ℝ)/2^44 = ((r.num.k 0:ℚ):ℝ) ∧
    (r.c1:ℝ)/2^44 = ((r.num.k 1:ℚ):ℝ) ∧ (r.c2:ℝ)/2^44 = ((r.num.k 2:ℚ):ℝ) := by
  have h1 : r.num.k 0 = r.c0/2^44 := by simp [RawN.num]
  have h2 : r.num.k 1 = r.c1/2^44 := by simp [RawN.num]
  have h3 : r.num.k 2 = r.c2/2^44 := by simp [RawN.num]
  rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [RawN.ε, RawN.e]; push_cast; rfl
  · simp only [RawN.num]; push_cast; rfl
  · simp only [RawN.num]; push_cast; rfl
  all_goals push_cast; rfl

/-- **Noise certificates at every coupling between two nodes.** -/
theorem RawN.Good.between {r s : RawN} (G : r.Good) (H : s.Good) (k₁ : r.K = 24) (k₂ : s.K = 24)
    {y : Fin 3 → Fin 2 → ℚ}
    (ok : r.e < s.e ∧ NumN.OK r.num s.num r.e s.e y) {e : ℝ} (he : 0 < e) (l1 : (r.e:ℝ) ≤ e)
    (l2 : e ≤ (s.e:ℝ)) : HeldN e he :=
  heldN G.cert H.cert k₁ k₂ r.num_eq s.num_eq ok.1 ok.2 he l1 l2

end
end Theory.KitaevGap.LCert
