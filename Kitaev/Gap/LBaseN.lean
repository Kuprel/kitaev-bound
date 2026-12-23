import Kitaev.Gap.LTouch

/-! The kernel terms of the soft ends and of the closings of the noise certificate. Windows: `s + 2
α + 64 t` (seven spins),
`s + 2 α` (six or eight spins). -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.LCert
open Finset KitaevCut KitaevCut.Cert KitaevGap.Window
open KitaevCut.Block (Code)
open KitaevCut.Window (Mat Psd one lft rgt sgnb lfts low_div)

/-- Five spins, all but the first of six. -/
def tR5 (c : ℤ) (u a : ℕ) (A : Code) : Tm := .pl (fun _ => c) (Int.natAbs c) 8 u a A
  (fun α => Nat.add (Nat.mul (Nat.add (Nat.mul 2 (Nat.mod α 2)) (Nat.div α 16)) 8)
      (Nat.mod (Nat.div α 2) 8)) 2 (fun α => Nat.add (Nat.mod α 2) (Nat.mul 16 (Nat.div α 16)))
/-- The last five of seven spins, last spin `t`. -/
def tS2 (c : ℤ) (u a : ℕ) (A : Code) (t : ℕ) : Tm := .pl (fun _ => c) (Int.natAbs c) 8 u a A
  (fun α => Nat.add (Nat.mul (Nat.add (Nat.mul 2 (Nat.mod (Nat.div α 2) 2)) t) 8) (Nat.div α 4)) 4
      (fun α => Nat.mod α 4)
/-- The spins 2, 3, 4 of seven. -/
def tM3 (c : ℤ) (u a : ℕ) (A : Code) : Tm := .pl (fun _ => c) (Int.natAbs c) 8 u a A
  (fun α => Nat.mod (Nat.div α 2) 8) 2 (fun α => Nat.add (Nat.mod α 2) (Nat.mul 16 (Nat.div α 16)))
/-- The same with the sign of the first bond. -/
def tG3 (c : ℤ) (u a : ℕ) (A : Code) (s : ℕ) :
    Tm :=
  .pl (fun α => Int.mul c (Int.mul (sg (Nat.add s (Nat.mul 2 α)) 0)
    (sg (Nat.add s (Nat.mul 2 α)) 1))) (Int.natAbs c) 8 u a A
  (fun α => Nat.mod (Nat.div α 2) 8) 2 (fun α => Nat.add (Nat.mod α 2) (Nat.mul 16 (Nat.div α 16)))
/-- The spins 3, …, 6 of eight, times the flip of the spin 7. -/
def tRJ (c : ℤ) (u a : ℕ) (A : Code) : Tm := .pl (fun _ => c) (Int.natAbs c) 4 u a A
  (fun α =>
      Nat.add (Nat.mul (Nat.add (Nat.mul 2 (Nat.mod (Nat.div α 4) 2)) (Nat.mod (Nat.div α 32) 2)) 4)
      (Nat.mod (Nat.div α 8) 4)) 8
  (fun α => Nat.add (Nat.mod α 8) (Nat.mul 32 (Nat.xor (Nat.div α 32) 2)))
def tRR (c : ℤ) (u a : ℕ) (A : Code) : Tm := .pl (fun _ => c) (Int.natAbs c) 4 u a A
  (fun α =>
      Nat.add (Nat.mul (Nat.add (Nat.mul 2 (Nat.mod (Nat.div α 4) 2)) (Nat.mod (Nat.div α 32) 2)) 4)
      (Nat.mod (Nat.div α 8) 4)) 8
  (fun α => Nat.add (Nat.mod α 8) (Nat.mul 32 (Nat.div α 32)))

section
variable {s t α β w : ℕ} (u a B : ℕ) (A : Code)

theorem bl3 (M : Mat) (x y : ℕ) :
    bl 3 M x y = if x%2 = y%2 ∧ x/16 = y/16 then M ((2*(x%2)+x/16)*8+x/2%8) (y/2%8) else 0 := rfl
theorem bl2 (M : Mat) (x y : ℕ) :
    bl 2 M x y = if x%2 = y%2 ∧ x/8 = y/8 then M ((2*(x%2)+x/8)*4+x/2%4) (y/2%4) else 0 := rfl

theorem tR5_sem (hs : s < 2) (hβ : β < 32) (c : ℤ) :
    ((tR5 c u a A).sem w α β : ℝ) = c * 2^B * lft (bl 3 (mk u a B A)) (s+2*α) (s+2*β) := by
  have := pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := 8)
      (A := A) (f := fun α => (2*(α%2)+α/16)*8+α/2%8)
    (s := 2) (o := fun α => α%2+16*(α/16)) (P := α%2 = β%2 ∧ α/16 = β/16) (r := β/2%8)
        (fun _ => by omega) fun q hq => by constructor <;> intro h <;> omega
  have l : lft (bl 3 (mk u a B A)) (s+2*α) (s+2*β) = bl 3 (mk u a B A) α β := by
    rw [lft, if_pos (show (s+2*α)%2 = (s+2*β)%2 by omega), show (s+2*α)/2 = α by omega,
        show (s+2*β)/2 = β by omega]
  rw [l, bl3]; exact this

theorem wd4 (s t α : ℕ) : wd 4 s t α = s+2*α+64*t := rfl

theorem tS2_sem (hs : s < 2) (hα : α < 32) (hβ : β < 32) (c : ℤ) :
    ((tS2 c u a A t).sem w α β : ℝ) = c * 2^B * lfts 2 (bl 3 (mk u a B A)) (wd 4 s t α) (wd 4 s t β)
    := by
  have := pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := 8)
      (A := A) (f := fun α => (2*(α/2%2)+t)*8+α/4)
    (s := 4) (o := fun α => α%4) (P := α%4 = β%4) (r := β/4) (fun _ => by omega) fun q hq => by
      constructor <;> intro h <;> omega
  refine this.trans ?_
  have p : ∀ α < 32, (s+2*α+64*t)%2^2 = s+2*(α%2) ∧ (s+2*α+64*t)/2^2 = α/2+16*t := fun α hα => by
    omega
  rw [lfts, wd4, wd4, (p α hα).1, (p α hα).2, (p β hβ).1, (p β hβ).2, bl3,
    show (α/2+16*t)%2 = α/2%2 by omega, show (β/2+16*t)%2 = β/2%2 by omega,
    show (α/2+16*t)/16 = t by omega, show (β/2+16*t)/16 = t by omega,
    show (α/2+16*t)/2%8 = α/4 by omega, show (β/2+16*t)/2%8 = β/4 by omega]
  by_cases h : α%4 = β%4
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg h]
    by_cases h2 : s+2*(α%2) = s+2*(β%2)
    · rw [if_pos h2, if_neg (by omega)]
    · rw [if_neg h2]

/-- Three spins inside seven. -/
theorem mid3 (hs : s < 2) (hα : α < 32) (hβ : β < 32) (M : Mat) :
    rgt 5 (lfts 2 M) (wd 4 s t α) (wd 4 s t β) =
    if α%2 = β%2 ∧ α/16 = β/16 then M (α/2%8) (β/2%8) else 0 := by
  have p : ∀ α < 32, (s+2*α+64*t)%2^5 = s+2*(α%16) ∧ (s+2*α+64*t)/2^5 = α/16+2*t ∧
      (s+2*(α%16))%2^2 = s+2*(α%2) ∧ (s+2*(α%16))/2^2 = α/2%8 := fun α hα => by omega
  rw [rgt, wd4, wd4, (p α hα).1, (p α hα).2.1, (p β hβ).1, (p β hβ).2.1, lfts, (p α hα).2.2.1,
      (p α hα).2.2.2, (p β hβ).2.2.1, (p β hβ).2.2.2]
  by_cases h : α%2 = β%2 ∧ α/16 = β/16
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg h]
    by_cases h1 : α/16+2*t = β/16+2*t
    · rw [if_pos h1, if_neg (by omega)]
    · rw [if_neg h1]
theorem tM3_ix (hα : α < 32) (hβ : β < 32) (hs : s < 2) (c : ℤ) :
    ((tM3 c u a A).sem w α β : ℝ) = c * 2^B * rgt 5 (lfts 2 (mk u a B A)) (wd 4 s t α) (wd 4 s t β)
    := by
  have := pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := 8)
      (A := A) (f := fun α => α/2%8)
    (s := 2) (o := fun α => α%2+16*(α/16)) (P := α%2 = β%2 ∧ α/16 = β/16) (r := β/2%8)
        (fun _ => by omega) fun q hq => by constructor <;> intro h <;> omega
  exact this.trans (by rw [mid3 hs hα hβ])

theorem tM3_sem {uy ay : ℕ} {Y : Code} (hY : ∀ i < 8, ∀ j < 8, iM uy ay Y i j = ∑ z ∈ range 8,
    iM u a A z i * iM u a A z j)
    (hs : s < 2) (hα : α < 32) (hβ : β < 32) (c : ℤ) :
    ((tM3 c uy ay Y).sem w α β : ℝ) = c * (2^B*2^B) * rgt 5 (lfts 2 (sq3 (mk u a B A))) (wd 4 s t α)
    (wd 4 s t β) := by
  rw [tM3_ix uy ay (2*B) Y hα hβ hs (t := t) c, mid3 hs hα hβ, mid3 hs hα hβ]
  have := congrArg (Int.cast : ℤ → ℝ) (hY (α/2%8) (by omega) (β/2%8) (by omega))
  push_cast at this
  have e : mk uy ay (2*B) Y (α/2%8) (β/2%8) = sq3 (mk u a B A) (α/2%8) (β/2%8) := by
    show (iM uy ay Y (α/2%8) (β/2%8) : ℝ)/2^(2*B) = _
    rw [this, sq3, show (2:ℕ)^3 = 8 by norm_num, sum_div]
    refine sum_congr rfl fun z _ => ?_
    simp only [KitaevCut.Cert.mk]; rw [two_mul, pow_add]; field_simp
  rw [e, two_mul, pow_add]

theorem tG3_sem (hs : s < 2) (hα : α < 32) (hβ : β < 32) (c : ℤ) :
    ((tG3 c u a A s).sem w α β : ℝ) = c * 2^B * rgt 5 (sg1 (mk u a B A)) (wd 4 s t α) (wd 4 s t β)
    := by
  have := pl_real u a B (w := w) (α := α) (β := β) (c := fun α => c * (sg (s+2*α) 0 * sg (s+2*α) 1))
      (cb := Int.natAbs c) (D := 8) (A := A) (f := fun α => α/2%8)
    (s := 2) (o := fun α => α%2+16*(α/16)) (P := α%2 = β%2 ∧ α/16 = β/16) (r := β/2%8)
        (fun _ => by omega) fun q hq => by constructor <;> intro h <;> omega
  refine this.trans ?_
  rw [← mid3 (t := t) hs hα hβ, rgt, rgt]
  have b : ∀ i < 2, sgnb ((s+2*α+64*t)%2^5) i = sgnb (s+2*α) i := fun i hi => by
    have h : ((s+2*α+64*t)%2^5).testBit i = (s+2*α).testBit i := by
      have e1 := Nat.testBit_mod_two_pow (s+2*α+64*t) 2 i
      have e2 := Nat.testBit_mod_two_pow (s+2*α) 2 i
      have e3 := Nat.testBit_mod_two_pow ((s+2*α+64*t)%2^5) 2 i
      rw [decide_eq_true hi, Bool.true_and] at e1 e2 e3
      rw [← e2, ← e3]; congr 1; omega
    rw [sgnb, sgnb, h]
  split_ifs
  · rw [sg1, ss, wd4, b 1 (by norm_num), b (1-1) (by norm_num)]
    push_cast; rw [sg_eq, sg_eq]; ring
  · simp

/-- `Λ²` with one more spin. -/
theorem L2_one (m : ℕ) (Λ : Mat) {x y : ℕ} (hx : x < 2^(m+1)) :
    L2 m 1 Λ x y = rgt m (fun i j => ∑ z ∈ range (2^m), Λ z i * Λ z j) x y := by
  have h1 : x/2^m < 2^1 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm]; exact hx
  rw [L2, KitaevCut.Window.split_pow, sum_comm, sum_eq_single (x/2^m)]
  · rw [rgt]
    by_cases c : x/2^m = y/2^m
    · rw [if_pos c]
      refine sum_congr rfl fun z hz => ?_
      have hz := mem_range.1 hz
      rw [rgt, rgt, (low_div hz).1, (low_div hz).2, if_pos rfl, if_pos c]
    · rw [if_neg c]
      refine sum_eq_zero fun z hz => ?_
      rw [rgt, rgt, (low_div (mem_range.1 hz)).2, if_neg c, mul_zero]
  · intro b _ hb
    refine sum_eq_zero fun z hz => ?_
    rw [rgt, (low_div (mem_range.1 hz)).2, if_neg hb, zero_mul]
  · intro hn; exact absurd (mem_range.2 h1) hn

theorem x16 : ∀ a < 32, a ^^^ 16 = if a < 16 then a+16 else a-16 := by decide
theorem x2 : ∀ a < 4, a ^^^ 2 = if a < 2 then a+2 else a-2 := by decide

theorem end4 (hβ : β < 128) {α' : ℕ} (hα : α' < 32) (M : Mat) :
    rgt 4 (bl 2 M) α' (β/4) = if α'%2 = β/4%2 ∧ α'/8 = β/32 then M ((2*(α'%2)+α'/8%2)*4+α'/2%4)
    (β/8%4) else 0 := by
  rw [rgt, bl2, show α'%2^4%2 = α'%2 by omega, show β/4%2^4%2 = β/4%2 by omega, show α'%2^4/8
      = α'/8%2 by omega, show β/4%2^4/8 = β/32%2 by omega,
    show α'%2^4/2%4 = α'/2%4 by omega, show β/4%2^4/2%4 = β/8%4 by omega]
  by_cases h : α'%2 = β/4%2 ∧ α'/8 = β/32
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg h]
    by_cases h1 : α'/2^4 = β/4/2^4
    · rw [if_pos h1, if_neg (by omega)]
    · rw [if_neg h1]

theorem lfts3 (hs : s < 2) (M : Mat) :
    lfts 3 M (s+2*α) (s+2*β) = if α%4 = β%4 then M (α/4) (β/4) else 0 := by
  rw [lfts, show (s+2*α)%2^3 = s+2*(α%4) by omega, show (s+2*β)%2^3 = s+2*(β%4) by omega,
      show (s+2*α)/2^3 = α/4 by omega, show (s+2*β)/2^3 = β/4 by omega]
  exact if_congr (by omega) rfl rfl

theorem tRJ_sem (hs : s < 2) (hα : α < 128) (hβ : β < 128) (c : ℤ) :
    ((tRJ c u a A).sem w α β : ℝ) = c * 2^B * lfts 3 (LJ (3+1) (bl 2 (mk u a B A))) (s+2*α) (s+2*β)
    := by
  have e2 := x2 (α/32) (by omega)
  have := pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := 4)
      (A := A) (f := fun α => (2*(α/4%2)+α/32%2)*4+α/8%4)
    (s := 8) (o := fun α => α%8+32*((α/32) ^^^ 2)) (P := α%8 = β%8 ∧ (α/32) ^^^ 2 = β/32)
        (r := β/8%4) (fun _ => by omega) fun q hq => by
      generalize (α/32) ^^^ 2 = X at *
      constructor <;> intro h <;> split_ifs at e2 <;> omega
  refine this.trans ?_
  have e1 := x16 (α/4) (by omega)
  rw [lfts3 hs, LJ, show (2:ℕ) <<< (3+1-1) = 16 from rfl,
      end4 hβ (α' := α/4 ^^^ 16) (by rw [e1]; split_ifs <;> omega)]
  generalize (α/32) ^^^ 2 = X at *
  generalize α/4 ^^^ 16 = Z at *
  have r1 : Z%2 = α/4%2 ∧ Z/8 = X ∧ Z/8%2 = α/32%2 ∧ Z/2%4 = α/8%4 := by
    split_ifs at e1 e2 <;> omega
  rw [r1.1, r1.2.2.1, r1.2.2.2, r1.2.1]
  by_cases h : α%8 = β%8 ∧ X = β/32
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg h]
    by_cases h1 : α%4 = β%4
    · rw [if_pos h1, if_neg (by omega)]
    · rw [if_neg h1]

theorem tRR_ix (hs : s < 2) (hα : α < 128) (hβ : β < 128) (c : ℤ) :
    ((tRR c u a A).sem w α β : ℝ) = c * 2^B * lfts 3 (rgt 4 (bl 2 (mk u a B A))) (s+2*α) (s+2*β) :=
  by
  have := pl_real u a B (w := w) (α := α) (β := β) (c := fun _ => c) (cb := Int.natAbs c) (D := 4)
      (A := A) (f := fun α => (2*(α/4%2)+α/32%2)*4+α/8%4)
    (s := 8) (o := fun α => α%8+32*(α/32)) (P := α%8 = β%8 ∧ α/32 = β/32) (r := β/8%4)
        (fun _ => by omega) fun q hq => by
      constructor <;> intro h <;> omega
  refine this.trans ?_
  rw [lfts3 hs, end4 hβ (α' := α/4) (by omega), show α/4/8 = α/32 by omega, show α/4/2
      = α/8 by omega]
  by_cases h : α%8 = β%8 ∧ α/32 = β/32
  · rw [if_pos h, if_pos (by omega), if_pos (by omega)]
  · rw [if_neg h]
    by_cases h1 : α%4 = β%4
    · rw [if_pos h1, if_neg (by omega)]
    · rw [if_neg h1]

theorem tRR_sem {uy ay : ℕ} {Y : Code} (hY : ∀ r < 4, ∀ i < 2^2, ∀ j < 2^2, iM uy ay Y (r*2^2+i) j
    = ∑ z ∈ range (2^2), iM u a A (r*2^2+z) i * iM u a A (r*2^2+z) j)
    (hs : s < 2) (hα : α < 128) (hβ : β < 128) (c : ℤ) :
    ((tRR c uy ay Y).sem w α β : ℝ) = c * (2^B*2^B) * lfts 3 (L2 (3+1) (0+1) (bl 2 (mk u a B A)))
    (s+2*α) (s+2*β) := by
  rw [tRR_ix uy ay (2*B) Y hs hα hβ c, lfts3 hs, lfts3 hs]
  split_ifs
  · have e : L2 (3+1) (0+1) (bl 2 (mk u a B A)) (α/4) (β/4) = _ :=
      L2_one 4 (bl 2 (mk u a B A)) (x := α/4) (y := β/4) (by norm_num; omega)
    rw [e, rgt, rgt]
    split_ifs
    · have sq : ∑ z ∈ range (2^4), bl 2 (mk u a B A) z (α/4%2^4) * bl 2 (mk u a B A) z (β/4%2^4)
          = bl 2 (mk uy ay (2*B) Y) (α/4%2^4) (β/4%2^4) := by
        refine bl_sq (l := 2) (fun r hr i hi j hj => ?_) (by norm_num; omega) (by norm_num; omega)
        have := congrArg (Int.cast : ℤ → ℝ) (hY r hr i hi j hj)
        push_cast at this
        show (iM uy ay Y (r*2^2+i) j : ℝ)/2^(2*B) = _
        rw [show (2:ℝ)^(2*B) = 2^B*2^B by rw [two_mul, pow_add], show (iM uy ay Y (r*2^2+i) j : ℝ)
            = _ from this, sum_div]
        refine sum_congr rfl fun z _ => ?_
        simp only [KitaevCut.Cert.mk]; field_simp; rfl
      rw [sq, two_mul, pow_add]
    · simp
  · simp
end

/-! ### Single entries -/
/-- `c` at the entries `(i, j)` and `(j, i)`. -/
def tW (c : ℤ) (i j : ℕ) :
    Tm := .dg (fun α => cond (Nat.beq α i) c (cond (Nat.beq α j) c 0)) (Int.natAbs c)
    (fun α => cond (Nat.beq α i) j (cond (Nat.beq α j) i α))
def two (i j : ℕ) (α β : ℕ) : ℤ := if (α = i ∧ β = j) ∨ (α = j ∧ β = i) then 1 else 0
theorem tW_sem {w α β i j : ℕ} (hij : i ≠ j) (c : ℤ) : (tW c i j).sem w α β = c * two i j α β := by
  show cond (Nat.beq α i) c (cond (Nat.beq α j) c 0) * (if β
      = cond (Nat.beq α i) j (cond (Nat.beq α j) i α) then 1 else 0) = _
  rw [cond_beq', cond_beq', cond_beq', cond_beq', two]
  by_cases h1 : α = i
  · subst h1
    rw [if_pos rfl, if_pos rfl]
    congr 1; exact if_congr (by constructor <;> intro h <;> tauto) rfl rfl
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : α = j
    · subst h2
      rw [if_pos rfl, if_pos rfl]
      congr 1; exact if_congr (by constructor <;> intro h <;> tauto) rfl rfl
    · rw [if_neg h2, if_neg h2, if_neg (show ¬((α = i ∧ β = j) ∨ (α = j ∧ β = i)) by tauto)]; ring

end Theory.KitaevGap.LCert
