import Kitaev.Gap.Ramp

/-! Adding up the windows of the cut certificate. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Window
open Finset KitaevCut.Window
open KitaevCut.Window.RampCert (weight cost cost_sum lin_le Q_lin triangle sum_Icc_range)
noncomputable section
variable {m₀ a b : ℕ}
namespace RampCert
variable {h K kc : ℕ} {e E d0 c : ℝ} {dr : ℕ → ℝ}

/-- The left end in the form that `sweep` needs. -/
theorem start_le (C : RampCert h K kc a b e E d0 c dr) (h2 : 2 ≤ h) {n : ℕ} (hn : h+2 ≤ n)
    {φ : ℕ → ℝ} (u : Up φ) :
    Q n 0 (h+2) (C.CL 0) φ - Q n 0 (h+2) (C.S 0) φ ≤ ∑ k ∈ range h, hh (1+e) n k φ := by
  have l := Q_up (n := n) C.left u
  rw [show h+1+1 = h+2 by ring, Q_sub (M :=
    fun x y => e^2 * one x y - 2*e * (if y = x ^^^ 2 then 1 else 0) + ∑ i ∈ Icc 1 (h-1),
      bond (1+e) i x y + C.S 0 x y),
    Q_add (M := fun x y => e^2 * one x y - 2*e * (if y = x ^^^ 2 then 1 else 0) + ∑ i ∈ Icc 1 (h-1),
        bond (1+e) i x y), left_end h2 hn] at l
  linarith

/-- **The cut certificate.** `m₀` flat windows, then a ramp over `a+b` runs. -/
theorem low (C : RampCert h K kc a b e E d0 c dr) (hE : 0 ≤ E) (h2 : 2 ≤ h) (ha : 0 < a)
    (hb : 0 < b) (h1c : 1 ≤ kc) {n : ℕ}
    (hK : K ≤ m₀) (hkc : kc ≤ m₀) (hn : m₀+a+b+(h+2) ≤ n) {φ : ℕ → ℝ} (u : Up φ) :
    ∑ x ∈ range (2^n), (E * (1 - (∑ j ∈ range (a+b), emp (m₀+j-kc) (h+3+kc) x)/(a+b)) -
      (c + d0*m₀ + (d0*(a-1)/2 + dr 0*(a+1)/2 + (d0*(b-1)/2 + dr 1*(b+1)/2)))) * φ x^2
      ≤ En (1+e) n φ := by
  have ab : (0:ℝ) < (a:ℝ)+b := by positivity
  set N2 := ∑ x ∈ range (2^n), φ x^2 with hN2
  have sw := sweep (n := n) (nb := h+2) (m₁ := m₀+a+b) (o := 0) (by omega)
    (S := fun m x y => lin m₀ a b (fun q => C.S q x y) m)
        (H := fun m x y => bond (1+e) h x y + d0 * one x y + C.pay m₀ m x y)
    (P := fun m k x y => lin m₀ a b (fun q => C.P q k x y) m)
        (R := fun m k x y => lin m₀ a b (fun q => C.R q k x y) m)
    (Z := fun m k x y => if m₀ < m then (if k = kc then E/((a:ℝ)+b) * zz x y else 0) else 0)
    (CL := C.CL) (CR := C.CR) (D := fun x y => c * one x y) (start := ∑ k ∈ range h, hh (1+e) n k φ)
        φ
    (fun m h1 h3 => C.bot ha hb h1 h3) (fun m h3 k hk => C.lev ha hb (by omega) h3 k)
    (by
      have : (fun x y => lin m₀ a b (fun q => C.S q x y) 0) = C.S 0 :=
        funext fun x => funext fun y => lin_0 (by omega)
      rw [this]; exact C.start_le h2 (by omega) u)
    (fun k hk => Q_up (C.levL' ha hb hK hk) u)
    (by
      refine Q_nonneg (Psd_congr' C.right fun x y => ?_)
      rw [lin_2 (by omega) ha]; push_cast
      have : (b:ℝ) ≠ 0 := by positivity
      field_simp; ring)
    (fun k hk => by
      refine Q_nonneg (Psd_congr' (C.levR k) fun x y => ?_)
      rw [lin_2 (by omega) ha]; push_cast
      have : (b:ℝ) ≠ 0 := by positivity
      field_simp; ring)
    (by
      have := Q_up (n := n) (C.meet (m₀+a+b) (by omega)) u
      rwa [show h+1+(m₀+a+b)+1 = h+2+(m₀+a+b) by ring] at this)
  rw [Q_smul, Q_one (by omega), ← hN2] at sw
  -- the windows one by one
  set H := fun m => hh (1+e) n (m+h-1) φ
  have eH : ∀ m, 1 ≤ m → m ≤ m₀+a+b → Q n (0+m-1) (h+2+1)
      (fun x y => bond (1+e) h x y + d0 * one x y + C.pay m₀ m x y) φ =
      H m + d0 * N2 + Q n (0+m-1) (h+2+1) (C.pay m₀ m) φ := by
    intro m h1 h3
    rw [Q_add (M := fun x y => bond (1+e) h x y + d0 * one x y),
        Q_add (M := bond (1+e) h) (M' := fun x y => d0 * one x y), Q_smul, Q_one (by omega),
      Q_bond (1+e) (by omega) (by omega) (by omega)]
    show hh (1+e) n (0+m-1+h) φ + _ + _ = hh (1+e) n (m+h-1) φ + _ + _
    rw [show 0+m-1+h = m+h-1 by omega]
  have flat : ∀ m, 1 ≤ m → m ≤ m₀ → Q n (0+m-1) (h+2+1) (C.pay m₀ m) φ + ∑ k ∈ range (m-1),
      Q n (0+m-2-k) (h+2+k+2)
      (fun x y => if m₀ < m then (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0) φ = 0 := by
    intro m h1 h3
    rw [show C.pay m₀ m = fun _ _ => 0 from funext fun x => funext fun y => if_pos h3, Q_zero,
        zero_add]
    refine sum_eq_zero fun k _ => ?_
    rw [show (fun x y => if m₀ < m then (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0)
        = fun _ _ => (0:ℝ) from
      funext fun x => funext fun y => if_neg (by omega), Q_zero]
  have zed : ∀ m, m₀ < m → m ≤ m₀+a+b → ∑ k ∈ range (m-1), Q n (0+m-2-k) (h+2+k+2)
      (fun x y => if m₀ < m then (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0) φ =
      E/((a:ℝ)+b) * ∑ x ∈ range (2^n), emp (m-1-kc) (h+3+kc) x * φ x^2 := by
    intro m h1 h3
    rw [sum_eq_single (kc-1)]
    · rw [show (fun x y => if m₀ < m then (if kc-1+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0)
          = fun x y => E/((a:ℝ)+b) * zz x y from
        funext fun x => funext fun y => by
          rw [if_pos h1, if_pos (by omega)], Q_smul, show h+2+(kc-1)+2 = h+3+kc by omega,
        show 0+m-2-(kc-1) = m-1-kc by omega, Q_zz (by omega)]
    · intro k _ hk
      rw [show (fun x y => if m₀ < m then (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0)
          = fun _ _ => (0:ℝ) from
        funext fun x => funext fun y => by rw [if_neg (show ¬ k+1 = kc by omega), ite_self], Q_zero]
    · intro hm; exact absurd (mem_range.2 (by omega)) hm
  -- the ramp
  set B := ∑ k ∈ range h, hh (1+e) n k φ
  have pre : ∀ m, ∑ k ∈ range (h+m), hh (1+e) n k φ = B + ∑ i ∈ range m, H (i+1) := by
    intro m
    rw [sum_range_add]
    congr 1
    exact sum_congr rfl fun i _ => by
      show _ = hh (1+e) n (i+1+h-1) φ; rw [show i+1+h-1 = h+i by omega]
  set G := ∑ i ∈ range m₀, H (i+1)
  set ej := fun j => ∑ x ∈ range (2^n), emp (m₀+j-kc) (h+3+kc) x * φ x^2
  have ramp : ∀ j < a+b, Q n (0+(m₀+j+1)-1) (h+2+1) (C.pay m₀ (m₀+j+1)) φ ≤
      (1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * H (m₀+j+1) + 1/((a:ℝ)+b)
          * (En (1+e) n φ - (B + G + ∑ i ∈ range (j+1), H (m₀+i+1))) +
        (cost m₀ a b d0 dr (m₀+1+j) - d0 - E/((a:ℝ)+b)) * N2 := by
    intro j hj
    have e1 : C.pay m₀ (m₀+j+1) = fun x y => (1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * bond (1+e) h x y
        +
        1/((a:ℝ)+b) * lin m₀ a b (fun q => (fun x y => 2 * LJ (h+1) (C.Λ q) x y
            - L2 (h+1) 2 (C.Λ q) x y) x y) (m₀+j+1) +
        (cost m₀ a b d0 dr (m₀+1+j) - d0 - E/((a:ℝ)+b)) * one x y := by
      funext x y
      rw [pay, if_neg (by omega), cost, show m₀+1+j = m₀+j+1 by ring]
      push_cast
      rw [show (m₀:ℝ)+j+1-m₀ = j+1 by ring]
    rw [e1, Q_add (M := fun x y => (1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * bond (1+e) h x y
        + 1/((a:ℝ)+b) *
        lin m₀ a b (fun q => (fun x y => 2 * LJ (h+1) (C.Λ q) x y - L2 (h+1) 2 (C.Λ q) x y) x y)
            (m₀+j+1))
        (M' := fun x y => (cost m₀ a b d0 dr (m₀+1+j) - d0 - E/((a:ℝ)+b)) * one x y),
      Q_add (M := fun x y => (1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * bond (1+e) h x y), Q_smul,
          Q_smul, Q_smul, Q_one (by omega),
      Q_bond (1+e) (by omega) (by omega) (by omega),
      Q_lin (fun q x y => 2 * LJ (h+1) (C.Λ q) x y - L2 (h+1) 2 (C.Λ q) x y) φ ha]
    have hb' : hh (1+e) n (0+(m₀+j+1)-1+h) φ = H (m₀+j+1) := by
      show _ = hh (1+e) n (m₀+j+1+h-1) φ
      rw [show 0+(m₀+j+1)-1+h = m₀+j+1+h-1 by omega]
    rw [hb']
    have s : lin m₀ a b (fun q => Q n (0+(m₀+j+1)-1) (h+2+1)
        (fun x y => 2 * LJ (h+1) (C.Λ q) x y - L2 (h+1) 2 (C.Λ q) x y) φ) (m₀+j+1) ≤
        En (1+e) n φ - (B + G + ∑ i ∈ range (j+1), H (m₀+i+1)) := by
      refine lin_le (fun q => ?_) ha hb (by omega) (by omega)
      have := soft_win (g := 1+e) (j := 1) (show (0+(m₀+j+1)-1)+(h+1)+(1+1) ≤ n by omega) (C.sΛ q)
          (C.kΛ q) φ
      rw [show 0+(m₀+j+1)-1+h+1 = h+(m₀+(j+1)) by omega, pre, sum_range_add] at this
      have t : ∑ i ∈ range (j+1), H (m₀+i+1) = ∑ i ∈ range (j+1), H (m₀+i+1) := rfl
      rw [Q_sub (M := fun x y => 2 * LJ (h+1) (C.Λ q) x y), Q_smul]
      have t1 : Q n (0+(m₀+j+1)-1) (h+2+1) (LJ (h+1) (C.Λ q)) φ
          = Q n (0+(m₀+j+1)-1) (h+1+(1+1)) (LJ (h+1) (C.Λ q)) φ := rfl
      have t2 : Q n (0+(m₀+j+1)-1) (h+2+1) (L2 (h+1) 2 (C.Λ q)) φ
          = Q n (0+(m₀+j+1)-1) (h+1+(1+1)) (L2 (h+1) (1+1) (C.Λ q)) φ := rfl
      rw [t1, t2]
      linarith
    have := mul_le_mul_of_nonneg_left s (show 0 ≤ 1/((a:ℝ)+b) by positivity)
    linarith
  -- everything together
  rw [sum_Icc_range, show m₀+a+b = m₀+(a+b) by ring, sum_range_add] at sw
  have f1 :
      ∑ i ∈ range m₀, (Q n (0+(i+1)-1) (h+2+1) (fun x y =>
      bond (1+e) h x y + d0 * one x y + C.pay m₀ (i+1) x y) φ +
      ∑ k ∈ range (i+1-1), Q n (0+(i+1)-2-k) (h+2+k+2)
        (fun x y => if m₀ < i+1 then (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0) φ)
            = G + m₀*(d0*N2) := by
    rw [show G + m₀*(d0*N2) = ∑ i ∈ range m₀, (H (i+1) + d0*N2)
        by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [eH (i+1) (by omega) (by omega), add_assoc, flat (i+1) (by omega) (by omega), add_zero]
  have f2 : ∑ j ∈ range (a+b), (Q n (0+(m₀+j+1)-1) (h+2+1)
      (fun x y => bond (1+e) h x y + d0 * one x y + C.pay m₀ (m₀+j+1) x y) φ +
      ∑ k ∈ range (m₀+j+1-1), Q n (0+(m₀+j+1)-2-k) (h+2+k+2)
        (fun x y => if m₀ < m₀+j+1 then (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0) φ) ≤
      ∑ j ∈ range (a+b), (H (m₀+j+1) + d0*N2 + ((1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * H (m₀+j+1) +
        1/((a:ℝ)+b) * (En (1+e) n φ - (B + G + ∑ i ∈ range (j+1), H (m₀+i+1))) +
        (cost m₀ a b d0 dr (m₀+1+j) - d0 - E/((a:ℝ)+b)) * N2) + E/((a:ℝ)+b) * ej j) := by
    refine sum_le_sum fun j hj => ?_
    have hj := mem_range.1 hj
    rw [eH (m₀+j+1) (by omega) (by omega), zed (m₀+j+1) (by omega) (by omega), show m₀+j+1-1-kc
        = m₀+j-kc by omega]
    have := ramp j hj
    linarith
  have f3 :
      ∑ j ∈ range (a+b), (H (m₀+j+1) + d0*N2 + ((1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * H (m₀+j+1) +
        1/((a:ℝ)+b) * (En (1+e) n φ - (B + G + ∑ i ∈ range (j+1), H (m₀+i+1))) +
        (cost m₀ a b d0 dr (m₀+1+j) - d0 - E/((a:ℝ)+b)) * N2) + E/((a:ℝ)+b) * ej j) =
      En (1+e) n φ - B - G + (d0*(a-1)/2 + dr 0*(a+1)/2 + (d0*(b-1)/2 + dr 1*(b+1)/2)) * N2 - E*N2 +
        E/((a:ℝ)+b) * ∑ j ∈ range (a+b), ej j := by
    have t := triangle (a+b) fun i => H (m₀+i+1)
    have u : ∀ j : ℕ, H (m₀+j+1) + d0*N2 + ((1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * H (m₀+j+1) +
        1/((a:ℝ)+b) * (En (1+e) n φ - (B + G + ∑ i ∈ range (j+1), H (m₀+i+1))) +
        (cost m₀ a b d0 dr (m₀+1+j) - d0 - E/((a:ℝ)+b)) * N2) + E/((a:ℝ)+b) * ej j =
        1/((a:ℝ)+b) * ((((a+b:ℕ):ℝ) - j) * H (m₀+j+1)) - 1/((a:ℝ)+b) * ∑ i ∈ range (j+1),
            H (m₀+i+1) +
        1/((a:ℝ)+b) * (En (1+e) n φ - B - G - E*N2) + cost m₀ a b d0 dr (m₀+1+j) * N2
            + E/((a:ℝ)+b) * ej j := by
      intro j; push_cast; field_simp; ring
    rw [sum_congr rfl fun j _ => u j]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_range,
        nsmul_eq_mul]
    rw [← t, cost_sum d0 dr ha hb]
    push_cast; field_simp; ring
  rw [f1] at sw
  have f4 : ∑ x ∈ range (2^n), (E * (1 - (∑ j ∈ range (a+b), emp (m₀+j-kc) (h+3+kc) x)/(a+b)) -
      (c + d0*m₀ + (d0*(a-1)/2 + dr 0*(a+1)/2 + (d0*(b-1)/2 + dr 1*(b+1)/2)))) * φ x^2 =
      (E - (c + d0*m₀ + (d0*(a-1)/2 + dr 0*(a+1)/2 + (d0*(b-1)/2 + dr 1*(b+1)/2)))) * N2
          - E/((a:ℝ)+b) * ∑ j ∈ range (a+b), ej j := by
    show _ = _ * N2 - _ * ∑ j ∈ range (a+b), ∑ x ∈ range (2^n), emp (m₀+j-kc) (h+3+kc) x * φ x^2
    rw [sum_comm, hN2, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul]; ring
  rw [f4]
  linarith

end RampCert
end
end Theory.KitaevGap.Window
