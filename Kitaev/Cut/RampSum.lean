import Kitaev.Cut.Ramp

/-! Adding up the windows of the cut certificate. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

variable {m₀ a b : ℕ}
namespace RampCert
variable {h K kc : ℕ} {e E d0 c : ℝ} {dr : ℕ → ℝ}

theorem lev (C : RampCert h K kc a b e E d0 c dr) (ha : 0 < a) (hb : 0 < b) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ m₀+a+b) {k : ℕ} (hk : k < K) :
    Psd (h+1+k+2) fun x y => (if m₀ < m then (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0) +
      rgt (h+1+k+1) (fun x y => lin m₀ a b (fun q => C.P q k x y) (m-1)) x y + lft (fun x y => lin m₀ a b (fun q => C.R q k x y) m) x y -
      lin m₀ a b (fun q => C.P q (k+1) x y) m - lin m₀ a b (fun q => C.R q (k+1) x y) m := by
  have a0 : (a:ℝ) ≠ 0 := by positivity
  have b0 : (b:ℝ) ≠ 0 := by positivity
  rcases Nat.lt_or_ge m₀ m with c0 | c0
  · have cm : ((m-1:ℕ):ℝ) = m-1 := by rw [Nat.cast_sub h1]; norm_num
    rcases Nat.lt_or_ge (m₀+a) m with c1 | c1
    · obtain ⟨w0, w1⟩ := weight (m₀ := m₀+a) hb c1 (by omega)
      push_cast at w0 w1
      rw [← sub_sub] at w0 w1
      refine Psd_mix w0 w1 (C.segL 1 (by norm_num) 0 (by norm_num) k hk) (C.segL 1 (by norm_num) 1 (by norm_num) k hk) fun x y => ?_
      have eR : (fun x y => lin m₀ a b (fun q => C.R q k x y) m) = fun x y => (1-((m:ℝ)-m₀-a)/b) * C.R 1 k x y + ((m:ℝ)-m₀-a)/b * C.R 2 k x y :=
        funext fun x => funext fun y => lin_2 c1.le ha
      have eP : (fun x y => lin m₀ a b (fun q => C.P q k x y) (m-1)) = fun x y => (1-(((m-1:ℕ):ℝ)-m₀-a)/b) * C.P 1 k x y + (((m-1:ℕ):ℝ)-m₀-a)/b * C.P 2 k x y :=
        funext fun x => funext fun y => lin_2 (by omega) ha
      rw [eR, eP, rgt_mix, lft_mix, lin_2 c1.le ha, lin_2 c1.le ha, if_pos c0, cm]
      norm_num
      split_ifs <;> field_simp <;> ring
    · obtain ⟨w0, w1⟩ := weight ha c0 c1
      refine Psd_mix w0 w1 (C.segL 0 (by norm_num) 0 (by norm_num) k hk) (C.segL 0 (by norm_num) 1 (by norm_num) k hk) fun x y => ?_
      have eR : (fun x y => lin m₀ a b (fun q => C.R q k x y) m) = fun x y => (1-((m:ℝ)-m₀)/a) * C.R 0 k x y + ((m:ℝ)-m₀)/a * C.R 1 k x y :=
        funext fun x => funext fun y => lin_1 c0.le c1 ha
      have eP : (fun x y => lin m₀ a b (fun q => C.P q k x y) (m-1)) = fun x y => (1-(((m-1:ℕ):ℝ)-m₀)/a) * C.P 0 k x y + (((m-1:ℕ):ℝ)-m₀)/a * C.P 1 k x y :=
        funext fun x => funext fun y => lin_1 (by omega) (by omega) ha
      rw [eR, eP, rgt_mix, lft_mix, lin_1 c0.le c1 ha, lin_1 c0.le c1 ha, if_pos c0, cm]
      norm_num
      split_ifs <;> field_simp <;> ring
  · refine Psd_congr' (C.flatL k hk) fun x y => ?_
    have eR : (fun x y => lin m₀ a b (fun q => C.R q k x y) m) = C.R 0 k := funext fun x => funext fun y => lin_0 c0
    have eP : (fun x y => lin m₀ a b (fun q => C.P q k x y) (m-1)) = C.P 0 k := funext fun x => funext fun y => lin_0 (by omega)
    rw [eR, eP, lin_0 c0, lin_0 c0, if_neg (by omega)]
    ring

/-- The payment per site at window `m`. -/
def cost (m₀ a b : ℕ) (d0 : ℝ) (dr : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ≤ m₀+a then (1-((m:ℝ)-m₀)/a) * d0 + ((m:ℝ)-m₀)/a * dr 0 else (1-((m:ℝ)-m₀-a)/b) * d0 + ((m:ℝ)-m₀-a)/b * dr 1

theorem half (d d' : ℝ) {a : ℕ} (ha : 0 < a) : ∑ j ∈ range a, ((1-((j:ℝ)+1)/a) * d + ((j:ℝ)+1)/a * d') = d*(a-1)/2 + d'*(a+1)/2 := by
  have a0 : (a:ℝ) ≠ 0 := by positivity
  have s : ∀ n : ℕ, ∑ j ∈ range n, ((j:ℝ)+1) = n*(n+1)/2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have : ∀ j : ℕ, (1-((j:ℝ)+1)/a) * d + ((j:ℝ)+1)/a * d' = d + ((j:ℝ)+1) * ((d'-d)/a) := fun j => by field_simp; ring
  simp only [this, sum_add_distrib, ← sum_mul, s, sum_const, card_range, nsmul_eq_mul]
  field_simp; ring

theorem cost_sum (d0 : ℝ) (dr : ℕ → ℝ) (ha : 0 < a) (hb : 0 < b) : ∑ j ∈ range (a+b), cost m₀ a b d0 dr (m₀+1+j) =
    d0*(a-1)/2 + dr 0*(a+1)/2 + (d0*(b-1)/2 + dr 1*(b+1)/2) := by
  rw [sum_range_add, ← half d0 (dr 0) ha, ← half d0 (dr 1) hb]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [cost, if_pos (by omega)]; push_cast
    rw [show (m₀:ℝ)+1+j-m₀ = j+1 by ring]
  · refine sum_congr rfl fun j hj => ?_
    rw [cost, if_neg (by omega)]; push_cast
    rw [show (m₀:ℝ)+1+(a+j)-m₀-a = j+1 by ring]

/-- `lin` stays below a bound that holds at the knots. -/
theorem lin_le {A : ℕ → ℝ} {B : ℝ} (h : ∀ q, A q ≤ B) (ha : 0 < a) (hb : 0 < b) {m : ℕ} (hm : m₀ < m) (h2 : m ≤ m₀+a+b) : lin m₀ a b A m ≤ B := by
  rcases Nat.lt_or_ge (m₀+a) m with c1 | c1
  · obtain ⟨w0, w1⟩ := weight (m₀ := m₀+a) hb c1 (by omega)
    push_cast at w0 w1
    rw [← sub_sub] at w0 w1
    rw [lin_2 c1.le ha]
    nlinarith [mul_le_mul_of_nonneg_left (h 1) w0, mul_le_mul_of_nonneg_left (h 2) w1]
  · obtain ⟨w0, w1⟩ := weight ha hm c1
    rw [lin_1 hm.le c1 ha]
    nlinarith [mul_le_mul_of_nonneg_left (h 0) w0, mul_le_mul_of_nonneg_left (h 1) w1]

theorem Q_lin {n lo w : ℕ} (F : ℕ → Mat) (φ : ℕ → ℝ) (ha : 0 < a) {m : ℕ} :
    Q n lo w (fun x y => lin m₀ a b (fun q => F q x y) m) φ = lin m₀ a b (fun q => Q n lo w (F q) φ) m := by
  have mix : ∀ (s t : ℝ) (A B : Mat), Q n lo w (fun x y => s * A x y + t * B x y) φ = s * Q n lo w A φ + t * Q n lo w B φ := fun s t A B => by
    rw [Q_add (M := fun x y => s * A x y) (M' := fun x y => t * B x y), Q_smul, Q_smul]
  unfold lin
  split_ifs
  · rfl
  · exact mix _ _ _ _
  · exact mix _ _ _ _

/-- A double sum over the ramp. -/
theorem triangle (n : ℕ) (f : ℕ → ℝ) : ∑ j ∈ range n, ∑ i ∈ range (j+1), f i = ∑ i ∈ range n, ((n:ℝ) - i) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => f i), sum_range_succ (fun i => (((n+1:ℕ):ℝ) - i) * f i), ← add_assoc, ← sum_add_distrib]
    push_cast
    rw [show (n:ℝ)+1-n = 1 by ring, one_mul]
    congr 1
    exact sum_congr rfl fun i _ => by ring

theorem sum_Icc_range (M : ℕ) (f : ℕ → ℝ) : ∑ m ∈ Icc 1 M, f m = ∑ i ∈ range M, f (i+1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- **The cut certificate.** `m₀` flat windows, then a ramp over `a+b` runs. -/
theorem low (C : RampCert h K kc a b e E d0 c dr) (he : 0 < e) (hE : 0 ≤ E) (h2 : 2 ≤ h) (ha : 0 < a) (hb : 0 < b) (h1c : 1 ≤ kc) (hkc : kc ≤ K) {n : ℕ}
    (hK : K ≤ m₀) (hn : m₀+a+b+(h+1) ≤ n) (φ : ℕ → ℝ) :
    ∑ x ∈ range (2^n), (E * (1 - (∑ j ∈ range (a+b), emp (m₀+j-kc) (h+2+kc) x)/(a+b)) -
      (c + d0*m₀ + (d0*(a-1)/2 + dr 0*(a+1)/2 + (d0*(b-1)/2 + dr 1*(b+1)/2)))) * φ x^2 ≤ En (1+e) n φ := by
  have ab : (0:ℝ) < (a:ℝ)+b := by positivity
  set N2 := ∑ x ∈ range (2^n), φ x^2 with hN2
  have sw := sweep (n := n) (nb := h+1) (K := K) (m₁ := m₀+a+b) (o := 0) (by omega)
    (S := fun m x y => lin m₀ a b (fun q => C.S q x y) m) (H := fun m x y => bond (1+e) h x y + d0 * one x y) (X := fun m => C.pay m₀ m)
    (P := fun m k x y => lin m₀ a b (fun q => C.P q k x y) m) (R := fun m k x y => lin m₀ a b (fun q => C.R q k x y) m)
    (Z := fun m k x y => if m₀ < m then (if k = kc then E/((a:ℝ)+b) * zz x y else 0) else 0)
    (CL := C.CL) (CR := C.CR) (D := fun x y => c * one x y) (start := N2 + ∑ k ∈ range h, hh (1+e) n k φ) (Or.inl (by omega)) φ
    (fun m => by funext x y; simp only [C.P0]; unfold lin; split_ifs <;> simp)
    (fun m => by funext x y; simp only [C.R0]; unfold lin; split_ifs <;> simp) C.L0 C.C0
    (fun m h1 h3 => C.bot ha hb h1 h3) (fun m h1 h3 k hk => C.lev ha hb h1 h3 hk)
    (by
      have l := Q_nonneg (n := n) (lo := 0) (φ := φ) C.left
      rw [Q_sub (M := fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) + ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y + C.S 0 x y),
        Q_add (M := fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) + ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y), left_end h2 (by omega)] at l
      have : (fun x y => lin m₀ a b (fun q => C.S q x y) 0) = C.S 0 := funext fun x => funext fun y => lin_0 (by omega)
      rw [this]; linarith)
    (fun k hk => by
      refine Psd_congr' (C.levL k hk) fun x y => ?_
      rw [lin_0 (show k+1 ≤ m₀ by omega)])
    (by
      refine Psd_congr' C.right fun x y => ?_
      rw [lin_2 (by omega) ha]; push_cast
      have : (b:ℝ) ≠ 0 := by positivity
      field_simp; ring)
    (fun k hk => by
      refine Psd_congr' (C.levR k hk) fun x y => ?_
      rw [lin_2 (by omega) ha]; push_cast
      have : (b:ℝ) ≠ 0 := by positivity
      field_simp; ring)
  rw [Q_smul, Q_one (by omega), ← hN2] at sw
  -- the windows one by one
  set H := fun m => hh (1+e) n (m+h-1) φ
  have eH : ∀ m, 1 ≤ m → m ≤ m₀+a+b → Q n (0+m-1) (h+1+1) (fun x y => bond (1+e) h x y + d0 * one x y) φ = H m + d0 * N2 := by
    intro m h1 h3
    rw [Q_add (M := bond (1+e) h) (M' := fun x y => d0 * one x y), Q_smul, Q_one (by omega), Q_bond (1+e) (by omega) (by omega) (by omega),
      ← hh_eq (by omega) (by omega)]
    show hh (1+e) n (0+m-1+h) φ + _ = hh (1+e) n (m+h-1) φ + _
    rw [show 0+m-1+h = m+h-1 by omega]
  have flat : ∀ m, 1 ≤ m → m ≤ m₀ → Q n (0+m-1) (h+1+1) (C.pay m₀ m) φ + ∑ k ∈ range (min K (m-1)), Q n (0+m-2-k) (h+1+k+2)
      (fun x y => if m₀ < m then (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0) φ = 0 := by
    intro m h1 h3
    rw [show C.pay m₀ m = fun _ _ => 0 from funext fun x => funext fun y => if_pos h3, Q_zero, zero_add]
    refine sum_eq_zero fun k _ => ?_
    rw [show (fun x y => if m₀ < m then (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0) = fun _ _ => (0:ℝ) from
      funext fun x => funext fun y => if_neg (by omega), Q_zero]
  have zed : ∀ m, m₀ < m → m ≤ m₀+a+b → ∑ k ∈ range (min K (m-1)), Q n (0+m-2-k) (h+1+k+2)
      (fun x y => if m₀ < m then (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0) φ =
      E/((a:ℝ)+b) * ∑ x ∈ range (2^n), emp (m-1-kc) (h+2+kc) x * φ x^2 := by
    intro m h1 h3
    rw [sum_eq_single (kc-1)]
    · rw [show (fun x y => if m₀ < m then (if kc-1+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0) = fun x y => E/((a:ℝ)+b) * zz x y from
        funext fun x => funext fun y => by rw [if_pos h1, if_pos (by omega)], Q_smul, show h+1+(kc-1)+2 = h+2+kc by omega,
        show 0+m-2-(kc-1) = m-1-kc by omega, Q_zz (by omega)]
    · intro k _ hk
      rw [show (fun x y => if m₀ < m then (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0) = fun _ _ => (0:ℝ) from
        funext fun x => funext fun y => by rw [if_neg (show ¬ k+1 = kc by omega), ite_self], Q_zero]
    · intro hm; exact absurd (mem_range.2 (by omega)) hm
  -- the ramp
  set B := ∑ k ∈ range h, hh (1+e) n k φ
  have pre : ∀ m, ∑ k ∈ range (h+m), hh (1+e) n k φ = B + ∑ i ∈ range m, H (i+1) := by
    intro m
    rw [sum_range_add]
    congr 1
    exact sum_congr rfl fun i _ => by show _ = hh (1+e) n (i+1+h-1) φ; rw [show i+1+h-1 = h+i by omega]
  set G := ∑ i ∈ range m₀, H (i+1)
  set ej := fun j => ∑ x ∈ range (2^n), emp (m₀+j-kc) (h+2+kc) x * φ x^2
  have ramp : ∀ j < a+b, Q n (0+(m₀+j+1)-1) (h+1+1) (C.pay m₀ (m₀+j+1)) φ ≤
      (1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * H (m₀+j+1) + 1/((a:ℝ)+b) * (En (1+e) n φ - (B + G + ∑ i ∈ range (j+1), H (m₀+i+1))) +
        (cost m₀ a b d0 dr (m₀+1+j) - d0 - (1+E)/((a:ℝ)+b)) * N2 := by
    intro j hj
    have e1 : C.pay m₀ (m₀+j+1) = fun x y => (1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * bond (1+e) h x y +
        1/((a:ℝ)+b) * lin m₀ a b (fun q => (fun x y => 2 * LJ h (C.Λ q) x y - L2 h (C.Λ q) x y) x y) (m₀+j+1) +
        (cost m₀ a b d0 dr (m₀+1+j) - d0 - (1+E)/((a:ℝ)+b)) * one x y := by
      funext x y
      rw [pay, if_neg (by omega), cost, show m₀+1+j = m₀+j+1 by ring]
      push_cast
      rw [show (m₀:ℝ)+j+1-m₀ = j+1 by ring]
    rw [e1, Q_add (M := fun x y => (1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * bond (1+e) h x y + 1/((a:ℝ)+b) *
        lin m₀ a b (fun q => (fun x y => 2 * LJ h (C.Λ q) x y - L2 h (C.Λ q) x y) x y) (m₀+j+1))
        (M' := fun x y => (cost m₀ a b d0 dr (m₀+1+j) - d0 - (1+E)/((a:ℝ)+b)) * one x y),
      Q_add (M := fun x y => (1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * bond (1+e) h x y), Q_smul, Q_smul, Q_smul, Q_one (by omega),
      Q_bond (1+e) (by omega) (by omega) (by omega), ← hh_eq (by omega) (by omega),
      Q_lin (fun q x y => 2 * LJ h (C.Λ q) x y - L2 h (C.Λ q) x y) φ ha]
    have hb' : hh (1+e) n (0+(m₀+j+1)-1+h) φ = H (m₀+j+1) := by
      show _ = hh (1+e) n (m₀+j+1+h-1) φ
      rw [show 0+(m₀+j+1)-1+h = m₀+j+1+h-1 by omega]
    rw [hb']
    have s : lin m₀ a b (fun q => Q n (0+(m₀+j+1)-1) (h+1+1) (fun x y => 2 * LJ h (C.Λ q) x y - L2 h (C.Λ q) x y) φ) (m₀+j+1) ≤
        En (1+e) n φ - (B + G + ∑ i ∈ range (j+1), H (m₀+i+1)) := by
      refine lin_le (fun q => ?_) ha hb (by omega) (by omega)
      have := soft_win he (show (0+(m₀+j+1)-1)+h+2 ≤ n by omega) (C.sΛ q) φ
      rw [show 0+(m₀+j+1)-1+h+1 = h+(m₀+(j+1)) by omega, pre, sum_range_add] at this
      have t : ∑ i ∈ range (j+1), H (m₀+i+1) = ∑ i ∈ range (j+1), H (m₀+i+1) := rfl
      rw [Q_sub (M := fun x y => 2 * LJ h (C.Λ q) x y), Q_smul]
      linarith
    have := mul_le_mul_of_nonneg_left s (show 0 ≤ 1/((a:ℝ)+b) by positivity)
    linarith
  -- everything together
  rw [sum_Icc_range, show m₀+a+b = m₀+(a+b) by ring, sum_range_add] at sw
  have f1 : ∑ i ∈ range m₀, (Q n (0+(i+1)-1) (h+1+1) (fun x y => bond (1+e) h x y + d0 * one x y) φ + Q n (0+(i+1)-1) (h+1+1) (C.pay m₀ (i+1)) φ +
      ∑ k ∈ range (min K (i+1-1)), Q n (0+(i+1)-2-k) (h+1+k+2)
        (fun x y => if m₀ < i+1 then (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0) φ) = G + m₀*(d0*N2) := by
    rw [show G + m₀*(d0*N2) = ∑ i ∈ range m₀, (H (i+1) + d0*N2) by rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [add_assoc, flat (i+1) (by omega) (by omega), add_zero, eH (i+1) (by omega) (by omega)]
  have f2 : ∑ j ∈ range (a+b), (Q n (0+(m₀+j+1)-1) (h+1+1) (fun x y => bond (1+e) h x y + d0 * one x y) φ + Q n (0+(m₀+j+1)-1) (h+1+1) (C.pay m₀ (m₀+j+1)) φ +
      ∑ k ∈ range (min K (m₀+j+1-1)), Q n (0+(m₀+j+1)-2-k) (h+1+k+2)
        (fun x y => if m₀ < m₀+j+1 then (if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0) else 0) φ) ≤
      ∑ j ∈ range (a+b), (H (m₀+j+1) + d0*N2 + ((1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * H (m₀+j+1) +
        1/((a:ℝ)+b) * (En (1+e) n φ - (B + G + ∑ i ∈ range (j+1), H (m₀+i+1))) +
        (cost m₀ a b d0 dr (m₀+1+j) - d0 - (1+E)/((a:ℝ)+b)) * N2) + E/((a:ℝ)+b) * ej j) := by
    refine sum_le_sum fun j hj => ?_
    have hj := mem_range.1 hj
    rw [eH (m₀+j+1) (by omega) (by omega), zed (m₀+j+1) (by omega) (by omega), show m₀+j+1-1-kc = m₀+j-kc by omega]
    have := ramp j hj
    linarith
  have f3 : ∑ j ∈ range (a+b), (H (m₀+j+1) + d0*N2 + ((1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * H (m₀+j+1) +
        1/((a:ℝ)+b) * (En (1+e) n φ - (B + G + ∑ i ∈ range (j+1), H (m₀+i+1))) +
        (cost m₀ a b d0 dr (m₀+1+j) - d0 - (1+E)/((a:ℝ)+b)) * N2) + E/((a:ℝ)+b) * ej j) =
      En (1+e) n φ - B - G + (d0*(a-1)/2 + dr 0*(a+1)/2 + (d0*(b-1)/2 + dr 1*(b+1)/2)) * N2 - (1+E)*N2 +
        E/((a:ℝ)+b) * ∑ j ∈ range (a+b), ej j := by
    have t := triangle (a+b) fun i => H (m₀+i+1)
    have u : ∀ j : ℕ, H (m₀+j+1) + d0*N2 + ((1/((a:ℝ)+b) - ((j:ℝ)+1)/((a:ℝ)+b)) * H (m₀+j+1) +
        1/((a:ℝ)+b) * (En (1+e) n φ - (B + G + ∑ i ∈ range (j+1), H (m₀+i+1))) +
        (cost m₀ a b d0 dr (m₀+1+j) - d0 - (1+E)/((a:ℝ)+b)) * N2) + E/((a:ℝ)+b) * ej j =
        1/((a:ℝ)+b) * ((((a+b:ℕ):ℝ) - j) * H (m₀+j+1)) - 1/((a:ℝ)+b) * ∑ i ∈ range (j+1), H (m₀+i+1) +
        1/((a:ℝ)+b) * (En (1+e) n φ - B - G - (1+E)*N2) + cost m₀ a b d0 dr (m₀+1+j) * N2 + E/((a:ℝ)+b) * ej j := by
      intro j; push_cast; field_simp; ring
    rw [sum_congr rfl fun j _ => u j]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
    rw [← t, cost_sum d0 dr ha hb]
    push_cast; field_simp; ring
  rw [f1] at sw
  have f4 : ∑ x ∈ range (2^n), (E * (1 - (∑ j ∈ range (a+b), emp (m₀+j-kc) (h+2+kc) x)/(a+b)) -
      (c + d0*m₀ + (d0*(a-1)/2 + dr 0*(a+1)/2 + (d0*(b-1)/2 + dr 1*(b+1)/2)))) * φ x^2 =
      (E - (c + d0*m₀ + (d0*(a-1)/2 + dr 0*(a+1)/2 + (d0*(b-1)/2 + dr 1*(b+1)/2)))) * N2 - E/((a:ℝ)+b) * ∑ j ∈ range (a+b), ej j := by
    show _ = _ * N2 - _ * ∑ j ∈ range (a+b), ∑ x ∈ range (2^n), emp (m₀+j-kc) (h+2+kc) x * φ x^2
    rw [sum_comm, hN2, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul]; ring
  rw [f4]
  linarith

end RampCert
end
end Theory.KitaevCut.Window
