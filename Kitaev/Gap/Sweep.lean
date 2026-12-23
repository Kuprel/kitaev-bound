import Kitaev.Cut.Window

/-! Adding up the inequalities of a certificate whose windows grow without end.
The states live on words with first bit 0; at the right end only the inequalities for the given
state are needed. -/

set_option autoImplicit false
namespace Theory.KitaevGap.Window
open Finset KitaevCut.Window
noncomputable section
variable {n lo w : ℕ} {M : Mat} {φ : ℕ → ℝ}

/-- The first bit is 0. -/
def Up (φ : ℕ → ℝ) : Prop := ∀ x, x % 2 = 1 → φ x = 0
/-- The last of `n` bits is 1. -/
def Dn (n : ℕ) (φ : ℕ → ℝ) : Prop := ∀ x < 2^(n-1), φ x = 0

/-- The part of a matrix on words with first bit 0, with last bit 1, with both. -/
def up0 (M : Mat) : Mat := fun x y => M (2*x) (2*y)
def dn1 (w : ℕ) (M : Mat) : Mat := fun x y => M (x+2^w) (y+2^w)
def ud (w : ℕ) (M : Mat) : Mat := fun x y => M (2*x+2^(w+1)) (2*y+2^(w+1))

/-- Windows at the left end only see words with first bit 0. -/
theorem Q_up (h : Psd w (up0 M)) (u : Up φ) : 0 ≤ Q n 0 (w+1) M φ := by
  simp only [Q, pow_zero, sum_range_one, zero_add, one_mul]
  refine sum_nonneg fun v _ => ?_
  have z : ∀ x, φ (1+2*x+2^(w+1)*v) = 0 :=
    fun x => u _ (by rw [show 1+2*x+2^(w+1)*v = 1+2*(x+2^w*v) by rw [pow_succ']; ring]; omega)
  have e : ∀ f : ℕ → ℝ, (∀ x, f (1+2*x) = 0) → ∑ x ∈ range (2^(w+1)), f x = ∑ x ∈ range (2^w),
      f (2*x) := fun f hf => by
    rw [pow_succ, split_low, sum_range_succ, sum_range_one, sum_congr rfl fun x _ => hf x,
        sum_const_zero, add_zero]
    simp only [zero_add]
  rw [e _ fun x => sum_eq_zero fun y _ => by rw [z]; ring]
  refine (h fun x => φ (2*x+2^(w+1)*v)).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [e _ fun y => by rw [z]; ring]; rfl

/-- Windows at the right end only see words with last bit 1. -/
theorem Q_dn (hn : lo+(w+1) = n) (h : Psd w (dn1 w M)) (u : Dn n φ) : 0 ≤ Q n lo (w+1) M φ := by
  subst hn
  simp only [Q, show lo+(w+1)-lo-(w+1) = 0 by omega, pow_zero, sum_range_one, mul_zero, add_zero]
  refine sum_nonneg fun v hv => ?_
  have hv := mem_range.1 hv
  have z : ∀ x < 2^w, φ (v+2^lo*x) = 0 := fun x hx => u _ (by
    rw [show lo+(w+1)-1 = lo+w by omega, pow_add]
    calc v+2^lo*x < 2^lo*(x+1) := by rw [mul_add, mul_one, add_comm]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hx)
  have e : ∀ f : ℕ → ℝ, (∀ x < 2^w, f x = 0) → ∑ x ∈ range (2^(w+1)), f x = ∑ x ∈ range (2^w),
      f (x+2^w) := fun f hf => by
    rw [pow_succ, split_high, sum_range_succ, sum_range_one, sum_eq_zero fun x hx =>
        by rw [mul_zero, add_zero]; exact hf x (mem_range.1 hx), zero_add]
    simp only [mul_one]
  rw [e _ fun x hx => sum_eq_zero fun y _ => by rw [z x hx]; ring]
  refine (h fun x => φ (v+2^lo*(x+2^w))).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [e _ fun y hy => by rw [z y hy]; ring]; rfl

/-- Windows that fill the chain see words with first bit 0 and last bit 1. -/
theorem Q_up_dn (hn : n = w+2) (h : Psd w (ud w M)) (u : Up φ) (d : Dn n φ) :
    0 ≤ Q n 0 (w+2) M φ := by
  subst hn
  simp only [Q, pow_zero, sum_range_one, zero_add, one_mul, show w+2-0-(w+2) = 0 by omega, mul_zero,
      add_zero]
  have e : ∀ f : ℕ → ℝ, (∀ x, φ x = 0 → f x = 0) → ∑ x ∈ range (2^(w+2)), f x = ∑ x ∈ range (2^w),
      f (2*x+2^(w+1)) := fun f hf => by
    have z1 : ∑ x ∈ range (2^w), f (1+2*x+2^w*2*1) = 0 := sum_eq_zero fun x _ => hf _ (u _ (by
      rw [show 1+2*x+2^w*2*1 = 1+2*(x+2^w) by ring]; omega))
    rw [pow_succ, split_high, sum_range_succ, sum_range_one, sum_eq_zero fun x hx => hf _ (d _ (by
      have := mem_range.1 hx
      rw [show w+2-1 = w+1 by omega]
      omega)), zero_add, pow_succ, split_low, sum_range_succ, sum_range_one, z1, add_zero]
    simp only [zero_add, mul_one]
  rw [e _ fun x hx => sum_eq_zero fun y _ => by rw [hx]; ring]
  refine (h fun x => φ (2*x+2^(w+1))).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [e _ fun y hy => by rw [hy]; ring]; rfl

/-- **The sweep.** Windows with right end `e = o+m+nb-1`, `m = 0, …, m₁`, in a chain with `n` bits.
`S m`, `P m k`, `R m k` act on the last `nb`, `nb+k+1`, `nb+k+1` bits up to `e`; the windows stop
only at the ends, where
`CL k`, `CR k` close them. `H m`, `Z m k` are what the certificate pays with. -/
theorem sweep {nb m₁ o : ℕ} (hn : o+m₁+nb ≤ n) {S H : ℕ → Mat} {P R Z : ℕ → ℕ → Mat}
    {CL CR : ℕ → Mat} {D : Mat} {start : ℝ} (φ : ℕ → ℝ)
    (bot : ∀ m, 1 ≤ m → m ≤ m₁ → Psd (nb+1) fun x y =>
      H m x y + lft (S m) x y - rgt nb (S (m-1)) x y - P m 0 x y - R m 0 x y)
    (lev : ∀ m, m ≤ m₁ → ∀ k, k+1 < m → Psd (nb+k+2) fun x y =>
      Z m (k+1) x y + rgt (nb+k+1) (P (m-1) k) x y + lft (R m k) x y - P m (k+1) x y
      - R m (k+1) x y)
    (left : Q n o nb (CL 0) φ - Q n o nb (S 0) φ ≤ start)
    (levL : ∀ k < m₁, 0 ≤ Q n o (nb+k+1) (fun x y => rgt (nb+k) (CL k) x y + R (k+1) k x y
    - CL (k+1) x y) φ)
    (right : 0 ≤ Q n (o+m₁) nb (fun x y => D x y - S m₁ x y - CR 0 x y) φ)
    (levR : ∀ k < m₁, 0 ≤ Q n (o+m₁-1-k) (nb+k+1) (fun x y =>
    lft (CR k) x y + P m₁ k x y - CR (k+1) x y) φ)
    (meet : 0 ≤ Q n o (nb+m₁) (fun x y => CL m₁ x y + CR m₁ x y) φ) :
    0 ≤ start + ∑ m ∈ Icc 1 m₁, (Q n (o+m-1) (nb+1) (H m) φ +
      ∑ k ∈ range (m-1), Q n (o+m-2-k) (nb+k+2) (Z m (k+1)) φ) + Q n (o+m₁) nb D φ := by
  -- one step
  have main : ∀ m, m ≤ m₁ → ∑ k ∈ range m, Q n (o+m-1-k) (nb+k+1) (P m k) φ - Q n (o+m) nb (S m) φ +
      Q n o (nb+m) (CL m) φ ≤ start + ∑ m ∈ Icc 1 m, (Q n (o+m-1) (nb+1) (H m) φ +
        ∑ k ∈ range (m-1), Q n (o+m-2-k) (nb+k+2) (Z m (k+1)) φ) := by
    intro m
    induction m with
    | zero => intro _; simpa [sub_eq_add_neg, add_comm] using left
    | succ m ih =>
      intro h
      have ih := ih (by omega)
      rw [sum_Icc_succ_top (by omega)]
      have b := Q_nonneg (n := n) (lo := o+m) (φ := φ) (bot (m+1) (by omega) h)
      simp only [Q_sub, Q_add] at b
      rw [Q_lft (by omega), Q_rgt (by omega), Nat.add_sub_cancel] at b
      -- the levels, summed up
      have t : ∀ j, j ≤ m → 0 ≤ ∑ k ∈ range j, Q n (o+m-1-k) (nb+k+2) (Z (m+1) (k+1)) φ +
          ∑ k ∈ range j, Q n (o+m-1-k) (nb+k+1) (P m k) φ + Q n (o+m) (nb+1) (R (m+1) 0) φ +
          Q n (o+m) (nb+1) (P (m+1) 0) φ - ∑ k ∈ range (j+1), Q n (o+m-k) (nb+k+1) (P (m+1) k) φ -
          Q n (o+m-j) (nb+j+1) (R (m+1) j) φ := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j jh =>
          intro h2
          have jh := jh (by omega)
          have l := Q_nonneg (n := n) (lo := o+m-1-j) (φ := φ) (lev (m+1) h j (by omega))
          simp only [Q_sub, Q_add] at l
          rw [show nb+j+2 = (nb+j+1)+1 by ring, Q_lft (by omega), Q_rgt (by omega),
              Nat.add_sub_cancel,
            show o+m-1-j+1 = o+m-j by omega] at l
          rw [sum_range_succ, sum_range_succ (fun k => Q n (o+m-1-k) (nb+k+1) (P m k) φ),
              sum_range_succ _ (j+1)]
          rw [show o+m-(j+1) = o+m-1-j by omega, show nb+(j+1)+1 = nb+j+1+1 by ring]
          rw [show nb+j+2 = nb+j+1+1 by ring]
          linarith
      have t := t m le_rfl
      have ez : ∀ k, o+(m+1)-2-k = o+m-1-k := fun k => by omega
      simp only [ez, Nat.add_sub_cancel, show o+(m+1)-1 = o+m by omega]
      rw [show o+m+1 = o+(m+1) by ring] at b
      have l := levL m (by omega)
      simp only [Q_sub, Q_add] at l
      rw [Q_rgt (by omega)] at l
      rw [show o+m-m = o by omega] at t
      rw [show nb+(m+1) = nb+m+1 by ring]
      linarith
  have mm := main m₁ le_rfl
  -- right end
  have r0 := right
  simp only [Q_sub] at r0
  have r : ∀ j, j ≤ m₁ → 0 ≤ Q n (o+m₁) nb (CR 0) φ + ∑ k ∈ range j,
      Q n (o+m₁-1-k) (nb+k+1) (P m₁ k) φ -
      Q n (o+m₁-j) (nb+j) (CR j) φ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j jh =>
      intro h
      have jh := jh (by omega)
      have l := levR j (by omega)
      simp only [Q_sub, Q_add] at l
      rw [Q_lft (by omega), show o+m₁-1-j+1 = o+m₁-j by omega] at l
      rw [sum_range_succ, show o+m₁-(j+1) = o+m₁-1-j by omega, show nb+(j+1) = nb+j+1 by ring]
      linarith
  have r := r m₁ le_rfl
  have s := meet
  rw [Q_add] at s
  rw [show o+m₁-m₁ = o by omega] at r
  linarith

end
end Theory.KitaevGap.Window
