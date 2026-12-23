import Mathlib

/-! Windows of a chain of bits. A state is a function of `x < 2^n`, bit `i` of `x` is site `i`.
`Q n lo w M φ` is the quadratic form of a matrix `M` that acts on the sites `lo, …, lo+w-1`.
`sweep` adds up the inequalities of a certificate from left to right. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

abbrev Mat := ℕ → ℕ → ℝ

def Q (n lo w : ℕ) (M : Mat) (φ : ℕ → ℝ) : ℝ :=
  ∑ u ∈ range (2^lo), ∑ v ∈ range (2^(n-lo-w)), ∑ x ∈ range (2^w), ∑ y ∈ range (2^w),
    M x y * (φ (u + 2^lo*(x + 2^w*v)) * φ (u + 2^lo*(y + 2^w*v)))

/-- `M` acts on all but the last site of a window with `w+1` sites. -/
def rgt (w : ℕ) (M : Mat) : Mat := fun x y => if x/2^w = y/2^w then M (x%2^w) (y%2^w) else 0
/-- `M` acts on all but the first site. -/
def lft (M : Mat) : Mat := fun x y => if x%2 = y%2 then M (x/2) (y/2) else 0
def Psd (w : ℕ) (M : Mat) : Prop := ∀ f : ℕ → ℝ, 0 ≤ ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), M x y * (f x * f y)
def one : Mat := fun x y => if x = y then 1 else 0

theorem split_high (N : ℕ) (f : ℕ → ℝ) : ∑ x ∈ range (N*2), f x = ∑ b ∈ range 2, ∑ x ∈ range N, f (x + N*b) := by
  rw [mul_two, sum_range_add, sum_range_succ, sum_range_one]
  simp [add_comm]

theorem split_low (N : ℕ) (f : ℕ → ℝ) : ∑ x ∈ range (N*2), f x = ∑ b ∈ range 2, ∑ x ∈ range N, f (b + 2*x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show (N+1)*2 = N*2+1+1 by ring, sum_range_succ, sum_range_succ, ih]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    rw [show N*2 = 2*N by ring, show 1+2*N = 2*N+1 by ring]; ring

variable {n lo w : ℕ} {M M' : Mat} {φ : ℕ → ℝ}

theorem Q_nonneg (h : Psd w M) : 0 ≤ Q n lo w M φ :=
  sum_nonneg fun u _ => sum_nonneg fun v _ => h fun x => φ (u + 2^lo*(x + 2^w*v))

theorem Q_add : Q n lo w (fun x y => M x y + M' x y) φ = Q n lo w M φ + Q n lo w M' φ := by
  simp only [Q, add_mul, sum_add_distrib]

theorem Q_sub : Q n lo w (fun x y => M x y - M' x y) φ = Q n lo w M φ - Q n lo w M' φ := by
  simp only [Q, sub_mul, sum_sub_distrib]

theorem Q_smul (c : ℝ) : Q n lo w (fun x y => c * M x y) φ = c * Q n lo w M φ := by
  simp only [Q, mul_assoc, mul_sum]

theorem Q_zero : Q n lo w (fun _ _ => 0) φ = 0 := by simp [Q]

theorem Q_rgt (h : lo+w+1 ≤ n) : Q n lo (w+1) (rgt w M) φ = Q n lo w M φ := by
  have e : 2^(n-lo-w) = 2^(n-lo-(w+1))*2 := by rw [← pow_succ]; congr 1; omega
  have p : 0 < 2^w := by positivity
  simp only [Q]
  refine sum_congr rfl fun u _ => ?_
  symm
  rw [e, split_low]
  refine sum_comm.trans (sum_congr rfl fun v _ => ?_)
  symm
  rw [pow_succ 2 w, split_high]
  refine sum_congr rfl fun b hb => sum_congr rfl fun x hx => ?_
  rw [split_high]
  have hx' := mem_range.1 hx
  have dv : ∀ y < 2^w, ∀ c, (y + 2^w*c)/2^w = c := fun y hy c => by
    rw [Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt hy, zero_add]
  have md : ∀ y < 2^w, ∀ c, (y + 2^w*c)%2^w = y := fun y hy c => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  rw [sum_eq_single b]
  · refine sum_congr rfl fun y hy => ?_
    have hy' := mem_range.1 hy
    rw [rgt, dv x hx', dv y hy', if_pos rfl, md x hx', md y hy',
      show x + 2^w*b + 2^w*2*v = x + 2^w*(b+2*v) by ring, show y + 2^w*b + 2^w*2*v = y + 2^w*(b+2*v) by ring]
  · intro c _ hc
    refine sum_eq_zero fun y hy => ?_
    rw [rgt, dv x hx', dv y (mem_range.1 hy), if_neg (Ne.symm hc), zero_mul]
  · intro h; exact absurd hb h

theorem Q_lft (h : lo+w+1 ≤ n) : Q n lo (w+1) (lft M) φ = Q n (lo+1) w M φ := by
  simp only [Q]
  symm
  rw [pow_succ 2 lo, split_high, show n-(lo+1)-w = n-lo-(w+1) by omega]
  refine sum_comm.trans (sum_congr rfl fun u _ => ?_)
  refine sum_comm.trans (sum_congr rfl fun v _ => ?_)
  symm
  rw [pow_succ 2 w, split_low]
  refine sum_congr rfl fun b hb => sum_congr rfl fun x hx => ?_
  rw [split_low]
  have b2 := mem_range.1 hb
  rw [sum_eq_single b]
  · refine sum_congr rfl fun y hy => ?_
    rw [lft, show (b+2*x)%2 = b by omega, show (b+2*y)%2 = b by omega, if_pos rfl,
      show (b+2*x)/2 = x by omega, show (b+2*y)/2 = y by omega,
      show u + 2^lo*(b+2*x+2^w*2*v) = u + 2^lo*b + 2^lo*2*(x+2^w*v) by ring,
      show u + 2^lo*(b+2*y+2^w*2*v) = u + 2^lo*b + 2^lo*2*(y+2^w*v) by ring]
  · intro c hc hcb
    have c2 := mem_range.1 hc
    refine sum_eq_zero fun y hy => ?_
    rw [lft, show (b+2*x)%2 = b by omega, show (c+2*y)%2 = c by omega, if_neg (Ne.symm hcb), zero_mul]
  · intro h; exact absurd hb h

/-- **The sweep.** Windows with right end `e = o+m+nb-1`, `m = 0, …, m₁`, in a chain with `n` sites.
`S m`, `P m k`, `R m k` act on the last `nb`, `nb+k+1`, `nb+k+1` sites up to `e`.
`CL k`, `CR k` close the left and the right end; with fewer windows than levels they meet. `H m`, `X m`, `Z m k` are what the certificate pays with. -/
theorem sweep {nb K m₁ o : ℕ} (hn : o+m₁+nb ≤ n) {S H X : ℕ → Mat} {P R Z : ℕ → ℕ → Mat}
    {CL CR : ℕ → Mat} {D : Mat} {start : ℝ} (hm : K ≤ m₁ ∨ m₁ < K ∧ Psd (nb+m₁) fun x y => CL m₁ x y + CR m₁ x y) (φ : ℕ → ℝ)
    (P0 : ∀ m, P m K = fun _ _ => 0) (R0 : ∀ m, R m K = fun _ _ => 0) (L0 : CL K = fun _ _ => 0) (C0 : CR K = fun _ _ => 0)
    (bot : ∀ m, 1 ≤ m → m ≤ m₁ → Psd (nb+1) fun x y =>
      H m x y + X m x y + lft (S m) x y - rgt nb (S (m-1)) x y - P m 0 x y - R m 0 x y)
    (lev : ∀ m, 1 ≤ m → m ≤ m₁ → ∀ k < K, Psd (nb+k+2) fun x y =>
      Z m (k+1) x y + rgt (nb+k+1) (P (m-1) k) x y + lft (R m k) x y - P m (k+1) x y - R m (k+1) x y)
    (left : Q n o nb (CL 0) φ - Q n o nb (S 0) φ ≤ start)
    (levL : ∀ k < K, Psd (nb+k+1) fun x y => rgt (nb+k) (CL k) x y + R (k+1) k x y - CL (k+1) x y)
    (right : Psd nb fun x y => D x y - S m₁ x y - CR 0 x y)
    (levR : ∀ k < K, Psd (nb+k+1) fun x y => lft (CR k) x y + P m₁ k x y - CR (k+1) x y) :
    0 ≤ start + ∑ m ∈ Icc 1 m₁, (Q n (o+m-1) (nb+1) (H m) φ + Q n (o+m-1) (nb+1) (X m) φ +
      ∑ k ∈ range (min K (m-1)), Q n (o+m-2-k) (nb+k+2) (Z m (k+1)) φ) + Q n (o+m₁) nb D φ := by
  -- one step
  have main : ∀ m, m ≤ m₁ → ∑ k ∈ range (min K m), Q n (o+m-1-k) (nb+k+1) (P m k) φ - Q n (o+m) nb (S m) φ +
      Q n o (nb+min K m) (CL (min K m)) φ ≤ start + ∑ m ∈ Icc 1 m, (Q n (o+m-1) (nb+1) (H m) φ +
        Q n (o+m-1) (nb+1) (X m) φ + ∑ k ∈ range (min K (m-1)), Q n (o+m-2-k) (nb+k+2) (Z m (k+1)) φ) := by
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
      -- the levels that fit, summed up
      have t : ∀ j, j ≤ K → j ≤ m → 0 ≤ ∑ k ∈ range j, Q n (o+m-1-k) (nb+k+2) (Z (m+1) (k+1)) φ +
          ∑ k ∈ range j, Q n (o+m-1-k) (nb+k+1) (P m k) φ + Q n (o+m) (nb+1) (R (m+1) 0) φ +
          Q n (o+m) (nb+1) (P (m+1) 0) φ - ∑ k ∈ range (j+1), Q n (o+m-k) (nb+k+1) (P (m+1) k) φ -
          Q n (o+m-j) (nb+j+1) (R (m+1) j) φ := by
        intro j
        induction j with
        | zero => intro _ _; simp
        | succ j jh =>
          intro h1 h2
          have jh := jh (by omega) (by omega)
          have l := Q_nonneg (n := n) (lo := o+m-1-j) (φ := φ) (lev (m+1) (by omega) h j (by omega))
          simp only [Q_sub, Q_add] at l
          rw [show nb+j+2 = (nb+j+1)+1 by ring, Q_lft (by omega), Q_rgt (by omega), Nat.add_sub_cancel,
            show o+m-1-j+1 = o+m-j by omega] at l
          rw [sum_range_succ, sum_range_succ (fun k => Q n (o+m-1-k) (nb+k+1) (P m k) φ), sum_range_succ _ (j+1)]
          rw [show o+m-(j+1) = o+m-1-j by omega, show nb+(j+1)+1 = nb+j+1+1 by ring]
          rw [show nb+j+2 = nb+j+1+1 by ring]
          linarith
      have t := t (min K m) (min_le_left _ _) (min_le_right _ _)
      have ez : ∀ k, o+(m+1)-2-k = o+m-1-k := fun k => by omega
      have ep : ∀ k, o+(m+1)-1-k = o+m-k := fun k => by omega
      simp only [ez, Nat.add_sub_cancel, show o+(m+1)-1 = o+m by omega]
      rw [show o+m+1 = o+(m+1) by ring] at b
      rcases Nat.lt_or_ge m K with hk | hk
      · rw [min_eq_right hk.le] at t ih ⊢
        rw [min_eq_right (show m+1 ≤ K by omega)]
        have l := Q_nonneg (n := n) (lo := o) (φ := φ) (levL m hk)
        simp only [Q_sub, Q_add] at l
        rw [Q_rgt (by omega)] at l
        rw [show o+m-m = o by omega] at t
        rw [show nb+(m+1) = nb+m+1 by ring]
        linarith
      · rw [min_eq_left hk] at t ih ⊢
        rw [min_eq_left (show K ≤ m+1 by omega)]
        rw [R0, Q_zero, sum_range_succ, P0, Q_zero] at t
        rw [L0, Q_zero] at ih ⊢
        linarith
  have mm := main m₁ le_rfl
  -- right end
  have r0 := Q_nonneg (n := n) (lo := o+m₁) (φ := φ) right
  simp only [Q_sub] at r0
  have r : ∀ j, j ≤ K → j ≤ m₁ → 0 ≤ Q n (o+m₁) nb (CR 0) φ + ∑ k ∈ range j, Q n (o+m₁-1-k) (nb+k+1) (P m₁ k) φ -
      Q n (o+m₁-j) (nb+j) (CR j) φ := by
    intro j
    induction j with
    | zero => intro _ _; simp
    | succ j jh =>
      intro h h'
      have jh := jh (by omega) (by omega)
      have l := Q_nonneg (n := n) (lo := o+m₁-1-j) (φ := φ) (levR j (by omega))
      simp only [Q_sub, Q_add] at l
      rw [Q_lft (by omega), show o+m₁-1-j+1 = o+m₁-j by omega] at l
      rw [sum_range_succ, show o+m₁-(j+1) = o+m₁-1-j by omega, show nb+(j+1) = nb+j+1 by ring]
      linarith
  rcases hm with hm | ⟨hm, short⟩
  · rw [min_eq_left hm, L0, Q_zero] at mm
    have r := r K le_rfl hm
    rw [C0, Q_zero] at r
    linarith
  · rw [min_eq_right hm.le] at mm
    have r := r m₁ hm.le le_rfl
    have s := Q_nonneg (n := n) (lo := o) (φ := φ) short
    rw [Q_add] at s
    rw [show o+m₁-m₁ = o by omega] at r
    linarith

end
end Theory.KitaevCut.Window
