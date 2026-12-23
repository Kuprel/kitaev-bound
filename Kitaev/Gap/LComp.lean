import Kitaev.Gap.Hard
import Kitaev.Gap.Noise
import Kitaev.Gap.Lab

/-! Levels and closings from small matrices, for vectors with a definite first and last spin, and
the geometric
continuation of the stored levels. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Window
open Finset KitaevCut.Window
noncomputable section

abbrev Blk := LFam.Blk

/-- The stored levels `0, …, K`, continued with the factor `lam`. -/
def tail (lam : ℝ) (K : ℕ) (A : ℕ → Blk) (k : ℕ) :
    Blk := fun s t i j => lam^(k-K) * A (min k K) s t i j
/-- The level after a stored one. -/
def nxt (lam : ℝ) (K : ℕ) (A : ℕ → Blk) (k : ℕ) :
    Blk := fun s t i j => if k < K then A (k+1) s t i j else lam * A K s t i j

theorem tail_succ (lam : ℝ) (K : ℕ) (A : ℕ → Blk) (k : ℕ) :
    tail lam K A (k+1) = fun s t i j => lam^(k-K) * nxt lam K A (min k K) s t i j := by
  funext s t i j
  rw [tail, nxt]
  rcases Nat.lt_or_ge k K with h | h
  · rw [min_eq_left h.le, if_pos h, min_eq_left (show k+1 ≤ K from h), show k+1-K = 0 by omega,
        show k-K = 0 by omega]
  · rw [min_eq_right h, if_neg (lt_irrefl _), min_eq_right (show K ≤ k+1 by omega), show k+1-K
        = (k-K)+1 by omega, pow_succ]
    ring
theorem tail_zero (lam : ℝ) (K : ℕ) (A : ℕ → Blk) : tail lam K A 0 = A 0 := by
  funext s t i j; rw [tail, Nat.zero_sub, Nat.zero_min, pow_zero, one_mul]

theorem Psd_mul {w : ℕ} {M : Mat} {μ : ℝ} (hμ : 0 ≤ μ) (h : Psd w M) :
    Psd w fun x y => μ * M x y := fun f => by
  have e : ∑ x ∈ range (2^w), ∑ y ∈ range (2^w), μ * M x y * (f x * f y) = μ * ∑ x ∈ range (2^w),
      ∑ y ∈ range (2^w), M x y * (f x * f y) := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [e]; exact mul_nonneg hμ (h f)

theorem rgt_mul {w x y : ℕ} {M M' : Mat} {μ : ℝ} (h : ∀ x y, M' x y = μ * M x y) :
    rgt w M' x y = μ * rgt w M x y := by
  rw [rgt, rgt]; split_ifs
  · exact h _ _
  · rw [mul_zero]
theorem lft_mul {x y : ℕ} {M M' : Mat} {μ : ℝ} (h : ∀ x y, M' x y = μ * M x y) :
    lft M' x y = μ * lft M x y := by
  rw [lft, lft]; split_ifs
  · exact h _ _
  · rw [mul_zero]

/-- A matrix that keeps the first spin. -/
theorem Psd_first {m : ℕ} {M : Mat} (keep : ∀ x < 2^(m+1), ∀ y < 2^(m+1), x%2 ≠ y%2 → M x y = 0)
    (h : ∀ s < 2, Pos (2^m) fun p q => M (s+2*p) (s+2*q)) : Psd (m+1) M := by
  refine Psd_cls (N := 2) (m := 2^m) (fun x => x%2) (fun x _ => Nat.mod_lt _ (by norm_num))
      (fun s p q => M (s+2*p) (s+2*q)) (fun p x => if x/2 = p then 1 else 0)
    (fun x hx y hy => ?_) h
  have lx : x/2 < 2^m := by rw [pow_succ] at hx; omega
  have ly : y/2 < 2^m := by rw [pow_succ] at hy; omega
  by_cases e : x%2 = y%2
  · rw [if_pos e, sum_eq_single (x/2), sum_eq_single (y/2)]
    · rw [if_pos rfl, if_pos rfl, mul_one, mul_one, Nat.mod_add_div, e, Nat.mod_add_div]
    · intro q _ hq; rw [if_neg (Ne.symm hq), mul_zero, mul_zero]
    · intro hn; exact absurd (mem_range.2 ly) hn
    · intro p _ hp; exact sum_eq_zero fun q _ => by rw [if_neg (Ne.symm hp), zero_mul, mul_zero]
    · intro hn; exact absurd (mem_range.2 lx) hn
  · rw [if_neg e, keep x hx y hy e]

/-- A matrix that keeps the first and the last spin. -/
theorem Psd_ends {m : ℕ} {M : Mat} (keep : ∀ x < 2^(m+2), ∀ y < 2^(m+2),
    ¬(x%2 = y%2 ∧ x/2^(m+1) = y/2^(m+1)) → M x y = 0)
    (h : ∀ s < 2, ∀ t < 2, Pos (2^m) fun p q => M (s+2*p+2^(m+1)*t) (s+2*q+2^(m+1)*t)) :
    Psd (m+2) M := by
  have two : ∀ x < 2^(m+2), x/2^(m+1) < 2 := fun x hx => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hx
  have back : ∀ x, x%2+2*(x/2%2^m)+2^(m+1)*(x/2^(m+1)) = x := fun x => by
    have e1 := Nat.mod_add_div (x/2) (2^m)
    have e2 := Nat.mod_add_div x 2
    have e3 : x/2/2^m = x/2^(m+1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e3] at e1
    generalize x/2^(m+1) = q at *
    have : 2^(m+1)*q = 2*(2^m*q) := by rw [pow_succ]; ring
    rw [this]; omega
  refine Psd_cls (N := 4) (m := 2^m) (fun x => x%2 + 2*(x/2^(m+1)))
      (fun x hx => by have := two x hx; omega)
    (fun c p q => M (c%2+2*p+2^(m+1)*(c/2)) (c%2+2*q+2^(m+1)*(c/2)))
        (fun p x => if x/2%2^m = p then 1 else 0) (fun x hx y hy => ?_)
    fun c hc => h _ (Nat.mod_lt _ (by norm_num)) _ (by omega)
  have lx : x/2%2^m < 2^m := Nat.mod_lt _ (by positivity)
  have ly : y/2%2^m < 2^m := Nat.mod_lt _ (by positivity)
  have c1 : ∀ z, (z%2 + 2*(z/2^(m+1)))%2 = z%2 ∧ (z%2 + 2*(z/2^(m+1)))/2 = z/2^(m+1) := fun z => by
    omega
  by_cases e : x%2 = y%2 ∧ x/2^(m+1) = y/2^(m+1)
  · rw [if_pos (by rw [e.1, e.2]), sum_eq_single (x/2%2^m), sum_eq_single (y/2%2^m)]
    · rw [if_pos rfl, if_pos rfl, mul_one, mul_one, (c1 x).1, (c1 x).2, back, e.1, e.2, back]
    · intro q _ hq; rw [if_neg (Ne.symm hq), mul_zero, mul_zero]
    · intro hn; exact absurd (mem_range.2 ly) hn
    · intro p _ hp; exact sum_eq_zero fun q _ => by rw [if_neg (Ne.symm hp), zero_mul, mul_zero]
    · intro hn; exact absurd (mem_range.2 lx) hn
  · rw [if_neg (by intro q; exact e ⟨by omega, by omega⟩), keep x hx y hy e]

namespace LFam
variable {d nb : ℕ} {I : Lab d} (F : LFam d nb I) {k x y : ℕ}

theorem P_mul (μ : ℝ) (A : Blk) : F.P (fun s t i j => μ * A s t i j) k x y = μ * F.P A k x y := by
  rw [P, P]; split_ifs
  · rw [mul_sum]; refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  · rw [mul_zero]
theorem Q_mul (μ : ℝ) (A : Blk) : F.Q (fun s t i j => μ * A s t i j) k x y = μ * F.Q A k x y := by
  rw [Q, Q]; split_ifs
  · rw [mul_sum]; refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  · rw [mul_zero]
theorem Cf_mul (μ : ℝ) (A : Blk) :
    F.Cf (fun s i j => μ * A s 0 i j) k x y = μ * F.Cf (fun s => A s 0) k x y := by
  rw [Cf, Cf]; split_ifs
  · rw [mul_sum]; refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  · rw [mul_zero]
theorem C1_mul (μ : ℝ) (A : Mat) : F.C1 (fun i j => μ * A i j) k x y = μ * F.C1 A k x y := by
  rw [C1, C1, mul_sum]; refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun q _ => by ring

/-- Only vectors with the first spin of the word. -/
theorem only_fs {a : ℕ} (la : a < 2^(nb+k)) (f : ℕ → ℝ) :
    ∑ o ∈ range (2*d), f o * F.V k o a = ∑ p ∈ range d, f (I.pf (a%2) p) * F.V k (I.pf (a%2) p) a :=
  by
  rw [← I.sum_fs (Nat.mod_lt a (by norm_num)) fun o => f o * F.V k o a]
  refine sum_congr rfl fun i hi => ?_
  split_ifs with h
  · rfl
  · by_cases z : F.V k i a = 0
    · rw [z, mul_zero]
    · exact absurd (F.van k i (mem_range.1 hi) a la z).1.symm h
/-- Only vectors with the last spin of the word. -/
theorem only_ls {a : ℕ} (la : a < 2^(nb+k)) (f : ℕ → ℝ) :
    ∑ o ∈ range (2*d), f o * F.V k o a = ∑ p ∈ range d, f (I.pl (a/2^(nb+k-1)) p) * F.V k
    (I.pl (a/2^(nb+k-1)) p) a := by
  have nb1 := F.nb1
  rw [← I.sum_ls (two_div (by rwa [Nat.sub_add_cancel (show 1 ≤ nb+k by omega)])) fun o =>
      f o * F.V k o a]
  refine sum_congr rfl fun i hi => ?_
  split_ifs with h
  · rfl
  · by_cases z : F.V k i a = 0
    · rw [z, mul_zero]
    · exact absurd (F.van k i (mem_range.1 hi) a la z).2.symm h

theorem pull (X : Mat) (v w : ℕ → ℝ) (N M : ℕ) :
    ∑ i ∈ range N, ∑ j ∈ range M, X i j * (v i * w j) = ∑ i ∈ range N,
    (∑ j ∈ range M, X i j * w j) * v i :=
  sum_congr rfl fun i _ => by rw [sum_mul]; exact sum_congr rfl fun j _ => by ring

theorem two_fs (X : Mat) {a b : ℕ} (la : a < 2^(nb+k)) (lb : b < 2^(nb+k)) :
    ∑ i ∈ range (2*d), ∑ j ∈ range (2*d), X i j * (F.V k i a * F.V k j b) =
      ∑ p ∈ range d, ∑ q ∈ range d, X (I.pf (a%2) p) (I.pf (b%2) q)
      * (F.V k (I.pf (a%2) p) a * F.V k (I.pf (b%2) q) b) := by
  rw [pull X (fun i => F.V k i a) (fun j => F.V k j b), F.only_fs la,
      pull (fun p q => X (I.pf (a%2) p) (I.pf (b%2) q)) (fun p => F.V k (I.pf (a%2) p) a)
      (fun q => F.V k (I.pf (b%2) q) b)]
  exact sum_congr rfl fun p _ => by rw [F.only_fs lb]
theorem two_ls (X : Mat) {a b : ℕ} (la : a < 2^(nb+k)) (lb : b < 2^(nb+k)) :
    ∑ i ∈ range (2*d), ∑ j ∈ range (2*d), X i j * (F.V k i a * F.V k j b) =
      ∑ p ∈ range d, ∑ q ∈ range d, X (I.pl (a/2^(nb+k-1)) p) (I.pl (b/2^(nb+k-1)) q)
      * (F.V k (I.pl (a/2^(nb+k-1)) p) a * F.V k (I.pl (b/2^(nb+k-1)) q) b) := by
  rw [pull X (fun i => F.V k i a) (fun j => F.V k j b), F.only_ls la,
    pull (fun p q => X (I.pl (a/2^(nb+k-1)) p) (I.pl (b/2^(nb+k-1)) q))
        (fun p => F.V k (I.pl (a/2^(nb+k-1)) p) a) (fun q => F.V k (I.pl (b/2^(nb+k-1)) q) b)]
  exact sum_congr rfl fun p _ => by rw [F.only_ls lb]

/-- Blocks by the first spin. -/
theorem exp_fs (A : Blk) (t : ℕ) {a b : ℕ} (la : a < 2^(nb+k)) (lb : b < 2^(nb+k)) :
    ∑ i ∈ range (2*d), ∑ j ∈ range (2*d), oQ I A t i j * (F.V k i a * F.V k j b) =
      if a%2 = b%2 then ∑ p ∈ range d, ∑ q ∈ range d, A (a%2) t p q
      * (F.V k (I.pf (a%2) p) a * F.V k (I.pf (a%2) q) b) else 0 := by
  rw [F.two_fs _ la lb]
  have sa : a%2 < 2 := Nat.mod_lt _ (by norm_num)
  have sb : b%2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h : a%2 = b%2
  · rw [if_pos h, ← h]
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    obtain ⟨-, p1, p2⟩ := I.hpf _ sa p (mem_range.1 hp)
    obtain ⟨-, q1, q2⟩ := I.hpf _ sa q (mem_range.1 hq)
    rw [oQ, p1, q1, p2, q2, if_pos rfl]
  · rw [if_neg h]
    refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
    rw [oQ, (I.hpf _ sa p (mem_range.1 hp)).2.1, (I.hpf _ sb q (mem_range.1 hq)).2.1, if_neg h,
        zero_mul]
/-- Blocks by the last spin. -/
theorem exp_ls (A : Blk) (s : ℕ) {a b : ℕ} (la : a < 2^(nb+k)) (lb : b < 2^(nb+k)) :
    ∑ i ∈ range (2*d), ∑ j ∈ range (2*d), oP I A s i j * (F.V k i a * F.V k j b) =
      if a/2^(nb+k-1) = b/2^(nb+k-1) then ∑ p ∈ range d, ∑ q ∈ range d, A s (a/2^(nb+k-1)) p q *
        (F.V k (I.pl (a/2^(nb+k-1)) p) a * F.V k (I.pl (a/2^(nb+k-1)) q) b) else 0 := by
  rw [F.two_ls _ la lb]
  have nb1 := F.nb1
  have sa : a/2^(nb+k-1) < 2 := two_div (by rwa [Nat.sub_add_cancel (show 1 ≤ nb+k by omega)])
  have sb : b/2^(nb+k-1) < 2 := two_div (by rwa [Nat.sub_add_cancel (show 1 ≤ nb+k by omega)])
  by_cases h : a/2^(nb+k-1) = b/2^(nb+k-1)
  · rw [if_pos h, ← h]
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    obtain ⟨-, p1, p2⟩ := I.hpl _ sa p (mem_range.1 hp)
    obtain ⟨-, q1, q2⟩ := I.hpl _ sa q (mem_range.1 hq)
    rw [oP, p1, q1, p2, q2, if_pos rfl]
  · rw [if_neg h]
    refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
    rw [oP, (I.hpl _ sa p (mem_range.1 hp)).2.1, (I.hpl _ sb q (mem_range.1 hq)).2.1, if_neg h,
        zero_mul]

theorem half {w x : ℕ} (hx : x < 2^(w+1)) : x/2 < 2^w := by rw [pow_succ] at hx; omega
theorem last_half {w : ℕ} (hw : 1 ≤ w) (x : ℕ) : x/2/2^(w-1) = x/2^w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hw
  rw [Nat.add_sub_cancel, Nat.div_div_eq_div_mul, ← pow_succ']

/-- A closing on the right, for first spin `s`. -/
def lvR (C A C' : Blk) (s : ℕ) : Mat := fun i j => oQ I C 0 i j + oP I A s i j - F.cQ C' s 0 i j

include F in
theorem lvR_psd {C A C' : Blk} (h : ∀ s < 2, Pos (2*d) (F.lvR C A C' s)) :
    Psd (nb+k+1) fun x y => lft (F.Cf (fun s => C s 0) k) x y + F.P A k x y
    - F.Cf (fun s => C' s 0) (k+1) x y := by
  have nb1 := F.nb1
  refine Psd_cls (N := 2) (fun x => x%2) (fun x _ => Nat.mod_lt _ (by norm_num)) (F.lvR C A C')
      (fun i x => F.V k i (x/2)) (fun x hx y hy => ?_) h
  have lx := half hx
  have ly := half hy
  rw [lft, P, Cf]
  by_cases e : x%2 = y%2
  · have s2 : x%2 < 2 := Nat.mod_lt _ (by norm_num)
    have e1 := F.exp_fs (k := k) C 0 lx ly
    have e2 := F.exp_ls (k := k) A (x%2) lx ly
    rw [last_half (by omega), last_half (by omega)] at e2
    have e3 : ∑ p ∈ range d, ∑ q ∈ range d, C' (x%2) 0 p q
        * (F.V (k+1) (I.pf (x%2) p) x * F.V (k+1) (I.pf (x%2) q) y) =
        ∑ i ∈ range (2*d), ∑ j ∈ range (2*d), F.cQ C' (x%2) 0 i j * (F.V k i (x/2) * F.V k j (y/2))
            := by
      rw [sum_congr rfl fun p hp => sum_congr rfl fun q hq => by
        rw [F.V_l (I.hpf _ s2 p (mem_range.1 hp)).1 hx rfl,
            F.V_l (I.hpf _ s2 q (mem_range.1 hq)).1 hy e.symm]]
      exact col2 (C' (x%2) 0) (fun p o => F.L (I.pf (x%2) p) (x%2) o)
          (fun q o => F.L (I.pf (x%2) q) (x%2) o) _ _
    have e4 : (if x%2 = y%2 ∧ x/2^(nb+k) = y/2^(nb+k) then ∑ p ∈ range d, ∑ q ∈ range d,
        A (x%2) (x/2^(nb+k)) p q * (F.V k (I.pl (x/2^(nb+k)) p) (x/2) * F.V k (I.pl (x/2^(nb+k)) q)
            (y/2)) else 0) =
        ∑ i ∈ range (2*d), ∑ j ∈ range (2*d), oP I A (x%2) i j * (F.V k i (x/2) * F.V k j (y/2)) :=
          by
      rw [e2]; exact if_congr (by tauto) rfl rfl
    rw [if_pos e, ← e1, e4, Cf, if_pos e, e3, if_pos e]
    simp only [lvR, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · rw [if_neg e, if_neg fun h => e h.1, Cf, if_neg e, if_neg e]; ring

/-- A closing on the left, for first spin `s`. Index `t d + p`. -/
def lvL (C A C' : Blk) (s : ℕ) :
    Mat := fun α β => (if α/d = β/d then C s 0 (α%d) (β%d) + A s (α/d) (α%d) (β%d) else 0) -
  ∑ p ∈ range d, ∑ q ∈ range d, C' s 0 p q * (F.R (I.pf s p) (α/d) (I.pf s (α%d)) * F.R (I.pf s q)
      (β/d) (I.pf s (β%d)))

include F in
theorem lvL_psd {C A C' : Blk} {s : ℕ} (hs : s < 2) (h : Pos (2*d) (F.lvL C A C' s)) :
    Pos (2^(nb+k)) fun x y =>
    rgt (nb+k) (F.Cf (fun s => C s 0) k) (s+2*x) (s+2*y) + F.Q A k (s+2*x) (s+2*y)
    - F.Cf (fun s => C' s 0) (k+1) (s+2*x) (s+2*y) := by
  have nb1 := F.nb1
  have lw : ∀ x < 2^(nb+k), s+2*x < 2^(nb+k+1) := fun x hx => by rw [pow_succ]; omega
  have fw : ∀ x, (s+2*x)%2 = s := fun x => by omega
  have fm : ∀ x, (s+2*x)%2^(nb+k)%2 = s := fun x => by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ nb+k by omega)
    rw [hm, Nat.mod_mod_of_dvd _ ⟨2^m, by rw [pow_succ]; ring⟩]; omega
  have ml : ∀ x, (s+2*x)%2^(nb+k) < 2^(nb+k) := fun x => Nat.mod_lt _ (by positivity)
  refine Psd_congr (w := nb+k) (fun x hx y hy => ?_) (rd_psd (D := 2*d) (d := d)
      (a := fun x i => (s+2*x)/2^(nb+k)*d+i)
    (v := fun i x => F.V k (I.pf s i) ((s+2*x)%2^(nb+k))) (fun x hx i hi => ?_) h)
  · have tx : (s+2*x)/2^(nb+k) < 2 := two_div (lw x hx)
    have ty : (s+2*y)/2^(nb+k) < 2 := two_div (lw y hy)
    set T := (s+2*x)/2^(nb+k) with hT
    set U := (s+2*y)/2^(nb+k) with hU
    set v := (s+2*x)%2^(nb+k) with hv
    set w := (s+2*y)%2^(nb+k) with hw
    have r : ∀ x' < 2^(nb+k), ∀ t, (s+2*x')/2^(nb+k) = t →
        ∀ i < 2*d, F.V (k+1) i (s+2*x') = ∑ p ∈ range d,
        F.R i t (I.pf s p) * F.V k (I.pf s p) ((s+2*x')%2^(nb+k)) := by
      intro x' hx' t ht i hi
      have := F.only_fs (k := k) (ml x') (fun o => F.R i t o)
      rw [F.V_r hi (lw x' hx') ht, this, fm]
    have e3 : ∑ p ∈ range d, ∑ q ∈ range d, C' s 0 p q * (F.V (k+1) (I.pf s p) (s+2*x) * F.V (k+1)
        (I.pf s q) (s+2*y)) =
        ∑ i ∈ range d, ∑ j ∈ range d, (∑ p ∈ range d, ∑ q ∈ range d,
            C' s 0 p q * (F.R (I.pf s p) T (I.pf s i) * F.R (I.pf s q) U (I.pf s j))) *
          (F.V k (I.pf s i) v * F.V k (I.pf s j) w) := by
      rw [sum_congr rfl fun p hp => sum_congr rfl fun q hq => by
        rw [r x hx T rfl _ (I.hpf s hs p (mem_range.1 hp)).1,
            r y hy U rfl _ (I.hpf s hs q (mem_range.1 hq)).1]]
      exact col2 (C' s 0) (fun p o => F.R (I.pf s p) T (I.pf s o))
          (fun q o => F.R (I.pf s q) U (I.pf s o)) _ _
    have fv : v%2 = s := fm x
    have fv' : w%2 = s := fm y
    rw [rgt, Q, Cf, Cf]
    simp only [fw, fv, fv', if_true, true_and, ← hT, ← hU, ← hv, ← hw]
    rw [e3, rd]
    simp only [← hT, ← hU, ← hv, ← hw]
    have ev : ∀ i ∈ range d, ∀ j ∈ range d, F.lvL C A C' s (T*d+i) (U*d+j)
        = (if T = U then C s 0 i j + A s T i j else 0) -
        ∑ p ∈ range d, ∑ q ∈ range d, C' s 0 p q * (F.R (I.pf s p) T (I.pf s i) * F.R (I.pf s q) U
            (I.pf s j)) := by
      intro i hi j hj
      rw [lvL, (Fam.decL (mem_range.1 hi)).1, (Fam.decL (mem_range.1 hi)).2,
          (Fam.decL (mem_range.1 hj)).1, (Fam.decL (mem_range.1 hj)).2]
    have e5 : ∑ i ∈ range d, ∑ j ∈ range d, F.lvL C A C' s (T*d+i) (U*d+j)
        * (F.V k (I.pf s i) v * F.V k (I.pf s j) w) =
        ∑ i ∈ range d, ∑ j ∈ range d, ((if T = U then C s 0 i j + A s T i j else 0) -
        ∑ p ∈ range d, ∑ q ∈ range d, C' s 0 p q * (F.R (I.pf s p) T (I.pf s i) * F.R (I.pf s q) U
            (I.pf s j))) * (F.V k (I.pf s i) v * F.V k (I.pf s j) w) :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [ev i hi j hj]
    rw [e5]
    by_cases e : T = U
    · rw [if_pos e, if_pos e]
      simp only [if_pos e, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · rw [if_neg e, if_neg e, add_zero, zero_sub, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [if_neg e]; ring
  · have := two_div (lw x hx)
    rcases (show ∀ q < 2, q = 0 ∨ q = 1 by omega) _ this with q | q <;> simp only [q] <;> omega

/-- The closing at a hard right end. Index `s d + p`. -/
def lvX (C A C' : Blk) : Mat :=
  fun α β => (if α/d = β/d then C 0 0 (α%d) (β%d) + A (α/d) 1 (α%d) (β%d) else 0) -
  ∑ p ∈ range d, ∑ q ∈ range d, C' 0 0 p q * (F.L (I.pl 1 p) (α/d) (I.pl 1 (α%d)) * F.L (I.pl 1 q)
      (β/d) (I.pl 1 (β%d)))

include F in
theorem lvX_psd {C A C' : Blk} (h : Pos (2*d) (F.lvX C A C')) :
    Psd (nb+k) (dn1 (nb+k) fun x y => lft (F.C1 (C 0 0) k) x y + F.P A k x y
    - F.C1 (C' 0 0) (k+1) x y) := by
  have nb1 := F.nb1
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ nb+k by omega)
  have lw : ∀ x < 2^(nb+k), x+2^(nb+k) < 2^(nb+k+1) := fun x hx => by rw [pow_succ 2 (nb+k)]; omega
  have tw : ∀ x < 2^(nb+k), (x+2^(nb+k))/2^(nb+k) = 1 := fun x hx => by
    rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hx]
  have hl : ∀ x < 2^(nb+k), (x+2^(nb+k))/2 < 2^(nb+k) := fun x hx => half (lw x hx)
  have tl : ∀ x < 2^(nb+k), (x+2^(nb+k))/2/2^(nb+k-1) = 1 := fun x hx => by
    rw [last_half (by omega), tw x hx]
  refine Psd_congr (fun x hx y hy => ?_) (rd_psd (D := 2*d) (d := d)
      (a := fun x i => (x+2^(nb+k))%2*d+i)
    (v := fun i x => F.V k (I.pl 1 i) ((x+2^(nb+k))/2)) (fun x hx i hi => ?_) h)
  · have r : ∀ x' < 2^(nb+k), ∀ s, (x'+2^(nb+k))%2 = s →
        ∀ i < 2*d, F.V (k+1) i (x'+2^(nb+k)) = ∑ p ∈ range d,
        F.L i s (I.pl 1 p) * F.V k (I.pl 1 p) ((x'+2^(nb+k))/2) := by
      intro x' hx' s hs i hi
      have := F.only_ls (k := k) (hl x' hx') (fun o => F.L i s o)
      rw [F.V_l hi (lw x' hx') hs, this, tl x' hx']
    show lft (F.C1 (C 0 0) k) (x+2^(nb+k)) (y+2^(nb+k)) + F.P A k (x+2^(nb+k)) (y+2^(nb+k))
        - F.C1 (C' 0 0) (k+1) (x+2^(nb+k)) (y+2^(nb+k)) = _
    rw [lft, P, tw x hx, tw y hy, C1, C1]
    set T := (x+2^(nb+k))%2 with hT
    set U := (y+2^(nb+k))%2 with hU
    set v := (x+2^(nb+k))/2 with hv
    set w := (y+2^(nb+k))/2 with hw
    have e3 : ∑ p ∈ range d, ∑ q ∈ range d, C' 0 0 p q * (F.V (k+1) (I.pl 1 p) (x+2^(nb+k)) * F.V
        (k+1) (I.pl 1 q) (y+2^(nb+k))) =
        ∑ i ∈ range d, ∑ j ∈ range d, (∑ p ∈ range d, ∑ q ∈ range d,
            C' 0 0 p q * (F.L (I.pl 1 p) T (I.pl 1 i) * F.L (I.pl 1 q) U (I.pl 1 j))) *
          (F.V k (I.pl 1 i) v * F.V k (I.pl 1 j) w) := by
      rw [sum_congr rfl fun p hp => sum_congr rfl fun q hq => by
        rw [r x hx T rfl _ (I.hpl 1 (by norm_num) p (mem_range.1 hp)).1,
            r y hy U rfl _ (I.hpl 1 (by norm_num) q (mem_range.1 hq)).1]]
      exact col2 (C' 0 0) (fun p o => F.L (I.pl 1 p) T (I.pl 1 o))
          (fun q o => F.L (I.pl 1 q) U (I.pl 1 o)) _ _
    have ev : ∀ i ∈ range d, ∀ j ∈ range d, F.lvX C A C' (T*d+i) (U*d+j)
        = (if T = U then C 0 0 i j + A T 1 i j else 0) -
        ∑ p ∈ range d, ∑ q ∈ range d, C' 0 0 p q * (F.L (I.pl 1 p) T (I.pl 1 i) * F.L (I.pl 1 q) U
            (I.pl 1 j)) := by
      intro i hi j hj
      rw [lvX, (Fam.decL (mem_range.1 hi)).1, (Fam.decL (mem_range.1 hi)).2,
          (Fam.decL (mem_range.1 hj)).1, (Fam.decL (mem_range.1 hj)).2]
    have e5 : ∑ i ∈ range d, ∑ j ∈ range d, F.lvX C A C' (T*d+i) (U*d+j)
        * (F.V k (I.pl 1 i) v * F.V k (I.pl 1 j) w) =
        ∑ i ∈ range d, ∑ j ∈ range d, ((if T = U then C 0 0 i j + A T 1 i j else 0) -
        ∑ p ∈ range d, ∑ q ∈ range d, C' 0 0 p q * (F.L (I.pl 1 p) T (I.pl 1 i) * F.L (I.pl 1 q) U
            (I.pl 1 j))) * (F.V k (I.pl 1 i) v * F.V k (I.pl 1 j) w) :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [ev i hi j hj]
    rw [e3, rd]
    simp only [← hT, ← hU, ← hv, ← hw]
    rw [e5]
    by_cases e : T = U
    · rw [if_pos e, if_pos ⟨e, trivial⟩]
      simp only [if_pos e, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · rw [if_neg e, if_neg fun h => e h.1, add_zero, zero_sub, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by rw [if_neg e]; ring
  · have : (x+2^(nb+k))%2 < 2 := Nat.mod_lt _ (by norm_num)
    rcases (show ∀ q < 2, q = 0 ∨ q = 1 by omega) _ this with q | q <;> simp only [q] <;> omega

include F in
/-- The two closings where they meet, for first spin `s`. -/
theorem meet_psd {C A : Blk} {s : ℕ} (hs : s < 2) (h : Pos d fun p q => C s 0 p q + A s 0 p q) :
    Pos (2^(nb+k-1)) fun x y =>
    F.Cf (fun s => C s 0) k (s+2*x) (s+2*y) + F.Cf (fun s => A s 0) k (s+2*x) (s+2*y) := by
  refine Psd_congr (w := nb+k-1) (fun x hx y hy => ?_) (rd_psd (D := d) (d := d) (a := fun _ i => i)
    (v := fun i x => F.V k (I.pf s i) (s+2*x)) (fun x hx i hi => hi) h)
  have fw : ∀ x, (s+2*x)%2 = s := fun x => by omega
  rw [Cf, Cf, rd]
  simp only [fw, if_true, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

include F in
/-- A chain that is one window, with a hard end on both sides. -/
theorem short_psd {C A : Blk} {T : Mat} (h2 : 2 ≤ nb) (h : Pos d T)
    (e : ∀ p < d, ∀ q < d, I.ls (I.pf 0 p) = 1 → I.ls (I.pf 0 q) = 1 →
    T p q = C 0 0 p q + A 0 0 (I.rl (I.pf 0 p)) (I.rl (I.pf 0 q))) :
    Psd (nb-2+k) (ud (nb-2+k) fun x y => F.Cf (fun s => C s 0) k x y + F.C1 (A 0 0) k x y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
  rw [Nat.add_sub_cancel]
  have lw : ∀ x < 2^(m+k), 2*x+2^(m+k+1) < 2^(m+2+k) := fun x hx => by
    rw [show m+2+k = m+k+1+1 by ring, pow_succ 2 (m+k+1), pow_succ 2 (m+k)]; omega
  have fw : ∀ x, (2*x+2^(m+k+1))%2 = 0 := fun x => by rw [pow_succ]; omega
  have tw : ∀ x < 2^(m+k), (2*x+2^(m+k+1))/2^(m+2+k-1) = 1 := fun x hx => by
    rw [show m+2+k-1 = m+k+1 by omega, Nat.add_div_right _ (by positivity),
        Nat.div_eq_of_lt (by rw [pow_succ]; omega)]
  refine Psd_congr (fun x hx y hy => ?_) (rd_psd (D := d) (d := d) (a := fun _ i => i)
      (v := fun i x => F.V k (I.pf 0 i) (2*x+2^(m+k+1))) (fun x hx i hi => hi) h)
  show F.Cf (fun s => C s 0) k (2*x+2^(m+k+1)) (2*y+2^(m+k+1))
      + F.C1 (A 0 0) k (2*x+2^(m+k+1)) (2*y+2^(m+k+1)) = _
  have c1 : F.C1 (A 0 0) k (2*x+2^(m+k+1)) (2*y+2^(m+k+1)) = ∑ p ∈ range d, ∑ q ∈ range d,
      oP I (fun _ _ => A 0 0) 0 (I.pf 0 p) (I.pf 0 q) *
      (F.V k (I.pf 0 p) (2*x+2^(m+k+1)) * F.V k (I.pf 0 q) (2*y+2^(m+k+1))) := by
    have e1 := F.two_fs (k := k) (oP I (fun _ _ => A 0 0) 0) (lw x hx) (lw y hy)
    have e2 := F.exp_ls (k := k) (fun _ _ => A 0 0) 0 (lw x hx) (lw y hy)
    rw [tw x hx, tw y hy, if_pos rfl] at e2
    rw [fw, fw] at e1
    rw [C1, ← e2, e1]
  rw [c1, Cf, fw, fw, if_pos rfl, rd]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  have ip := (I.hpf 0 (by norm_num) p (mem_range.1 hp)).1
  have iq := (I.hpf 0 (by norm_num) q (mem_range.1 hq)).1
  by_cases z1 : F.V k (I.pf 0 p) (2*x+2^(m+k+1)) = 0
  · rw [z1]; ring
  by_cases z2 : F.V k (I.pf 0 q) (2*y+2^(m+k+1)) = 0
  · rw [z2]; ring
  have l1 := (F.van k _ ip _ (lw x hx) z1).2
  have l2 := (F.van k _ iq _ (lw y hy) z2).2
  rw [tw x hx] at l1
  rw [tw y hy] at l2
  rw [e p (mem_range.1 hp) q (mem_range.1 hq) l1.symm l2.symm, oP, ← l1, ← l2, if_pos rfl]; ring

/-! ### With the continuation -/
variable {lam : ℝ} {K : ℕ}

include F in
theorem lvl_tail (l0 : 0 ≤ lam) {u v : ℝ} {Y : Blk} {A B C : ℕ → Blk}
    (h : ∀ s < 2, ∀ t < 2, Pos (2*d)
    (F.lvl u v 1 Y (A (min k K)) (B (min k K)) (C (min k K)) (nxt lam K A (min k K))
    (nxt lam K C (min k K)) s t)) :
    Psd (nb+k+2) fun x y => lam^(k-K) * F.Z Y k x y + u * rgt (nb+k+1) (F.P (tail lam K A k) k) x y
    + v * rgt (nb+k+1) (F.P (tail lam K B k) k) x y +
      lft (F.Q (tail lam K C k) k) x y - F.P (tail lam K A (k+1)) (k+1) x y
      - F.Q (tail lam K C (k+1)) (k+1) x y := by
  refine Psd_congr' (Psd_mul (pow_nonneg l0 (k-K)) (F.lvl_psd (k := k) h)) fun x y => ?_
  rw [tail_succ, tail_succ, F.P_mul, F.Q_mul, rgt_mul (M' := F.P (tail lam K A k) k)
      (M := F.P (A (min k K)) k) (μ := lam^(k-K)) fun x y => F.P_mul _ _,
    rgt_mul (M' := F.P (tail lam K B k) k) (M := F.P (B (min k K)) k) (μ := lam^(k-K)) fun x y =>
        F.P_mul _ _, lft_mul (M' := F.Q (tail lam K C k) k) (M := F.Q (C (min k K)) k)
        (μ := lam^(k-K)) fun x y => F.Q_mul _ _]
  ring

include F in
theorem lvR_tail (l0 : 0 ≤ lam) {C A : ℕ → Blk} (h : ∀ s < 2,
    Pos (2*d) (F.lvR (C (min k K)) (A (min k K)) (nxt lam K C (min k K)) s)) :
    Psd (nb+k+1) fun x y => lft (F.Cf (fun s => tail lam K C k s 0) k) x y
    + F.P (tail lam K A k) k x y - F.Cf (fun s => tail lam K C (k+1) s 0) (k+1) x y := by
  refine Psd_congr' (Psd_mul (pow_nonneg l0 (k-K)) (F.lvR_psd (k := k) h)) fun x y => ?_
  rw [tail_succ, F.Cf_mul (lam^(k-K)) (nxt lam K C (min k K)),
      lft_mul (M' := F.Cf (fun s => tail lam K C k s 0) k) (M := F.Cf (fun s => C (min k K) s 0) k)
      (μ := lam^(k-K)) fun x y => F.Cf_mul _ (C (min k K)),
    show F.P (tail lam K A k) k x y = _ from F.P_mul _ _]
  ring

include F in
theorem lvL_tail (l0 : 0 ≤ lam) {C A : ℕ → Blk} {s : ℕ} (hs : s < 2)
    (h : Pos (2*d) (F.lvL (C (min k K)) (A (min k K)) (nxt lam K C (min k K)) s)) :
    Psd (nb+k) fun x y => rgt (nb+k) (F.Cf (fun s => tail lam K C k s 0) k) (s+2*x) (s+2*y)
    + F.Q (tail lam K A k) k (s+2*x) (s+2*y) -
      F.Cf (fun s => tail lam K C (k+1) s 0) (k+1) (s+2*x) (s+2*y) := by
  refine Psd_congr' (Psd_mul (pow_nonneg l0 (k-K)) (F.lvL_psd (k := k) hs h)) fun x y => ?_
  rw [tail_succ, F.Cf_mul (lam^(k-K)) (nxt lam K C (min k K)),
      rgt_mul (M' := F.Cf (fun s => tail lam K C k s 0) k) (M := F.Cf (fun s => C (min k K) s 0) k)
      (μ := lam^(k-K)) fun x y => F.Cf_mul _ (C (min k K)),
    show F.Q (tail lam K A k) k (s+2*x) (s+2*y) = _ from F.Q_mul _ _]
  ring

include F in
theorem lvX_tail (l0 : 0 ≤ lam) {C A : ℕ → Blk} (h : Pos (2*d)
    (F.lvX (C (min k K)) (A (min k K)) (nxt lam K C (min k K)))) :
    Psd (nb+k) (dn1 (nb+k) fun x y => lft (F.C1 (tail lam K C k 0 0) k) x y
    + F.P (tail lam K A k) k x y - F.C1 (tail lam K C (k+1) 0 0) (k+1) x y) := by
  refine Psd_congr' (Psd_mul (pow_nonneg l0 (k-K)) (F.lvX_psd (k := k) h)) fun x y => ?_
  simp only [dn1]
  rw [tail_succ, F.C1_mul (lam^(k-K)) (nxt lam K C (min k K) 0 0),
      lft_mul (M' := F.C1 (tail lam K C k 0 0) k) (M := F.C1 (C (min k K) 0 0) k) (μ := lam^(k-K))
      fun x y => F.C1_mul _ (C (min k K) 0 0),
    show F.P (tail lam K A k) k (x+2^(nb+k)) (y+2^(nb+k)) = _ from F.P_mul _ _]
  ring

/-- One word. -/
def unZ (z : ℕ) (w : ℝ) : Blk := fun s t i j => if (s = 0 ∧ t = 0) ∧ i = z ∧ j = z then w else 0
theorem Z_unit {z : ℕ} {v : ℝ} (hz : z < 2*d) (e0 : ∀ w < 2^(nb+k), F.V k z w = if w
    = 0 then v else 0) (w : ℝ)
    (hx : x < 2^(nb+k+2)) (hy : y < 2^(nb+k+2)) : F.Z (unZ z w) k x y = w * v^2 * zz x y := by
  have mx : x/2%2^(nb+k) < 2^(nb+k) := Nat.mod_lt _ (by positivity)
  have my : y/2%2^(nb+k) < 2^(nb+k) := Nat.mod_lt _ (by positivity)
  have w0 : ∀ x, x = 0 ↔ (x%2 = 0 ∧ x/2^(nb+k+1) = 0) ∧ x/2%2^(nb+k) = 0 := fun x => by
    constructor
    · rintro rfl; simp
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have e1 := Nat.mod_add_div (x/2) (2^(nb+k))
      have e3 : x/2/2^(nb+k) = x/2^(nb+k+1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ']
      rw [e3, h2, h3] at e1; omega
  rw [Z]
  have s : ∑ i ∈ range (2*d), ∑ j ∈ range (2*d), unZ z w (x%2) (x/2^(nb+k+1)) i j
      * (F.V k i (x/2%2^(nb+k)) * F.V k j (y/2%2^(nb+k))) =
      if x%2 = 0 ∧ x/2^(nb+k+1) = 0 then w * ((if x/2%2^(nb+k) = 0 then v else 0) * if y/2%2^(nb+k)
          = 0 then v else 0) else 0 := by
    rw [sum_eq_single z, sum_eq_single z]
    · rw [unZ, e0 _ mx, e0 _ my]
      by_cases c : x%2 = 0 ∧ x/2^(nb+k+1) = 0
      · rw [if_pos ⟨c, rfl, rfl⟩, if_pos c]
      · rw [if_neg fun h => c h.1, if_neg c, zero_mul]
    · intro j _ hj; rw [unZ, if_neg fun h => hj h.2.2, zero_mul]
    · intro hn; exact absurd (mem_range.2 hz) hn
    · intro i _ hi; exact sum_eq_zero fun j _ => by rw [unZ, if_neg fun h => hi h.2.1, zero_mul]
    · intro hn; exact absurd (mem_range.2 hz) hn
  rw [s, zz]
  by_cases c1 : x = 0
  · by_cases c2 : y = 0
    · subst c1 c2; simp; left; ring
    · rw [if_neg (show ¬(x = 0 ∧ y = 0) by tauto), mul_zero]
      subst c1
      by_cases c3 : y/2%2^(nb+k) = 0
      · rw [if_neg]
        rintro ⟨h1, h2⟩
        exact c2 ((w0 y).2 ⟨⟨by omega, by rw [← h2]; simp⟩, c3⟩)
      · rw [if_neg c3, mul_zero, mul_zero]; split_ifs <;> rfl
  · rw [if_neg (show ¬(x = 0 ∧ y = 0) by tauto), mul_zero]
    by_cases c3 : x/2%2^(nb+k) = 0
    · rw [if_neg (show ¬(x%2 = 0 ∧ x/2^(nb+k+1) = 0) from fun h => c1 ((w0 x).2 ⟨h, c3⟩))]
      split_ifs <;> rfl
    · rw [if_neg c3, zero_mul, mul_zero]; split_ifs <;> rfl

end LFam
end
end Theory.KitaevGap.Window
