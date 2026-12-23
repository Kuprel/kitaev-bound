import Kitaev.Gap.RingLow

/-! The number of runs of bonds from windows. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Ring
open Finset Theory.ManyBitPauli KitaevPauli KitaevPauli.Ring
open KitaevCut.Window
open scoped Fin.CommRing
noncomputable section

/-- The parity of the first `w` bits. -/
def pb : ℕ → ℕ → Bool
  | 0, _ => false
  | w+1, x => xor (pb w x) (x.testBit w)

theorem pb_xor (w x y : ℕ) : pb w (x ^^^ y) = xor (pb w x) (pb w y) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [pb, pb, pb, ih, Nat.testBit_xor]
    cases pb w x <;> cases pb w y <;> cases x.testBit w <;> cases y.testBit w <;> rfl

theorem pb_high {w x : ℕ} {t : ℕ} (h : ∀ i < w, t.testBit i = false) : pb w (x ^^^ t) = pb w x := by
  have : ∀ w, (∀ i < w, t.testBit i = false) → pb w t = false := by
    intro w
    induction w with
    | zero => intro _; rfl
    | succ w ih => intro h; rw [pb, ih fun i hi => h i (by omega), h w (by omega)]; rfl
  rw [pb_xor, this w h, Bool.xor_false]

/-- Flips `s` of the bonds of a run. -/
def gm (s : ℕ) : ℕ := s ^^^ (2*s)

theorem gm_bit (s i : ℕ) :
    (gm s).testBit i = xor (s.testBit i) (decide (0 < i) && s.testBit (i-1)) := by
  rw [gm, Nat.testBit_xor, show 2*s = 2^1*s by ring, Nat.testBit_two_pow_mul]
  rcases i with _ | i
  · simp
  · rw [decide_eq_true (by omega : i+1 ≥ 1), decide_eq_true (by omega : 0 < i+1)]

theorem gm_lt {r s : ℕ} (h : s < 2^r) : gm s < 2^(r+1) := by
  refine Nat.xor_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))) ?_
  rw [pow_succ]; omega

theorem gm_add {r s : ℕ} (h : s < 2^r) (b : ℕ) (hb : b < 2) :
    gm (s+2^r*b) = gm s ^^^ (if b = 1 then 3 <<< r else 0) := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp
  · refine Nat.eq_of_testBit_eq fun i => ?_
    have t : ∀ i, (s+2^r*1).testBit i = xor (s.testBit i) (decide (i = r)) := by
      intro i
      rw [add_comm, Nat.testBit_two_pow_mul_add _ h]
      by_cases c : i < r
      · rw [if_pos c, decide_eq_false (by omega), Bool.xor_false]
      · rw [if_neg c, Nat.testBit_lt_two_pow (lt_of_lt_of_le h
            (Nat.pow_le_pow_right (by norm_num) (by omega))), Bool.false_xor]
        by_cases d : i = r
        · subst d; simp
        · rw [decide_eq_false d]; exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
    rw [if_pos rfl, Nat.testBit_xor, gm_bit, gm_bit, t, t, three_bit]
    rcases i with _ | i
    · by_cases c : 0 = r <;> simp [c]
    · have e : decide (i+1 = r ∨ i+1 = r+1) = xor (decide (i+1 = r)) (decide (i = r)) := by
        by_cases c : i = r
        · subst c; simp
        · by_cases d : i+1 = r <;> simp [c, d]
      rw [e, Nat.add_sub_cancel]
      cases s.testBit (i+1) <;> cases s.testBit i <;> cases decide (i+1 = r) <;>
          cases decide (i = r) <;> simp

/-- Every word with even parity is one product of flips. -/
theorem gm_count (r : ℕ) :
    ∀ z < 2^(r+1), ∑ s ∈ range (2^r), (if z = gm s then (1:ℝ) else 0) = if pb (r+1) z
    = false then 1 else 0 := by
  induction r with
  | zero =>
    intro z hz
    rcases (show z = 0 ∨ z = 1 by simp at hz; omega) with rfl | rfl <;> simp [gm, pb]
  | succ r ih =>
    intro z hz
    have three : ∀ i, (3 <<< r).testBit i = decide (i = r ∨ i = r+1) := three_bit r
    have lt3 : 3 <<< r < 2^(r+1+1) := three_lt (by omega)
    rw [pow_succ, split_high, sum_range_succ, sum_range_one]
    have e : ∀ b < 2, ∑ s ∈ range (2^r), (if z = gm (s+2^r*b) then (1:ℝ) else 0)
        = ∑ s ∈ range (2^r), if z ^^^ (if b = 1 then 3 <<< r else 0) = gm s then 1 else 0 := by
      intro b hb
      refine sum_congr rfl fun s hs => if_congr ?_ rfl rfl
      rw [gm_add (mem_range.1 hs) b hb]
      constructor
      · intro h; rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      · intro h; rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [e 0 (by norm_num), e 1 (by norm_num), if_neg (by norm_num), if_pos rfl, Nat.xor_zero]
    have big : ∀ y, y.testBit (r+1) = true → ∑ s ∈ range (2^r), (if y = gm s then (1:ℝ) else 0)
        = 0 := fun y hy =>
      sum_eq_zero fun s hs => if_neg fun h => by
        rw [h, Nat.testBit_lt_two_pow (gm_lt (mem_range.1 hs))] at hy; exact absurd hy (by decide)
    have small : ∀ y < 2^(r+1+1), y.testBit (r+1) = false → y < 2^(r+1) := fun y hy h => by
      by_contra c
      have : y.testBit (r+1) = true := by
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
        rw [show 2^(r+1)+u = 2^(r+1)*1+u by ring, Nat.testBit_two_pow_mul_add _
            (by rw [pow_succ 2 (r+1)] at hy; omega)]
        simp
      rw [h] at this; exact absurd this (by decide)
    cases hb : z.testBit (r+1)
    · rw [ih z (small z hz hb), big (z ^^^ (3 <<< r)) (by rw [Nat.testBit_xor, hb, three]; simp),
          add_zero, show pb (r+1+1) z = xor (pb (r+1) z) (z.testBit (r+1)) from rfl, hb,
          Bool.xor_false]
    · have h' : (z ^^^ (3 <<< r)).testBit (r+1) = false := by rw [Nat.testBit_xor, hb, three]; simp
      rw [big z hb, zero_add, ih _ (small _ (Nat.xor_lt_two_pow hz lt3) h'), pb_xor,
          show pb (r+1+1) z = xor (pb (r+1) z) (z.testBit (r+1)) from rfl, hb]
      have : pb (r+1) (3 <<< r) = true := by
        rw [pb, three]
        have : pb r (3 <<< r) = false := by
          have := pb_high (w := r) (x := 0) (t := 3 <<< r) fun i hi => by
            rw [three]; exact decide_eq_false (by omega)
          rw [Nat.zero_xor] at this
          rw [this]
          have : ∀ w, pb w 0 = false := fun w => by induction w with
            | zero => rfl
            | succ w ih => rw [pb, ih]; simp
          exact this r
        rw [this]; simp
      rw [this]

/-- The projection on words with fixed parity classes, `2^{-r} [parity x = parity y]`. -/
def parM (r : ℕ) : Mat := fun x y => if pb (r+1) x = pb (r+1) y then 1/2^r else 0

theorem parM_eq {r x y : ℕ} (hx : x < 2^(r+1)) (hy : y < 2^(r+1)) :
    parM r x y = ∑ s ∈ range (2^r), if y = x ^^^ gm s then 1/2^r else 0 := by
  have := gm_count r (x ^^^ y) (Nat.xor_lt_two_pow hx hy)
  have e : ∀ s, (y = x ^^^ gm s ↔ x ^^^ y = gm s) := fun s => by
    constructor
    · intro h; rw [h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · intro h; rw [← h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  simp only [e]
  have : ∑ s ∈ range (2^r), (if x ^^^ y = gm s then (1:ℝ)/2^r else 0)
      = (∑ s ∈ range (2^r), if x ^^^ y = gm s then (1:ℝ) else 0) * (1/2^r) := by
    rw [sum_mul]; exact sum_congr rfl fun s _ => by split_ifs <;> ring
  rw [this, gm_count r _ (Nat.xor_lt_two_pow hx hy), parM, pb_xor]
  cases pb (r+1) x <;> cases pb (r+1) y <;> simp

variable {N : ℕ} [NeZero N]

theorem av_dec (f : Bits N → ℝ) (j : Fin N) :
    ∀ r, r+1 ≤ N → ∀ t < 2^N, av r j f (dec j t) = (∑ s ∈ range (2^r), f (dec j (t ^^^ gm s)))/2^r
    := by
  intro r
  induction r with
  | zero => intro _ t _; simp [av, gm]
  | succ r ih =>
    intro hr t ht
    have q : 3 <<< r < 2^N := three_lt (by omega)
    have sp : av (r+1) j f (dec j t) = (av r j f (dec j t)
        + av r j f (pairFlip (j + (r : Fin N)) (dec j t)))/2 := rfl
    rw [sp, ← dec_flip j t (by omega : r+1 < N), ih (by omega) t ht,
        ih (by omega) _ (Nat.xor_lt_two_pow ht q), pow_succ, split_high, sum_range_succ,
        sum_range_one]
    have a : ∑ s ∈ range (2^r), f (dec j (t ^^^ gm (s+2^r*0))) = ∑ s ∈ range (2^r),
        f (dec j (t ^^^ gm s)) := by simp
    have b : ∑ s ∈ range (2^r), f (dec j (t ^^^ gm (s+2^r*1))) = ∑ s ∈ range (2^r),
        f (dec j (t ^^^ (3 <<< r) ^^^ gm s)) := by
      refine sum_congr rfl fun s hs => ?_
      rw [gm_add (mem_range.1 hs) 1 (by norm_num), if_pos rfl, Nat.xor_assoc,
          Nat.xor_comm (3 <<< r)]
    rw [a, b, pow_succ (2:ℝ), ← add_div, div_div]

theorem RQ_par {r : ℕ} (h : r+1 ≤ N) (f : Bits N → ℝ) : RQ (r+1) (parM r) f = Bf r f := by
  rw [RQ, Bf]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_dec j, split3 (show 0+(r+1) ≤ N by omega), Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => sum_congr rfl fun x hx => ?_
  have hu := mem_range.1 hu
  have hx := mem_range.1 hx
  have g : ∀ s ∈ range (2^r), gm s < 2^(r+1) := fun s hs => gm_lt (mem_range.1 hs)
  have lt : u + 2^0*(x + 2^(r+1)*v) < 2^N := by
    have hv := mem_range.1 hv
    have hu0 : u = 0 := by simpa using hu
    subst hu0
    have p : 2^N = 2^(r+1)*2^(N-0-(r+1)) := by rw [← pow_add]; congr 1; omega
    rw [p, zero_add, pow_zero, one_mul]
    calc x+2^(r+1)*v < 2^(r+1)+2^(r+1)*v := by omega
      _ = 2^(r+1)*(v+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hv
  rw [av_dec f j r h _ lt, sum_congr rfl fun y hy => by rw [parM_eq hx (mem_range.1 hy), sum_mul]]
  rw [sum_comm, mul_div_assoc', mul_sum, sum_div]
  refine sum_congr rfl fun s hs => ?_
  have e := xor_mid (lo := 0) (w := r+1) (u := u) (x := x) (v := v) (t := gm s) hu hx (g s hs)
  rw [Nat.shiftLeft_zero] at e
  rw [e]
  simp only [ite_mul, zero_mul, sum_ite_eq']
  rw [if_pos (mem_range.2 (Nat.xor_lt_two_pow hx (g s hs))), fr, fr]
  ring

/-- `r` empty sites at the places `1, …, r` of a window with `r+2` sites. -/
def midE (r : ℕ) : Mat := fun x y => if x = y then (if x/2%2^r = 0 then 1 else 0) else 0
/-- The projection at the places `1, …, r+1` of a window with `r+3` sites. -/
def midP (r : ℕ) : Mat := lft (rgt (r+1) (parM r))

theorem RQ_midP {r : ℕ} (h : r+3 ≤ N) (f : Bits N → ℝ) : RQ (r+3) (midP r) f = Bf r f := by
  rw [midP, show r+3 = (r+1+1)+1 by ring, RQ_lft (by omega), RQ_rgt (by omega), RQ_par (by omega)]

theorem RQ_midE {r : ℕ} (h : r+2 ≤ N) (f : Bits N → ℝ) :
    RQ (r+2) (midE r) f = ∑ x, cnt r x * f x^2 := by
  have e : ∀ j : Fin N, Q N 0 (r+2) (midE r) (fr f j) = ∑ x, run r (j+1) x * f x^2 := by
    intro j
    rw [← sum_dec j, split3 (show 0+(r+2) ≤ N by omega), Q]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => sum_congr rfl fun x hx => ?_
    have hu := mem_range.1 hu
    have hx' := mem_range.1 hx
    have lt : u + 2^0*(x + 2^(r+2)*v) < 2^N := by
      have hv := mem_range.1 hv
      have hu0 : u = 0 := by simpa using hu
      subst hu0
      have p : 2^N = 2^(r+2)*2^(N-0-(r+2)) := by rw [← pow_add]; congr 1; omega
      rw [p, zero_add, pow_zero, one_mul]
      calc x+2^(r+2)*v < 2^(r+2)+2^(r+2)*v := by omega
        _ = 2^(r+2)*(v+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hv
    have em : emp 1 r (u + 2^0*(x + 2^(r+2)*v)) = if x/2%2^r = 0 then 1 else 0 := by
      have hu0 : u = 0 := by simpa using hu
      subst hu0
      rw [emp, zero_add, pow_zero, one_mul, pow_one,
        show x+2^(r+2)*v = x + 2*(2^r*(2*v)) by rw [pow_add]; ring,
        Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_mod_self_left]
    rw [← show ((1:ℕ) : Fin N) = 1 from Nat.cast_one, ← emp_run j (by omega) lt, em]
    simp only [midE, ite_mul, zero_mul, sum_ite_eq, if_pos hx, fr]
    ring_nf
  simp only [RQ, e, cnt, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addRight (1 : Fin N)) _ _ fun j => rfl

/-! ### The two certificates of the ring -/

/-- **The noise certificate of the ring.** -/
theorem noise_cert {nb K r p : ℕ} {e C νq dν : ℝ} (he : 0 ≤ e) (hC : 0 ≤ C) (hr : r+3 ≤ nb+K+1)
    (hr' : nb+2 ≤ r+3) (h1 : 1 ≤ p) (hp : p+1 < nb+1) {S : Mat} {P R : ℕ → Mat}
    (P0 : P K = fun _ _ => 0) (R0 : R K = fun _ _ => 0)
    (bot : Psd (nb+1) fun x y => C * bond (1+e) p x y + νq * one x y + lft S x y - rgt nb S x y
    - P 0 x y - R 0 x y) {T : Mat}
    (tch : ∀ x < 2^(r+3), ∀ y < 2^(r+3), touch (1+e) r x y ≤ T x y)
    (lev : ∀ k < K, Psd (nb+k+2) fun x y => (if nb+k+2 = r+3 then dν * fullM r x y - T x y else 0)
    + rgt (nb+k+1) (P k) x y + lft (R k) x y - P (k+1) x y - R (k+1) x y) :
    NoiseLow e r (nb+K+1) C νq dν := by
  intro N _ hN f
  -- first for functions without signs
  have pos : ∀ f : Bits N → ℝ, (∀ x, 0 ≤ f x) → Noi (1+e) r f
      ≤ C * EF (1+e) f + νq * (N * ∑ x, f x^2) + dν * ∑ x, cnt r x * f x^2 := by
    intro f hf
    obtain ⟨k₀, hk⟩ := Nat.exists_eq_add_of_le hr'
    have c := ring_cert (f := f) hN (H := fun x y => C * bond (1+e) p x y + νq * one x y)
        (Z := fun k x y => if nb+k+1 = r+3 then dν * fullM r x y - T x y else 0) P0 R0 bot
      (fun k hk => by simpa only [add_assoc, one_add_one_eq_two] using lev k hk)
    have a : RQ (nb+1) (fun x y => C * bond (1+e) p x y + νq * one x y) f
        = C * EF (1+e) f + νq * (N * ∑ x, f x^2) := by
      rw [RQ_add, ← RQ_bond (w := nb+1) (i := p) (by omega) h1 hp (1+e) f,
          ← RQ_one (w := nb+1) (by omega) f, RQ, RQ, RQ, RQ, mul_sum, mul_sum]
      simp only [Q_smul]
    have b : ∑ k ∈ range K, RQ (nb+k+2) (fun x y => if nb+(k+1)+1
        = r+3 then dν * fullM r x y - T x y else 0) f = RQ (r+3)
        (fun x y => dν * fullM r x y - T x y) f := by
      rw [sum_eq_single_of_mem k₀ (mem_range.2 (by omega))]
      · rw [show nb+k₀+2 = r+3 by omega]
        simp only [show nb+(k₀+1)+1 = r+3 by omega, if_true]
      · intro k _ hne
        simp only [show ¬ nb+(k+1)+1 = r+3 by omega, if_false]
        exact RQ_zero
    have t : RQ (r+3) (touch (1+e) r) f ≤ RQ (r+3) T f :=
      sum_le_sum fun j _ => Q_mono tch fun x => hf _
    have d : RQ (r+3) (fun x y => dν * fullM r x y - T x y) f = dν * ∑ x,
        cnt r x * f x^2 - RQ (r+3) T f := by
      rw [RQ_sub, ← RQ_full (by omega) f, RQ, RQ, RQ, mul_sum]
      simp only [Q_smul]
    rw [RQ_touch (by omega)] at t
    rw [a, b, d] at c
    linarith
  have a := pos (fun x => |f x|) fun x => abs_nonneg _
  simp only [sq_abs] at a
  have b := abs_Noi (show 1 ≤ 1+e by linarith) r f
  have c := mul_le_mul_of_nonneg_left (abs_EF (show 1 ≤ 1+e by linarith) f) hC
  linarith

/-- **The certificate for two kinds of runs.** -/
theorem two_cert {nb K r p : ℕ} {e C θ : ℝ} (hr : r+3 ≤ nb+K+1) (hr' : nb+2 ≤ r+2) (h1 : 1 ≤ p)
    (hp : p+1 < nb+1) {S : Mat} {P R : ℕ → Mat}
    (P0 : P K = fun _ _ => 0) (R0 : R K = fun _ _ => 0)
    (bot : Psd (nb+1) fun x y => C * bond (1+e) p x y - θ * one x y + lft S x y - rgt nb S x y
    - P 0 x y - R 0 x y)
    (lev : ∀ k < K, Psd (nb+k+2) fun x y => ((if nb+k+2 = r+2 then midE r x y else 0)
    + (if nb+k+2 = r+3 then midP r x y else 0)) + rgt (nb+k+1) (P k) x y + lft (R k) x y
    - P (k+1) x y - R (k+1) x y) :
    TwoLow e r (nb+K+1) C θ := by
  intro N _ hN f
  obtain ⟨k₀, hk⟩ := Nat.exists_eq_add_of_le hr'
  have c := ring_cert (f := f) hN (H := fun x y => C * bond (1+e) p x y - θ * one x y)
    (Z := fun k x y => (if nb+k+1 = r+2 then midE r x y else 0)
        + (if nb+k+1 = r+3 then midP r x y else 0)) P0 R0 bot
    (fun k hk => by simpa only [add_assoc, one_add_one_eq_two] using lev k hk)
  have a : RQ (nb+1) (fun x y => C * bond (1+e) p x y - θ * one x y) f
      = C * EF (1+e) f - θ * (N * ∑ x, f x^2) := by
    rw [RQ_sub, ← RQ_bond (w := nb+1) (i := p) (by omega) h1 hp (1+e) f,
        ← RQ_one (w := nb+1) (by omega) f, RQ, RQ, RQ, RQ, mul_sum, mul_sum]
    simp only [Q_smul]
  have pick : ∀ (M : Mat) (w k₁ : ℕ), k₁ < K → nb+k₁+2 = w →
      ∑ k ∈ range K, RQ (nb+k+2) (fun x y => if nb+(k+1)+1 = w then M x y else 0) f = RQ w M f := by
    intro M w k₁ h hw
    rw [sum_eq_single_of_mem k₁ (mem_range.2 h)]
    · rw [hw]
      simp only [show nb+(k₁+1)+1 = w by omega, if_true]
    · intro k _ hne
      simp only [show ¬ nb+(k+1)+1 = w by omega, if_false]
      exact RQ_zero
  have b : ∑ k ∈ range K, RQ (nb+k+2) (fun x y => (if nb+(k+1)+1 = r+2 then midE r x y else 0)
      + (if nb+(k+1)+1 = r+3 then midP r x y else 0)) f = ∑ x, cnt r x * f x^2 + Bf r f := by
    rw [sum_congr rfl fun k _ => RQ_add, sum_add_distrib, pick _ _ k₀ (by omega) (by omega),
        pick _ _ (k₀+1) (by omega) (by omega), RQ_midE (by omega), RQ_midP (by omega)]
  rw [a, b] at c
  linarith

end
end Theory.KitaevGap.Ring
