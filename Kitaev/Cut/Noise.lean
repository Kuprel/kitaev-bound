import Kitaev.Cut.RampAct
import Kitaev.Cut.Form

/-! The noise certificate on a chain: one window for every run of the block, soft ends on both sides.
All matrices here act on words. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

/-- A run occupies the sites `2, …, r+1` of a window with `r+3` sites. -/
def full (r x : ℕ) : ℝ := if x/4%2^r = 0 then 1 else 0
/-- The flips that change a run, inside its window. -/
def touch (g : ℝ) (r : ℕ) : Mat := fun x y =>
  ∑ j ∈ range (r+1), if y = x ^^^ (3 <<< (j+1)) then (g - sgnb x j) * |full r x - full r y| else 0
def fullM (r : ℕ) : Mat := fun x y => if x = y then full r x else 0

/-- The change of one run, on the chain. -/
def runN (g : ℝ) (n lo r : ℕ) (φ : ℕ → ℝ) : ℝ := ∑ k ∈ range (n+1), ∑ x ∈ range (2^n),
  (g - sl x k) * |emp (lo+2) r x - emp (lo+2) r (x ^^^ msk n k)| * (φ x * φ (x ^^^ msk n k))

theorem Q_congr' {n lo w : ℕ} {M M' : Mat} (h : ∀ x y, M x y = M' x y) (φ : ℕ → ℝ) : Q n lo w M φ = Q n lo w M' φ := by
  rw [show M = M' from funext fun x => funext fun y => h x y]

theorem sum_Icc_range' (M : ℕ) (f : ℕ → ℝ) : ∑ m ∈ Icc 1 M, f m = ∑ i ∈ range M, f (i+1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem Q_mono {n lo w : ℕ} {M M' : Mat} (h : ∀ x < 2^w, ∀ y < 2^w, M x y ≤ M' x y) {φ : ℕ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    Q n lo w M φ ≤ Q n lo w M' φ :=
  sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun x hx => sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_right (h x (mem_range.1 hx) y (mem_range.1 hy)) (mul_nonneg (hφ _) (hφ _))

theorem emp_win {lo r u v x : ℕ} (hu : u < 2^lo) (hx : x < 2^(r+3)) : emp (lo+2) r (u+2^lo*(x+2^(r+3)*v)) = full r x := by
  rw [emp, full, pow_add 2 lo 2, ← Nat.div_div_eq_div_mul, (low_div hu).2, show (2:ℕ)^2 = 4 by norm_num,
    show x+2^(r+3)*v = x + 4*(2^r*(2*v)) by rw [pow_add]; ring, Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_mod_self_left]

theorem Q_fullM {n lo r : ℕ} (hn : lo+(r+3) ≤ n) (φ : ℕ → ℝ) : Q n lo (r+3) (fullM r) φ = ∑ x ∈ range (2^n), emp (lo+2) r x * φ x^2 := by
  rw [split3 hn, Q]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
  rw [emp_win (mem_range.1 hu) (mem_range.1 hx)]
  simp only [fullM, ite_mul, zero_mul, sum_ite_eq, if_pos hx]
  ring

/-- Bits outside the run do not matter. -/
theorem emp_same {n lo r k : ℕ} (hk : k < lo+1 ∨ lo+1+r < k) (x : ℕ) : emp (lo+2) r (x ^^^ msk n k) = emp (lo+2) r x := by
  have : (x ^^^ msk n k)/2^(lo+2)%2^r = x/2^(lo+2)%2^r := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor]
    rcases Nat.lt_or_ge i r with h | h
    · have : (msk n k).testBit (i+(lo+2)) = false := by
        rcases hk with hk | hk
        · exact msk_bit' (by omega)
        · exact msk_bit (by omega)
      rw [this, Bool.xor_false]
    · rw [decide_eq_false (by omega), Bool.false_and, Bool.false_and]
  rw [emp, emp, this]

theorem Q_touch {g : ℝ} {n lo r : ℕ} (hn : lo+(r+3) ≤ n) (φ : ℕ → ℝ) : Q n lo (r+3) (touch g r) φ = runN g n lo r φ := by
  have s : runN g n lo r φ = ∑ j ∈ range (r+1), ∑ x ∈ range (2^n),
      (g - sl x (lo+1+j)) * |emp (lo+2) r x - emp (lo+2) r (x ^^^ msk n (lo+1+j))| * (φ x * φ (x ^^^ msk n (lo+1+j))) := by
    have z : ∀ k, (k < lo+1 ∨ lo+1+r < k) → ∑ x ∈ range (2^n),
        (g - sl x k) * |emp (lo+2) r x - emp (lo+2) r (x ^^^ msk n k)| * (φ x * φ (x ^^^ msk n k)) = 0 := fun k hk =>
      sum_eq_zero fun x _ => by rw [emp_same hk, sub_self, abs_zero, mul_zero, zero_mul]
    rw [runN, show n+1 = (lo+1)+((r+1)+(n-lo-r-1)) by omega, sum_range_add, sum_range_add _ (r+1),
      sum_eq_zero fun k hk => z k (Or.inl (mem_range.1 hk)), zero_add,
      sum_eq_zero (s := range (n-lo-r-1)) fun k _ => z _ (Or.inr (by omega)), add_zero]
  rw [s, Q]
  have t : ∀ j ∈ range (r+1), ∑ x ∈ range (2^n),
      (g - sl x (lo+1+j)) * |emp (lo+2) r x - emp (lo+2) r (x ^^^ msk n (lo+1+j))| * (φ x * φ (x ^^^ msk n (lo+1+j))) =
      ∑ u ∈ range (2^lo), ∑ v ∈ range (2^(n-lo-(r+3))), ∑ x ∈ range (2^(r+3)), ∑ y ∈ range (2^(r+3)),
        (if y = x ^^^ (3 <<< (j+1)) then (g - sgnb x j) * |full r x - full r y| else 0) *
          (φ (u + 2^lo*(x + 2^(r+3)*v)) * φ (u + 2^lo*(y + 2^(r+3)*v))) := by
    intro j hj
    have hj := mem_range.1 hj
    rw [split3 hn]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
    have hu := mem_range.1 hu
    have hx := mem_range.1 hx
    have q : 3 <<< (j+1) < 2^(r+3) := three_lt (by omega)
    have e : msk n (lo+1+j) = (3 <<< (j+1)) <<< lo := by
      rw [msk, Nat.mod_eq_of_lt (three_lt (by omega)), ← Nat.shiftLeft_add]; congr 1; omega
    have b : sl (u+2^lo*(x+2^(r+3)*v)) (lo+1+j) = sgnb x j := by
      rw [sl, if_neg (by omega), sgnb, sgnb, show lo+1+j-1 = lo+j by omega, bit_mid hu hx (by omega)]
    rw [b, e, xor_mid hu hx q, emp_win hu hx, emp_win hu (Nat.xor_lt_two_pow hx q)]
    simp only [ite_mul, zero_mul, sum_ite_eq']
    rw [if_pos (mem_range.2 (Nat.xor_lt_two_pow hx q))]
  rw [sum_congr rfl t]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [touch, sum_mul]

/-- `M` on all but the first `j` sites. -/
def lfts (j : ℕ) (M : Mat) : Mat := fun x y => if x%2^j = y%2^j then M (x/2^j) (y/2^j) else 0

theorem Q_lfts {n w : ℕ} {M : Mat} {φ : ℕ → ℝ} : ∀ (j lo : ℕ), lo+w+j ≤ n → Q n lo (w+j) (lfts j M) φ = Q n (lo+j) w M φ
  | 0, lo, _ => Q_congr' (fun x y => by simp [lfts, Nat.mod_one]) φ
  | j+1, lo, h => by
    have e : ∀ x y, lfts (j+1) M x y = lft (lfts j M) x y := by
      intro x y
      rw [lfts, lft, lfts, pow_succ', Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mod_mul, Nat.mod_mul]
      by_cases c : x%2 = y%2
      · rw [if_pos c]
        by_cases c' : x/2%2^j = y/2%2^j
        · rw [if_pos c', if_pos (by omega)]
        · rw [if_neg c', if_neg (by omega)]
      · rw [if_neg c, if_neg (by omega)]
    rw [Q_congr' e, show w+(j+1) = (w+j)+1 by ring, Q_lft (by omega), Q_lfts j (lo+1) (by omega), show lo+1+j = lo+(j+1) by ring]

theorem Q_rgts {n lo w : ℕ} {M : Mat} {φ : ℕ → ℝ} : ∀ j : ℕ, lo+w+j ≤ n → Q n lo (w+j) (rgt w M) φ = Q n lo w M φ
  | 0, _ => by
    simp only [add_zero]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    rw [rgt, Nat.div_eq_of_lt (mem_range.1 hx), Nat.div_eq_of_lt (mem_range.1 hy), if_pos rfl, Nat.mod_eq_of_lt (mem_range.1 hx),
      Nat.mod_eq_of_lt (mem_range.1 hy)]
  | j+1, h => by
    have e : ∀ x y, rgt w M x y = rgt (w+j) (rgt w M) x y := by
      intro x y
      have d : ∀ z, z%2^(w+j)%2^w = z%2^w := fun z => Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
      have q : ∀ z, z/2^w = z%2^(w+j)/2^w + 2^j*(z/2^(w+j)) := fun z => by
        conv_lhs => rw [← Nat.mod_add_div z (2^(w+j))]
        rw [pow_add, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
      have l : ∀ z, z%2^(w+j)/2^w < 2^j := fun z => by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm j]; exact Nat.mod_lt _ (by positivity)
      have qq : ∀ z, z/2^w/2^j = z/2^(w+j) := fun z => by rw [Nat.div_div_eq_div_mul, pow_add]
      rw [rgt, rgt, rgt, d, d]
      by_cases c : x/2^w = y/2^w
      · have c1 : x/2^(w+j) = y/2^(w+j) := by rw [← qq, ← qq, c]
        have c2 := c
        rw [q x, q y, c1] at c2
        rw [if_pos c, if_pos c1, if_pos (Nat.add_right_cancel c2)]
      · rw [if_neg c]
        by_cases c1 : x/2^(w+j) = y/2^(w+j)
        · rw [if_pos c1, if_neg fun c2 => c (by rw [q x, q y, c1, c2])]
        · rw [if_neg c1]
    rw [Q_congr' e, show w+(j+1) = (w+j)+1 by ring, Q_rgt (by omega), Q_rgts j (by omega)]

/-! ### The left soft end -/

/-- Mask of the flips: sites `c, c+1, c+2`, an even number of them. -/
def kp (t : ℕ) : ℕ := if t = 1 then 3 else if t = 2 then 5 else if t = 3 then 6 else 0
/-- The operator on the sites `c+1, c+2`, made to commute with the chain up to `c`. -/
def Lft (c : ℕ) (Λ : Mat) : Op where
  toFun φ x := ∑ t ∈ range 4, Λ (x/2^(c+1)%4) ((x/2^(c+1)%4) ^^^ t) * φ (x ^^^ (kp t <<< c))
  map_add' _ _ := by funext x; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' _ _ := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem Lft_apply (c : ℕ) (Λ : Mat) (φ : ℕ → ℝ) (x : ℕ) :
    Lft c Λ φ x = ∑ t ∈ range 4, Λ (x/2^(c+1)%4) ((x/2^(c+1)%4) ^^^ t) * φ (x ^^^ (kp t <<< c)) := rfl

theorem kp_lt (t : ℕ) : kp t < 8 := by unfold kp; split_ifs <;> norm_num
theorem kp_shift {t : ℕ} (ht : t < 4) (c x : ℕ) : (x ^^^ (kp t <<< c))/2^(c+1)%4 = (x/2^(c+1)%4) ^^^ t := by
  have h : kp t / 2 = t := by interval_cases t <;> rfl
  have e : (kp t <<< c)/2^(c+1) = t := by
    rw [Nat.shiftLeft_eq, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity), h]
  rw [Nat.xor_div_two_pow, e, show 4 = 2^2 by norm_num, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt (show t < 2^2 by omega)]

theorem kp_bit {t c i : ℕ} (h : i < c) : (kp t <<< c).testBit i = false := by
  rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]

theorem Lft_Lo (c : ℕ) (Λ : Mat) {i : ℕ} (hi : i < c) : Commute (Lft c Λ) (Lo i) := by
  ext φ x
  show Lft c Λ (Lo i φ) x = Lo i (Lft c Λ φ) x
  rw [Lo_apply, Lft_apply, Lft_apply, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Lo_apply, sgnb, sgnb, Nat.testBit_xor, kp_bit hi, Bool.xor_false]; ring

theorem Lft_Jo (c : ℕ) (Λ : Mat) {i : ℕ} (hi : i < c) : Commute (Lft c Λ) (Jo i) := by
  ext φ x
  show Lft c Λ (Jo i φ) x = Jo i (Lft c Λ φ) x
  have e : (x ^^^ (3 <<< i))/2^(c+1) = x/2^(c+1) := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (three_lt (show i+1 < c+1 by omega)), Nat.xor_zero]
  rw [Jo_apply, Lft_apply, Lft_apply, e]
  refine sum_congr rfl fun t _ => ?_
  rw [Jo_apply, Nat.xor_assoc, Nat.xor_comm (kp t <<< c), ← Nat.xor_assoc]

theorem Lft_sy {n c : ℕ} (hc : c+3 ≤ n) {Λ : Mat} (s : ∀ i < 4, ∀ j < 4, Λ i j = Λ j i) : Sy n (Lft c Λ) := fun φ ψ => by
  simp only [Lft_apply, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := range (2^n))]
  refine sum_congr rfl fun t ht => ?_
  have ht := mem_range.1 ht
  have l : kp t <<< c < 2^n := by
    rw [Nat.shiftLeft_eq]
    calc _ < 8*2^c := Nat.mul_lt_mul_of_pos_right (kp_lt t) (by positivity)
      _ = 2^(c+3) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hc
  rw [← flip_sum l]
  refine sum_congr rfl fun x _ => ?_
  have hu : x/2^(c+1)%4 < 4 := Nat.mod_lt _ (by norm_num)
  have hv : (x/2^(c+1)%4) ^^^ t < 4 := Nat.xor_lt_two_pow (n := 2) hu ht
  rw [kp_shift ht, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, s _ hv _ hu]
  ring

/-- The same operator in a window of four sites `c-1, …, c+2`. -/
def Lw (Λ : Mat) : Mat := fun x y => ∑ t ∈ range 4, if y = x ^^^ (kp t <<< 1) then Λ (x/4) ((x/4) ^^^ t) else 0

theorem Lft_win {c u x v : ℕ} (hu : u < 2^c) (hx : x < 2^4) (Λ : Mat) (φ : ℕ → ℝ) :
    Lft (c+1) Λ φ (u+2^c*(x+2^4*v)) = ∑ y ∈ range (2^4), Lw Λ x y * φ (u+2^c*(y+2^4*v)) := by
  have e : (u+2^c*(x+2^4*v))/2^(c+1+1)%4 = x/4 := by
    rw [show c+1+1 = c+2 by ring, pow_add, ← Nat.div_div_eq_div_mul, (low_div hu).2]; omega
  have k : ∀ t, kp t <<< 1 < 2^4 := fun t => by rw [Nat.shiftLeft_eq]; have := kp_lt t; omega
  rw [Lft_apply, e]
  simp only [Lw, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [show kp t <<< (c+1) = (kp t <<< 1) <<< c by rw [← Nat.shiftLeft_add, add_comm], xor_mid hu hx (k t)]
  simp only [ite_mul, zero_mul, sum_ite_eq']
  rw [if_pos (mem_range.2 (Nat.xor_lt_two_pow hx (k t)))]

/-- **The left soft end for one window.** -/
theorem soft_win_left {g : ℝ} {n c : ℕ} (hc : c+4 ≤ n) {Λ : Mat} (s : ∀ i < 4, ∀ j < 4, Λ i j = Λ j i) (φ : ℕ → ℝ) :
    2 * Q n c 4 (fun x y => sgnb x 0 * Lw Λ x y) φ - Q n c 4 (fun x y => ∑ z ∈ range (2^4), Lw Λ z x * Lw Λ z y) φ ≤
      ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range (c+1), hh g n k φ := by
  have b := soft_left (g := g) (show c+1 < n by omega) (Lft_sy (show c+1+3 ≤ n by omega) s) (fun i hi => Lft_Lo (c+1) Λ hi)
    (fun i hi => Lft_Jo (c+1) Λ hi) φ
  have q1 : Q n c 4 (fun x y => sgnb x 0 * Lw Λ x y) φ = ∑ x ∈ range (2^n), sl x (c+1) * φ x * Lft (c+1) Λ φ x := by
    rw [split3 hc, Q]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
    have hu := mem_range.1 hu
    have hx := mem_range.1 hx
    have e := bit_mid (v := v) hu hx (show 0 < 4 by norm_num)
    rw [Lft_win hu hx, sl, if_neg (by omega), sgnb, sgnb, show c+1-1 = c+0 by omega, e, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have q2 : Q n c 4 (fun x y => ∑ z ∈ range (2^4), Lw Λ z x * Lw Λ z y) φ = ∑ x ∈ range (2^n), (Lft (c+1) Λ φ x)^2 := by
    rw [split3 hc, Q]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => ?_
    symm
    rw [sum_congr rfl fun z hz => by rw [Lft_win (mem_range.1 hu) (mem_range.1 hz)]]
    symm
    simp only [sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [pow_two, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [q1, q2]
  linarith

/-- The data. Windows of level `kr` have `r+3` sites. The bond of a window is bond `p+1`. -/
structure NoiseCert (l q h K kr r p : ℕ) (e C νq dν c0 c1 c2 : ℝ) where
  S : Mat
  P : ℕ → Mat
  R : ℕ → Mat
  CL : ℕ → Mat
  CR : ℕ → Mat
  SL : Mat
  SR : Mat
  Λl : Mat
  Λr : Mat
  hl : h = l+q
  l3 : 3 ≤ l
  wid : h+kr = r+1
  hp : p+1 ≤ h
  hk : 1 ≤ kr ∧ kr ≤ K
  P0 : P K = fun _ _ => 0
  R0 : R K = fun _ _ => 0
  L0 : CL K = fun _ _ => 0
  C0 : CR K = fun _ _ => 0
  bot : Psd (h+1+1) fun x y => C * bond (1+e) (p+1) x y + νq * one x y + lft S x y - rgt (h+1) S x y - P 0 x y - R 0 x y
  /-- `T` majorises the change of a run. -/
  T : Mat
  tch : ∀ x < 2^(r+3), ∀ y < 2^(r+3), touch (1+e) r x y ≤ T x y
  lev : ∀ k < K, Psd (h+1+k+2) fun x y => (if k+1 = kr then dν * fullM r x y - T x y else 0) +
    rgt (h+1+k+1) (P k) x y + lft (R k) x y - P (k+1) x y - R (k+1) x y
  levL : ∀ k < K, Psd (h+1+k+1) fun x y => rgt (h+1+k) (CL k) x y + R k x y - CL (k+1) x y
  levR : ∀ k < K, Psd (h+1+k+1) fun x y => lft (CR k) x y + P k x y - CR (k+1) x y
  sl : ∀ i < 4, ∀ j < 4, Λl i j = Λl j i
  sr : ∀ i < 2^3, ∀ j < 2^3, Λr i j = Λr j i
  left : Psd (h+1) fun x y => C * ∑ i ∈ Icc 1 p, bond (1+e) i x y + S x y + rgt (l+1) SL x y + c0 * one x y - CL 0 x y
  right : Psd (h+1) fun x y => (C * ∑ i ∈ Icc (p+1) (h-1), bond (1+e) i x y - lfts q SR x y) - S x y - CR 0 x y
  softL : Psd (l+1+2) fun x y => C * ∑ i ∈ Icc 1 2, bond (1+e) i x y + c1 * one x y +
    C * (2 * rgt 4 (fun x y => sgnb x 0 * Lw Λl x y) x y - rgt 4 (fun x y => ∑ z ∈ range (2^4), Lw Λl z x * Lw Λl z y) x y) - lfts 2 SL x y
  softR : Psd (l+1+4) fun x y => C * ∑ i ∈ Icc l (l+3), bond (1+e) i x y + (c2-C) * one x y +
    C * (2 * lfts l (LJ 3 Λr) x y - lfts l (L2 3 Λr) x y) + rgt (l+1) SR x y

theorem Q_bonds {n lo w : ℕ} (g : ℝ) (φ : ℕ → ℝ) (hn : lo+w ≤ n) (i : ℕ) (hi : 1 ≤ i) : ∀ j, i+j ≤ w-1 →
    Q n lo w (fun x y => ∑ l ∈ Ico i (i+j), bond g l x y) φ = ∑ l ∈ range j, hh g n (lo+i+l) φ
  | 0, _ => by simp only [add_zero, Ico_self, sum_empty, range_zero]; exact Q_zero
  | j+1, h => by
    rw [sum_range_succ, ← Q_bonds g φ hn i hi j (by omega), Q_congr' (fun x y => by rw [← add_assoc, sum_Ico_succ_top (by omega)]) φ, Q_add,
      Q_bond g hn (by omega) (by omega), ← hh_eq (by omega) (by omega), add_assoc]

theorem Q_Icc {n lo w : ℕ} (g : ℝ) (φ : ℕ → ℝ) (hn : lo+w ≤ n) {i j : ℕ} (hi : 1 ≤ i) (hj : i ≤ j+1) (hw : j+1 ≤ w-1) :
    Q n lo w (fun x y => ∑ l ∈ Icc i j, bond g l x y) φ = ∑ l ∈ range (j+1-i), hh g n (lo+i+l) φ := by
  rw [← Q_bonds g φ hn i hi (j+1-i) (by omega), show Icc i j = Ico i (i+(j+1-i)) by ext; simp; omega]

/-- **The noise certificate**: the changes of `nr` runs, the first one at site `s ≥ 4`. -/
theorem NoiseCert.low {l q h K kr r p : ℕ} {e C νq dν c0 c1 c2 : ℝ} (N : NoiseCert l q h K kr r p e C νq dν c0 c1 c2) (he : 0 < e) (hC : 0 ≤ C) {n s nr : ℕ}
    (hs : 4 ≤ s) (hK : K ≤ nr+kr) (hn : s+nr+r+4 ≤ n) {φ : ℕ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    ∑ j ∈ range nr, runN (1+e) n (s-2+j) r φ ≤ C * En (1+e) n φ +
      (c0 + c1 + c2 + νq*(nr+kr)) * ∑ x ∈ range (2^n), φ x^2 + dν * ∑ j ∈ range nr, ∑ x ∈ range (2^n), emp (s+j) r x * φ x^2 := by
  have w := N.wid
  have hp := N.hp
  have hl := N.hl
  have l3 := N.l3
  obtain ⟨k1, k2⟩ := N.hk
  set N2 := ∑ x ∈ range (2^n), φ x^2 with hN2
  set o := s-2 with ho
  -- left end
  have l1 := Q_nonneg (n := n) (lo := o-2) (φ := φ) N.softL
  rw [Q_sub (M' := lfts 2 N.SL), Q_add (M' := fun x y => C * (2 * rgt 4 (fun x y => sgnb x 0 * Lw N.Λl x y) x y -
      rgt 4 (fun x y => ∑ z ∈ range (2^4), Lw N.Λl z x * Lw N.Λl z y) x y)), Q_add (M' := fun x y => c1 * one x y),
    Q_smul, Q_smul, Q_smul, Q_sub (M := fun x y => 2 * rgt 4 (fun x y => sgnb x 0 * Lw N.Λl x y) x y), Q_smul, Q_one (by omega),
    Q_lfts 2 _ (by omega), ← hN2, Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega),
    show l+1+2 = 4+(l-1) by omega, Q_rgts (l-1) (by omega), Q_rgts (l-1) (by omega)] at l1
  have l2 := soft_win_left (g := 1+e) (n := n) (c := o-2) (by omega) N.sl φ
  have l3' := Q_nonneg (n := n) (lo := o) (φ := φ) N.left
  have l4 : Q n o (h+1) (rgt (l+1) N.SL) φ = Q n o (l+1) N.SL φ := by rw [show h+1 = l+1+q by omega, Q_rgts q (by omega)]
  rw [Q_sub (M' := N.CL 0), Q_add (M' := fun x y => c0 * one x y), Q_add (M' := rgt (l+1) N.SL), Q_add (M' := N.S), Q_smul, Q_smul, Q_one (by omega),
    Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega), Nat.add_sub_cancel, l4, ← hN2] at l3'
  rw [show o-2+2 = o by omega, show 2+1-1 = 2 by norm_num] at l1
  -- right end
  set m₁ := nr+kr with hm
  have r1 := Q_nonneg (n := n) (lo := o+m₁+q) (φ := φ) N.softR
  rw [Q_add (M' := rgt (l+1) N.SR), Q_add (M' := fun x y => C * (2 * lfts l (LJ 3 N.Λr) x y - lfts l (L2 3 N.Λr) x y)),
    Q_add (M' := fun x y => (c2-C) * one x y), Q_smul, Q_smul, Q_smul, Q_sub (M := fun x y => 2 * lfts l (LJ 3 N.Λr) x y), Q_smul, Q_one (by omega),
    Q_rgts 4 (by omega), ← hN2, Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega), show l+3+1-l = 4 by omega,
    show l+1+4 = (3+2)+l by ring, Q_lfts l _ (by omega), Q_lfts l _ (by omega), show o+m₁+q+l = o+m₁+h by omega] at r1
  have r2 := soft_win he (n := n) (lo := o+m₁+h) (h := 3) (by omega) N.sr φ
  -- the windows
  have sw := sweep (n := n) (nb := h+1) (K := K) (m₁ := m₁) (o := o) (by omega)
    (S := fun _ => N.S) (H := fun _ x y => C * bond (1+e) (p+1) x y) (X := fun _ x y => νq * one x y)
    (P := fun _ => N.P) (R := fun _ => N.R) (Z := fun _ k x y => if k = kr then dν * fullM r x y - N.T x y else 0)
    (CL := N.CL) (CR := N.CR) (D := fun x y => C * ∑ i ∈ Icc (p+1) (h-1), bond (1+e) i x y - lfts q N.SR x y)
    (start := C * ∑ l ∈ range p, hh (1+e) n (o+1+l) φ + Q n o (l+1) N.SL φ + c0 * N2) (Or.inl hK) φ (fun _ => N.P0) (fun _ => N.R0) N.L0 N.C0
    (fun _ _ _ => N.bot) (fun _ _ _ => N.lev) (by linarith) N.levL N.right N.levR
  have r4 : Q n (o+m₁) (h+1) (lfts q N.SR) φ = Q n (o+m₁+q) (l+1) N.SR φ := by rw [show h+1 = l+1+q by omega, Q_lfts q _ (by omega)]
  rw [Q_sub (M' := lfts q N.SR), Q_smul, Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega),
    show h-1+1-(p+1) = h-1-p by omega, r4] at sw
  have wz : ∀ m, 1 ≤ m → m ≤ m₁ → ∑ k ∈ range (min K (m-1)), Q n (o+m-2-k) (h+1+k+2) (fun x y => if k+1 = kr then dν * fullM r x y - N.T x y else 0) φ ≤
      if kr < m then dν * ∑ x ∈ range (2^n), emp (o+(m-1-kr)+2) r x * φ x^2 - runN (1+e) n (o+(m-1-kr)) r φ else 0 := by
    intro m h1 h2
    split_ifs with c
    · rw [sum_eq_single (kr-1)]
      · rw [show (fun x y => if kr-1+1 = kr then dν * fullM r x y - N.T x y else 0) = fun x y => dν * fullM r x y - N.T x y from
          funext fun x => funext fun y => if_pos (by omega), show h+1+(kr-1)+2 = r+3 by omega, show o+m-2-(kr-1) = o+(m-1-kr) by omega,
          Q_sub (M := fun x y => dν * fullM r x y), Q_smul, Q_fullM (by omega), ← Q_touch (by omega)]
        have := Q_mono (n := n) (lo := o+(m-1-kr)) N.tch hφ
        linarith
      · intro k _ hk
        rw [show (fun x y => if k+1 = kr then dν * fullM r x y - N.T x y else 0) = fun _ _ => (0:ℝ) from
          funext fun x => funext fun y => if_neg (by omega), Q_zero]
      · intro hm; exact absurd (mem_range.2 (by omega)) hm
    · refine le_of_eq (sum_eq_zero fun k hk => ?_)
      have := mem_range.1 hk
      rw [show (fun x y => if k+1 = kr then dν * fullM r x y - N.T x y else 0) = fun _ _ => (0:ℝ) from
        funext fun x => funext fun y => if_neg (by omega), Q_zero]
  have w1 : ∑ m ∈ Icc 1 m₁, (Q n (o+m-1) (h+1+1) (fun x y => C * bond (1+e) (p+1) x y) φ + Q n (o+m-1) (h+1+1) (fun x y => νq * one x y) φ +
      ∑ k ∈ range (min K (m-1)), Q n (o+m-2-k) (h+1+k+2) (fun x y => if k+1 = kr then dν * fullM r x y - N.T x y else 0) φ) ≤
      ∑ i ∈ range m₁, (C * hh (1+e) n (o+1+p+i) φ + νq * N2 + if kr < i+1 then dν * ∑ x ∈ range (2^n), emp (o+(i+1-1-kr)+2) r x * φ x^2 -
        runN (1+e) n (o+(i+1-1-kr)) r φ else 0) := by
    rw [sum_Icc_range']
    refine sum_le_sum fun i hi => ?_
    have hi := mem_range.1 hi
    refine add_le_add (le_of_eq ?_) (wz (i+1) (by omega) (by omega))
    rw [Q_smul, Q_smul, Q_one (by omega), Q_bond (1+e) (by omega) (by omega) (by omega), ← hh_eq (by omega) (by omega),
      show o+(i+1)-1+(p+1) = o+1+p+i by omega]
  have w2 : ∑ i ∈ range m₁, (C * hh (1+e) n (o+1+p+i) φ + νq * N2 + if kr < i+1 then dν * ∑ x ∈ range (2^n), emp (o+(i+1-1-kr)+2) r x * φ x^2 -
        runN (1+e) n (o+(i+1-1-kr)) r φ else 0) = C * ∑ i ∈ range m₁, hh (1+e) n (o+1+p+i) φ + m₁*(νq*N2) +
        (dν * ∑ j ∈ range nr, ∑ x ∈ range (2^n), emp (s+j) r x * φ x^2 - ∑ j ∈ range nr, runN (1+e) n (o+j) r φ) := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    congr 1
    rw [hm, add_comm nr kr, sum_range_add, sum_eq_zero fun i hi => if_neg (by have := mem_range.1 hi; omega), zero_add, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [if_pos (by omega), show o+(kr+j+1-1-kr)+2 = s+j by omega, show o+(kr+j+1-1-kr) = o+j by omega]
  -- all bonds up to the right soft end
  have all : ∑ k ∈ range (o+m₁+h+3+1), hh (1+e) n k φ = ∑ k ∈ range (o-2+1), hh (1+e) n k φ + ∑ l ∈ range 2, hh (1+e) n (o-2+1+l) φ +
      ∑ l ∈ range p, hh (1+e) n (o+1+l) φ + ∑ i ∈ range m₁, hh (1+e) n (o+1+p+i) φ + ∑ l ∈ range (h-1-p), hh (1+e) n (o+m₁+(p+1)+l) φ +
      ∑ l ∈ range 4, hh (1+e) n (o+m₁+h+l) φ := by
    have a1 : ∀ t u t', t' = t → ∑ l ∈ range u, hh (1+e) n (t'+l) φ = ∑ k ∈ range (t+u), hh (1+e) n k φ - ∑ k ∈ range t, hh (1+e) n k φ := by
      rintro t u _ rfl; rw [sum_range_add]; ring
    rw [a1 (o-2+1) 2 _ rfl, a1 (o-2+1+2) p _ (by omega), a1 (o-2+1+2+p) m₁ _ (by omega), a1 (o-2+1+2+p+m₁) (h-1-p) _ (by omega),
      a1 (o-2+1+2+p+m₁+(h-1-p)) 4 _ (by omega), show o-2+1+2+p+m₁+(h-1-p)+4 = o+m₁+h+3+1 by omega]
    ring
  rw [all] at r2
  have l2 := mul_le_mul_of_nonneg_left l2 hC
  have r2 := mul_le_mul_of_nonneg_left r2 hC
  rw [w2] at w1
  have cm : (m₁:ℝ) = nr+kr := by rw [hm]; push_cast; rfl
  rw [cm] at w1
  linarith

end
end Theory.KitaevCut.Window
