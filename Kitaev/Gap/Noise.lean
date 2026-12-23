import Kitaev.Gap.RampAct
import Kitaev.Gap.Sweep
import Kitaev.Gap.Form
import Kitaev.Cut.Noise

/-! The noise certificate on a chain of spins: one window for every run of the block, soft ends on
both sides.
A run is a run of `r` zero bits. All matrices here act on words of spins. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Window
open Finset KitaevCut.Window
noncomputable section

/-- The flips that change a run, inside its window. The run occupies the bits `2, …, r+1`. -/
def touch (g : ℝ) (r : ℕ) : Mat := fun x y =>
  ∑ j ∈ range r, if y = x ^^^ ((2:ℕ) <<< (j+1)) then (g - ss x (j+1)) * |full r x - full r y| else 0

theorem Q_touch {g : ℝ} {n lo r : ℕ} (hn : lo+(r+3) ≤ n) (φ : ℕ → ℝ) :
    Q n lo (r+3) (touch g r) φ = runN g n (lo+2) r φ := by
  have s : runN g n (lo+2) r φ = ∑ j ∈ range r, ∑ x ∈ range (2^n),
      (g - sl x (lo+1+j)) * |emp (lo+2) r x - emp (lo+2) r (x ^^^ ((2:ℕ) <<< (lo+1+j)))|
          * (φ x * φ (x ^^^ ((2:ℕ) <<< (lo+1+j)))) := by
    have z : ∀ k, (k+1 < lo+2 ∨ lo+2+r ≤ k+1) → ∑ x ∈ range (2^n),
        (g - sl x k) * |emp (lo+2) r x - emp (lo+2) r (x ^^^ ((2:ℕ) <<< k))|
            * (φ x * φ (x ^^^ ((2:ℕ) <<< k))) = 0 := fun k hk =>
      sum_eq_zero fun x _ => by rw [emp_same hk, sub_self, abs_zero, mul_zero, zero_mul]
    rw [runN, show n-2 = (lo+1)+(r+(n-2-lo-1-r)) by omega, sum_range_add, sum_range_add _ r,
      sum_eq_zero fun k hk => z k (Or.inl (by have := mem_range.1 hk; omega)), zero_add,
      sum_eq_zero (s := range (n-2-lo-1-r)) fun k _ => z _ (Or.inr (by omega)), add_zero]
  rw [s, Q]
  have t : ∀ j ∈ range r, ∑ x ∈ range (2^n),
      (g - sl x (lo+1+j)) * |emp (lo+2) r x - emp (lo+2) r (x ^^^ ((2:ℕ) <<< (lo+1+j)))|
          * (φ x * φ (x ^^^ ((2:ℕ) <<< (lo+1+j)))) =
      ∑ u ∈ range (2^lo), ∑ v ∈ range (2^(n-lo-(r+3))), ∑ x ∈ range (2^(r+3)),
          ∑ y ∈ range (2^(r+3)),
        (if y = x ^^^ ((2:ℕ) <<< (j+1)) then (g - ss x (j+1)) * |full r x - full r y| else 0) *
          (φ (u + 2^lo*(x + 2^(r+3)*v)) * φ (u + 2^lo*(y + 2^(r+3)*v))) := by
    intro j hj
    have hj := mem_range.1 hj
    rw [split3 hn]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
    have hu := mem_range.1 hu
    have hx := mem_range.1 hx
    have q : (2:ℕ) <<< (j+1) < 2^(r+3) := two_lt (by omega)
    have e : (2:ℕ) <<< (lo+1+j) = ((2:ℕ) <<< (j+1)) <<< lo := by
      rw [← Nat.shiftLeft_add]; congr 1; omega
    have b : sl (u+2^lo*(x+2^(r+3)*v)) (lo+1+j) = ss x (j+1) := by
      rw [sl, if_neg (by omega), show lo+1+j = lo+(j+1) by omega,
          ss_mid hu hx (by omega) (by omega)]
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

/-! ### The left soft end -/

/-- An operator on the spins `c+1, c+2, c+3`. -/
def Lft (c : ℕ) (Λ : Mat) : Op where
  toFun φ x := ∑ t ∈ range (2^3), Λ (x/2^(c+1)%2^3) ((x/2^(c+1)%2^3) ^^^ t) * φ
      (x ^^^ (t <<< (c+1)))
  map_add' _ _ := by funext x; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' _ _ := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
theorem Lft_apply (c : ℕ) (Λ : Mat) (φ : ℕ → ℝ) (x : ℕ) :
    Lft c Λ φ x = ∑ t ∈ range (2^3), Λ (x/2^(c+1)%2^3) ((x/2^(c+1)%2^3) ^^^ t) * φ
    (x ^^^ (t <<< (c+1))) := rfl

theorem shl_bit {t c i : ℕ} (h : i ≤ c) : (t <<< (c+1)).testBit i = false := by
  rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]

theorem Lft_Lo (c : ℕ) (Λ : Mat) {i : ℕ} (hi : i < c) : Commute (Lft c Λ) (Lo i) := by
  ext φ x
  show Lft c Λ (Lo i φ) x = Lo i (Lft c Λ φ) x
  rw [Lo_apply, Lft_apply, Lft_apply, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Lo_apply, ss, ss, sgnb, sgnb, sgnb, sgnb, Nat.testBit_xor, Nat.testBit_xor,
      shl_bit (by omega), shl_bit (by omega), Bool.xor_false, Bool.xor_false]
  ring

theorem Lft_Jo (c : ℕ) (Λ : Mat) {i : ℕ} (hi : i < c) : Commute (Lft c Λ) (Jo i) := by
  ext φ x
  show Lft c Λ (Jo i φ) x = Jo i (Lft c Λ φ) x
  have e : (x ^^^ ((2:ℕ) <<< i))/2^(c+1) = x/2^(c+1) := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt (two_lt (show i+1 < c+1 by omega)), Nat.xor_zero]
  rw [Jo_apply, Lft_apply, Lft_apply, e]
  refine sum_congr rfl fun t _ => ?_
  rw [Jo_apply, Nat.xor_assoc, Nat.xor_comm (t <<< (c+1)), ← Nat.xor_assoc]

/-- In a window of three spins it is a matrix. -/
theorem Lft_win {c u x v : ℕ} (hu : u < 2^(c+1)) (hx : x < 2^3) (Λ : Mat) (φ : ℕ → ℝ) :
    Lft c Λ φ (u+2^(c+1)*(x+2^3*v)) = ∑ y ∈ range (2^3), Λ x y * φ (u+2^(c+1)*(y+2^3*v)) := by
  have e : (u+2^(c+1)*(x+2^3*v))/2^(c+1)%2^3 = x := by
    rw [(low_div hu).2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  rw [Lft_apply, e]
  conv_rhs => rw [← flip_sum hx]
  refine sum_congr rfl fun t ht => ?_
  have ht := mem_range.1 ht
  rw [xor_mid hu hx ht, Nat.xor_comm t x]

theorem Lft_sy {n c : ℕ} (hc : c+1+3 ≤ n) {Λ : Mat} (s : ∀ i < 2^3, ∀ j < 2^3, Λ i j = Λ j i) :
    Sy n (Lft c Λ) := fun φ ψ => by
  rw [split3 hc, split3 hc]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => ?_
  have hu := mem_range.1 hu
  rw [sum_congr rfl fun x hx => by rw [Lft_win hu (mem_range.1 hx), sum_mul]]
  symm
  rw [sum_congr rfl fun x hx => by rw [Lft_win hu (mem_range.1 hx), mul_sum], sum_comm]
  exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
    rw [s _ (mem_range.1 hy) _ (mem_range.1 hx)]; ring

/-- The square of a symmetric matrix on three spins. -/
def sq3 (Λ : Mat) : Mat := fun x y => ∑ z ∈ range (2^3), Λ z x * Λ z y
/-- The matrix with the sign of the first site of its window. -/
def sg1 (Λ : Mat) : Mat := fun x y => ss x 1 * lfts 2 Λ x y

/-- **The left soft end for one window.** -/
theorem soft_win_left {g : ℝ} {n lo : ℕ} (hn : lo+5 ≤ n) {Λ : Mat}
    (s : ∀ i < 2^3, ∀ j < 2^3, Λ i j = Λ j i) (φ : ℕ → ℝ) :
    2 * Q n lo 5 (sg1 Λ) φ - Q n lo 5 (lfts 2 (sq3 Λ)) φ ≤ ∑ x ∈ range (2^n),
    φ x^2 + ∑ k ∈ range (lo+1), hh g n k φ := by
  have b := soft_left (g := g) (show lo+1 < n by omega) (Lft_sy (show lo+1+1+3 ≤ n by omega) s)
      (fun i hi => Lft_Lo (lo+1) Λ hi)
    (fun i hi => Lft_Jo (lo+1) Λ hi) φ
  have q2 : Q n lo 5 (lfts 2 (sq3 Λ)) φ = ∑ x ∈ range (2^n), (Lft (lo+1) Λ φ x)^2 := by
    rw [show 5 = 3+2 by norm_num, Q_lfts 2 lo (by omega), split3 (show lo+2+3 ≤ n by omega), Q]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => ?_
    symm
    rw [sum_congr rfl fun z hz => by rw [Lft_win (c := lo+1) (mem_range.1 hu) (mem_range.1 hz)]]
    symm
    simp only [sq3, sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [pow_two, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have q1 : Q n lo 5 (sg1 Λ) φ = ∑ x ∈ range (2^n), sl x (lo+1) * φ x * Lft (lo+1) Λ φ x := by
    rw [split3 hn, Q]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v _ => sum_congr rfl fun x hx => ?_
    have hu := mem_range.1 hu
    have hx := mem_range.1 hx
    have e4 : (2:ℕ)^2 = 4 := by norm_num
    have b1 : u+2^lo*(x%2^2) < 2^(lo+1+1) := by
      rw [show lo+1+1 = lo+2 by ring, pow_add]
      have : x%2^2 < 2^2 := Nat.mod_lt _ (by norm_num)
      calc _ < 2^lo + 2^lo*(x%2^2) := by omega
        _ = 2^lo*(x%2^2+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this
    have b2 : x/2^2 < 2^3 := by rw [Nat.div_lt_iff_lt_mul (by norm_num)]; exact hx
    have e : ∀ z, u+2^lo*(x%2^2+2^2*z+2^5*v) = (u+2^lo*(x%2^2))+2^(lo+1+1)*(z+2^3*v) := fun z => by
      rw [show lo+1+1 = lo+2 by ring, pow_add]; ring
    have win : Lft (lo+1) Λ φ (u+2^lo*(x+2^5*v)) = ∑ y ∈ range (2^5),
        lfts 2 Λ x y * φ (u+2^lo*(y+2^5*v)) := by
      conv_lhs => rw [← Nat.mod_add_div x (2^2), e, Lft_win b1 b2]
      rw [show (2:ℕ)^5 = 2^(2+3) by norm_num, split_pow, sum_comm]
      symm
      rw [show (2:ℕ)^(2+3) = 2^5 by norm_num]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_eq_single (x%2^2)]
      · rw [lfts, if_pos (by omega), show (x%2^2+2^2*z)/2^2 = z by omega, e]
      · intro b hb hne
        have hb := mem_range.1 hb
        rw [lfts, if_neg (by omega), zero_mul]
      · intro hm; exact absurd (mem_range.2 (Nat.mod_lt _ (by norm_num))) hm
    rw [win, sl, if_neg (by omega), ss_mid hu hx le_rfl (by norm_num), mul_sum]
    exact sum_congr rfl fun y _ => by rw [sg1]; ring
  rw [q1, q2]
  linarith

/-- The data. Windows of level `kr` have `r+3` bits. The bond of a window is bond `p+1`. -/
structure NoiseCert (h K kr r p : ℕ) (e C νq dν c0 c1 c2 : ℝ) where
  S : Mat
  P : ℕ → Mat
  R : ℕ → Mat
  CL : ℕ → Mat
  CR : ℕ → Mat
  SL : Mat
  SR : Mat
  Λl : Mat
  Λr : Mat
  wid : h+kr = r
  hp : p+1 ≤ h
  hk : 1 ≤ kr
  bot : Psd (h+2+1) fun x y => C * bond (1+e) (p+1) x y + νq * one x y + lft S x y - rgt (h+2) S x y
      - P 0 x y - R 0 x y
  /-- `T` majorises the change of a run. -/
  T : Mat
  tch : ∀ x < 2^(r+3), ∀ y < 2^(r+3), touch (1+e) r x y ≤ T x y
  lev : ∀ k, Psd (h+2+k+2) fun x y => (if k+1 = kr then dν * fullM r x y - T x y else 0) +
    rgt (h+2+k+1) (P k) x y + lft (R k) x y - P (k+1) x y - R (k+1) x y
  levL : ∀ k, Psd (h+2+k+1) fun x y => rgt (h+2+k) (CL k) x y + R k x y - CL (k+1) x y
  levR : ∀ k, Psd (h+2+k+1) fun x y => lft (CR k) x y + P k x y - CR (k+1) x y
  meet : ∀ k, K ≤ k → Psd (h+2+k) fun x y => CL k x y + CR k x y
  sl : ∀ i < 2^3, ∀ j < 2^3, Λl i j = Λl j i
  sr : ∀ i < 2^(3+1), ∀ j < 2^(3+1), Λr i j = Λr j i
  kr' : Keep 3 Λr
  left : Psd (h+2) fun x y => C * ∑ i ∈ Icc 1 p, bond (1+e) i x y + S x y + SL x y + c0 * one x y
      - CL 0 x y
  right : Psd (h+2) fun x y => (C * ∑ i ∈ Icc (p+1) (h-1), bond (1+e) i x y - SR x y) - S x y
      - CR 0 x y
  softL : Psd (h+2+2) fun x y => C * ∑ i ∈ Icc 1 2, bond (1+e) i x y + c1 * one x y +
    C * (2 * rgt 5 (sg1 Λl) x y - rgt 5 (lfts 2 (sq3 Λl)) x y) - lfts 2 SL x y
  softR : Psd (h+2+3) fun x y => C * ∑ i ∈ Icc h (h+3), bond (1+e) i x y + (c2-C) * one x y +
    C * (2 * lfts h (LJ (3+1) Λr) x y - lfts h (L2 (3+1) (0+1) Λr) x y) + rgt (h+2) SR x y

theorem Q_bonds {n lo w : ℕ} (g : ℝ) (φ : ℕ → ℝ) (hn : lo+w ≤ n) (i : ℕ) (hi : 1 ≤ i) :
    ∀ j, i+j ≤ w-1 →
    Q n lo w (fun x y => ∑ l ∈ Ico i (i+j), bond g l x y) φ = ∑ l ∈ range j, hh g n (lo+i+l) φ
  | 0, _ => by simp only [add_zero, Ico_self, sum_empty, range_zero]; exact Q_zero
  | j+1, h => by
    rw [sum_range_succ, ← Q_bonds g φ hn i hi j (by omega),
        Q_congr' (fun x y => by rw [← add_assoc, sum_Ico_succ_top (by omega)]) φ, Q_add,
      Q_bond g hn (by omega) (by omega), add_assoc]

theorem Q_Icc {n lo w : ℕ} (g : ℝ) (φ : ℕ → ℝ) (hn : lo+w ≤ n) {i j : ℕ} (hi : 1 ≤ i) (hj : i ≤ j+1)
    (hw : j+1 ≤ w-1) :
    Q n lo w (fun x y => ∑ l ∈ Icc i j, bond g l x y) φ = ∑ l ∈ range (j+1-i), hh g n (lo+i+l) φ :=
  by
  rw [← Q_bonds g φ hn i hi (j+1-i) (by omega), show Icc i j
      = Ico i (i+(j+1-i)) by ext; simp; omega]

/-- **The noise certificate**: the changes of `nr` runs, the first one at spin `s ≥ 4`. -/
theorem NoiseCert.low {h K kr r p : ℕ} {e C νq dν c0 c1 c2 : ℝ}
    (N : NoiseCert h K kr r p e C νq dν c0 c1 c2) (hC : 0 ≤ C) {n s nr : ℕ}
    (hs : 4 ≤ s) (hK : K ≤ nr+kr) (hn : s+nr+r+3 ≤ n) {φ : ℕ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    ∑ j ∈ range nr, runN (1+e) n (s+j) r φ ≤ C * En (1+e) n φ +
      (c0 + c1 + c2 + νq*(nr+kr)) * ∑ x ∈ range (2^n), φ x^2 + dν * ∑ j ∈ range nr,
      ∑ x ∈ range (2^n), emp (s+j) r x * φ x^2 := by
  have w := N.wid
  have hp := N.hp
  have k1 := N.hk
  set N2 := ∑ x ∈ range (2^n), φ x^2 with hN2
  obtain ⟨o, rfl⟩ : ∃ o, s = o+2 := ⟨s-2, by omega⟩
  -- left end
  have l1 := Q_nonneg (n := n) (lo := o-2) (φ := φ) N.softL
  rw [Q_sub (M' := lfts 2 N.SL), Q_add (M' :=
    fun x y => C * (2 * rgt 5 (sg1 N.Λl) x y - rgt 5 (lfts 2 (sq3 N.Λl)) x y)),
      Q_add (M' := fun x y => c1 * one x y),
    Q_smul, Q_smul, Q_smul, Q_sub (M := fun x y => 2 * rgt 5 (sg1 N.Λl) x y), Q_smul,
        Q_one (by omega),
    Q_lfts 2 _ (by omega), ← hN2, Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega),
    show h+2+2 = 5+(h-1) by omega, Q_rgts (h-1) (by omega), Q_rgts (h-1) (by omega)] at l1
  have l2 := soft_win_left (g := 1+e) (n := n) (lo := o-2) (by omega) N.sl φ
  have l3 := Q_nonneg (n := n) (lo := o) (φ := φ) N.left
  rw [Q_sub (M' := N.CL 0), Q_add (M' := fun x y => c0 * one x y), Q_add (M' := N.SL),
      Q_add (M' := N.S), Q_smul, Q_smul, Q_one (by omega),
    Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega), Nat.add_sub_cancel, ← hN2] at l3
  rw [show o-2+2 = o by omega, show 2+1-1 = 2 by norm_num] at l1
  -- right end
  set m₁ := nr+kr with hm
  have r1 := Q_nonneg (n := n) (lo := o+m₁) (φ := φ) N.softR
  rw [Q_add (M' := rgt (h+2) N.SR), Q_add (M' :=
    fun x y => C * (2 * lfts h (LJ (3+1) N.Λr) x y - lfts h (L2 (3+1) (0+1) N.Λr) x y)),
    Q_add (M' := fun x y => (c2-C) * one x y), Q_smul, Q_smul, Q_smul,
        Q_sub (M := fun x y => 2 * lfts h (LJ (3+1) N.Λr) x y), Q_smul, Q_one (by omega),
    Q_rgts 3 (by omega), ← hN2, Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega),
        show h+3+1-h = 4 by omega,
    show h+2+3 = (3+1+(0+1))+h by ring, Q_lfts h _ (by omega), Q_lfts h _ (by omega)] at r1
  have r2 := soft_win (g := 1+e) (n := n) (lo := o+m₁+h) (h := 3) (j := 0) (by omega) N.sr N.kr' φ
  -- the windows
  have sw := sweep (n := n) (nb := h+2) (m₁ := m₁) (o := o) (by omega)
    (S := fun _ => N.S) (H := fun _ x y => C * bond (1+e) (p+1) x y + νq * one x y)
    (P := fun _ => N.P) (R := fun _ => N.R) (Z :=
      fun _ k x y => if k = kr then dν * fullM r x y - N.T x y else 0)
    (CL := N.CL) (CR := N.CR) (D :=
      fun x y => C * ∑ i ∈ Icc (p+1) (h-1), bond (1+e) i x y - N.SR x y)
    (start := C * ∑ l ∈ range p, hh (1+e) n (o+1+l) φ + Q n o (h+2) N.SL φ + c0 * N2) φ
    (fun _ _ _ => N.bot) (fun _ _ k _ => N.lev k) (by linarith) (fun k _ => Q_nonneg (N.levL k))
        (Q_nonneg N.right) (fun k _ => Q_nonneg (N.levR k))
    (Q_nonneg (N.meet m₁ hK))
  rw [Q_sub (M' := N.SR), Q_smul, Q_Icc (1+e) φ (by omega) (by omega) (by omega) (by omega),
    show h-1+1-(p+1) = h-1-p by omega] at sw
  have wz : ∀ m, 1 ≤ m → m ≤ m₁ → ∑ k ∈ range (m-1), Q n (o+m-2-k) (h+2+k+2)
      (fun x y => if k+1 = kr then dν * fullM r x y - N.T x y else 0) φ ≤
      if kr < m then dν * ∑ x ∈ range (2^n), emp (o+(m-1-kr)+2) r x * φ x^2
          - runN (1+e) n (o+(m-1-kr)+2) r φ else 0 := by
    intro m h1 h2
    split_ifs with c
    · rw [sum_eq_single (kr-1)]
      · rw [show (fun x y => if kr-1+1 = kr then dν * fullM r x y - N.T x y else 0)
              = fun x y => dν * fullM r x y - N.T x y from
            funext fun x => funext fun y => if_pos (by omega),
          show h+2+(kr-1)+2 = r+3 by omega, show o+m-2-(kr-1) = o+(m-1-kr) by omega,
          Q_sub (M := fun x y => dν * fullM r x y), Q_smul, Q_fullM (by omega),
          ← Q_touch (by omega)]
        have := Q_mono (n := n) (lo := o+(m-1-kr)) N.tch hφ
        linarith
      · intro k _ hk
        rw [show (fun x y => if k+1 = kr then dν * fullM r x y - N.T x y else 0) = fun _ _ =>
            (0:ℝ) from
          funext fun x => funext fun y => if_neg (by omega), Q_zero]
      · intro hm; exact absurd (mem_range.2 (by omega)) hm
    · refine le_of_eq (sum_eq_zero fun k hk => ?_)
      have := mem_range.1 hk
      rw [show (fun x y => if k+1 = kr then dν * fullM r x y - N.T x y else 0) = fun _ _ =>
          (0:ℝ) from
        funext fun x => funext fun y => if_neg (by omega), Q_zero]
  have w1 :
      ∑ m ∈ Icc 1 m₁, (Q n (o+m-1) (h+2+1) (fun x y => C * bond (1+e) (p+1) x y + νq * one x y) φ +
      ∑ k ∈ range (m-1), Q n (o+m-2-k) (h+2+k+2) (fun x y => if k+1
          = kr then dν * fullM r x y - N.T x y else 0) φ) ≤
      ∑ i ∈ range m₁, (C * hh (1+e) n (o+1+p+i) φ + νq * N2 + if kr
          < i+1 then dν * ∑ x ∈ range (2^n), emp (o+(i+1-1-kr)+2) r x * φ x^2 -
        runN (1+e) n (o+(i+1-1-kr)+2) r φ else 0) := by
    rw [sum_Icc_range']
    refine sum_le_sum fun i hi => ?_
    have hi := mem_range.1 hi
    refine add_le_add (le_of_eq ?_) (wz (i+1) (by omega) (by omega))
    rw [Q_add (M := fun x y => C * bond (1+e) (p+1) x y) (M' := fun x y => νq * one x y), Q_smul,
        Q_smul, Q_one (by omega),
      Q_bond (1+e) (by omega) (by omega) (by omega), show o+(i+1)-1+(p+1) = o+1+p+i by omega]
  have w2 : ∑ i ∈ range m₁, (C * hh (1+e) n (o+1+p+i) φ + νq * N2 + if kr
      < i+1 then dν * ∑ x ∈ range (2^n), emp (o+(i+1-1-kr)+2) r x * φ x^2 -
        runN (1+e) n (o+(i+1-1-kr)+2) r φ else 0) = C * ∑ i ∈ range m₁,
            hh (1+e) n (o+1+p+i) φ + m₁*(νq*N2) +
        (dν * ∑ j ∈ range nr, ∑ x ∈ range (2^n), emp (o+2+j) r x * φ x^2 - ∑ j ∈ range nr,
            runN (1+e) n (o+2+j) r φ) := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    congr 1
    rw [hm, add_comm nr kr, sum_range_add, sum_eq_zero fun i hi =>
        if_neg (by have := mem_range.1 hi; omega), zero_add, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [if_pos (by omega), show o+(kr+j+1-1-kr)+2 = o+2+j by omega]
  -- all bonds up to the right soft end
  have all : ∑ k ∈ range (o+m₁+h+3+1), hh (1+e) n k φ = ∑ k ∈ range (o-2+1),
      hh (1+e) n k φ + ∑ l ∈ range 2, hh (1+e) n (o-2+1+l) φ +
      ∑ l ∈ range p, hh (1+e) n (o+1+l) φ + ∑ i ∈ range m₁,
          hh (1+e) n (o+1+p+i) φ + ∑ l ∈ range (h-1-p), hh (1+e) n (o+m₁+(p+1)+l) φ +
      ∑ l ∈ range 4, hh (1+e) n (o+m₁+h+l) φ := by
    have a1 : ∀ t u t', t' = t → ∑ l ∈ range u, hh (1+e) n (t'+l) φ = ∑ k ∈ range (t+u),
        hh (1+e) n k φ - ∑ k ∈ range t, hh (1+e) n k φ := by
      rintro t u _ rfl; rw [sum_range_add]; ring
    rw [a1 (o-2+1) 2 _ rfl, a1 (o-2+1+2) p _ (by omega), a1 (o-2+1+2+p) m₁ _ (by omega),
        a1 (o-2+1+2+p+m₁) (h-1-p) _ (by omega),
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
end Theory.KitaevGap.Window
