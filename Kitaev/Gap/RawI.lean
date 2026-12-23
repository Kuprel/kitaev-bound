import Kitaev.Gap.RawR

/-! The certificate for two kinds of runs as a list of kernel tests. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Raw
open Finset KitaevCut.Block KitaevCut.Window KitaevCut.Cert
open KitaevGap.Ring (TwoLow two_cert pb pb_xor midE midP parM)

section family
variable {d nb : ℕ} (F : Fam d nb)

/-- A diagonal matrix on selected vectors. -/
theorem LV_sel {Z : ℕ → Prop} [DecidablePred Z] {c : ℝ} {k x y : ℕ} (hx : x < 2^(nb+k+2))
    (hy : y < 2^(nb+k+2)) :
    F.LV (fun α β => if α = β ∧ Z (α%(2*d)/2) then c else 0) k x y = if x%2 = y%2 ∧
    x/2/2^(nb+k) = y/2/2^(nb+k) then
      c * ∑ i ∈ range d, (if Z i then F.V k i (x/2%2^(nb+k)) * F.V k i (y/2%2^(nb+k)) else 0) else 0
      := by
  obtain ⟨tx, -, -, -, -⟩ := Fam.parts hx
  obtain ⟨ty, -, -, -, -⟩ := Fam.parts hy
  have ix : ∀ i < d, ∀ j < d, (if x%2*(2*d)+(2*i+x/2/2^(nb+k)) = y%2*(2*d)+(2*j+y/2/2^(nb+k)) ∧
      Z ((x%2*(2*d)+(2*i+x/2/2^(nb+k)))%(2*d)/2) then c else 0) =
      if (x%2 = y%2 ∧ x/2/2^(nb+k) = y/2/2^(nb+k)) ∧ i = j ∧ Z i then c else 0 := by
    intro i hi j hj
    generalize x/2/2^(nb+k) = X at *
    generalize y/2/2^(nb+k) = Y at *
    have l1 : 2*i+X < 2*d := by omega
    have l2 : 2*j+Y < 2*d := by omega
    have m1 : (x%2*(2*d)+(2*i+X))%(2*d)/2 = i := by rw [mdl l1]; omega
    have q : x%2*(2*d)+(2*i+X) = y%2*(2*d)+(2*j+Y) ↔ x%2 = y%2 ∧ X = Y ∧ i = j := by
      constructor
      · intro H
        have H1 := congrArg (· / (2*d)) H
        have H2 := congrArg (· % (2*d)) H
        simp only [mdl l1, mdl l2] at H2
        have p : 0 < 2*d := by omega
        simp only [mul_comm _ (2*d), Nat.mul_add_div p, Nat.div_eq_of_lt l1, Nat.div_eq_of_lt l2,
            add_zero] at H1
        exact ⟨H1, by omega, by omega⟩
      · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3]
    rw [m1]
    exact if_congr (by rw [q]; tauto) rfl rfl
  rw [Fam.LV, rd, sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
      by rw [ix i (mem_range.1 hi) j (mem_range.1 hj)]]
  split_ifs with h
  · rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single i]
    · by_cases c' : Z i
      · rw [if_pos ⟨h, rfl, c'⟩, if_pos c']
      · rw [if_neg (by tauto), if_neg c', zero_mul, mul_zero]
    · intro j _ hj; rw [if_neg (by tauto), zero_mul]
    · intro hn; exact absurd hi hn
  · exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [if_neg (by tauto), zero_mul]

theorem pb_mod (w x : ℕ) : ∀ n, n ≤ w → pb n (x%2^w) = pb n x
  | 0, _ => rfl
  | n+1, h => by
    rw [pb, pb, pb_mod w x n (by omega), Nat.testBit_mod_two_pow, decide_eq_true (by omega : n < w),
      Bool.true_and]

theorem pb_top {n x : ℕ} (hx : x < 2^(n+1)) :
    pb (n+1) x = xor (pb n (x%2^n)) (decide (x/2^n = 1)) := by
  have t : x/2^n < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hx
  rw [pb, pb_mod n x n le_rfl]
  congr 1
  rw [Nat.testBit_eq_decide_div_mod_eq]
  generalize x/2^n = q at *
  exact decide_eq_decide.2 (by omega)

/-- The two parity classes from one step to the next, with a factor `c` for every site. -/
theorem par_vec {E O : ℕ} {c : ℝ} (hE : E < d) (hO : O < d) (ne : E ≠ O)
    (b0 : ∀ w < 2^nb, F.V 0 E w = if pb nb w = false then c^nb else 0)
    (b1 : ∀ w < 2^nb, F.V 0 O w = if pb nb w = true then c^nb else 0)
    (rE : ∀ t < 2, ∀ o < d, F.R E t o = if (t = 0 ∧ o = E) ∨ (t = 1 ∧ o = O) then c else 0)
    (rO : ∀ t < 2, ∀ o < d, F.R O t o = if (t = 0 ∧ o = O) ∨ (t = 1 ∧ o = E) then c else 0) :
    ∀ k, (∀ w < 2^(nb+k), F.V k E w = if pb (nb+k) w = false then c^(nb+k) else 0) ∧
    ∀ w < 2^(nb+k), F.V k O w = if pb (nb+k) w = true then c^(nb+k) else 0
  | 0 => ⟨b0, b1⟩
  | k+1 => by
    obtain ⟨i0, i1⟩ := par_vec hE hO ne b0 b1 rE rO k
    have step : ∀ i < d, ∀ w < 2^(nb+(k+1)), F.V (k+1) i w = ∑ o ∈ range d,
        F.R i (w/2^(nb+k)) o * F.V k o (w%2^(nb+k)) := by
      intro i hi w hw
      conv_lhs => rw [← Nat.mod_add_div w (2^(nb+k))]
      exact F.hR k i hi _ (Nat.mod_lt _ (by positivity)) _
          (by rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hw)
    have pick : ∀ (i j : ℕ), j < d → ∀ t, t < 2 → ∀ v : ℕ →
        ℝ, (∀ o < d, F.R i t o = if o = j then c else 0) →
        ∑ o ∈ range d, F.R i t o * v o = c * v j := by
      intro i j hj t ht v h
      rw [sum_congr rfl fun o ho => by rw [h o (mem_range.1 ho), ite_mul, zero_mul], sum_ite_eq',
          if_pos (mem_range.2 hj)]
    have both : ∀ w < 2^(nb+(k+1)), (F.V (k+1) E w = if pb (nb+(k+1)) w
        = false then c^(nb+(k+1)) else 0) ∧ (F.V (k+1) O w = if pb (nb+(k+1)) w
        = true then c^(nb+(k+1)) else 0) := by
      intro w hw
      have l : w%2^(nb+k) < 2^(nb+k) := Nat.mod_lt _ (by positivity)
      have t : w/2^(nb+k) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hw
      have e : pb (nb+(k+1)) w = xor (pb (nb+k) (w%2^(nb+k))) (decide (w/2^(nb+k) = 1)) := pb_top hw
      rw [step E hE w hw, step O hO w hw, e]
      rcases (show ∀ q < 2, q = 0 ∨ q = 1 by omega) _ t with q | q <;> rw [q]
      · rw [pick E E hE 0 (by norm_num) _ fun o ho => (rE 0 (by norm_num) o ho).trans
            (if_congr (by simp) rfl rfl),
          pick O O hO 0 (by norm_num) _ fun o ho => (rO 0 (by norm_num) o ho).trans
              (if_congr (by simp) rfl rfl), i0 _ l, i1 _ l]
        cases pb (nb+k) (w%2^(nb+k)) <;> simp [← add_assoc, pow_succ']
      · rw [pick E O hO 1 (by norm_num) _ fun o ho => (rE 1 (by norm_num) o ho).trans
            (if_congr (by simp) rfl rfl),
          pick O E hE 1 (by norm_num) _ fun o ho => (rO 1 (by norm_num) o ho).trans
              (if_congr (by simp) rfl rfl), i0 _ l, i1 _ l]
        cases pb (nb+k) (w%2^(nb+k)) <;> simp [← add_assoc, pow_succ']
    exact ⟨fun w hw => (both w hw).1, fun w hw => (both w hw).2⟩

theorem LV_midE {z k r : ℕ} (hz : z < d) (hr : nb+k = r)
    (ez : ∀ w < 2^(nb+k), F.V k z w = if w = 0 then 1 else 0)
    {x y : ℕ} (hx : x < 2^(nb+k+2)) (hy : y < 2^(nb+k+2)) :
    F.LV (fun α β => if α = β ∧ α%(2*d)/2 = z then 1 else 0) k x y = midE r x y := by
  have := LV_sel F (Z := fun i => i = z) (c := 1) hx hy
  rw [this]
  obtain ⟨-, ex, wx, -, -⟩ := Fam.parts hx
  obtain ⟨-, ey, wy, -, -⟩ := Fam.parts hy
  rw [sum_ite_eq', if_pos (mem_range.2 hz), ez _ wx, ez _ wy, midE, ← hr]
  have same : x = y ↔ x%2 = y%2 ∧ x/2/2^(nb+k) = y/2/2^(nb+k) ∧ x/2%2^(nb+k) = y/2%2^(nb+k) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h1, h2, h3⟩; rw [h2, h3, ← ey] at ex; omega
  by_cases h : x%2 = y%2 ∧ x/2/2^(nb+k) = y/2/2^(nb+k)
  · rw [if_pos h]
    by_cases a : x/2%2^(nb+k) = 0
    · by_cases b : y/2%2^(nb+k) = 0
      · rw [if_pos a, if_pos b, if_pos (same.2 ⟨h.1, h.2, a.trans b.symm⟩)]; norm_num
      · rw [if_neg b, if_neg fun e => b ((same.1 e).2.2 ▸ a)]; norm_num
    · rw [if_neg a, zero_mul, mul_zero]; split_ifs <;> rfl
  · rw [if_neg h, if_neg fun e => h ⟨(same.1 e).1, (same.1 e).2.1⟩]

theorem LV_midP {E O k r : ℕ} {q κ : ℝ} (hE : E < d) (hO : O < d) (ne : E ≠ O) (hr : nb+k = r+1)
    (hq : κ*(q*q) = 1/2^r)
    (eE : ∀ w < 2^(nb+k), F.V k E w = if pb (nb+k) w = false then q else 0)
    (eO : ∀ w < 2^(nb+k), F.V k O w = if pb (nb+k) w = true then q else 0) {x y : ℕ}
    (hx : x < 2^(nb+k+2)) (hy : y < 2^(nb+k+2)) :
    F.LV (fun α β => if α = β ∧ (α%(2*d)/2 = E ∨ α%(2*d)/2 = O) then κ else 0) k x y = midP r x y :=
  by
  have := LV_sel F (Z := fun i => i = E ∨ i = O) (c := κ) hx hy
  rw [this]
  obtain ⟨-, -, wx, -, -⟩ := Fam.parts hx
  obtain ⟨-, -, wy, -, -⟩ := Fam.parts hy
  have s : ∑ i ∈ range d, (if i = E ∨ i = O then F.V k i (x/2%2^(nb+k)) * F.V k i (y/2%2^(nb+k))
      else 0) =
      if pb (nb+k) (x/2%2^(nb+k)) = pb (nb+k) (y/2%2^(nb+k)) then q*q else 0 := by
    rw [← sum_filter, show (range d).filter (fun i => i = E ∨ i = O) = {E, O} from by
      ext i; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      exact ⟨fun H => H.2, fun H => ⟨by rcases H with H | H <;> rw [H] <;> assumption, H⟩⟩,
          sum_pair ne, eE _ wx, eE _ wy, eO _ wx, eO _ wy]
    cases pb (nb+k) (x/2%2^(nb+k)) <;> cases pb (nb+k) (y/2%2^(nb+k)) <;> simp
  rw [s, midP, lft, rgt, parM, ← hr, ← hq]
  by_cases h1 : x%2 = y%2 <;> by_cases h2 : x/2/2^(nb+k) = y/2/2^(nb+k) <;> simp [h1, h2]
end family

/-- 15 vectors, `K` levels, denominators `2^44`, tensors `2^16`, `g = 1 + u/D`, runs of 16. The
vectors 13 and 14 are the two
parity classes, with a factor `46341/2^16` (about `2^(-1/2)`) for every site. -/
structure RawI where
  (K D u : ℕ)
  (Rc Lc Uc RR LL E1 E2 : Code)
  (S : Code)
  (P R : ℕ → Code)
  (C θ : ℤ)

namespace RawI
variable (r : RawI)
def gn : ℤ := Int.ofNat (Nat.add r.D r.u)
def gd : ℤ := Int.ofNat r.D
def mm : ℕ := Nat.add (Nat.add r.D r.u) r.D
def sq (c : ℕ) : ℤ := Int.ofNat (Nat.mul c (Nat.mul r.D r.D))
def nx (k : ℕ) : Bool := Nat.ble (k+2) r.K
/-- `2^160 D²`. -/
def V : ℤ := Int.mul (p2 160) (r.sq 1)
def bot : List Tm := bds (Int.mul r.C (p2 160)) r.gn r.gd r.mm 3 1 ++
    [idT (Int.neg (Int.mul r.θ r.V)), tl r.V (2^5) 72 71 r.S, th (Int.neg r.V) (2^5) 72 71 r.S,
  .cj (Int.neg (r.sq 1)) (2*15) 92 91 (r.P 0) 81 r.E1, .cj (Int.neg (r.sq 1)) (2*15) 92 91 (r.R 0)
      81 r.E2]
def dz (c : ℤ) : Tm := .dg (fun α => cond (Nat.beq (Nat.div (Nat.mod α 30) 2) 12) c 0)
    (Int.natAbs c) (fun α => α)
def dp (c : ℤ) : Tm := .dg (fun α => cond (Nat.ble 13 (Nat.div (Nat.mod α 30) 2)) c 0)
    (Int.natAbs c) (fun α => α)
/-- `2^76 / (2^16 c^34)` rounded down, `c = 46341/2^16`. -/
def κP : ℤ := 151110185246780303636156
def lev (k : ℕ) : List Tm := cond (Nat.beq k 11) [dz (p2 76)] (cond (Nat.beq k 12) [dp κP] []) ++
  lvlT 15 17 92 91 (p2 32) 0 (p2 32) 0 1 12 r.RR r.LL (r.P k) (r.P k) (r.R k) (r.P (k+1))
      (r.R (k+1)) (r.nx k)

noncomputable def ε : ℝ := r.u/r.D

/-- Everything the kernel has to check. -/
structure Good : Prop where
  D0 : 0 < r.D
  K13 : 13 ≤ r.K
  ten : Ten 15 (4+1) 256 17 320 81 16 r.Rc r.Lc r.Uc
  rows : Rows 15 (4+1) 256 17 320 81 r.Rc r.Lc r.Uc r.RR r.LL r.E1 r.E2
  u0 : ∀ x < 2^5, iM 320 81 r.Uc 12 x = if x = 0 then 2^80 else 0
  uE : ∀ x < 2^5, iM 320 81 r.Uc 13 x = if pb 5 x = false then 46341^5 else 0
  uO : ∀ x < 2^5, iM 320 81 r.Uc 14 x = if pb 5 x = true then 46341^5 else 0
  z0 : ∀ q < 2, ∀ o < 15, iM 256 17 r.Rc 12 (2*o+q) = if q = 0 ∧ o = 12 then 2^16 else 0
  zE : ∀ q < 2, ∀ o < 15, iM 256 17 r.Rc 13 (2*o+q) = if (q = 0 ∧ o = 13) ∨
      (q = 1 ∧ o = 14) then 46341 else 0
  zO : ∀ q < 2, ∀ o < 15, iM 256 17 r.Rc 14 (2*o+q) = if (q = 0 ∧ o = 14) ∨
      (q = 1 ∧ o = 13) then 46341 else 0
  bot : Ok 320 (2^6) r.bot
  lev : ∀ k < r.K, Ok 256 60 (r.lev k)

variable {r}
theorem nx_eq (k : ℕ) : r.nx k = decide (k+1 < r.K) := by
  rw [nx]
  by_cases h : k+1 < r.K
  · rw [decide_eq_true h]; rw [Nat.ble_eq]; omega
  · rw [decide_eq_false h]; exact ble_f (by omega)
theorem sq_eq (c : ℕ) : (r.sq c : ℝ) = c*(r.D:ℝ)^2 := by
  show (((c*(r.D*r.D) : ℕ):ℤ):ℝ) = _; push_cast; ring
theorem gd_eq : (r.gd : ℝ) = r.D := rfl
theorem gn_eq (h : 0 < r.D) : (r.gn : ℝ) = (1+r.ε)*r.gd := by
  have : (r.D:ℝ) ≠ 0 := by positivity
  rw [gd_eq, ε]
  show (((r.D+r.u : ℕ):ℤ):ℝ) = _
  push_cast; field_simp

theorem beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases q : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true q) h

theorem dz_sem {w α β : ℕ} (c : ℤ) :
    ((dz c).sem w α β : ℝ) = c * if α = β ∧ α%(2*15)/2 = 12 then 1 else 0 := by
  show (((cond (Nat.beq (α%30/2) 12) c 0) * if β = α then 1 else 0 : ℤ) : ℝ) = _
  by_cases h0 : α = β
  · subst h0
    by_cases h1 : α%30/2 = 12
    · rw [h1]; simp
    · rw [beqF h1]; simp [h1]
  · rw [if_neg fun h => h0 h.symm, if_neg fun h => h0 h.1]; simp

theorem dp_sem {w α β : ℕ} (c : ℤ) :
    ((dp c).sem w α β : ℝ) = c * if α = β ∧ (α%(2*15)/2 = 13 ∨ α%(2*15)/2 = 14) then 1 else 0 := by
  show (((cond (Nat.ble 13 (α%30/2)) c 0) * if β = α then 1 else 0 : ℤ) : ℝ) = _
  by_cases h0 : α = β
  · subst h0
    have e : (α = α ∧ (α%30/2 = 13 ∨ α%30/2 = 14)) ↔ 13 ≤ α%30/2 := by omega
    rw [if_congr (show (α = α ∧ (α%(2*15)/2 = 13 ∨ α%(2*15)/2 = 14)) ↔ _ from e) rfl rfl]
    by_cases h1 : 13 ≤ α%30/2
    · rw [ble_t h1, if_pos h1]; simp
    · rw [ble_f h1, if_neg h1]; simp
  · rw [if_neg fun h => h0 h.symm, if_neg fun h => h0 h.1]; simp

/-- **The certificate for two kinds of runs from the kernel tests.** -/
theorem Good.low (G : r.Good) : TwoLow r.ε 16 (5+r.K+1) (r.C/2^44) (r.θ/2^44) := by
  have D1 : (0:ℝ) < r.D := by exact_mod_cast G.D0
  have g1 := gn_eq G.D0
  have g2 := gd_eq (r := r)
  have K13 := G.K13
  set F := fam G.ten with hF
  have b0 : ∀ x < 2^(4+1), F.V 0 12 x = if x = 0 then 1 else 0 := fun x hx => by
    show (iM 320 81 r.Uc 12 x : ℝ)/2^(16*(4+1)) = _
    rw [G.u0 x hx]; split_ifs <;> norm_num
  have bE : ∀ x < 2^(4+1), F.V 0 13 x = if pb (4+1) x = false then (46341/2^16:ℝ)^(4+1) else 0 :=
    fun x hx => by
    show (iM 320 81 r.Uc 13 x : ℝ)/2^(16*(4+1)) = _
    rw [G.uE x hx]; split_ifs <;> norm_num
  have bO : ∀ x < 2^(4+1), F.V 0 14 x = if pb (4+1) x = true then (46341/2^16:ℝ)^(4+1) else 0 :=
    fun x hx => by
    show (iM 320 81 r.Uc 14 x : ℝ)/2^(16*(4+1)) = _
    rw [G.uO x hx]; split_ifs <;> norm_num
  have h0 : ∀ q < 2, ∀ o < 15, F.R 12 q o = if q = 0 ∧ o = 12 then 1 else 0 := fun q hq o ho => by
    show (iM 256 17 r.Rc 12 (2*o+q) : ℝ)/2^16 = _
    rw [G.z0 q hq o ho]; split_ifs <;> norm_num
  have hE : ∀ q < 2, ∀ o < 15, F.R 13 q o = if (q = 0 ∧ o = 13) ∨
      (q = 1 ∧ o = 14) then (46341/2^16:ℝ) else 0 := fun q hq o ho => by
    show (iM 256 17 r.Rc 13 (2*o+q) : ℝ)/2^16 = _
    rw [G.zE q hq o ho]; split_ifs <;> norm_num
  have hO : ∀ q < 2, ∀ o < 15, F.R 14 q o = if (q = 0 ∧ o = 14) ∨
      (q = 1 ∧ o = 13) then (46341/2^16:ℝ) else 0 := fun q hq o ho => by
    show (iM 256 17 r.Rc 14 (2*o+q) : ℝ)/2^16 = _
    rw [G.zO q hq o ho]; split_ifs <;> norm_num
  set κ : ℝ := 1/2^16/((46341/2^16)^17*(46341/2^16)^17) with hκ
  have κ1 : ((κP:ℤ):ℝ)/2^76 ≤ κ := by rw [hκ, κP]; norm_num
  refine two_cert (nb := 5) (K := r.K) (r := 16) (p := 3) (S := KitaevCut.Cert.mk 72 71 44 r.S)
      (P := fun k => cut0 r.K k (F.PL (KitaevCut.Cert.mk 92 91 44 (r.P k)) k))
    (R := fun k => cut0 r.K k (F.QR (KitaevCut.Cert.mk 92 91 44 (r.R k)) k)) (by omega)
        (by norm_num) (by norm_num) (by norm_num) (cut0_K _ _) (cut0_K _ _) ?_ fun k hk => ?_
  · rw [cut0_lt (by omega), cut0_lt (by omega)]
    refine G.bot.pos (den := 2^204*(r.D:ℝ)^2) (by positivity) fun x hx y hy => ?_
    have hy' : y < 2*2^(4+1) := hy
    rw [RawI.bot, semT_append]
    simp only [semT, Int.cast_add, Int.cast_zero]
    have b := bds_Icc (w := 320) (m := r.mm) (x := x) (y := y) (i := 3) (j := 3) (gn := r.gn)
        (gd := r.gd) (g := 1+r.ε) g1 (Int.mul r.C (p2 160)) (by norm_num)
    rw [show 3+1-3 = 1 from rfl, Icc_self, sum_singleton] at b
    rw [b, g2, id_sem', lft_sem 72 71 44 r.S hy', rgt_sem 72 71 44 r.S (4+1),
        PL_sem G.ten G.rows 92 91 44 (r.P 0) hx hy, QR_sem G.ten G.rows 92 91 44 (r.R 0) hx hy,
        ← hF]
    simp only [V, cm, cn, p2_eq, sq_eq]
    push_cast
    ring
  · rw [cut0_lt hk, cut0_lt hk]
    set Z : Mat := fun α β => (if k = 11 then (if α = β ∧ α%(2*15)/2 = 12 then 1 else 0) else 0) +
      (if k = 12 then (if α = β ∧ (α%(2*15)/2 = 13 ∨ α%(2*15)/2 = 14) then κ else 0) else 0) with hZ
    have p : Pos (4*15) fun α β => Z α β +
        F.lvl r.K k 1 0 0 (KitaevCut.Cert.mk 92 91 44 (r.P k)) (KitaevCut.Cert.mk 92 91 44 (r.P k))
            (KitaevCut.Cert.mk 92 91 44 (r.R k)) (KitaevCut.Cert.mk 92 91 44 (r.P (k+1)))
            (KitaevCut.Cert.mk 92 91 44 (r.R (k+1))) 12 α β := by
      have q : Pos (4*15) fun α β => (if k = 11 then (if α = β ∧ α%(2*15)/2 = 12 then 1 else 0) else
          0) +
          (if k = 12 then (((κP:ℤ):ℝ)/2^76 * if α = β ∧ (α%(2*15)/2 = 13 ∨ α%(2*15)/2 = 14) then 1
              else 0) else 0) +
          F.lvl r.K k 1 0 0 (KitaevCut.Cert.mk 92 91 44 (r.P k))
              (KitaevCut.Cert.mk 92 91 44 (r.P k)) (KitaevCut.Cert.mk 92 91 44 (r.R k))
              (KitaevCut.Cert.mk 92 91 44 (r.P (k+1))) (KitaevCut.Cert.mk 92 91 44 (r.R (k+1))) 12 α
              β := by
        refine (G.lev k hk).pos (den := 2^32*2^44) (by positivity) fun α hα β hβ => ?_
        rw [RawI.lev, semT_append, Int.cast_add]
        rw [lvlT_sem G.ten G.rows 92 91 44 (nx_eq k) (D := 2^32) (u' := 1) (v := 0) (w := 0)
            (by rw [p2_eq, mul_one]) (by norm_num) (p2_eq _) (by norm_num) (by norm_num) hα hβ,
            mul_add]
        congr 1
        by_cases c : k = 11
        · subst c
          rw [show Nat.beq 11 11 = true from rfl, cond_true]
          simp only [semT, Int.cast_add, Int.cast_zero, dz_sem, p2_eq]
          norm_num
        · rw [beqF c, cond_false]
          by_cases c' : k = 12
          · subst c'
            rw [show Nat.beq 12 12 = true from rfl, cond_true]
            simp only [semT, Int.cast_add, Int.cast_zero, dp_sem]
            norm_num
            split_ifs <;> ring
          · rw [beqF c', cond_false]; simp [semT, c, c']
      intro f
      refine (q f).trans (sum_le_sum fun α _ => sum_le_sum fun β _ => ?_)
      rw [hZ]
      beta_reduce
      by_cases c' : k = 12
      · rw [if_pos c', if_pos c']
        by_cases c : α = β ∧ (α%(2*15)/2 = 13 ∨ α%(2*15)/2 = 14)
        · rw [if_pos c, if_pos c, ← c.1, mul_one, add_mul, add_mul, add_mul, add_mul]
          have := mul_le_mul_of_nonneg_right κ1 (mul_self_nonneg (f α))
          linarith
        · rw [if_neg c, if_neg c, mul_zero]
      · rw [if_neg c', if_neg c']
    refine Psd_congr (fun x hx y hy => ?_) (F.lvl_add p)
    have eZ : F.LV Z k x y = (if 5+k+2 = 16+2 then midE 16 x y else 0)
        + (if 5+k+2 = 16+3 then midP 16 x y else 0) := by
      by_cases c : k = 11
      · subst c
        rw [if_pos (by norm_num), if_neg (by norm_num), add_zero,
            ← LV_midE F (k := 11) (r := 16) (by norm_num : (12:ℕ) < 15) rfl
            (point_vec F (by norm_num) (by positivity) b0 h0 11) hx hy]
        congr 1
        funext α β; rw [hZ]; simp
      · by_cases c' : k = 12
        · subst c'
          have v := par_vec F (by norm_num : (13:ℕ) < 15) (by norm_num : (14:ℕ) < 15) (by norm_num)
              bE bO hE hO 12
          rw [if_neg (by norm_num), if_pos (by norm_num), zero_add,
              ← LV_midP F (k := 12) (r := 16) (κ := κ) (by norm_num : (13:ℕ) < 15)
              (by norm_num : (14:ℕ) < 15) (by norm_num) rfl
            (by rw [hκ]; norm_num) v.1 v.2 hx hy]
          congr 1
          funext α β; rw [hZ]; simp
        · rw [if_neg (by omega), if_neg (by omega), add_zero, hZ]
          simp only [Fam.LV, rd, if_neg c, if_neg c', add_zero, zero_mul, sum_const_zero]
    rw [eZ]
end RawI

end Theory.KitaevGap.Raw
