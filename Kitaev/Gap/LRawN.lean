import Kitaev.Gap.LBaseN
import Kitaev.Gap.LData

/-! The noise certificate of the odd chain as a list of kernel tests. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.LCert
open Finset KitaevCut KitaevCut.Cert KitaevGap.Window
open KitaevCut.Block (Code)
open KitaevCut.Window (Mat Psd one lft rgt sgnb Fam lfts full fullM)

/-- 21 vectors for each first spin, 10 of them with even parity, the empty word at 6 and the word
with only its first spin down
at 37. Levels `0, …, K`, continued with the factor `9/10`. Denominators `2^44`, tensors `2^16`,
words `2^80`, `g = 1 + u/D`,
constant 24, runs of 13 spins. `Λl`, `Λr` are stored with the factor 24. -/
structure RawN where
  (K D u : ℕ)
  (Rc Lc Uc LX : Code)
  (RR LL RL E1 E2 : ℕ → Code)
  (S SL SR Λl Yl Λr Yr : Code)
  (P R CL CR : ℕ → Code)
  (νq dν c0 c1 c2 : ℤ)

/-- The rows that are indicator functions of words. -/
def Jn (i : ℕ) : Bool := Bool.or (Bool.and (Nat.ble 6 (Nat.mod i 21)) (Nat.ble (Nat.mod i 21) 9))
    (Nat.ble 16 (Nat.mod i 21))
/-- The rows of the full words and of their flips. -/
def iaN (a : ℕ) : ℕ := cond (Nat.beq a 0) 6 37
def ijN (a j : ℕ) : ℕ := cond (Nat.beq a 0) (cond (Nat.beq j 0) 8 (cond (Nat.beq j 12) 17 9))
  (cond (Nat.beq j 0) 39 (cond (Nat.beq j 1) 40 (cond (Nat.beq j 12) 28 41)))
/-- The changes of a run, times `D`: `lo` at an equal bond, `hi` at a broken one. -/
def nW (lo hi : ℤ) (v : ℕ) : List (ℤ × ℕ × ℕ) :=
  [(lo, 6, 9), (lo, 6, 17), (cond (Nat.beq v 0) lo hi, 6, 8), (cond (Nat.beq v 0) hi lo, 37, 39),
      (hi, 37, 40), (lo, 37, 41), (lo, 37, 28)]
def nM (lo hi : ℤ) (v i j : ℕ) : ℤ := ((nW lo hi v).map fun x => x.1 * two x.2.1 x.2.2 i j).sum

namespace RawN
variable (r : RawN)
def gd : ℕ := r.D
def gn : ℕ := Nat.add r.D r.u
def mm : ℕ := Nat.add r.gn r.gd
def lo : ℤ := Int.ofNat r.u
def hi : ℤ := Int.ofNat (Nat.add (Nat.mul 2 r.D) r.u)
/-- `2^k c D²`. -/
def cq (k c : ℕ) : ℤ := Int.mul (p2 k) (Int.mul (Int.ofNat c) (Int.ofNat (Nat.mul r.D r.D)))
def nx (k : ℕ) : ℕ := cond (Nat.ble r.K k) r.K (Nat.succ k)
def f (k : ℕ) : ℤ := cond (Nat.ble r.K k) 10 (cond (Nat.beq k 8) (Int.ofNat r.D) 1)
def g (k : ℕ) : ℤ := cond (Nat.ble r.K k) 9 (cond (Nat.beq k 8) (Int.ofNat r.D) 1)
def F (k : ℕ) : ℤ := Int.mul (r.f k) (p2 32)

/-- The full words and the changes, at the level of the runs. -/
def tN (s : ℕ) : List Tm :=
  tU (Int.mul (Int.mul (Int.ofNat r.D) (p2 32)) r.dν) 6 :: tU
    (Int.mul (Int.mul (Int.ofNat r.D) (p2 32)) r.dν) 37 ::
  (nW r.lo r.hi s).map fun x => tW (Int.neg (Int.mul (p2 76) x.1)) x.2.1 x.2.2
def tLev (k s t : ℕ) : List Tm :=
  cond (Nat.beq k 8) (r.tN s) [] ++ lvT 10 21 80 79 17 6 0 (r.F k) 0 (r.F k) (r.g k) r.RR r.LL
    (r.P k) (r.P k) (r.R k) (r.P (r.nx k)) (r.R (r.nx k)) s t
def tCL (k s : ℕ) : List Tm :=
  ltT 21 80 79 17 (r.F k) (r.g k) r.RL (r.CL k) (r.R k) (r.CL (r.nx k)) s
def tCR (k s : ℕ) : List Tm :=
  rtT 10 21 80 79 17 (r.F k) (r.g k) r.LL (r.CR k) (r.P k) (r.CR (r.nx k)) s
def tM (s : ℕ) : List Tm := mtT 21 80 79 (r.CL r.K) (r.CR r.K) s

def bBot (s t : ℕ) : List Tm :=
  [bnD (Int.mul (p2 204) 24) r.gn r.gd r.mm 3 (wd 4 s t),
    bnF (Int.mul (p2 204) 24) r.gn r.gd r.mm 3 (wd 4 s t),
  idT (Int.mul (r.cq 160 1) r.νq), tSl (r.cq 160 1) 4 64 63 r.S t,
      tSr (Int.neg (r.cq 160 1)) 4 64 63 r.S s,
  .cj (Int.neg (r.cq 0 1)) 21 80 79 (rowsAt (r.P 0) 21 (2*s+t)) 97 (r.E1 t),
      .cj (Int.neg (r.cq 0 1)) 21 80 79 (rowsAt (r.R 0) 21 (2*s+t)) 97 (r.E2 s)]
def cLeft (s : ℕ) : List Tm :=
  tSr (r.cq 160 1) 4 64 63 r.S s :: tLL (r.cq 160 1) 3 64 63 r.SL s :: idT
    (Int.mul (r.cq 160 1) r.c0) ::
  .cj (Int.neg (r.cq 0 1)) 21 80 79 (rowsAt (r.CL 0) 21 s) 97 (r.E2 s) :: bns (Int.mul (p2 204) 24)
      r.gn r.gd r.mm 1 (wd 4 s 0) 2
def cRight (s : ℕ) : List Tm :=
  [bnD (Int.mul (p2 204) 24) r.gn r.gd r.mm 3 (wd 4 s 0),
    bnF (Int.mul (p2 204) 24) r.gn r.gd r.mm 3 (wd 4 s 0),
  tR5 (Int.neg (r.cq 160 1)) 64 63 r.SR, tSr (Int.neg (r.cq 160 1)) 4 64 63 r.S s,
      .cj (Int.neg (r.cq 0 1)) 21 80 79 (rowsAt (r.CR 0) 21 s) 97 (r.E2 s)]
def sLeft (s t : ℕ) : List Tm :=
  idT (Int.mul (r.cq 44 24) r.c1) :: tG3 (r.cq 44 48) 64 63 r.Λl s :: tM3 (Int.neg (r.cq 0 1)) 128
    127 r.Yl ::
  tS2 (Int.neg (r.cq 44 24)) 64 63 r.SL t :: bns (Int.mul (p2 88) 576) r.gn r.gd r.mm 1 (wd 4 s t) 2
def sRight (s : ℕ) : List Tm :=
  idT (Int.mul (r.cq 44 24) (Int.sub r.c2 (Int.mul 24 (p2 44)))) :: tRJ (r.cq 44 48) 64 63 r.Λr ::
    tRR (Int.neg (r.cq 0 1)) 128 127 r.Yr ::
  tLL (r.cq 44 24) 3 64 63 r.SR s :: bns (Int.mul (p2 88) 576) r.gn r.gd r.mm 3 (wd 6 s 0) 4

/-- The coupling as a real number. -/
noncomputable def ε : ℝ := r.u/r.D

/-- Everything the kernel has to check. -/
structure Good : Prop where
  D0 : 0 < r.D
  K9 : 9 ≤ r.K
  ten : Ten (2*21) (4+2) 256 17 320 97 16 r.Rc r.Lc r.Uc
  ends : Ends 10 21 (4+2) 256 17 320 97 r.Rc r.Uc
  rows : RowsL 10 21 (4+2) 256 17 320 97 r.Rc r.Lc r.Uc r.RR r.LL r.RL r.LX r.E1 r.E2
  pos : PosL (2*21) (4+2) 256 17 320 97 Jn r.Rc r.Uc
  u0 : ∀ x < 2^(4+2), iM 320 97 r.Uc 6 x = if x = 0 then 2^80 else 0
  u1 : ∀ x < 2^(4+2), iM 320 97 r.Uc 37 x = if x = 1 then 2^80 else 0
  z0 : ∀ q < 2, ∀ o < 2*21, iM 256 17 r.Rc 6 (2*o+q) = if q = 0 ∧ o = 6 then 2^16 else 0
  z1 : ∀ q < 2, ∀ o < 2*21, iM 256 17 r.Rc 37 (2*o+q) = if q = 0 ∧ o = 37 then 2^16 else 0
  pN : ∀ v < 2, ∀ i < 2*21, ∀ j < 2*21, 0 ≤ nM r.lo r.hi v i j ∧
      (nM r.lo r.hi v i j ≠ 0 → Jn i = true ∧ Jn j = true)
  cN : ∀ v < 2, ∀ a < 2, ∀ j < 13, cvr (2*21) (4+2) 256 17 320 97 16 (2^80) 8 Jn r.Rc r.Uc r.gn r.gd
      (nM r.lo r.hi) iaN ijN v a j = true
  sl : ∀ i < 2^3, ∀ j < 2^3, iM 64 63 r.Λl i j = iM 64 63 r.Λl j i
  yl : ∀ i < 8, ∀ j < 8, iM 128 127 r.Yl i j = ∑ z ∈ range 8, iM 64 63 r.Λl z i * iM 64 63 r.Λl z j
  sr : ∀ v < 4, ∀ i < 2^2, ∀ j < 2^2, iM 64 63 r.Λr (v*2^2+i) j = iM 64 63 r.Λr (v*2^2+j) i
  yr : ∀ v < 4, ∀ i < 2^2, ∀ j < 2^2, iM 128 127 r.Yr (v*2^2+i) j = ∑ z ∈ range (2^2),
      iM 64 63 r.Λr (v*2^2+z) i * iM 64 63 r.Λr (v*2^2+z) j
  bot : ∀ s < 2, ∀ t < 2, Ok 320 (2^5) (r.bBot s t)
  lev : ∀ k < r.K+1, ∀ s < 2, ∀ t < 2, Ok 256 (2*21) (r.tLev k s t)
  left : ∀ s < 2, Ok 320 (2^5) (r.cLeft s)
  right : ∀ s < 2, Ok 320 (2^5) (r.cRight s)
  lcl : ∀ k < r.K+1, ∀ s < 2, Ok 256 (2*21) (r.tCL k s)
  lcr : ∀ k < r.K+1, ∀ s < 2, Ok 256 (2*21) (r.tCR k s)
  meet : ∀ s < 2, Ok 256 21 (r.tM s)
  softL : ∀ s < 2, ∀ t < 2, Ok 320 (2^5) (r.sLeft s t)
  softR : ∀ s < 2, Ok 320 (2^7) (r.sRight s)

variable {r}
theorem cq_eq (k c : ℕ) : (r.cq k c : ℝ) = 2^k*(c*(r.D:ℝ)^2) := by
  show ((Int.mul (p2 k) (Int.mul (Int.ofNat c) (Int.ofNat (r.D*r.D))) : ℤ):ℝ) = _
  rw [cm, cm, p2_eq, show ((Int.ofNat (r.D*r.D) : ℤ):ℝ) = (r.D:ℝ)^2
      by show (((r.D*r.D : ℕ):ℤ):ℝ) = _; push_cast; ring]
  rfl
theorem gd_eq : ((r.gd : ℤ):ℝ) = r.D := rfl
theorem gn_eq (h : 0 < r.D) : ((r.gn : ℤ):ℝ) = (1+r.ε)*((r.gd : ℤ):ℝ) := by
  have : (r.D:ℝ) ≠ 0 := by positivity
  rw [gd_eq, ε]
  show (((r.D+r.u : ℕ):ℤ):ℝ) = _
  push_cast; field_simp

/-- The factor of the next level. -/
noncomputable def μ (r : RawN) (k : ℕ) : ℝ := if k < r.K then 1 else 9/10
theorem nxt_eq {A : ℕ → Blk} {k : ℕ} (hk : k ≤ r.K) :
    nxt (9/10) r.K A k = fun s t i j => r.μ k * A (r.nx k) s t i j := by
  funext s t i j
  rw [nxt, μ, nx]
  by_cases h : k < r.K
  · rw [if_pos h, if_pos h, ble_f (by omega), cond_false, one_mul]
  · rw [if_neg h, if_neg h, ble_t (by omega), cond_true]
theorem F_eq (k : ℕ) : (r.F k : ℝ) = r.f k * 2^32 := by rw [F, cm, p2_eq]
theorem g_eq (k : ℕ) : (r.g k : ℝ) = r.f k * r.μ k := by
  rw [g, f, μ]
  by_cases h : k < r.K
  · rw [if_pos h, ble_f (by omega), cond_false, mul_one]; rfl
  · rw [if_neg h, ble_t (by omega), cond_true]; norm_num
theorem f_pos (h : 0 < r.D) (k : ℕ) : (0:ℝ) < r.f k := by
  have : (0:ℝ) < ((Int.ofNat r.D : ℤ):ℝ) := by show (0:ℝ) < ((r.D:ℤ):ℝ); exact_mod_cast h
  rw [f]; cases Nat.ble r.K k <;> cases Nat.beq k 8 <;> first | exact this | norm_num

/-- One word on every level. -/
theorem single {d nb : ℕ} (F : Fam d nb) {z w0 : ℕ} {v : ℝ} (hz : z < d) (hw : w0 < 2^nb)
    (b0 : ∀ w < 2^nb, F.V 0 z w = if w = w0 then v else 0)
    (h0 : ∀ t < 2, ∀ o < d, F.R z t o = if t = 0 ∧ o = z then 1 else 0) :
    ∀ k, ∀ w < 2^(nb+k), F.V k z w = if w = w0 then v else 0
  | 0 => b0
  | k+1 => fun w hw' => by
    have p : 0 < 2^(nb+k) := by positivity
    have q0 : 2^nb ≤ 2^(nb+k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have t : w/2^(nb+k) < 2 := by rw [Nat.div_lt_iff_lt_mul p, mul_comm, ← pow_succ]; exact hw'
    have l : w%2^(nb+k) < 2^(nb+k) := Nat.mod_lt _ p
    have e : F.V (k+1) z w = ∑ o ∈ range d, F.R z (w/2^(nb+k)) o * F.V k o (w%2^(nb+k)) := by
      conv_lhs => rw [← Nat.mod_add_div w (2^(nb+k))]
      exact F.hR k z hz _ l _ t
    have q := Nat.mod_add_div w (2^(nb+k))
    rw [e, sum_eq_single z]
    · rw [h0 _ t z hz, single F hz hw b0 h0 k _ l]
      by_cases c1 : w/2^(nb+k) = 0
      · rw [c1, mul_zero, add_zero] at q
        rw [if_pos ⟨c1, rfl⟩, one_mul, q]
      · have : 2^(nb+k) ≤ w := by by_contra H; exact c1 (Nat.div_eq_of_lt (by omega))
        rw [if_neg fun h => c1 h.1, zero_mul, if_neg (by omega)]
    · intro o ho hne; rw [h0 _ t o (mem_range.1 ho), if_neg fun h => hne h.2, zero_mul]
    · intro hn; exact absurd (mem_range.2 hz) hn

/-- The part of the level of the runs. -/
noncomputable def Yn (r : RawN) :
    Blk := fun s _ i j => (r.dν/2^44 : ℝ) * (if i = j ∧ (i = 6 ∨ i = 37) then 1/(1/2^16)^2 else 0) -
  (nM r.lo r.hi s i j : ℝ)/((r.gd : ℤ):ℝ) * (2^(16*(4+2))/((2^80 : ℕ):ℝ))^2

theorem tN_sem (hD : 0 < r.D) {w α β : ℕ} (s t : ℕ) :
    (semT w α β (r.tN s) : ℝ) = (r.D:ℝ) * 2^32 * 2^12 * r.Yn s t α β := by
  have D1 : (r.D:ℝ) ≠ 0 := by positivity
  have e : ∀ l : List (ℤ × ℕ × ℕ), (∀ x ∈ l, x.2.1 ≠ x.2.2) →
      (semT w α β (l.map fun x => tW (Int.neg (Int.mul (p2 76) x.1)) x.2.1 x.2.2) : ℝ)
      = -(2^76 * ((l.map fun x => x.1 * two x.2.1 x.2.2 α β).sum : ℤ)) := by
    intro l h
    induction l with
    | nil => simp [semT]
    | cons x l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons]
      show (((tW (Int.neg (Int.mul (p2 76) x.1)) x.2.1 x.2.2).sem w α β + semT w α β _ : ℤ):ℝ) = _
      rw [Int.cast_add, ih fun y hy => h y (List.mem_cons_of_mem _ hy),
          tW_sem (h x List.mem_cons_self)]
      push_cast; rw [cn, cm, p2_eq]; ring
  have d : ∀ x ∈ nW r.lo r.hi s, x.2.1 ≠ x.2.2 := by
    intro x hx
    simp only [nW, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  rw [tN]
  show (((tU _ 6).sem w α β + ((tU _ 37).sem w α β + semT w α β _) : ℤ):ℝ) = _
  rw [Int.cast_add, Int.cast_add, e _ d, tU_sem, tU_sem, cm, cm, p2_eq, Yn, gd_eq,
      show (((nW r.lo r.hi s).map fun x => x.1 * two x.2.1 x.2.2 α β).sum : ℤ)
      = nM r.lo r.hi s α β from rfl]
  have c : ∀ X : ℝ, (if α = 6 ∧ β = 6 then X else 0) + (if α = 37 ∧ β = 37 then X else 0) = X * if α
      = β ∧ (α = 6 ∨ α = 37) then 1 else 0 := by
    intro X; split_ifs <;> first | omega | ring
  have c' : (if α = β ∧ (α = 6 ∨ α = 37) then (1:ℝ)/(1/2^16)^2 else 0) = 2^32 * if α = β ∧
      (α = 6 ∨ α = 37) then 1 else 0 := by split_ifs <;> norm_num
  rw [← add_assoc, c, c', show ((Int.ofNat r.D : ℤ):ℝ) = r.D from rfl]
  push_cast; field_simp; ring

end RawN
end Theory.KitaevGap.LCert
