import Kitaev.Gap.RingB
import Kitaev.Cut.Data

/-! The noise certificate of the ring as a list of kernel tests. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Raw
open Finset KitaevCut.Block KitaevCut.Window KitaevCut.Cert
open KitaevGap.Ring (NoiseLow noise_cert)

/-- 21 vectors, `K` levels, denominators `2^44`, tensors `2^16`, `g = 1 + u/D`, runs of 16 sites. -/
structure RawR where
  (K D u : ℕ)
  (Rc Lc Uc RR LL E1 E2 : Code)
  (S N : Code)
  (P R : ℕ → Code)
  (C νq dν : ℤ)

namespace RawR
variable (r : RawR)
/-- The coupling. -/
def gn : ℤ := Int.ofNat (Nat.add r.D r.u)
def gd : ℤ := Int.ofNat r.D
def mm : ℕ := Nat.add (Nat.add r.D r.u) r.D
/-- `c D²`. -/
def sq (c : ℕ) : ℤ := Int.ofNat (Nat.mul c (Nat.mul r.D r.D))
def nx (k : ℕ) : Bool := Nat.ble (k+2) r.K
/-- `2^160 D²`. -/
def V : ℤ := Int.mul (p2 160) (r.sq 1)
def bot : List Tm := bds (Int.mul r.C (p2 160)) r.gn r.gd r.mm 3 1 ++
    [idT (Int.mul r.νq r.V), tl r.V (2^5) 72 71 r.S, th (Int.neg r.V) (2^5) 72 71 r.S,
  .cj (Int.neg (r.sq 1)) (2*21) 92 91 (r.P 0) 81 r.E1, .cj (Int.neg (r.sq 1)) (2*21) 92 91 (r.R 0)
      81 r.E2]
def lev (k : ℕ) : List Tm :=
  cond (Nat.beq k 12) [RawN.dgT (Int.mul (Int.mul (p2 32) r.gd) r.dν),
    th (Int.neg (p2 76)) (4*21) 14 13 r.N] [] ++
  lvlT 21 17 92 91 (Int.mul (p2 32) r.gd) 0 (Int.mul (p2 32) r.gd) 0 r.gd 12 r.RR r.LL (r.P k)
      (r.P k) (r.R k) (r.P (k+1)) (r.R (k+1)) (r.nx k)
/-- The word after flip `j` of the empty word `a`. -/
def ij (a j : ℕ) : ℕ := cond (Nat.beq j 0) (16+a) (cond (Nat.beq j 1) (19-a)
    (cond (Nat.beq j 16) (14+a) (19+a)))

/-- The coupling as a real number. -/
noncomputable def ε : ℝ := r.u/r.D

/-- Everything the kernel has to check. -/
structure Good : Prop where
  D0 : 0 < r.D
  K13 : 13 ≤ r.K
  C0 : 0 < r.C
  ten : Ten 21 (4+1) 256 17 320 81 16 r.Rc r.Lc r.Uc
  rows : Rows 21 (4+1) 256 17 320 81 r.Rc r.Lc r.Uc r.RR r.LL r.E1 r.E2
  u0 : ∀ x < 2^5, iM 320 81 r.Uc 12 x = if x = 0 then 2^80 else 0
  u1 : ∀ x < 2^5, iM 320 81 r.Uc 13 x = if x = 1 then 2^80 else 0
  z0 : ∀ q < 2, ∀ o < 21, iM 256 17 r.Rc 12 (2*o+q) = if q = 0 ∧ o = 12 then 2^16 else 0
  z1 : ∀ q < 2, ∀ o < 21, iM 256 17 r.Rc 13 (2*o+q) = if q = 0 ∧ o = 13 then 2^16 else 0
  fp : FamPos 21 12 (4+1) 256 17 320 81 r.Rc r.Uc
  pN : ∀ α < 4*21, ∀ β < 4*21, 0 ≤ iM 14 13 r.N α β ∧ (iM 14 13 r.N α β ≠ 0 → 12 ≤ α%(2*21)/2 ∧
      12 ≤ β%(2*21)/2)
  cN : ∀ v < 4, ∀ q < 2, ∀ j < 16+1, cover 21 12 (4+1) 256 17 320 81 16 12 16 14 13 r.gn r.gd r.Rc
      r.Uc r.N ij (v+2^(16+2)*q) j = true
  bot : Ok 320 (2^6) r.bot
  lev : ∀ k < r.K, Ok 256 84 (r.lev k)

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

/-- **The noise certificate of the ring from the kernel tests.** -/
theorem Good.low (G : r.Good) : NoiseLow r.ε 16 (5+r.K+1) (r.C/2^44) (r.νq/2^44) (r.dν/2^44) := by
  have D1 : (0:ℝ) < r.D := by exact_mod_cast G.D0
  have C1 : (0:ℝ) < r.C := by exact_mod_cast G.C0
  have g1 := gn_eq G.D0
  have g2 := gd_eq (r := r)
  have K13 := G.K13
  set F := fam G.ten with hF
  set NN : Mat := fun α β => (iM 14 13 r.N α β : ℝ)/((r.gd:ℤ):ℝ) with hN
  have b0 : ∀ x < 2^(4+1), F.V 0 12 x = if x = 0 then 1 else 0 := fun x hx => by
    show (iM 320 81 r.Uc 12 x : ℝ)/2^(16*(4+1)) = _
    rw [G.u0 x hx]; split_ifs <;> norm_num
  have b1 : ∀ x < 2^(4+1), F.V 0 13 x = if x = 1 then 1 else 0 := fun x hx => by
    show (iM 320 81 r.Uc 13 x : ℝ)/2^(16*(4+1)) = _
    rw [G.u1 x hx]; split_ifs <;> norm_num
  have h0 : ∀ q < 2, ∀ o < 21, F.R 12 q o = if q = 0 ∧ o = 12 then 1 else 0 := fun q hq o ho => by
    show (iM 256 17 r.Rc 12 (2*o+q) : ℝ)/2^16 = _
    rw [G.z0 q hq o ho]; split_ifs <;> norm_num
  have h1 : ∀ q < 2, ∀ o < 21, F.R 13 q o = if q = 0 ∧ o = 13 then 1 else 0 := fun q hq o ho => by
    show (iM 256 17 r.Rc 13 (2*o+q) : ℝ)/2^16 = _
    rw [G.z1 q hq o ho]; split_ifs <;> norm_num
  refine noise_cert (nb := 5) (K := r.K) (r := 16) (p := 3) (S := KitaevCut.Cert.mk 72 71 44 r.S)
      (P := fun k => cut0 r.K k (F.PL (KitaevCut.Cert.mk 92 91 44 (r.P k)) k))
    (R := fun k => cut0 r.K k (F.QR (KitaevCut.Cert.mk 92 91 44 (r.R k)) k)) (T := F.LV NN 12)
        (div_nonneg (Nat.cast_nonneg _) D1.le) (by positivity) (by omega) (by norm_num)
        (by norm_num) (by norm_num)
    (cut0_K _ _) (cut0_K _ _) ?_ (fun x hx y hy => ?_) fun k hk => ?_
  · rw [cut0_lt (by omega), cut0_lt (by omega)]
    refine G.bot.pos (den := 2^204*(r.D:ℝ)^2) (by positivity) fun x hx y hy => ?_
    have hy' : y < 2*2^(4+1) := hy
    rw [RawR.bot, semT_append]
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
  · exact touch_le G.ten G.fp (ij := ij) (by norm_num) (by norm_num) (by rw [g2]; exact D1) g1
        (by norm_num)
      (fun a ha j hj => by
        have : ∀ a < 2, ∀ j ≤ 16, 12 ≤ ij a j ∧ ij a j < 21 := by decide
        exact this a ha j hj) G.pN G.cN hx hy
  · rw [cut0_lt hk, cut0_lt hk]
    have p : Pos (4*21) fun α β => (if k = 12 then (r.dν/2^44:ℝ) * dgM 21 12 13 α β - NN α β else 0)
        +
        F.lvl r.K k 1 0 0 (KitaevCut.Cert.mk 92 91 44 (r.P k)) (KitaevCut.Cert.mk 92 91 44 (r.P k))
            (KitaevCut.Cert.mk 92 91 44 (r.R k)) (KitaevCut.Cert.mk 92 91 44 (r.P (k+1)))
            (KitaevCut.Cert.mk 92 91 44 (r.R (k+1))) 12 α β := by
      refine (G.lev k hk).pos (den := (2^32*(r.D:ℝ))*2^44) (by positivity) fun α hα β hβ => ?_
      rw [RawR.lev, semT_append, Int.cast_add]
      rw [lvlT_sem G.ten G.rows 92 91 44 (nx_eq k) (D := 2^32*(r.D:ℝ)) (u' := 1) (v := 0) (w := 0)
          (by rw [cm, p2_eq, g2, mul_one]) (by norm_num) (by rw [cm, p2_eq, g2]) (by norm_num)
        (by rw [g2]; ring) hα hβ]
      have e :
          (semT 256 α β (cond (Nat.beq k 12) [RawN.dgT (Int.mul (Int.mul (p2 32) r.gd) r.dν),
          th (Int.neg (p2 76)) (4*21) 14 13 r.N] []) : ℝ) =
          2^32*(r.D:ℝ)*2^44 * if k = 12 then (r.dν:ℝ)/2^44 * dgM 21 12 13 α β - NN α β else 0 := by
        by_cases c : k = 12
        · subst c
          rw [show Nat.beq 12 12 = true from rfl, cond_true, if_pos rfl]
          simp only [semT, Int.cast_add, Int.cast_zero]
          have i := id_sem (w := 256) 14 13 0 r.N hα hβ (Int.neg (p2 76))
          rw [RawN.dgT_sem hα, i, KitaevCut.Cert.mk, hN]
          simp only [cm, cn, p2_eq, g2]
          field_simp
          ring
        · have : Nat.beq k 12 = false := by
            cases q : Nat.beq k 12
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true q) c
          rw [this, cond_false, if_neg c]; simp [semT]
      rw [e, mul_add]
    refine Psd_congr (fun x hx y hy => ?_) (F.lvl_add p)
    by_cases c : k = 12
    · subst c
      have e1 := LV_dgM F (k := 12) (r := 16) (by norm_num) (by norm_num)
          (by norm_num : (12:ℕ) ≠ 13) rfl
        (point_vec F (by norm_num) (by positivity) b0 h0 12)
            (point_vec F (by norm_num) (Nat.one_lt_two_pow (by norm_num)) b1 h1 12) hx hy
      have e2 :
          F.LV (fun α β => (if (12:ℕ) = 12 then (r.dν/2^44:ℝ) * dgM 21 12 13 α β - NN α β else 0))
          12 x y = r.dν/2^44 * fullM 16 x y - F.LV NN 12 x y := by
        rw [← e1]
        simp only [Fam.LV, rd, if_true, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [e2, if_pos (by norm_num)]
    · have e2 : F.LV (fun α β => (if k = 12 then (r.dν/2^44:ℝ) * dgM 21 12 13 α β - NN α β else 0))
          k x y = 0 := by
        simp only [Fam.LV, rd, if_neg c, zero_mul, sum_const_zero]
      rw [e2, if_neg (by omega)]
end RawR

end Theory.KitaevGap.Raw
