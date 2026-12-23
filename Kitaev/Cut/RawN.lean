import Kitaev.Cut.SmallN
import Kitaev.Cut.SoftTerm
import Kitaev.Cut.RawW

/-! The noise certificate as a list of kernel tests. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Cert
open Finset Block Window

theorem Lw_div (Λ : Mat) (C : ℝ) (x y : ℕ) : Lw (fun i j => Λ i j / C) x y = Lw Λ x y / C := by
  simp only [Lw, sum_div, ite_div, zero_div]
theorem LJ_div (h : ℕ) (Λ : Mat) (C : ℝ) (x y : ℕ) : LJ h (fun i j => Λ i j / C) x y = LJ h Λ x y / C := by
  simp only [LJ, rgt, ite_div, zero_div]
theorem L2_div (h : ℕ) (Λ : Mat) (C : ℝ) (x y : ℕ) : L2 h (fun i j => Λ i j / C) x y = L2 h Λ x y / C^2 := by
  simp only [L2, rgt, sum_div]
  refine sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

theorem bds_Icc {w m x y i j : ℕ} {gn gd : ℤ} {g : ℝ} (hg : (gn:ℝ) = g*gd) (c : ℤ) (hj : i ≤ j+1) :
    (semT w x y (bds c gn gd m i (j+1-i)) : ℝ) = c * gd^2 * ∑ l ∈ Icc i j, bond g l x y := by
  rw [bds_sem hg, show Icc i j = Ico i (i+(j+1-i)) by ext; simp; omega, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- 21 vectors, `K` levels, denominators `2^44`, tensors `2^16`, `g = 1 + u/D`, runs of 12 sites. -/
structure RawN where
  (K D u : ℕ)
  (Rc Lc Uc RR LL E1 E2 : Code)
  (S SL SR La Lb Ya Yb N : Code)
  (P R CL CR : ℕ → Code)
  (C νq dν c1 c2 : ℤ)

namespace RawN
variable (r : RawN)
/-- The coupling. -/
def gn : ℤ := Int.ofNat (Nat.add r.D r.u)
def gd : ℤ := Int.ofNat r.D
def mm : ℕ := Nat.add (Nat.add r.D r.u) r.D
/-- `c D²`. -/
def sq (c : ℕ) : ℤ := Int.ofNat (Nat.mul c (Nat.mul r.D r.D))
def nx (k : ℕ) : Bool := Nat.ble (k+2) r.K
/-- `2^160 D²`. -/
def V : ℤ := Int.mul (p2 160) (r.sq 1)
def bot : List Tm := bds (Int.mul r.C (p2 160)) r.gn r.gd r.mm 3 1 ++ [idT (Int.mul r.νq r.V), tl r.V (2^5) 72 71 r.S, th (Int.neg r.V) (2^5) 72 71 r.S,
  .cj (Int.neg (r.sq 1)) (2*21) 92 91 (r.P 0) 81 r.E1, .cj (Int.neg (r.sq 1)) (2*21) 92 91 (r.R 0) 81 r.E2]
def left : List Tm := bds (Int.mul r.C (p2 160)) r.gn r.gd r.mm 1 2 ++ [idT (Int.mul r.νq r.V), th r.V (2^5) 72 71 r.S, th r.V (2^4) 52 51 r.SL,
  .cj (Int.neg (r.sq 1)) 21 92 91 (r.CL 0) 81 r.Uc]
def right : List Tm := bds (Int.mul r.C (p2 160)) r.gn r.gd r.mm 3 1 ++ [th (Int.neg r.V) (2^5) 72 71 r.S, lP 1 (th (Int.neg r.V) (2^4) 52 51 r.SR),
  .cj (Int.neg (r.sq 1)) 21 92 91 (r.CR 0) 81 r.Uc]
def sl : List Tm := bds (Int.mul r.C r.C) r.gn r.gd r.mm 1 2 ++ [idT (Int.mul (Int.mul r.C (r.sq 1)) r.c1),
  lwT (fun x => Int.mul (Int.mul r.C (r.sq 2)) (sg x 0)) (Int.natAbs (Int.mul r.C (r.sq 2))) 52 51 r.La, lwT (fun _ => Int.neg (r.sq 1)) (Int.natAbs (Int.neg (r.sq 1))) 104 103 r.Ya,
  lP 2 (th (Int.neg (Int.mul r.C (r.sq 1))) (2^4) 52 51 r.SL)]
def sr : List Tm := bds (Int.mul r.C r.C) r.gn r.gd r.mm 3 4 ++ [idT (Int.mul (Int.mul r.C (r.sq 1)) (Int.sub r.c2 r.C)),
  lP 3 (tj (Int.mul r.C (r.sq 2)) 3 52 51 r.Lb), lP 3 (th (Int.neg (r.sq 1)) (2^3) 104 103 r.Yb), th (Int.mul r.C (r.sq 1)) (2^4) 52 51 r.SR]
def dgT (c : ℤ) : Tm := .dg (fun α => (fun o => cond (Nat.beq o 12) c (cond (Nat.beq o 13) c 0)) (Nat.div (Nat.mod α 42) 2)) (Int.natAbs c) (fun α => α)
def lev (k : ℕ) : List Tm := cond (Nat.beq k 8) [dgT (Int.mul (Int.mul (p2 32) r.gd) r.dν), th (Int.neg (p2 76)) (4*21) 14 13 r.N] [] ++
  lvlT 21 17 92 91 (Int.mul (p2 32) r.gd) 0 (Int.mul (p2 32) r.gd) 0 r.gd 12 r.RR r.LL (r.P k) (r.P k) (r.R k) (r.P (k+1)) (r.R (k+1)) (r.nx k)
def tCL (k : ℕ) : List Tm := lvLT 21 17 92 91 (p2 32) r.Rc (r.CL k) (r.R k) (r.CL (k+1)) (r.nx k)
def tCR (k : ℕ) : List Tm := lvRT 21 17 92 91 (p2 32) r.Lc (r.CR k) (r.P k) (r.CR (k+1)) (r.nx k)
/-- The word after flip `j` of the empty word `a`. -/
def ij (a j : ℕ) : ℕ := cond (Nat.beq j 0) (16+a) (cond (Nat.beq j 1) (19-a) (cond (Nat.beq j 12) (14+a) (19+a)))

/-- The coupling as a real number. -/
noncomputable def ε : ℝ := r.u/r.D

/-- Everything the kernel has to check. Rows are `256` bits per entry on the levels, `320` on words, `192` at the soft ends. -/
structure Good : Prop where
  D0 : 0 < r.D
  K9 : 9 ≤ r.K
  C0 : 0 < r.C
  ten : Ten 21 (4+1) 256 17 320 81 16 r.Rc r.Lc r.Uc
  rows : Rows 21 (4+1) 256 17 320 81 r.Rc r.Lc r.Uc r.RR r.LL r.E1 r.E2
  u0 : ∀ x < 2^5, iM 320 81 r.Uc 12 x = if x = 0 then 2^80 else 0
  u1 : ∀ x < 2^5, iM 320 81 r.Uc 13 x = if x = 1 then 2^80 else 0
  z0 : ∀ q < 2, ∀ o < 21, iM 256 17 r.Rc 12 (2*o+q) = if q = 0 ∧ o = 12 then 2^16 else 0
  z1 : ∀ q < 2, ∀ o < 21, iM 256 17 r.Rc 13 (2*o+q) = if q = 0 ∧ o = 13 then 2^16 else 0
  fp : FamPos 21 12 (4+1) 256 17 320 81 r.Rc r.Uc
  pN : ∀ α < 4*21, ∀ β < 4*21, 0 ≤ iM 14 13 r.N α β ∧ (iM 14 13 r.N α β ≠ 0 → 12 ≤ α%(2*21)/2 ∧ 12 ≤ β%(2*21)/2)
  cN : ∀ v < 4, ∀ q < 2, ∀ j < 12+1, cover 21 12 (4+1) 256 17 320 81 16 8 12 14 13 r.gn r.gd r.Rc r.Uc r.N ij (v+2^(12+2)*q) j = true
  sa : ∀ i < 4, ∀ j < 4, iM 52 51 r.La i j = iM 52 51 r.La j i
  sb : ∀ i < 2^3, ∀ j < 2^3, iM 52 51 r.Lb i j = iM 52 51 r.Lb j i
  ya : ∀ i < 4, ∀ j < 4, iM 104 103 r.Ya i j = ∑ z ∈ range 4, iM 52 51 r.La z i * iM 52 51 r.La z j
  yb : ∀ i < 2^3, ∀ j < 2^3, iM 104 103 r.Yb i j = ∑ z ∈ range (2^3), iM 52 51 r.Lb z i * iM 52 51 r.Lb z j
  bot : Ok 320 (2^6) r.bot
  left : Ok 320 (2^5) r.left
  right : Ok 320 (2^5) r.right
  sl : Ok 192 (2^6) r.sl
  sr : Ok 192 (2^8) r.sr
  lev : ∀ k < r.K, Ok 256 84 (r.lev k)
  lcl : ∀ k < r.K, Ok 256 42 (r.tCL k)
  lcr : ∀ k < r.K, Ok 256 42 (r.tCR k)

variable {r}
theorem nx_eq (k : ℕ) : r.nx k = decide (k+1 < r.K) := by
  rw [nx]
  by_cases h : k+1 < r.K
  · rw [decide_eq_true h]; rw [Nat.ble_eq]; omega
  · rw [decide_eq_false h]
    cases q : Nat.ble (k+2) r.K
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true q) (by omega)
theorem sq_eq (c : ℕ) : (r.sq c : ℝ) = c*(r.D:ℝ)^2 := by show (((c*(r.D*r.D) : ℕ):ℤ):ℝ) = _; push_cast; ring
theorem gd_eq : (r.gd : ℝ) = r.D := rfl
theorem gn_eq (h : 0 < r.D) : (r.gn : ℝ) = (1+r.ε)*r.gd := by
  have : (r.D:ℝ) ≠ 0 := by positivity
  rw [gd_eq, ε]
  show (((r.D+r.u : ℕ):ℤ):ℝ) = _
  push_cast; field_simp

theorem dgT_sem {w α β : ℕ} (hα : α < 4*21) (c : ℤ) : ((dgT c).sem w α β : ℝ) = c * dgM 21 12 13 α β := by
  show (((fun o => cond (Nat.beq o 12) c (cond (Nat.beq o 13) c 0)) (α%42/2) * if β = α then 1 else 0 : ℤ) : ℝ) = _
  have b : ∀ a b : ℕ, Nat.beq a b = decide (a = b) := fun a b => by
    by_cases h : a = b
    · rw [h, decide_eq_true rfl]; exact Nat.beq_refl b
    · rw [decide_eq_false h]; cases q : Nat.beq a b
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true q) h
  simp only [b, dgM]
  by_cases h0 : α = β
  · subst h0
    by_cases h1 : α%42/2 = 12
    · simp [h1]
    · by_cases h2 : α%42/2 = 13 <;> simp [h1, h2]
  · rw [if_neg fun h => h0 h.symm, if_neg fun h => h0 h.1]; simp

noncomputable def small (G : r.Good) :
    SmallN (fam G.ten) 3 1 r.K 9 12 2 r.ε (r.C/2^44) (r.νq/2^44) (r.dν/2^44) (r.νq/2^44) (r.c1/2^44) (r.c2/2^44) := by
  have D1 : (0:ℝ) < r.D := by exact_mod_cast G.D0
  have g1 := gn_eq G.D0
  have g2 := gd_eq (r := r)
  exact {
  z := 12
  a := 13
  hz := by norm_num
  ha := by norm_num
  hne := by norm_num
  S := Cert.mk 72 71 44 r.S
  SL := Cert.mk 52 51 44 r.SL
  SR := Cert.mk 52 51 44 r.SR
  Λl := fun i j => Cert.mk 52 51 44 r.La i j / (r.C/2^44)
  Λr := fun i j => Cert.mk 52 51 44 r.Lb i j / (r.C/2^44)
  NN := fun α β => (iM 14 13 r.N α β : ℝ)/((r.gd:ℤ):ℝ)
  P := fun k => Cert.mk 92 91 44 (r.P k)
  R := fun k => Cert.mk 92 91 44 (r.R k)
  CL := fun k => Cert.mk 92 91 44 (r.CL k)
  CR := fun k => Cert.mk 92 91 44 (r.CR k)
  hl := rfl
  l3 := le_rfl
  wid := rfl
  hp := by norm_num
  hk := by have := G.K9; omega
  b0 := fun x hx => by
    show (iM 320 81 r.Uc 12 x : ℝ)/2^(16*(4+1)) = _
    rw [G.u0 x hx]; split_ifs <;> norm_num
  b1 := fun x hx => by
    show (iM 320 81 r.Uc 13 x : ℝ)/2^(16*(4+1)) = _
    rw [G.u1 x hx]; split_ifs <;> norm_num
  hR := fun i hi q hq o ho => by
    show (iM 256 17 r.Rc i (2*o+q) : ℝ)/2^16 = _
    rcases hi with rfl | rfl
    · rw [G.z0 q hq o ho]; split_ifs <;> norm_num
    · rw [G.z1 q hq o ho]; split_ifs <;> norm_num
  tch := fun x hx y hy => touch_le G.ten G.fp (ij := ij) (by norm_num) (by norm_num) (by rw [g2]; exact D1) g1 (by norm_num)
    (fun a ha j hj => by
      have : ∀ a < 2, ∀ j ≤ 12, 12 ≤ ij a j ∧ ij a j < 21 := by decide
      exact this a ha j hj) G.pN G.cN hx hy
  bot := by
    refine G.bot.pos (den := 2^204*(r.D:ℝ)^2) (by positivity) fun x hx y hy => ?_
    have hy' : y < 2*2^(4+1) := hy
    rw [RawN.bot, semT_append]
    simp only [semT, Int.cast_add, Int.cast_zero]
    have b := bds_Icc (w := 320) (m := r.mm) (x := x) (y := y) (i := 3) (j := 3) (gn := r.gn) (gd := r.gd) (g := 1+r.ε) g1 (Int.mul r.C (p2 160)) (by norm_num)
    rw [show 3+1-3 = 1 from rfl, Icc_self, sum_singleton] at b
    rw [b, g2, id_sem', lft_sem 72 71 44 r.S hy', rgt_sem 72 71 44 r.S (4+1), PL_sem G.ten G.rows 92 91 44 (r.P 0) hx hy, QR_sem G.ten G.rows 92 91 44 (r.R 0) hx hy]
    simp only [V, cm, cn, p2_eq, sq_eq]
    push_cast
    ring
  lev := fun k hk => by
    refine (G.lev k hk).pos (den := (2^32*(r.D:ℝ))*2^44) (by positivity) fun α hα β hβ => ?_
    rw [RawN.lev, semT_append, Int.cast_add]
    rw [lvlT_sem G.ten G.rows 92 91 44 (nx_eq k) (D := 2^32*(r.D:ℝ)) (u' := 1) (v := 0) (w := 0) (by rw [cm, p2_eq, g2, mul_one]) (by norm_num) (by rw [cm, p2_eq, g2]) (by norm_num)
      (by rw [g2]; ring) hα hβ]
    have e : (semT 256 α β (cond (Nat.beq k 8) [dgT (Int.mul (Int.mul (p2 32) r.gd) r.dν), th (Int.neg (p2 76)) (4*21) 14 13 r.N] []) : ℝ) =
        2^32*(r.D:ℝ)*2^44 * if k+1 = 9 then (r.dν:ℝ)/2^44 * dgM 21 12 13 α β - (iM 14 13 r.N α β : ℝ)/((r.gd:ℤ):ℝ) else 0 := by
      by_cases c : k = 8
      · subst c
        rw [show Nat.beq 8 8 = true from rfl, cond_true, if_pos rfl]
        simp only [semT, Int.cast_add, Int.cast_zero]
        have i := id_sem (w := 256) 14 13 0 r.N hα hβ (Int.neg (p2 76))
        rw [dgT_sem hα, i, Cert.mk]
        simp only [cm, cn, p2_eq, g2]
        push_cast
        field_simp
        ring
      · have : Nat.beq k 8 = false := by
          cases q : Nat.beq k 8
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true q) c
        rw [this, cond_false, if_neg (by omega)]; simp [semT]
    rw [e, mul_add]
  levL := fun k hk => by
    refine (G.lcl k hk).pos (den := (2^16*2^16)*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tCL, lvLT_sem G.ten 92 91 44 (nx_eq k) (by rw [p2_eq]; norm_num) hα hβ]
  levR := fun k hk => by
    refine (G.lcr k hk).pos (den := (2^16*2^16)*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tCR, lvRT_sem G.ten 92 91 44 (by norm_num) (nx_eq k) (by rw [p2_eq]; norm_num) hα hβ]
  sl := fun i hi j hj => by
    show (_/_)/_ = (_/_)/_; rw [G.sa i hi j hj]
  sr := fun i hi j hj => by
    show (_/_)/_ = (_/_)/_; rw [G.sb i hi j hj]
  left := by
    refine G.left.pos (den := 2^204*(r.D:ℝ)^2) (by positivity) fun x hx y hy => ?_
    rw [RawN.left, semT_append]
    simp only [semT, Int.cast_add, Int.cast_zero]
    have b := bds_Icc (w := 320) (m := r.mm) (x := x) (y := y) (i := 1) (j := 2) (gn := r.gn) (gd := r.gd) (g := 1+r.ε) g1 (Int.mul r.C (p2 160)) (by norm_num)
    rw [show 2+1-1 = 2 from rfl] at b
    rw [b, g2, id_sem', id_sem 72 71 44 r.S hx hy, rgt_sem 52 51 44 r.SL 4, CF_sem G.ten 92 91 44 (r.CL 0)]
    simp only [V, cm, cn, p2_eq, sq_eq]
    push_cast
    ring
  right := by
    refine G.right.pos (den := 2^204*(r.D:ℝ)^2) (by positivity) fun x hx y hy => ?_
    rw [RawN.right, semT_append]
    simp only [semT, Int.cast_add, Int.cast_zero]
    have b := bds_Icc (w := 320) (m := r.mm) (x := x) (y := y) (i := 3) (j := 3) (gn := r.gn) (gd := r.gd) (g := 1+r.ε) g1 (Int.mul r.C (p2 160)) (by norm_num)
    rw [show 3+1-3 = 1 from rfl] at b
    rw [b, g2, id_sem 72 71 44 r.S hx hy, l_id (B := 44) 1 (2^4) (Int.neg r.V) hx hy, CF_sem G.ten 92 91 44 (r.CR 0)]
    simp only [V, cm, cn, p2_eq, sq_eq]
    push_cast
    ring
  softL := by
    have c0 : (0:ℝ) < r.C := by exact_mod_cast G.C0
    refine G.sl.pos (den := r.C*2^44*(r.D:ℝ)^2) (by positivity) fun x hx y hy => ?_
    rw [RawN.sl, semT_append]
    simp only [semT, Int.cast_add, Int.cast_zero]
    have b := bds_Icc (w := 192) (m := r.mm) (x := x) (y := y) (i := 1) (j := 2) (gn := r.gn) (gd := r.gd) (g := 1+r.ε) g1 (Int.mul r.C r.C) (by norm_num)
    rw [show 2+1-1 = 2 from rfl] at b
    rw [b, g2, id_sem', lw1_sem (B := 44) _ hx hy, lw2_sem (B := 44) G.ya _ hx hy, l_id (B := 44) 2 (2^4) _ hx hy]
    simp only [Lw_div]
    have e1 : ∀ M : Mat, rgt 4 (fun x y => sgnb x 0 * (Lw M x y / (r.C/2^44))) x y = rgt 4 (fun x y => sgnb x 0 * Lw M x y) x y / (r.C/2^44) := by
      intro M; simp only [rgt]; split_ifs <;> ring
    have e2 : ∀ M : Mat, rgt 4 (fun x y => ∑ z ∈ range (2^4), Lw M z x / (r.C/2^44) * (Lw M z y / (r.C/2^44))) x y =
        rgt 4 (fun x y => ∑ z ∈ range (2^4), Lw M z x * Lw M z y) x y / (r.C/2^44)^2 := by
      intro M; simp only [rgt]; split_ifs
      · rw [sum_div]; exact sum_congr rfl fun z _ => by ring
      · ring
    rw [e1, e2]
    simp only [cm, cn, sq_eq]
    push_cast
    field_simp
    ring
  softR := by
    have c0 : (0:ℝ) < r.C := by exact_mod_cast G.C0
    refine G.sr.pos (den := r.C*2^44*(r.D:ℝ)^2) (by positivity) fun x hx y hy => ?_
    rw [RawN.sr, semT_append]
    simp only [semT, Int.cast_add, Int.cast_zero]
    have b := bds_Icc (w := 192) (m := r.mm) (x := x) (y := y) (i := 3) (j := 6) (gn := r.gn) (gd := r.gd) (g := 1+r.ε) g1 (Int.mul r.C r.C) (by norm_num)
    rw [show 6+1-3 = 4 from rfl] at b
    rw [b, g2, id_sem', l_LJ (B := 44) 3 3 _ (by exact hx), l_L2 (B := 44) 3 3 G.yb _ (by exact hx) (by exact hy), rgt_sem 52 51 44 r.SR 4]
    have e1 : ∀ M : Mat, lfts 3 (LJ 3 fun i j => M i j / (r.C/2^44)) x y = lfts 3 (LJ 3 M) x y / (r.C/2^44) := by
      intro M; simp only [lfts, LJ_div]; split_ifs <;> ring
    have e2 : ∀ M : Mat, lfts 3 (L2 3 fun i j => M i j / (r.C/2^44)) x y = lfts 3 (L2 3 M) x y / (r.C/2^44)^2 := by
      intro M; simp only [lfts, L2_div]; split_ifs <;> ring
    rw [e1, e2]
    simp only [cm, cn, cs, sq_eq]
    push_cast
    field_simp
    ring }
end RawN

end Theory.KitaevCut.Cert
