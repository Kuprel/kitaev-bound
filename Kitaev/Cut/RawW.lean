import Kitaev.Cut.Bottom

/-! The cut certificate as a list of kernel tests. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Cert
open Finset Block Window

section
variable {d h wt s w su T : ℕ} {Rc Lc Uc RR LL E1 E2 : Code} (t : Ten d (h+1) wt s w su T Rc Lc Uc) (r : Rows d (h+1) wt s w su Rc Lc Uc RR LL E1 E2)

/-- A window: `c1 bond + cJ ΛJ + cY Λ² + cδ + cS S - …`. -/
def boT (d h su uS sS uΛ sΛ uY sY uP sP m : ℕ) (gn gd c1 cJ cY cδ cS cμ cν cP : ℤ) (E1 E2 S S' Λ Y P R : Code) : List Tm :=
  bdD c1 gn gd m h :: bdF c1 gn gd m h :: tj cJ h uΛ sΛ Λ :: th cY (2^h) uY sY Y :: idT cδ :: tl cS (2^(h+1)) uS sS S ::
    th cμ (2^(h+1)) uS sS S :: th cν (2^(h+1)) uS sS S' :: [.cj cP (2*d) uP sP P su E1, .cj cP (2*d) uP sP R su E2]

include r in
theorem boT_sem {uS sS uΛ sΛ uY sY uP sP m B : ℕ} {gn gd c1 cJ cY cδ cS cμ cν cP : ℤ} {S S' Λ Y P R : Code} {g D β γ δ μ ν : ℝ}
    (hY : ∀ i < 2^h, ∀ j < 2^h, iM uY sY Y i j = ∑ z ∈ range (2^h), iM uΛ sΛ Λ z i * iM uΛ sΛ Λ z j)
    (hg : (gn:ℝ) = g*gd) (h1 : (c1:ℝ)*gd^2 = D*β) (hJ : (cJ:ℝ)*2^B = D*(2*γ)) (hY' : (cY:ℝ)*(2^B*2^B) = -(D*γ)) (hδ : (cδ:ℝ) = D*δ)
    (hS : (cS:ℝ)*2^B = D) (hμ : (cμ:ℝ)*2^B = -(D*μ)) (hν : (cν:ℝ)*2^B = -(D*ν)) (hP : (cP:ℝ)*(2^B*(2^(T*(h+1))*2^(T*(h+1)))) = -D)
    {x y : ℕ} (hx : x < 2^(h+2)) (hy : y < 2^(h+2)) :
    (semT w x y (boT d h su uS sS uΛ sΛ uY sY uP sP m gn gd c1 cJ cY cδ cS cμ cν cP E1 E2 S S' Λ Y P R) : ℝ) = D * (β * bond g h x y +
      γ * (2 * LJ h (mk uΛ sΛ B Λ) x y - L2 h (mk uΛ sΛ B Λ) x y) + δ * one x y + lft (mk uS sS B S) x y - μ * rgt (h+1) (mk uS sS B S) x y -
      ν * rgt (h+1) (mk uS sS B S') x y - (fam t).PL (mk uP sP B P) 0 x y - (fam t).QR (mk uP sP B R) 0 x y) := by
  have hy' : y < 2*2^(h+1) := by rw [← pow_succ']; exact hy
  simp only [boT, semT]
  push_cast
  rw [← add_assoc, bd_sem hg, LJ_sem uΛ sΛ B Λ h hx, L2_sem (B := B) h hY hx hy, id_sem', lft_sem uS sS B S hy', rgt_sem uS sS B S, rgt_sem uS sS B S',
    PL_sem t r uP sP B P hx hy, QR_sem t r uP sP B R hx hy, h1, hJ, hY', hδ, hS, hμ, hν, hP]
  ring

/-- The left closing. -/
def leT (d h su uS sS uP sP m : ℕ) (gn gd c1 cδ cf cS cP : ℤ) (Uc S X : Code) : List Tm :=
  idT cδ :: flT cf 3 :: th cS (2^(h+1)) uS sS S :: .cj cP d uP sP X su Uc :: bds c1 gn gd m 1 (h-1)

theorem leT_sem {uS sS uP sP m B : ℕ} {gn gd c1 cδ cf cS cP : ℤ} {S X : Code} {e D : ℝ} (hh : 1 ≤ h)
    (hg : (gn:ℝ) = (1+e)*gd) (h1 : (c1:ℝ)*gd^2 = D) (hδ : (cδ:ℝ) = D*(1+e^2)) (hf : (cf:ℝ) = -(D*(2*e)))
    (hS : (cS:ℝ)*2^B = D) (hP : (cP:ℝ)*(2^B*(2^(T*(h+1))*2^(T*(h+1)))) = -D) {x y : ℕ} (hx : x < 2^(h+1)) (hy : y < 2^(h+1)) :
    (semT w x y (leT d h su uS sS uP sP m gn gd c1 cδ cf cS cP Uc S X) : ℝ) = D * ((1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) +
      ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y + mk uS sS B S x y - (fam t).CF (mk uP sP B X) 0 x y) := by
  simp only [leT, semT]
  push_cast
  have e1 : ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y = ∑ l ∈ range (h-1), bond (1+e) (1+l) x y := by
    rw [show Icc 1 (h-1) = Ico 1 (1+(h-1)) by ext; simp; omega, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [id_sem', fl_sem, id_sem uS sS B S hx hy, CF_sem t uP sP B X, bds_sem hg, h1, hδ, hf, hS, hP, e1]
  ring

/-- The right closings: soft with `last = 0`, or hard. -/
def riT (d h su uS sS uP sP m : ℕ) (gn gd c1 cδ cS cP : ℤ) (Uc S X : Code) : List Tm :=
  laD c1 gn gd m h :: laF c1 gn gd m h :: idT cδ :: th cS (2^(h+1)) uS sS S :: [.cj cP d uP sP X su Uc]

theorem riT_sem {uS sS uP sP m B : ℕ} {gn gd c1 cδ cS cP : ℤ} {S X : Code} {g D δ β : ℝ}
    (hg : (gn:ℝ) = g*gd) (h1 : (c1:ℝ)*gd^2 = D*β) (hδ : (cδ:ℝ) = D*δ)
    (hS : (cS:ℝ)*2^B = -D) (hP : (cP:ℝ)*(2^B*(2^(T*(h+1))*2^(T*(h+1)))) = -D) {x y : ℕ} (hx : x < 2^(h+1)) (hy : y < 2^(h+1)) :
    (semT w x y (riT d h su uS sS uP sP m gn gd c1 cδ cS cP Uc S X) : ℝ) = D * (δ * one x y + β * last g h x y - mk uS sS B S x y -
      (fam t).CF (mk uP sP B X) 0 x y) := by
  simp only [riT, semT]
  push_cast
  rw [← add_assoc, la_sem hg, id_sem', id_sem uS sS B S hx hy, CF_sem t uP sP B X, h1, hδ, hS, hP]
  ring
end

/-- The stored certificate: 13 vectors, `K` levels, denominators `2^44`, tensors `2^16`, `g = 1 + u/(4q)`, ramp 600 + 200. -/
structure RawW where
  (K q u : ℕ)
  (Rc Lc Uc RR LL E1 E2 : Code)
  (S Λ Y : ℕ → Code)
  (P R : ℕ → ℕ → Code)
  (CL CR X : ℕ → Code)
  (E c c' d0 : ℤ)
  dr : ℕ → ℤ

/-- `2^k`. -/
def p2 (k : ℕ) : ℤ := Int.ofNat (Nat.pow 2 k)
theorem p2_eq (k : ℕ) : (p2 k : ℝ) = 2^k := by
  show ((Int.ofNat (2^k) : ℤ) : ℝ) = _
  rw [Int.ofNat_eq_natCast]; push_cast; rfl

theorem cm (a b : ℤ) : ((Int.mul a b : ℤ):ℝ) = a*b := Int.cast_mul a b
theorem ca (a b : ℤ) : ((Int.add a b : ℤ):ℝ) = a+b := Int.cast_add a b
theorem cs (a b : ℤ) : ((Int.sub a b : ℤ):ℝ) = a-b := Int.cast_sub a b
theorem cn (a : ℤ) : ((Int.neg a : ℤ):ℝ) = -a := Int.cast_neg a
/-- Casts of the integer coefficients. -/
macro "casts" : tactic => `(tactic| (simp only [cm, ca, cs, cn, p2_eq]; push_cast; ring))

namespace RawW
/-- `ln/200` and `600/ln`. -/
def l3 (s : ℕ) : ℤ := cond (Nat.beq s 0) 3 1
def i3 (s : ℕ) : ℤ := cond (Nat.beq s 0) 1 3
def τ (σ : ℕ) : ℤ := cond (Nat.beq σ 0) 1 (-1)
/-- `800 (1 - x + 1/800)` at knot `q`. -/
def b8 (q : ℕ) : ℤ := cond (Nat.beq q 0) 801 (cond (Nat.beq q 1) 201 1)

variable (r : RawW)
/-- The coupling: `gd = 4q`, `gn = 4q+u`. -/
def gd : ℕ := Nat.mul 4 r.q
def gn : ℕ := Nat.add (Nat.mul 4 r.q) r.u
def qq : ℤ := Int.ofNat (Nat.mul r.q r.q)
/-- `2^k c q²`. -/
def cq (k c : ℕ) : ℤ := Int.mul (p2 k) (Int.mul (Int.ofNat c) r.qq)
def nx (k : ℕ) : Bool := Nat.ble (k+2) r.K
def tFlat (k : ℕ) : List Tm := lvlT 13 17 80 79 (p2 34) 0 (p2 34) 0 4 12 r.RR r.LL (r.P 0 k) (r.P 0 k) (r.R 0 k) (r.P 0 (k+1)) (r.R 0 (k+1)) (r.nx k)
def tSeg (s σ k : ℕ) : List Tm := lvlT 13 17 80 79 (Int.mul (p2 34) (Int.add (Int.mul 200 (l3 s)) (τ σ))) (Int.neg (Int.mul (p2 34) (τ σ)))
  (Int.mul (p2 34) (Int.mul 200 (l3 s))) (cond (Nat.beq k 4) (Int.mul (p2 32) (Int.mul (l3 s) r.E)) 0) (Int.mul 800 (l3 s)) 12
  r.RR r.LL (r.P (s+σ) k) (r.P (s+1-σ) k) (r.R (s+σ) k) (r.P (s+σ) (k+1)) (r.R (s+σ) (k+1)) (r.nx k)
def bFlat : List Tm := boT 13 5 97 60 59 48 47 96 95 80 79 (Nat.add r.gn r.gd) r.gn r.gd (Int.mul (p2 227) 2400) 0 0 (Int.mul (r.cq 192 75) r.d0)
  (r.cq 192 75) (Int.neg (r.cq 192 75)) 0 (Int.neg (r.cq 0 75)) r.E1 r.E2 (r.S 0) (r.S 0) (r.Λ 0) (r.Y 0) (r.P 0 0) (r.R 0 0)
def bSeg (s σ : ℕ) : List Tm := boT 13 5 97 60 59 48 47 96 95 80 79 (Nat.add r.gn r.gd) r.gn r.gd (Int.mul (p2 227) (Int.mul 3 (b8 (s+σ)))) (r.cq 188 3)
  (Int.neg (r.cq 143 3))
  (Int.sub (Int.mul (r.cq 192 75) (cond (Nat.beq σ 0) r.d0 (r.dr s))) (Int.mul (r.cq 187 3) (Int.add (p2 44) r.E)))
  (r.cq 192 75) (Int.neg (Int.add (r.cq 192 75) (Int.mul (r.cq 189 1) (Int.mul (τ σ) (i3 s)))))
  (Int.mul (r.cq 189 1) (Int.mul (τ σ) (i3 s))) (Int.neg (r.cq 0 75)) r.E1 r.E2 (r.S (s+σ)) (r.S (s+1-σ)) (r.Λ (s+σ)) (r.Y (s+σ)) (r.P (s+σ) 0) (r.R (s+σ) 0)
def cLeft : List Tm := leT 13 5 97 60 59 80 79 (Nat.add r.gn r.gd) r.gn r.gd (Int.mul (p2 232) 75)
  (Int.mul (p2 232) (Int.mul 75 (Int.ofNat (Nat.add (Nat.mul 16 (Nat.mul r.q r.q)) (Nat.mul r.u r.u))))) (Int.neg (Int.mul (p2 232) (Int.mul 600 (Int.ofNat (Nat.mul r.q r.u)))))
  (r.cq 192 75) (Int.neg (r.cq 0 75)) r.Uc (r.S 0) (r.CL 0)
def cRight : List Tm := riT 13 5 97 60 59 80 79 (Nat.add r.gn r.gd) r.gn r.gd 0 (Int.mul (r.cq 192 75) r.c) (Int.neg (r.cq 192 75)) (Int.neg (r.cq 0 75)) r.Uc (r.S 2) (r.CR 0)
def cHard : List Tm := riT 13 5 97 60 59 80 79 (Nat.add r.gn r.gd) r.gn r.gd (Int.mul (p2 232) 75) (Int.mul (r.cq 192 75) r.c') (Int.neg (r.cq 192 75)) (Int.neg (r.cq 0 75)) r.Uc (r.S 0) (r.X 0)
def tCL (k : ℕ) : List Tm := lvLT 13 17 80 79 (p2 32) r.Rc (r.CL k) (r.R 0 k) (r.CL (k+1)) (r.nx k)
def tCR (k : ℕ) : List Tm := lvRT 13 17 80 79 (p2 32) r.Lc (r.CR k) (r.P 2 k) (r.CR (k+1)) (r.nx k)
def tX (k : ℕ) : List Tm := lvRT 13 17 80 79 (p2 32) r.Lc (r.X k) (r.P 0 k) (r.X (k+1)) (r.nx k)
def tSh (k : ℕ) : List Tm := [th 1 13 80 79 (r.CL k), th 1 13 80 79 (r.X k)]

/-- The coupling as a real number. -/
noncomputable def ε : ℝ := r.u/(4*r.q)

/-- Everything the kernel has to check. Rows are `256` bits per entry on the levels, `320` on words. -/
structure Good : Prop where
  q0 : 0 < r.q
  K5 : 5 ≤ r.K
  ten : Ten 13 (5+1) 256 17 320 97 16 r.Rc r.Lc r.Uc
  rows : Rows 13 (5+1) 256 17 320 97 r.Rc r.Lc r.Uc r.RR r.LL r.E1 r.E2
  sy : ∀ q < 3, ∀ i < 2^5, ∀ j < 2^5, iM 48 47 (r.Λ q) i j = iM 48 47 (r.Λ q) j i
  yy : ∀ q < 3, ∀ i < 2^5, ∀ j < 2^5, iM 96 95 (r.Y q) i j = ∑ z ∈ range (2^5), iM 48 47 (r.Λ q) z i * iM 48 47 (r.Λ q) z j
  u0 : ∀ x < 2^6, iM 320 97 r.Uc 12 x = if x = 0 then 2^96 else 0
  z0 : ∀ q < 2, ∀ o < 13, iM 256 17 r.Rc 12 (2*o+q) = if q = 0 ∧ o = 12 then 2^16 else 0
  bflat : Ok 320 (2^7) r.bFlat
  bseg : ∀ s < 2, ∀ σ < 2, Ok 320 (2^7) (r.bSeg s σ)
  flat : ∀ k < r.K, Ok 256 52 (r.tFlat k)
  seg : ∀ s < 2, ∀ σ < 2, ∀ k < r.K, Ok 256 52 (r.tSeg s σ k)
  left : Ok 320 (2^6) r.cLeft
  right : Ok 320 (2^6) r.cRight
  hard : Ok 320 (2^6) r.cHard
  lcl : ∀ k < r.K, Ok 256 26 (r.tCL k)
  lcr : ∀ k < r.K, Ok 256 26 (r.tCR k)
  lx : ∀ k < r.K, Ok 256 26 (r.tX k)
  sh : ∀ k < r.K, Ok 256 13 (r.tSh k)

variable {r}
theorem nx_eq (k : ℕ) : r.nx k = decide (k+1 < r.K) := by
  rw [nx]
  by_cases h : k+1 < r.K
  · rw [decide_eq_true h]; rw [Nat.ble_eq]; omega
  · rw [decide_eq_false h]
    cases q : Nat.ble (k+2) r.K
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true q) (by omega)

theorem cq_eq (k c : ℕ) : (r.cq k c : ℝ) = 2^k*(c*(r.q:ℝ)^2) := by
  show ((Int.mul (p2 k) (Int.mul (Int.ofNat c) r.qq) : ℤ):ℝ) = _
  rw [cm, cm, p2_eq, show ((r.qq : ℤ):ℝ) = (r.q:ℝ)^2 by show (((r.q*r.q : ℕ):ℤ):ℝ) = _; push_cast; ring]
  rfl
theorem gd_eq : ((r.gd : ℤ):ℝ) = 4*r.q := by show (((4*r.q : ℕ):ℤ):ℝ) = _; push_cast; rfl
theorem gn_eq (h : 0 < r.q) : ((r.gn : ℤ):ℝ) = (1+r.ε)*((r.gd : ℤ):ℝ) := by
  have : (r.q:ℝ) ≠ 0 := by positivity
  rw [gd_eq, ε]
  show (((4*r.q+r.u : ℕ):ℤ):ℝ) = _
  push_cast; field_simp

theorem v1 : l3 0 = 3 := rfl
theorem v2 : l3 1 = 1 := rfl
theorem v3 : i3 0 = 1 := rfl
theorem v4 : i3 1 = 3 := rfl
theorem v5 : τ 0 = 1 := rfl
theorem v6 : τ 1 = -1 := rfl
theorem v7 : b8 0 = 801 := rfl
theorem v8 : b8 1 = 201 := rfl
theorem v9 : b8 2 = 1 := rfl
/-- The values at the knots. -/
macro "knots" : tactic => `(tactic| simp only [cm, ca, cs, cn, p2_eq, v1, v2, v3, v4, v5, v6, v7, v8, v9, show Nat.beq 0 0 = true from rfl,
  show Nat.beq 1 0 = false from rfl, cond_true, cond_false, if_true, if_false, one_ne_zero, zero_add, add_zero, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero])

noncomputable def small (G : r.Good) :
    Small (fam G.ten) r.K 5 600 200 r.ε (r.E/2^44) (r.d0/2^44) (r.c/2^44) (fun s => (r.dr s:ℝ)/2^44) (r.c'/2^44) := by
  have q1 : (0:ℝ) < r.q := by exact_mod_cast G.q0
  have g1 := gn_eq G.q0
  have g2 := gd_eq (r := r)
  have D0 : (0:ℝ) < 2^236*(75*(r.q:ℝ)^2) := by positivity
  exact {
  z := 12
  hz := by norm_num
  S := fun q => Cert.mk 60 59 44 (r.S q)
  Λ := fun q => if q < 3 then Cert.mk 48 47 44 (r.Λ q) else fun _ _ => 0
  P := fun q k => Cert.mk 80 79 44 (r.P q k)
  R := fun q k => Cert.mk 80 79 44 (r.R q k)
  CL := fun k => Cert.mk 80 79 44 (r.CL k)
  CR := fun k => Cert.mk 80 79 44 (r.CR k)
  X := fun k => Cert.mk 80 79 44 (r.X k)
  hK := by have := G.K5; omega
  b0 := fun x hx => by
    show (iM 320 97 r.Uc 12 x : ℝ)/2^(16*(5+1)) = _
    rw [G.u0 x hx]; split_ifs <;> norm_num
  hR := fun q hq o ho => by
    show (iM 256 17 r.Rc 12 (2*o+q) : ℝ)/2^16 = _
    rw [G.z0 q hq o ho]; split_ifs <;> norm_num
  sΛ := fun q u hu v hv => by
    split_ifs with h
    · show (_:ℝ)/_ = _/_; rw [G.sy q h u hu v hv]
    · rfl
  flatB := by
    refine G.bflat.pos D0 fun x hx y hy => ?_
    rw [bFlat, boT_sem G.ten G.rows (B := 44) (g := 1+r.ε) (D := 2^236*(75*(r.q:ℝ)^2)) (β := 1) (γ := 0) (δ := r.d0/2^44) (μ := 1) (ν := 0) (G.yy 0 (by norm_num))
      g1 (by rw [g2, cm, p2_eq]; push_cast; ring) (by norm_num) (by norm_num) (by rw [cm, cq_eq]; push_cast; ring) (by rw [cq_eq]; push_cast; ring) (by rw [cn, cq_eq]; push_cast; ring)
      (by norm_num) (by rw [cn, cq_eq]; push_cast; ring) hx hy]
    ring
  segB := fun s hs σ hσ => by
    have q3 : s+σ < 3 := by omega
    refine (G.bseg s hs σ hσ).pos D0 fun x hx y hy => ?_
    rw [bSeg, boT_sem G.ten G.rows (B := 44) (g := 1+r.ε) (D := 2^236*(75*(r.q:ℝ)^2)) (β := b8 (s+σ)/800) (γ := 1/800)
      (δ := (if σ = 0 then (r.d0:ℝ)/2^44 else (r.dr s:ℝ)/2^44) - (1+(r.E:ℝ)/2^44)/800) (μ := 1 + τ σ/(200*l3 s)) (ν := -(τ σ/(200*l3 s))) (G.yy _ q3)
      g1 (by rw [g2, cm, cm, p2_eq]; push_cast; ring) (by rw [cq_eq]; push_cast; ring) (by rw [cn, cq_eq]; push_cast; ring) ?_ (by rw [cq_eq]; push_cast; ring) ?_ ?_
      (by rw [cn, cq_eq]; push_cast; ring) hx hy]
    · simp only [if_pos q3]
      rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl <;> knots <;> norm_num <;> first | ring1 | (left; ring1)
    all_goals (rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl <;> knots <;> simp only [cq_eq] <;> push_cast <;> ring1)
  flatL := fun k hk => by
    refine (G.flat k hk).pos (den := 2^34*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tFlat, lvlT_sem G.ten G.rows 80 79 44 (nx_eq k) (D := 2^34) (u' := 1) (v := 0) (w := 0) (by rw [p2_eq]; norm_num) (by norm_num) (p2_eq _) (by norm_num)
      (by norm_num) hα hβ]
  segL := fun s hs σ hσ k hk => by
    refine (G.seg s hs σ hσ k hk).pos (den := (2^34*(200*l3 s))*2^44) (by rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> knots <;> norm_num) fun α hα β hβ => ?_
    rw [tSeg, lvlT_sem G.ten G.rows 80 79 44 (nx_eq k) (D := 2^34*(200*l3 s)) (u' := 1 + (if σ = 0 then 1 else -1)/(if s = 0 then ((600:ℕ):ℝ) else (200:ℕ)))
      (v := -((if σ = 0 then 1 else -1)/(if s = 0 then ((600:ℕ):ℝ) else (200:ℕ)))) (w := if k+1 = 5 then (r.E:ℝ)/2^44/((600:ℕ)+(200:ℕ)) else 0) ?_ ?_ ?_ ?_ ?_ hα hβ]
    · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl <;> knots <;> norm_num
    · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl <;> knots <;> norm_num
    · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> knots <;> norm_num
    · by_cases c : k = 4
      · subst c
        rw [if_pos (by norm_num), show Nat.beq 4 4 = true from rfl, cond_true]
        rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> knots <;> norm_num <;> ring
      · have : Nat.beq k 4 = false := by
          cases q : Nat.beq k 4
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true q) c
        rw [if_neg (by omega), this, cond_false]; simp
    · rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl <;> knots <;> norm_num
  left := by
    refine G.left.pos D0 fun x hx y hy => ?_
    have eu : (r.u:ℝ) = 4*r.q*r.ε := by rw [ε]; field_simp
    rw [cLeft, leT_sem G.ten (B := 44) (e := r.ε) (D := 2^236*(75*(r.q:ℝ)^2)) (by norm_num) g1 (by rw [g2, cm, p2_eq]; push_cast; ring)
      (by rw [cm, cm, p2_eq]; show _*(_*(((16*(r.q*r.q)+r.u*r.u : ℕ):ℤ):ℝ)) = _; push_cast; rw [eu]; ring)
      (by rw [cn, cm, cm, p2_eq]; show -(_*(_*(((r.q*r.u : ℕ):ℤ):ℝ))) = _; push_cast; rw [eu]; ring)
      (by rw [cq_eq]; push_cast; ring) (by rw [cn, cq_eq]; push_cast; ring) hx hy]
  levL := fun k hk => by
    refine (G.lcl k hk).pos (den := (2^16*2^16)*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tCL, lvLT_sem G.ten 80 79 44 (nx_eq k) (by rw [p2_eq]; norm_num) hα hβ]
  right := by
    refine G.right.pos D0 fun x hx y hy => ?_
    rw [cRight, riT_sem G.ten (B := 44) (g := 1+r.ε) (D := 2^236*(75*(r.q:ℝ)^2)) (β := 0) (δ := r.c/2^44) g1 (by norm_num) (by rw [cm, cq_eq]; push_cast; ring)
      (by rw [cn, cq_eq]; push_cast; ring) (by rw [cn, cq_eq]; push_cast; ring) hx hy]
    ring
  levR := fun k hk => by
    refine (G.lcr k hk).pos (den := (2^16*2^16)*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tCR, lvRT_sem G.ten 80 79 44 (by norm_num) (nx_eq k) (by rw [p2_eq]; norm_num) hα hβ]
  hard := by
    refine G.hard.pos D0 fun x hx y hy => ?_
    rw [cHard, riT_sem G.ten (B := 44) (g := 1+r.ε) (D := 2^236*(75*(r.q:ℝ)^2)) (β := 1) (δ := r.c'/2^44) g1 (by rw [g2, cm, p2_eq]; push_cast; ring) (by rw [cm, cq_eq]; push_cast; ring)
      (by rw [cn, cq_eq]; push_cast; ring) (by rw [cn, cq_eq]; push_cast; ring) hx hy]
    ring
  levX := fun k hk => by
    refine (G.lx k hk).pos (den := (2^16*2^16)*2^44) (by positivity) fun α hα β hβ => ?_
    rw [tX, lvRT_sem G.ten 80 79 44 (by norm_num) (nx_eq k) (by rw [p2_eq]; norm_num) hα hβ]
  short := fun k hk => by
    refine (G.sh k hk).pos (den := 2^44) (by positivity) fun α hα β hβ => ?_
    simp only [tSh, semT]
    push_cast
    rw [id_sem 80 79 44 (r.CL k) hα hβ, id_sem 80 79 44 (r.X k) hα hβ]
    push_cast; ring }
end RawW

end Theory.KitaevCut.Cert
