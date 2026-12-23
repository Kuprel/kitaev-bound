import Kitaev.Gap.LBase

/-! The certificate of the odd chain as a list of kernel tests. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.LCert
open Finset KitaevCut KitaevCut.Cert KitaevGap.Window
open KitaevCut.Block (Code)
open KitaevCut.Window (Mat Psd one lft rgt sgnb Fam)

/-- 18 vectors for each first spin, 10 of them with even parity, the empty word at 9. Levels `0, …,
K`, continued with the factor
`23/25`. Denominators `2^44`, tensors `2^16`, words `2^96`, `g = 1 + u/D`, ramp 600 + 200. -/
structure RawW where
  (K D u : ℕ)
  (Rc Lc Uc LX : Code)
  (RR LL RL E1 E2 : ℕ → Code)
  (S Λ Y : ℕ → Code)
  (P R : ℕ → ℕ → Code)
  (CL CR X : ℕ → Code)
  (E c c' d0 : ℤ)
  dr : ℕ → ℤ

namespace RawW
def τ (σ : ℕ) : ℤ := cond (Nat.beq σ 0) 1 (-1)
/-- `600/ln` for the parts of length 600 and 200. -/
def i1 (s : ℕ) : ℤ := cond (Nat.beq s 0) 1 3
/-- `800 (1 - x + 1/800)` at knot `q`. -/
def b8 (q : ℕ) : ℤ := cond (Nat.beq q 0) 801 (cond (Nat.beq q 1) 201 1)

variable (r : RawW)
def gd : ℕ := r.D
def gn : ℕ := Nat.add r.D r.u
def mm : ℕ := Nat.add r.gn r.gd
/-- `2^k c D²`. -/
def cq (k c : ℕ) : ℤ := Int.mul (p2 k) (Int.mul (Int.ofNat c) (Int.ofNat (Nat.mul r.D r.D)))
def nx (k : ℕ) : ℕ := cond (Nat.ble r.K k) r.K (Nat.succ k)
def f (k : ℕ) : ℤ := cond (Nat.ble r.K k) 25 1
def g (k : ℕ) : ℤ := cond (Nat.ble r.K k) 23 1
def F (k : ℕ) : ℤ := Int.mul (r.f k) (p2 32)

def tFlat (k s t : ℕ) : List Tm :=
  lvT 10 18 80 79 17 9 0 (r.F k) 0 (r.F k) (r.g k) r.RR r.LL (r.P 0 k) (r.P 0 k) (r.R 0 k)
    (r.P 0 (r.nx k)) (r.R 0 (r.nx k)) s t
def tSeg (v σ k s t : ℕ) :
    List Tm := lvT 10 18 80 79 17 9 (cond (Nat.beq k 4) (Int.mul (Int.mul 3 (p2 30)) r.E) 0)
  (Int.mul (r.F k) (Int.add 600 (Int.mul (τ σ) (i1 v))))
      (Int.neg (Int.mul (r.F k) (Int.mul (τ σ) (i1 v)))) (Int.mul (r.F k) 600) (Int.mul (r.g k) 600)
      r.RR r.LL
  (r.P (v+σ) k) (r.P (v+1-σ) k) (r.R (v+σ) k) (r.P (v+σ) (r.nx k)) (r.R (v+σ) (r.nx k)) s t
def tCL (q k : ℕ) : List Tm :=
  ltT 18 80 79 17 (r.F k) (r.g k) r.RL (r.CL k) (r.R q k) (r.CL (r.nx k)) 0
def tCR (k s : ℕ) : List Tm :=
  rtT 10 18 80 79 17 (r.F k) (r.g k) r.LL (r.CR k) (r.P 2 k) (r.CR (r.nx k)) s
def tX (k : ℕ) : List Tm := hdT 18 80 79 17 (r.F k) (r.g k) r.LX (r.X k) (r.P 0 k) (r.X (r.nx k))
def tM : List Tm := mtT 18 80 79 (r.CL r.K) (r.CR r.K) 0
def tSh (k : ℕ) : List Tm := shT (p2 50) 10 18 80 79 (r.CL k) (r.X k)

def bFlat (s t : ℕ) : List Tm :=
  [bnD (Int.mul (p2 236) 2400) r.gn r.gd r.mm 5 (wd 5 s t),
    bnF (Int.mul (p2 236) 2400) r.gn r.gd r.mm 5 (wd 5 s t),
  idT (Int.mul (r.cq 192 2400) r.d0), tSl (r.cq 192 2400) 5 52 51 (r.S 0) t,
      tSr (Int.neg (r.cq 192 2400)) 5 52 51 (r.S 0) s,
  .cj (Int.neg (r.cq 0 2400)) 18 80 79 (rowsAt (r.P 0 0) 18 (2*s+t)) 97 (r.E1 t),
      .cj (Int.neg (r.cq 0 2400)) 18 80 79 (rowsAt (r.R 0 0) 18 (2*s+t)) 97 (r.E2 s)]
def bSeg (v σ s t : ℕ) : List Tm :=
  [bnD (Int.mul (p2 236) (Int.mul 3 (b8 (v+σ)))) r.gn r.gd r.mm 5 (wd 5 s t),
    bnF (Int.mul (p2 236) (Int.mul 3 (b8 (v+σ)))) r.gn r.gd r.mm 5 (wd 5 s t),
  tLJ (r.cq 192 6) 4 48 47 (r.Λ (v+σ)) s, tLL (Int.neg (r.cq 148 3)) 4 96 95 (r.Y (v+σ)) s,
  idT (Int.sub (Int.mul (r.cq 192 2400) (cond (Nat.beq σ 0) r.d0 (r.dr v)))
      (Int.mul (r.cq 192 3) r.E)),
  tSl (r.cq 192 2400) 5 52 51 (r.S (v+σ)) t, tSr (Int.neg
      (Int.mul (r.cq 192 4) (Int.add 600 (Int.mul (τ σ) (i1 v))))) 5 52 51 (r.S (v+σ)) s,
  tSr (Int.mul (r.cq 192 4) (Int.mul (τ σ) (i1 v))) 5 52 51 (r.S (v+1-σ)) s,
  .cj (Int.neg (r.cq 0 2400)) 18 80 79 (rowsAt (r.P (v+σ) 0) 18 (2*s+t)) 97 (r.E1 t),
      .cj (Int.neg (r.cq 0 2400)) 18 80 79 (rowsAt (r.R (v+σ) 0) 18 (2*s+t)) 97 (r.E2 s)]
def cLeft : List Tm := idT (Int.mul (p2 236) (Int.mul 2400 (Int.ofNat (Nat.mul r.u r.u)))) :: flT
    (Int.neg (Int.mul (p2 236) (Int.mul 4800 (Int.ofNat (Nat.mul r.u r.D))))) 1 ::
  tSr (r.cq 192 2400) 5 52 51 (r.S 0) 0 :: .cj (Int.neg (r.cq 0 2400)) 18 80 79
      (rowsAt (r.CL 0) 18 0) 97 (r.E2 0) :: bns (Int.mul (p2 236) 2400) r.gn r.gd r.mm 1 (wd 5 0 0)
      4
def cRight (s : ℕ) : List Tm :=
  [idT (Int.mul (r.cq 192 2400) r.c), tSr (Int.neg (r.cq 192 2400)) 5 52 51 (r.S 2) s,
  .cj (Int.neg (r.cq 0 2400)) 18 80 79 (rowsAt (r.CR 0) 18 s) 97 (r.E2 s)]
def cHard : List Tm := [laS (Int.mul (p2 236) 2400) r.gn r.gd r.mm 5 (fun α => Nat.add α 64),
    idT (Int.mul (r.cq 192 2400) r.c'),
  tSl (Int.neg (r.cq 192 2400)) 5 52 51 (r.S 0) 1, .cj (Int.neg (r.cq 0 2400)) 18 80 79
      (rowsAt (r.X 0) 18 0) 97 (r.E1 1)]

/-- The coupling as a real number. -/
noncomputable def ε : ℝ := r.u/r.D

/-- Everything the kernel has to check. -/
structure Good : Prop where
  D0 : 0 < r.D
  K5 : 5 ≤ r.K
  ten : Ten (2*18) (5+2) 256 17 320 97 16 r.Rc r.Lc r.Uc
  ends : Ends 10 18 (5+2) 256 17 320 97 r.Rc r.Uc
  rows : RowsL 10 18 (5+2) 256 17 320 97 r.Rc r.Lc r.Uc r.RR r.LL r.RL r.LX r.E1 r.E2
  sy : ∀ q < 3, ∀ v < 4, ∀ i < 2^4, ∀ j < 2^4, iM 48 47 (r.Λ q) (v*2^4+i) j
      = iM 48 47 (r.Λ q) (v*2^4+j) i
  yy : ∀ q < 3, ∀ v < 4, ∀ i < 2^4, ∀ j < 2^4, iM 96 95 (r.Y q) (v*2^4+i) j = ∑ z ∈ range (2^4),
      iM 48 47 (r.Λ q) (v*2^4+z) i * iM 48 47 (r.Λ q) (v*2^4+z) j
  u0 : ∀ x < 2^(5+2), iM 320 97 r.Uc 9 x = if x = 0 then 2^96 else 0
  z0 : ∀ q < 2, ∀ o < 2*18, iM 256 17 r.Rc 9 (2*o+q) = if q = 0 ∧ o = 9 then 2^16 else 0
  bflat : ∀ s < 2, ∀ t < 2, Ok 320 (2^6) (r.bFlat s t)
  bseg : ∀ v < 2, ∀ σ < 2, ∀ s < 2, ∀ t < 2, Ok 320 (2^6) (r.bSeg v σ s t)
  flat : ∀ k < r.K+1, ∀ s < 2, ∀ t < 2, Ok 256 (2*18) (r.tFlat k s t)
  seg : ∀ v < 2, ∀ σ < 2, ∀ k < r.K+1, ∀ s < 2, ∀ t < 2, Ok 256 (2*18) (r.tSeg v σ k s t)
  left : Ok 320 (2^6) r.cLeft
  right : ∀ s < 2, Ok 320 (2^6) (r.cRight s)
  hard : Ok 320 (2^6) r.cHard
  lcl : ∀ k < r.K+1, Ok 256 (2*18) (r.tCL 0 k)
  lcK : ∀ q < 3, Ok 256 (2*18) (r.tCL q r.K)
  lcr : ∀ k < r.K+1, ∀ s < 2, Ok 256 (2*18) (r.tCR k s)
  lx : ∀ k < r.K+1, Ok 256 (2*18) (r.tX k)
  meet : Ok 256 18 r.tM
  sh : ∀ k < r.K+1, Ok 256 18 (r.tSh k)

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
noncomputable def μ (r : RawW) (k : ℕ) : ℝ := if k < r.K then 1 else 23/25
theorem nxt_eq {A : ℕ → Blk} {k : ℕ} (hk : k ≤ r.K) :
    nxt (23/25) r.K A k = fun s t i j => r.μ k * A (r.nx k) s t i j := by
  funext s t i j
  rw [nxt, μ, nx]
  by_cases h : k < r.K
  · rw [if_pos h, if_pos h, ble_f (by omega), cond_false, one_mul]
  · rw [if_neg h, if_neg h, ble_t (by omega), cond_true]
theorem F_eq (k : ℕ) : (r.F k : ℝ) = r.f k * 2^32 := by rw [F, cm, p2_eq]
theorem g_eq (k : ℕ) : (r.g k : ℝ) = r.f k * r.μ k := by
  rw [g, f, μ]
  by_cases h : k < r.K
  · rw [if_pos h, ble_f (by omega), cond_false]; norm_num
  · rw [if_neg h, ble_t (by omega), cond_true]; norm_num
theorem f_pos (k : ℕ) : (0:ℝ) < r.f k := by rw [f]; cases Nat.ble r.K k <;> norm_num

/-- The empty word on every level. -/
theorem empty {d nb : ℕ} (F : Fam d nb) {z : ℕ} {v : ℝ} (hz : z < d)
    (b0 : ∀ w < 2^nb, F.V 0 z w = if w = 0 then v else 0)
    (h0 : ∀ t < 2, ∀ o < d, F.R z t o = if t = 0 ∧ o = z then 1 else 0) :
    ∀ k, ∀ w < 2^(nb+k), F.V k z w = if w = 0 then v else 0
  | 0 => b0
  | k+1 => fun w hw => by
    have t : w/2^(nb+k) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hw
    have l : w%2^(nb+k) < 2^(nb+k) := Nat.mod_lt _ (by positivity)
    have e : F.V (k+1) z w = ∑ o ∈ range d, F.R z (w/2^(nb+k)) o * F.V k o (w%2^(nb+k)) := by
      conv_lhs => rw [← Nat.mod_add_div w (2^(nb+k))]
      exact F.hR k z hz _ l _ t
    have q := Nat.mod_add_div w (2^(nb+k))
    rw [e, sum_eq_single z]
    · rw [h0 _ t z hz, empty F hz b0 h0 k _ l]
      by_cases c : w = 0
      · subst c; simp
      · rw [if_neg c]
        by_cases c1 : w/2^(nb+k) = 0
        · rw [if_neg (show ¬ w%2^(nb+k) = 0 from fun h =>
              c (by rw [c1, h] at q; simpa using q.symm)), mul_zero]
        · rw [if_neg fun h => c1 h.1, zero_mul]
    · intro o ho hne; rw [h0 _ t o (mem_range.1 ho), if_neg fun h => hne h.2, zero_mul]
    · intro hn; exact absurd (mem_range.2 hz) hn

theorem v1 : i1 0 = 1 := rfl
theorem v2 : i1 1 = 3 := rfl
theorem v3 : τ 0 = 1 := rfl
theorem v4 : τ 1 = -1 := rfl
theorem v5 : b8 0 = 801 := rfl
theorem v6 : b8 1 = 201 := rfl
theorem v7 : b8 2 = 1 := rfl
/-- The values at the knots. -/
macro "lknots" :
    tactic => `(tactic| simp only [cm, ca, cs, cn, p2_eq, cq_eq, v1, v2, v3, v4, v5, v6, v7,
    show Nat.beq 0 0 = true from rfl,
  show Nat.beq 1 0 = false from rfl, cond_true, cond_false, if_true, if_false, one_ne_zero,
      zero_add, add_zero, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero])

theorem fl1 {α β : ℕ} : (2*β = (2*α) ^^^ 2) ↔ β = α ^^^ 1 := by
  have e : (2*α) ^^^ 2 = 2*(α ^^^ 1) := by
    have := KitaevCut.Window.xor_low (n := α+1) (b := 0) (y := α) (m := 1) (by norm_num)
        (lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (by omega)))
        (Nat.one_lt_two_pow (by omega))
    simpa using this
  rw [e]; omega

/-- **The certificate of the odd chain from the kernel tests.** -/
noncomputable def Good.small (G : r.Good) :
    SmallW (h := 5) (lfam (by norm_num) (by norm_num) G.ten G.ends) r.K 5 600 200 r.ε (r.E/2^44)
    (r.d0/2^44) (r.c/2^44) (r.c'/2^44)
    (23/25) (1/2^16) (fun s => (r.dr s:ℝ)/2^44) := by
  have D1 : (0:ℝ) < r.D := by exact_mod_cast G.D0
  have g1 := gn_eq G.D0
  have g2 := gd_eq (r := r)
  have K5 := G.K5
  have den : (0:ℝ) < 2^236*(2400*(r.D:ℝ)^2) := by positivity
  have two : ∀ q, q < 2 → q = 0 ∨ q = 1 := fun q hq => by omega
  have W0 : ∀ α, α+2^(5+1)*1 = α+64 := fun α => rfl
  exact {
    lam0 := by norm_num
    kcK := G.K5
    z := 9
    hz := by norm_num
    v0 := by norm_num
    e0 := empty (lfam (by norm_num) (by norm_num) G.ten G.ends).toFam (z := 9) (v := 1/2^16)
        (by norm_num) (fun x hx => by
      show (iM 320 97 r.Uc 9 x : ℝ)/2^(16*(5+2)) = _
      rw [G.u0 x hx]; split_ifs <;> norm_num) fun q hq o ho => by
      show (iM 256 17 r.Rc 9 (2*o+q) : ℝ)/2^16 = _
      rw [G.z0 q hq o ho]; split_ifs <;> norm_num
    S := fun q => bl 5 (KitaevCut.Cert.mk 52 51 44 (r.S q))
    Λ := fun q => if q < 3 then bl 4 (KitaevCut.Cert.mk 48 47 44 (r.Λ q)) else fun _ _ => 0
    P := fun q k => bk 18 80 79 12 (r.P q k)
    R := fun q k => bk 18 80 79 12 (r.R q k)
    CL := fun k => ck 18 80 79 12 (r.CL k)
    CR := fun k => ck 18 80 79 12 (r.CR k)
    X := fun k => ck 18 80 79 12 (r.X k)
    sΛ := fun q u hu w hw => by
      split_ifs with c
      · rw [bl, bl]
        by_cases e : u%2 = w%2 ∧ u/2^(4+1) = w/2^(4+1)
        · have t2 : w/2^(4+1) < 2 := by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_eq hw (by norm_num)
          rw [if_pos e, if_pos ⟨e.1.symm, e.2.symm⟩, e.1, e.2]
          show (_:ℝ)/_ = _/_
          rw [G.sy q c _ (by omega) _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))]
        · rw [if_neg e, if_neg fun h => e ⟨h.1.symm, h.2.symm⟩]
      · rfl
    kΛ := fun q u hu w hw ne => by
      split_ifs with c
      · refine if_neg fun e => ne ?_
        have b : ∀ x, sgnb x 5 = if x/2^5%2 = 1 then -1 else 1 := fun x => by
          rw [sgnb, Nat.testBit_eq_decide_div_mod_eq]; by_cases c : x/2^5%2 = 1 <;> simp
        rw [b, b, show u/2^5 = w/2^5 from e.2]
      · rfl
    flatB := by
      refine Psd_wd (l := 5) (fun x hx y hy n => ?_) fun s hs t ht => ?_
      · rw [KE_bond (w := 7) _ (by norm_num) x hx y hy n, KE_one 7 x hx y hy n,
            KE_lft (KE_bl 5 _) x hx y hy n, KE_rgt (w := 7) (v := 6) (by norm_num) (KE_bl 5 _) x hx
            y hy n, KE_P _ _ x hx y hy n, KE_Q _ _ x hx y hy n]
        ring
      · refine (G.bflat s hs t ht).pos den fun x hx y hy => ?_
        simp only [bFlat, semT]
        push_cast
        have b := bn_sem (w := 320) (m := r.mm) (i := 5) (α := x) (β := y) (W := wd 5 s t) g1 wd_inj
            (by rw [wd_flip hs hx (by norm_num), wd_inj]) (Int.mul (p2 236) 2400)
        rw [← add_assoc, b, id_sem', tSl_sem 52 51 44 (r.S 0) hs hx hy,
            tSr_sem (t := t) 52 51 44 (r.S 0) hs hx hy, bP_sem (by norm_num) (by norm_num) G.ten
            G.ends G.rows 80 79 12 (r.P 0 0) hs ht hx hy,
          bQ_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12 (r.R 0 0) hs ht hx hy, g2,
              one_wd]
        simp only [cm, cn, p2_eq, cq_eq]
        push_cast; ring
    flatL := fun k hk s hs t ht => by
      rw [nxt_eq hk, nxt_eq hk]
      refine (G.flat k (by omega) s hs t ht).pos (den := (r.f k * 2^32)*2^12)
          (mul_pos (mul_pos (f_pos k) (by positivity)) (by positivity)) fun α hα β hβ => ?_
      exact lvT_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12 (D := r.f k * 2^32)
          (u' := 1) (v := 0) (μ := r.μ k) (w := 0) (by norm_num) (by rw [F_eq, mul_one])
          (by norm_num) (F_eq k)
        (by rw [g_eq]; ring) hα hβ hs ht
    segB := fun v hv σ hσ => by
      have q3 : v+σ < 3 := by omega
      refine Psd_wd (l := 5) (fun x hx y hy n => ?_) fun s hs t ht => ?_
      · simp only [if_pos q3]
        rw [KE_bond (w := 7) _ (by norm_num) x hx y hy n, KE_LJ (l := 4) _ x hx y hy n,
            KE_L2 (l := 4) _ x hx y hy n, KE_one 7 x hx y hy n, KE_lft (KE_bl 5 _) x hx y hy n,
          KE_rgt (w := 7) (v := 6) (by norm_num) (KE_bl 5 _) x hx y hy n,
              KE_rgt (w := 7) (v := 6) (by norm_num) (KE_bl 5 _) x hx y hy n,
              KE_rgt (w := 7) (v := 6) (by norm_num) (KE_bl 5 _) x hx y hy n,
          KE_P _ _ x hx y hy n, KE_Q _ _ x hx y hy n]; ring
      · refine (G.bseg v hv σ hσ s hs t ht).pos den fun x hx y hy => ?_
        simp only [bSeg, semT, if_pos q3]
        push_cast
        have b := bn_sem (w := 320) (m := r.mm) (i := 5) (α := x) (β := y) (W := wd 5 s t) g1 wd_inj
            (by rw [wd_flip hs hx (by norm_num), wd_inj]) (Int.mul (p2 236) (Int.mul 3 (b8 (v+σ))))
        rw [← add_assoc, b, tLJ_sem (l := 4) (t := t) 48 47 44 (r.Λ (v+σ)) hs hx,
            tLL_sem (l := 4) (t := t) 48 47 44 (r.Λ (v+σ)) (G.yy _ q3) hs ht hx hy, id_sem',
          tSl_sem 52 51 44 (r.S (v+σ)) hs hx hy, tSr_sem (t := t) 52 51 44 (r.S (v+σ)) hs hx hy,
              tSr_sem (t := t) 52 51 44 (r.S (v+1-σ)) hs hx hy,
          bP_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12 (r.P (v+σ) 0) hs ht hx hy,
          bQ_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12 (r.R (v+σ) 0) hs ht hx hy,
              g2, one_wd]
        rcases two v hv with rfl | rfl <;> rcases two σ hσ with rfl | rfl <;> lknots <;>
            push_cast <;> norm_num <;> ring
    segL := fun v hv σ hσ k hk s hs t ht => by
      rw [nxt_eq hk, nxt_eq hk]
      refine (G.seg v hv σ hσ k (by omega) s hs t ht).pos (den := (r.f k * 2^32 * 600)*2^12)
          (mul_pos (mul_pos (mul_pos (f_pos k) (by positivity)) (by norm_num)) (by positivity)) fun
          α hα β hβ => ?_
      refine lvT_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12
          (D := r.f k * 2^32 * 600) (μ := r.μ k) ?_ ?_ ?_ (by rw [cm, F_eq]; push_cast; ring)
          (by rw [cm, g_eq]; push_cast; ring) hα hβ hs ht
      · by_cases c : k = 4
        · subst c
          rw [show Nat.beq 4 4 = true from rfl, cond_true, if_pos (by norm_num), f,
              ble_f (by omega), cond_false, cm, cm, p2_eq]
          push_cast; norm_num; ring
        · rw [KitaevCut.Cert.cond_beq, if_neg c, if_neg (by omega)]; simp
      · rw [cm, ca, cm, F_eq]
        rcases two v hv with rfl | rfl <;> rcases two σ hσ with rfl | rfl <;> lknots <;>
            push_cast <;> norm_num <;> ring
      · rw [cn, cm, cm, F_eq]
        rcases two v hv with rfl | rfl <;> rcases two σ hσ with rfl | rfl <;> lknots <;>
            push_cast <;> norm_num <;> ring
    left := by
      refine G.left.pos den fun x hx y hy => ?_
      have hx' : x < 2^(5+1) := hx
      have hy' : y < 2^(5+1) := hy
      have b := bns_sem (w := 320) (m := r.mm) (i := 1) (α := x) (β := y) (W := wd 5 0 0) g1 wd_inj
          (Int.mul (p2 236) 2400) 4 fun j h1 h2 => by
        rw [wd_flip (by norm_num) hx' (by omega), wd_inj]
      have i4 : ∀ f : ℕ → ℝ, ∑ i ∈ Icc 1 (5-1), f i = ∑ l ∈ range 4, f (1+l) := fun f => by
        rw [show Icc 1 (5-1) = Ico 1 5 by rfl, sum_Ico_eq_sum_range]
      have w0 : ∀ z, wd 5 0 0 z = 2*z := fun z => by rw [wd]; ring
      simp only [cLeft, semT]
      push_cast
      rw [b, id_sem', fl_sem, tSr_sem' 52 51 44 (r.S 0) (by norm_num),
          bC_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12 (r.CL 0) (by norm_num) hx'
          hy', g2]
      simp only [up0, i4, w0, zero_add]
      rw [show one (2*x) (2*y) = one x y from if_congr (by omega) rfl rfl,
          if_congr (fl1 (α := x) (β := y)) rfl rfl]
      simp only [cm, cn, p2_eq, cq_eq]
      have e : (r.ε) = r.u/r.D := rfl
      rw [show ((Int.ofNat (Nat.mul r.u r.u) : ℤ):ℝ) = r.u*r.u by
          show (((r.u*r.u : ℕ):ℤ):ℝ) = _; push_cast; rfl,
        show ((Int.ofNat (Nat.mul r.u r.D) : ℤ):ℝ) = r.u*r.D by
          show (((r.u*r.D : ℕ):ℤ):ℝ) = _; push_cast; rfl, e]
      push_cast
      field_simp
      ring
    levL := fun k hk q hq hc => by
      rw [nxt_eq hk]
      have t : Ok 256 (2*18) (r.tCL q k) := by
        rcases hc with rfl | rfl
        · exact G.lcl k (by omega)
        · exact G.lcK q hq
      refine t.pos (den :=
        (r.f k * 2^32)*2^12) (mul_pos (mul_pos (f_pos k) (by positivity)) (by positivity)) fun α hα
          β hβ => ?_
      exact ltT_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12 (D := r.f k * 2^32)
          (μ := r.μ k) (F_eq k) (by rw [g_eq]; ring) hα hβ (by norm_num)
    right := by
      refine Psd_first (m := 6) (fun x hx y hy n => ?_) fun s hs => ?_
      · rw [show one x y = 0 from if_neg fun e => n (by rw [e]), show bl 5 _ x y
            = 0 from if_neg fun e => n e.1, LFam.Cf, if_neg n]
        ring
      · refine (G.right s hs).pos den fun x hx y hy => ?_
        simp only [cRight, semT]
        push_cast
        rw [id_sem', tSr_sem' 52 51 44 (r.S 2) hs, bC_sem (by norm_num) (by norm_num) G.ten G.ends
            G.rows 80 79 12 (r.CR 0) hs hx hy, show one (s+2*x) (s+2*y)
            = one x y from if_congr (by omega) rfl rfl]
        simp only [cm, cn, cq_eq]
        push_cast; ring
    levR := fun k hk s hs => by
      rw [nxt_eq hk]
      refine (G.lcr k (by omega) s hs).pos (den := (r.f k * 2^32)*2^12)
          (mul_pos (mul_pos (f_pos k) (by positivity)) (by positivity)) fun α hα β hβ => ?_
      exact rtT_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12 (D := r.f k * 2^32)
          (μ := r.μ k) (F_eq k) (by rw [g_eq]; ring) hα hβ hs
    meet := by
      refine G.meet.pos (den := 2^12) (by positivity) fun α hα β hβ => ?_
      exact mtT_sem 80 79 12 hβ 0
    hard := by
      refine G.hard.pos den fun x hx y hy => ?_
      simp only [cHard, semT]
      push_cast
      have b := la_sem' (w := 320) (m := r.mm) (h := 5) (α := x) (β := y)
          (W := fun α => Nat.add α 64) g1 (show x+64 = y+64 ↔ x = y by omega)
          (Int.mul (p2 236) 2400)
      rw [b, id_sem', tSl_sem' 52 51 44 (r.S 0) hx hy, bX_sem (by norm_num) (by norm_num) G.ten
          G.ends G.rows 80 79 12 (r.X 0) hx hy, g2]
      simp only [dn1, cm, cn, p2_eq, cq_eq]
      rw [show one (x+2^(5+1)) (y+2^(5+1)) = one x y from if_congr (by omega) rfl rfl]
      simp only [mul_one]
      show _ = 2^236*(2400*(r.D:ℝ)^2) * ((r.c':ℝ)/2^44 * one x y
          + KitaevGap.Window.last (1+r.ε) 5 (Nat.add x 64) (Nat.add y 64) - _ - _)
      push_cast; ring
    levX := fun k hk => by
      rw [nxt_eq hk]
      refine (G.lx k (by omega)).pos (den := (r.f k * 2^32)*2^12)
          (mul_pos (mul_pos (f_pos k) (by positivity)) (by positivity)) fun α hα β hβ => ?_
      exact hdT_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12 (D := r.f k * 2^32)
          (μ := r.μ k) (F_eq k) (by rw [g_eq]; ring) hα hβ
    short := fun k hk => by
      refine ⟨fun α β => (semT 256 α β (r.tSh k) : ℝ)/2^12,
          (G.sh k (by omega)).pos (den := 2^12) (by positivity) fun α hα β hβ => by
        field_simp, fun p hp q hq l1 l2 => ?_⟩
      have z : ∀ p, (lab 10 18 (by norm_num)).pf 0 p = p := fun p => by show 0*18+p = p; omega
      rw [z] at l1 l2
      rw [z, z]
      have e := shT_sem (d0 := 10) 80 79 12 (w := 256) (p2 50) (C := r.CL k) (X := r.X k) hp hq l1
          l2
      show (semT 256 p q (shT (p2 50) 10 18 80 79 (r.CL k) (r.X k)) : ℝ)/2^12 = _
      rw [e]
      show _ = ck 18 80 79 12 (r.CL k) 0 0 p q + ck 18 80 79 12 (r.X k) 0 0 (Rl 10 18 p)
          (Rl 10 18 q)
      field_simp }

end RawW
end Theory.KitaevGap.LCert
