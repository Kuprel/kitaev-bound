import Kitaev.Gap.LRawN

/-! The noise certificate of the odd chain from the kernel tests. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.LCert
open Finset KitaevCut KitaevCut.Cert KitaevGap.Window
open KitaevCut.Block (Code)
open KitaevCut.Window (Mat Psd one lft rgt sgnb Fam lfts full fullM Psd_rgt Psd_lfts Psd_congr)

/-! ### Longer windows -/
section
variable {w x y : ℕ}
theorem parts_eq (w x y : ℕ) : x = y ↔ x/2^w = y/2^w ∧ x%2^w = y%2^w := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨a, b⟩; rw [← Nat.mod_add_div x (2^w), ← Nat.mod_add_div y (2^w), a, b]
theorem rgt_one (w x y : ℕ) : rgt w one x y = one x y := by
  rw [rgt, one, one, if_congr (parts_eq w x y) rfl rfl]
  split_ifs <;> first | rfl | (exfalso; tauto)
theorem bit_low {w i : ℕ} (h : i < w) (x : ℕ) : sgnb (x%2^w) i = sgnb x i := by
  rw [sgnb, sgnb, Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and]
theorem rgt_bond {w i : ℕ} (g : ℝ) (h : i+1 < w) (x y : ℕ) :
    rgt w (bond g i) x y = bond g i x y := by
  have m : (x ^^^ ((2:ℕ) <<< i))/2^w = x/2^w ∧ (x ^^^ ((2:ℕ) <<< i))%2^w
      = (x%2^w) ^^^ ((2:ℕ) <<< i) := by
    rw [two_shl, Nat.xor_div_two_pow, Nat.xor_mod_two_pow,
        Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h), Nat.xor_zero,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]
    exact ⟨rfl, rfl⟩
  have e : ss (x%2^w) i = ss x i := by rw [ss, ss, bit_low (by omega), bit_low (by omega)]
  rw [rgt, bond, bond, e, if_congr (parts_eq w x y) rfl rfl,
      if_congr (parts_eq w y (x ^^^ ((2:ℕ) <<< i))) rfl rfl, m.1, m.2]
  by_cases c : x/2^w = y/2^w
  · rw [if_pos c, if_congr (show (x/2^w = y/2^w ∧ x%2^w = y%2^w) ↔ x%2^w = y%2^w by tauto) rfl rfl,
      if_congr (show (y/2^w = x/2^w ∧ y%2^w = (x%2^w) ^^^ ((2:ℕ) <<< i)) ↔
          y%2^w = (x%2^w) ^^^ ((2:ℕ) <<< i) from ⟨fun h => h.2, fun h => ⟨c.symm, h⟩⟩) rfl rfl]
  · rw [if_neg c, if_neg (show ¬(x/2^w = y/2^w ∧ x%2^w = y%2^w) from fun h => c h.1),
        if_neg (show ¬(y/2^w = x/2^w ∧ y%2^w = (x%2^w) ^^^ ((2:ℕ) <<< i)) from fun h => c h.1.symm)]
    ring
theorem rgt_rgt {a b : ℕ} (h : a ≤ b) (M : Mat) (x y : ℕ) : rgt b (rgt a M) x y = rgt a M x y := by
  have p : ∀ x : ℕ, x%2^b%2^a = x%2^a := fun x => Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)
  have q : ∀ x : ℕ, x/2^a = x%2^b/2^a + 2^(b-a)*(x/2^b) := fun x => by
    conv_lhs => rw [← Nat.mod_add_div x (2^b)]
    rw [show 2^b*(x/2^b) = 2^a*(2^(b-a)*(x/2^b)) by rw [← mul_assoc, ← pow_add]; congr 2; omega,
        Nat.add_mul_div_left _ _ (by positivity)]
  have l : ∀ x : ℕ, x%2^b/2^a < 2^(b-a) := fun x => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show b-a+a = b by omega]
    exact Nat.mod_lt _ (by positivity)
  have r : ∀ x : ℕ, x/2^a/2^(b-a) = x/2^b := fun x => by
    rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
  have r' : ∀ x : ℕ, x/2^a%2^(b-a) = x%2^b/2^a := fun x => by
    rw [q, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (l x)]
  rw [rgt, rgt, rgt, p, p]
  by_cases c : x/2^a = y/2^a
  · rw [if_pos c, if_pos (by rw [← r x, ← r y, c]), if_pos (by rw [← r' x, ← r' y, c])]
  · rw [if_neg c]
    by_cases c1 : x/2^b = y/2^b
    · rw [if_pos c1, if_neg fun h => c (by rw [q x, q y, h, c1])]
    · rw [if_neg c1]
theorem rgt_lfts (j w : ℕ) (M : Mat) (x y : ℕ) :
    rgt (j+w) (lfts j M) x y = lfts j (rgt w M) x y := by
  have p : ∀ x : ℕ, x%2^(j+w)%2^j = x%2^j :=
    fun x => Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have q : ∀ x : ℕ, x%2^(j+w)/2^j = x/2^j%2^w := fun x => by
    rw [pow_add, Nat.mod_mul_right_div_self]
  have r : ∀ x : ℕ, x/2^j/2^w = x/2^(j+w) := fun x => by rw [Nat.div_div_eq_div_mul, ← pow_add]
  simp only [rgt, lfts, p, q, r]
  split_ifs <;> rfl

theorem lft_eq (M : Mat) (x y : ℕ) : lfts 1 M x y = if x%2 = y%2 then M (x/2) (y/2) else 0 := by
  rw [lfts, pow_one]
theorem lft_one (x y : ℕ) : lfts 1 one x y = one x y := by
  rw [lft_eq, one, one]; split_ifs <;> first | rfl | omega
theorem lft_lfts (j : ℕ) (M : Mat) (x y : ℕ) : lfts 1 (lfts j M) x y = lfts (j+1) M x y := by
  have p : ∀ x : ℕ, x%2^(j+1)%2 = x%2 := fun x => Nat.mod_mod_of_dvd _ ⟨2^j, by rw [pow_succ']⟩
  have q : ∀ x : ℕ, x%2^(j+1)/2 = x/2%2^j := fun x => by rw [pow_succ', Nat.mod_mul_right_div_self]
  have r : ∀ x : ℕ, x/2/2^j = x/2^(j+1) := fun x => by rw [Nat.div_div_eq_div_mul, ← pow_succ']
  have e : x%2^(j+1) = y%2^(j+1) ↔ x%2 = y%2 ∧ x/2%2^j = y/2%2^j := by
    rw [← p x, ← p y, ← q x, ← q y]; omega
  rw [lft_eq, lfts, lfts, r, r, if_congr e rfl rfl]
  split_ifs <;> first | rfl | (exfalso; tauto)
theorem lft_rgt (w : ℕ) (M : Mat) (x y : ℕ) : lfts 1 (rgt w M) x y = rgt (w+1) (lft M) x y := by
  have p : ∀ x : ℕ, x%2^(w+1)%2 = x%2 := fun x => Nat.mod_mod_of_dvd _ ⟨2^w, by rw [pow_succ']⟩
  have q : ∀ x : ℕ, x%2^(w+1)/2 = x/2%2^w := fun x => by rw [pow_succ', Nat.mod_mul_right_div_self]
  have r : ∀ x : ℕ, x/2/2^w = x/2^(w+1) := fun x => by rw [Nat.div_div_eq_div_mul, ← pow_succ']
  rw [lft_eq, rgt, rgt, lft, p, p, q, q, r, r]
  split_ifs <;> rfl
theorem bit_half (x i : ℕ) : sgnb (x/2) i = sgnb x (i+1) := by
  rw [sgnb, sgnb, show x/2 = x/2^1 by rw [pow_one], Nat.testBit_div_two_pow]
theorem lft_bond {i : ℕ} (g : ℝ) (h : 1 ≤ i) (x y : ℕ) :
    lfts 1 (bond g i) x y = bond g (i+1) x y := by
  have m : (x ^^^ ((2:ℕ) <<< (i+1)))%2 = x%2 ∧ (x ^^^ ((2:ℕ) <<< (i+1)))/2
      = (x/2) ^^^ ((2:ℕ) <<< i) := by
    have a := Nat.xor_mod_two_pow (a := x) (b := 2^(i+1+1)) (n := 1)
    have b := Nat.xor_div_two_pow (a := x) (b := 2^(i+1+1)) (n := 1)
    rw [pow_one] at a b
    rw [two_shl, two_shl, a, b, pow_succ 2 (i+1), Nat.mul_mod_left, Nat.xor_zero,
        Nat.mul_div_cancel _ (by norm_num)]
    exact ⟨rfl, rfl⟩
  have e : ss (x/2) i = ss x (i+1) := by
    rw [ss, ss, bit_half, bit_half, Nat.sub_add_cancel h, Nat.add_sub_cancel]
  have h1 : x = y ↔ x%2 = y%2 ∧ x/2 = y/2 := by omega
  have h2 : y = x ^^^ ((2:ℕ) <<< (i+1)) ↔ x%2 = y%2 ∧ y/2 = (x/2) ^^^ ((2:ℕ) <<< i) := by
    rw [← m.2, ← m.1]
    generalize x ^^^ ((2:ℕ) <<< (i+1)) = z
    omega
  rw [lft_eq, bond, bond, e, if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  by_cases c : x%2 = y%2
  · rw [if_pos c, if_congr (show (x%2 = y%2 ∧ x/2 = y/2) ↔ x/2 = y/2 by tauto) rfl rfl,
        if_congr (show (x%2 = y%2 ∧ y/2 = (x/2) ^^^ ((2:ℕ) <<< i)) ↔
        y/2 = (x/2) ^^^ ((2:ℕ) <<< i) by tauto) rfl rfl]
  · rw [if_neg c, if_neg fun h => c h.1, if_neg fun h => c h.1]; ring

theorem lfts_smul (j : ℕ) (q : ℝ) (M : Mat) (x y : ℕ) :
    lfts j (fun x y => q * M x y) x y = q * lfts j M x y := by
  rw [lfts, lfts]; split_ifs <;> ring
theorem rgt_smul (j : ℕ) (q : ℝ) (M : Mat) (x y : ℕ) :
    rgt j (fun x y => q * M x y) x y = q * rgt j M x y := by
  rw [rgt, rgt]; split_ifs <;> ring
theorem sg1_smul (q : ℝ) (M : Mat) : sg1 (fun x y => q * M x y) = fun x y => q * sg1 M x y := by
  funext x y; rw [sg1, sg1, lfts_smul]; ring
theorem sq3_smul (q : ℝ) (M : Mat) : sq3 (fun x y => q * M x y) = fun x y => q^2 * sq3 M x y := by
  funext x y; rw [sq3, sq3, mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem LJ_smul (h : ℕ) (q : ℝ) (M : Mat) :
    LJ h (fun x y => q * M x y) = fun x y => q * LJ h M x y := by
  funext x y; rw [LJ, LJ, rgt_smul]
theorem L2_smul (h j : ℕ) (q : ℝ) (M : Mat) :
    L2 h j (fun x y => q * M x y) = fun x y => q^2 * L2 h j M x y := by
  funext x y; rw [L2, L2, mul_sum]; exact sum_congr rfl fun _ _ => by rw [rgt_smul, rgt_smul]; ring
end

/-! ### The first spin is kept -/
def KF (w : ℕ) (M : Mat) : Prop := ∀ x < 2^w, ∀ y < 2^w, x%2 ≠ y%2 → M x y = 0
theorem KF_rgt {w v : ℕ} {M : Mat} (hv : 1 ≤ v) (k : KF v M) :
    KF w (rgt v M) := fun x hx y hy n => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hv
  have p : ∀ x : ℕ, x%2^(m+1)%2 = x%2 := fun x => Nat.mod_mod_of_dvd _ ⟨2^m, by rw [pow_succ']⟩
  rw [rgt]; split_ifs
  · exact k _ (Nat.mod_lt _ (by positivity)) _ (Nat.mod_lt _ (by positivity))
        (by rw [p, p]; exact n)
  · rfl
theorem KF_lft (w : ℕ) (M : Mat) : KF w (lft M) := fun x _ y _ n => if_neg n
theorem KF_Cf {d nb : ℕ} {I : Lab d} (F : LFam d nb I) (A : ℕ → Mat) (k w : ℕ) :
    KF w (F.Cf A k) := fun x _ y _ n => if_neg n
theorem KF_Q {d nb : ℕ} {I : Lab d} (F : LFam d nb I) (A : Blk) (k w : ℕ) :
    KF w (F.Q A k) := fun x _ y _ n => if_neg fun h => n h.1
theorem KF_one (w : ℕ) : KF w one := fun x _ y _ n => if_neg fun e => n (by rw [e])
theorem KF_bond (g : ℝ) (w i : ℕ) : KF w (bond g i) := fun x _ y _ n => by
  have q : (x ^^^ ((2:ℕ) <<< i))%2 = x%2 := by
    have := Nat.xor_mod_two_pow (a := x) (b := 2^(i+1)) (n := 1)
    rw [pow_one] at this
    rw [two_shl, this, pow_succ, Nat.mul_mod_left, Nat.xor_zero]
  rw [bond, if_neg fun e => n (by rw [e]), if_neg fun e => n (by rw [e, q]), sub_zero]
theorem KF_bl (l w : ℕ) (M : Mat) : KF w (bl l M) := fun x _ y _ n => if_neg fun h => n h.1

namespace RawN
variable {r : RawN}

/-- The stored matrices. -/
noncomputable def mS (r : RawN) : Mat := bl 4 (KitaevCut.Cert.mk 64 63 44 r.S)
noncomputable def mL (r : RawN) : Mat := bl 3 (KitaevCut.Cert.mk 64 63 44 r.SL)
noncomputable def mR (r : RawN) : Mat := bl 3 (KitaevCut.Cert.mk 64 63 44 r.SR)
noncomputable def lL (r : RawN) : Mat := KitaevCut.Cert.mk 64 63 44 r.Λl
noncomputable def lR (r : RawN) : Mat := bl 2 (KitaevCut.Cert.mk 64 63 44 r.Λr)
noncomputable def bP (r : RawN) (k : ℕ) : Blk := bk 21 80 79 12 (r.P k)
noncomputable def bR (r : RawN) (k : ℕ) : Blk := bk 21 80 79 12 (r.R k)
noncomputable def bL (r : RawN) (k : ℕ) : Blk := ck 21 80 79 12 (r.CL k)
noncomputable def bC (r : RawN) (k : ℕ) : Blk := ck 21 80 79 12 (r.CR k)

/-- The family of vectors. -/
noncomputable def fm (G : r.Good) :
    LFam 21 (4+2) (lab 10 21 (by norm_num)) := lfam (by norm_num) (by norm_num) G.ten G.ends

theorem empty0 (G : r.Good) (k : ℕ) :
    ∀ w < 2^(4+2+k), (fam G.ten).V k 6 w = if w = 0 then 1/2^16 else 0 :=
  single (fam G.ten) (by norm_num) (by norm_num) (fun x hx => by
    show (iM 320 97 r.Uc 6 x : ℝ)/2^(16*(4+2)) = _
    rw [G.u0 x hx]; split_ifs <;> norm_num) (fun q hq o ho => by
    show (iM 256 17 r.Rc 6 (2*o+q) : ℝ)/2^16 = _
    rw [G.z0 q hq o ho]; split_ifs <;> norm_num) k
theorem empty1 (G : r.Good) (k : ℕ) :
    ∀ w < 2^(4+2+k), (fam G.ten).V k 37 w = if w = 1 then 1/2^16 else 0 :=
  single (fam G.ten) (by norm_num) (by norm_num) (fun x hx => by
    show (iM 320 97 r.Uc 37 x : ℝ)/2^(16*(4+2)) = _
    rw [G.u1 x hx]; split_ifs <;> norm_num) (fun q hq o ho => by
    show (iM 256 17 r.Rc 37 (2*o+q) : ℝ)/2^16 = _
    rw [G.z1 q hq o ho]; split_ifs <;> norm_num) k

/-- What a run can change. -/
noncomputable def TN (G : r.Good) :
    Mat := (fm G).Z (fun v _ i j => (nM r.lo r.hi v i j : ℝ)/((r.gd : ℤ):ℝ)
    * (2^(16*(4+2))/((2^80 : ℕ):ℝ))^2) 8

theorem touch_TN (G : r.Good) :
    ∀ x < 2^(13+3), ∀ y < 2^(13+3), touch (1+r.ε) 13 x y ≤ TN G x y := fun x hx y hy =>
  touch_leL (by norm_num) (by norm_num) G.ten G.ends G.pos (k := 8) (r := 13) (ia := iaN)
      (ij := ijN) rfl (by norm_num) (by norm_num)
    (by rw [gd_eq]; exact_mod_cast G.D0) (gn_eq G.D0) G.pN G.cN hx hy

theorem Z_Yn (G : r.Good) {x y : ℕ} (hx : x < 2^(13+3)) (hy : y < 2^(13+3)) :
    (fm G).Z r.Yn 8 x y = r.dν/2^44 * fullM 13 x y - TN G x y := by
  rw [← Z_full (h0 := (by norm_num : (10:ℕ) ≤ 21)) (h1 := (by norm_num : 1 ≤ 4+2)) (t := G.ten)
      (e := G.ends) (k := 8) (r := 13) (z := 6) (a := 37) (v := 1/2^16) rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (empty0 G 8) (empty1 G 8) hx hy, TN]
  show (fm G).Z r.Yn 8 x y = r.dν/2^44 * (fm G).Z _ 8 x y - (fm G).Z _ 8 x y
  simp only [LFam.Z]
  split_ifs
  · rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Yn]; ring
  · ring

/-- **The levels.** -/
theorem lev_psd (G : r.Good) (k : ℕ) :
    Psd (4+2+k+2) fun x y => (if k+1 = 9 then r.dν/2^44 * fullM 13 x y - TN G x y else 0) +
    rgt (4+2+k+1) ((fm G).P (tail (9/10) r.K r.bP k) k) x y
    + lft ((fm G).Q (tail (9/10) r.K r.bR k) k) x y -
      (fm G).P (tail (9/10) r.K r.bP (k+1)) (k+1) x y - (fm G).Q (tail (9/10) r.K r.bR (k+1)) (k+1)
      x y := by
  have K9 := G.K9
  have h : ∀ s < 2, ∀ t < 2, KitaevCut.Window.Pos (2*21)
      ((fm G).lvl 1 0 1 (if min k r.K = 8 then r.Yn else fun _ _ _ _ => 0) (r.bP (min k r.K))
      (r.bP (min k r.K)) (r.bR (min k r.K))
      (nxt (9/10) r.K r.bP (min k r.K)) (nxt (9/10) r.K r.bR (min k r.K)) s t) := by
    intro s hs t ht
    have hk : min k r.K ≤ r.K := min_le_right _ _
    set k' := min k r.K with hk'
    rw [nxt_eq hk, nxt_eq hk]
    refine (G.lev k' (by omega) s hs t ht).pos (den := (r.f k' * 2^32)*2^12)
        (mul_pos (mul_pos (f_pos G.D0 k') (by positivity)) (by positivity)) fun α hα β hβ => ?_
    have L := lvT_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12 (z := 6) (c0 := 0)
        (c2 := 0) (P := r.P k') (P' := r.P k') (R := r.R k') (P1 := r.P (r.nx k'))
        (R1 := r.R (r.nx k'))
      (D := r.f k' * 2^32) (u' := 1) (v := 0) (μ := r.μ k') (w := 0) (by norm_num)
          (by rw [F_eq, mul_one]) (by norm_num) (F_eq k') (by rw [g_eq]; ring) hα hβ hs ht
    rw [tLev, semT_append, Int.cast_add]
    have e : (semT 256 α β (cond (Nat.beq k' 8) (r.tN s) []) : ℝ)
        = (r.f k' * 2^32)*2^12 * (if k' = 8 then r.Yn else fun _ _ _ _ => 0) s t α β := by
      by_cases c : k' = 8
      · rw [c, if_pos rfl, show Nat.beq 8 8 = true from rfl, cond_true, tN_sem G.D0 s t, f,
            ble_f (by omega), cond_false, show Nat.beq 8 8 = true from rfl, cond_true]
        rfl
      · rw [if_neg c, show Nat.beq k' 8 = false from by
          cases q : Nat.beq k' 8
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true q) c]; simp [semT]
    rw [e, L]
    simp only [LFam.lvl]
    rw [show LFam.unZ 6 0 s t α β = 0 by rw [LFam.unZ]; split_ifs <;> rfl]
    show _ = _ * (_ + 1 * LFam.oP _ (r.bP k') s α β + 0 * LFam.oP _ (r.bP k') s α β
        + LFam.oQ _ (r.bR k') t α β - _ - _)
    simp only [fm, bP, bR]
    ring
  refine Psd_congr (fun x hx y hy => ?_) ((fm G).lvl_tail (k := k) (by norm_num) (A := r.bP)
      (B := r.bP) (C := r.bR) h)
  have z0 : (fm G).Z (fun _ _ _ _ => 0) k x y = 0 := by simp [LFam.Z]
  by_cases c : k = 8
  · subst c
    have m : min 8 r.K = 8 := by omega
    rw [m, if_pos rfl, if_pos (by norm_num), Z_Yn G hx hy, show 8 - r.K = 0 by omega]; ring
  · rw [if_neg (show ¬ min k r.K = 8 by omega), if_neg (by omega), z0]; ring

theorem KE_rgt' {w v : ℕ} {M : Mat} (hv : 1 ≤ v) (h : v ≤ w) (k : KF v M) :
    KE w (rgt v M) := fun x hx y hy n => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hv
  have p : ∀ x : ℕ, x%2^(m+1)%2 = x%2 := fun x => Nat.mod_mod_of_dvd _ ⟨2^m, by rw [pow_succ']⟩
  rw [rgt]; split_ifs with c
  · refine k _ (Nat.mod_lt _ (by positivity)) _ (Nat.mod_lt _ (by positivity)) ?_
    rw [p, p]; intro q
    refine n ⟨q, ?_⟩
    rw [show 2^w = 2^(m+1)*2^(w-(m+1)) by rw [← pow_add]; congr 1; omega, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, c]
  · rfl
theorem KF_lfts {w j : ℕ} (hj : 1 ≤ j) (M : Mat) : KF w (lfts j M) := fun x _ y _ n => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have p : ∀ x : ℕ, x%2^(m+1)%2 = x%2 := fun x => Nat.mod_mod_of_dvd _ ⟨2^m, by rw [pow_succ']⟩
  exact if_neg fun h => n (by rw [← p x, ← p y, h])
theorem KE_two (l : ℕ) (M : Mat) : KE (l+3) (lfts 2 (bl l M)) := fun x _ y _ n => by
  rw [lfts]; split_ifs with c
  · refine if_neg fun h => n ⟨by omega, ?_⟩
    have := h.2
    rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add,
      show 2+(l+1) = l+3 by ring] at this
  · rfl

/-- **The noise certificate of the odd chain.** -/
noncomputable def Good.cert (G : r.Good) :
    NoiseCert 4 r.K 9 13 2 r.ε 24 (r.νq/2^44) (r.dν/2^44) (r.c0/2^44) (r.c1/2^44) (r.c2/2^44) := by
  have D1 : (0:ℝ) < r.D := by exact_mod_cast G.D0
  have g1 := gn_eq G.D0
  have g2 := gd_eq (r := r)
  have K9 := G.K9
  have den : (0:ℝ) < 2^204*(r.D:ℝ)^2 := by positivity
  have de2 : (0:ℝ) < 2^88*(24*(r.D:ℝ)^2) := by positivity
  have w0 : ∀ s z, wd 4 s 0 z = s+2*z := fun s z => by rw [wd4]; ring
  have w6 : ∀ s z, wd 6 s 0 z = s+2*z := fun s z => by rw [wd]; ring
  exact {
    S := r.mS
    P := fun k => (fm G).P (tail (9/10) r.K r.bP k) k
    R := fun k => (fm G).Q (tail (9/10) r.K r.bR k) k
    CL := fun k => (fm G).Cf (fun s => tail (9/10) r.K r.bL k s 0) k
    CR := fun k => (fm G).Cf (fun s => tail (9/10) r.K r.bC k s 0) k
    SL := rgt 5 r.mL
    SR := lft r.mR
    Λl := fun x y => 1/24 * r.lL x y
    Λr := fun x y => 1/24 * r.lR x y
    wid := rfl
    hp := by norm_num
    hk := by norm_num
    bot := by
      simp only [tail_zero]
      refine Psd_wd (l := 4) (fun x hx y hy n => ?_) fun s hs t ht => ?_
      · rw [KE_bond (w := 6) _ (by norm_num) x hx y hy n, KE_one 6 x hx y hy n, show lft r.mS x y
            = 0 from KE_lft (KE_bl 4 _) x hx y hy n, show rgt (4+2) r.mS x y
            = 0 from KE_rgt (w := 6) (v := 5) (by norm_num) (KE_bl 4 _) x hx y hy n,
            KE_P _ _ x hx y hy n, KE_Q _ _ x hx y hy n]
        ring
      · refine (G.bot s hs t ht).pos den fun x hx y hy => ?_
        simp only [bBot, semT]
        push_cast
        have b := bn_sem (w := 320) (m := r.mm) (i := 3) (α := x) (β := y) (W := wd 4 s t) g1 wd_inj
            (by rw [wd_flip hs hx (by norm_num), wd_inj]) (Int.mul (p2 204) 24)
        rw [← add_assoc, b, id_sem', tSl_sem 64 63 44 r.S hs hx hy,
            tSr_sem (t := t) 64 63 44 r.S hs hx hy, bP_sem (by norm_num) (by norm_num) G.ten G.ends
            G.rows 80 79 12 (r.P 0) hs ht hx hy,
          bQ_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12 (r.R 0) hs ht hx hy, g2,
              one_wd]
        simp only [cm, cn, p2_eq, cq_eq, mS, fm]
        show _ = 2^204*(r.D:ℝ)^2 * (24 * _ + _ * _ + _ - _ - LFam.P _ (bk 21 80 79 12 (r.P 0)) 0 _ _
            - LFam.Q _ (bk 21 80 79 12 (r.R 0)) 0 _ _)
        push_cast; ring
    T := TN G
    tch := touch_TN G
    lev := fun k => lev_psd G k
    levL := fun k => by
      refine Psd_first (m := 4+2+k) (fun x hx y hy n => ?_) fun s hs => ?_
      · rw [KF_rgt (by omega) (KF_Cf _ _ _ _) x hx y hy n, KF_Q _ _ _ _ x hx y hy n,
            KF_Cf _ _ _ _ x hx y hy n]
        ring
      · have hk : min k r.K ≤ r.K := min_le_right _ _
        refine (fm G).lvL_tail (k := k) (by norm_num) (C := r.bL) (A := r.bR) hs ?_
        rw [nxt_eq hk]
        refine (G.lcl (min k r.K) (by omega) s hs).pos (den := (r.f (min k r.K) * 2^32)*2^12)
            (mul_pos (mul_pos (f_pos G.D0 _) (by positivity)) (by positivity)) fun α hα β hβ => ?_
        exact ltT_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12
            (D := r.f (min k r.K) * 2^32) (μ := r.μ (min k r.K)) (F_eq _) (by rw [g_eq]; ring) hα hβ
            hs
    levR := fun k => by
      have hk : min k r.K ≤ r.K := min_le_right _ _
      refine (fm G).lvR_tail (k := k) (by norm_num) (C := r.bC) (A := r.bP) fun s hs => ?_
      rw [nxt_eq hk]
      refine (G.lcr (min k r.K) (by omega) s hs).pos (den := (r.f (min k r.K) * 2^32)*2^12)
          (mul_pos (mul_pos (f_pos G.D0 _) (by positivity)) (by positivity)) fun α hα β hβ => ?_
      exact rtT_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12
          (D := r.f (min k r.K) * 2^32) (μ := r.μ (min k r.K)) (F_eq _) (by rw [g_eq]; ring) hα hβ
          hs
    meet := fun k hk => by
      refine Psd_congr (w := 4+2+k) (M :=
        fun x y => (9/10:ℝ)^(k-r.K) * ((fm G).Cf (fun s => r.bL r.K s 0) k x y
          + (fm G).Cf (fun s => r.bC r.K s 0) k x y)) (fun x hx y hy => ?_) (Psd_mul (by
        positivity) ?_)
      · rw [SmallW.tail_ge hk, SmallW.tail_ge hk, (fm G).Cf_mul ((9/10)^(k-r.K)) (r.bL r.K),
            (fm G).Cf_mul ((9/10)^(k-r.K)) (r.bC r.K)]
        ring
      · rw [show 4+2+k = (4+2+k-1)+1 by omega]
        refine Psd_first (fun x hx y hy n => ?_) fun s hs => ?_
        · rw [KF_Cf _ _ _ _ x hx y hy n, KF_Cf _ _ _ _ x hx y hy n]; ring
        · refine (fm G).meet_psd (k :=
            k) hs ((G.meet s hs).pos (den := 2^12) (by positivity) fun α hα β hβ => ?_)
          exact mtT_sem 80 79 12 hβ s
    sl := fun i hi j hj => by
      show 1/24 * ((iM 64 63 r.Λl i j : ℝ)/2^44) = 1/24 * ((iM 64 63 r.Λl j i : ℝ)/2^44)
      rw [G.sl i hi j hj]
    sr := fun i hi j hj => by
      show 1/24 * bl 2 _ i j = 1/24 * bl 2 _ j i
      congr 1
      rw [bl, bl]
      by_cases e : i%2 = j%2 ∧ i/2^(2+1) = j/2^(2+1)
      · have t2 : j/2^(2+1) < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_eq hj (by norm_num)
        rw [if_pos e, if_pos ⟨e.1.symm, e.2.symm⟩, e.1, e.2]
        show (_:ℝ)/_ = _/_
        rw [G.sr _ (by omega) _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))]
      · rw [if_neg e, if_neg fun h => e ⟨h.1.symm, h.2.symm⟩]
    kr' := fun u hu w hw ne => by
      show 1/24 * bl 2 _ u w = 0
      rw [bl, if_neg, mul_zero]
      intro e
      refine ne ?_
      have b : ∀ x, sgnb x 3 = if x/2^3%2 = 1 then -1 else 1 := fun x => by
        rw [sgnb, Nat.testBit_eq_decide_div_mod_eq]; by_cases c : x/2^3%2 = 1 <;> simp
      rw [b, b, show u/2^3 = w/2^3 from e.2]
    left := by
      simp only [tail_zero]
      refine Psd_first (m := 5) (fun x hx y hy n => ?_) fun s hs => ?_
      · rw [sum_eq_zero fun i _ => KF_bond _ 6 i x hx y hy n, show rgt 5 r.mL x y
            = 0 from KF_rgt (w := 6) (by norm_num) (KF_bl 3 5 _) x hx y hy n, show r.mS x y
            = 0 from KF_bl 4 6 _ x hx y hy n, KF_one 6 x hx y hy n, KF_Cf _ _ _ 6 x hx y hy n]
        ring
      · refine (G.left s hs).pos den fun x hx y hy => ?_
        have b := bns_sem (w := 320) (m := r.mm) (i := 1) (α := x) (β := y) (W := wd 4 s 0) g1
            wd_inj (Int.mul (p2 204) 24) 2 fun j h1 h2 => by
          rw [wd_flip hs hx (by omega), wd_inj]
        have i4 : ∀ f : ℕ → ℝ, ∑ i ∈ Icc 1 2, f i = ∑ l ∈ range 2, f (1+l) := fun f => by
          rw [show Icc 1 2 = Ico 1 3 by rfl, sum_Ico_eq_sum_range]
        simp only [cLeft, semT]
        push_cast
        rw [b, id_sem', tSr_sem' 64 63 44 r.S hs, tLL_ix (l := 3) 64 63 44 r.SL hs _ 0,
            bC_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12 (r.CL 0) hs hx hy, g2]
        simp only [i4, w0, cm, cn, p2_eq, cq_eq, mS, mL, fm]
        rw [show one x y = one (s+2*x) (s+2*y) from if_congr (by omega) rfl rfl]
        show _ = 2^204*(r.D:ℝ)^2 * (24 * _ + _ + _ + _ * _
            - LFam.Cf _ (fun s => ck 21 80 79 12 (r.CL 0) s 0) 0 _ _)
        push_cast; ring
    right := by
      simp only [tail_zero]
      refine Psd_first (m := 5) (fun x hx y hy n => ?_) fun s hs => ?_
      · rw [sum_eq_zero fun i _ => KF_bond _ 6 i x hx y hy n, KF_lft 6 _ x hx y hy n, show r.mS x y
            = 0 from KF_bl 4 6 _ x hx y hy n, KF_Cf _ _ _ 6 x hx y hy n]
        ring
      · refine (G.right s hs).pos den fun x hx y hy => ?_
        have b := bn_sem (w := 320) (m := r.mm) (i := 3) (α := x) (β := y) (W := wd 4 s 0) g1 wd_inj
            (by rw [wd_flip hs hx (by norm_num), wd_inj]) (Int.mul (p2 204) 24)
        simp only [cRight, semT]
        push_cast
        rw [← add_assoc, b, tR5_sem 64 63 44 r.SR hs hy, tSr_sem' 64 63 44 r.S hs,
            bC_sem (by norm_num) (by norm_num) G.ten G.ends G.rows 80 79 12 (r.CR 0) hs hx hy, g2]
        simp only [w0, cm, cn, p2_eq, cq_eq, mS, mR, fm]
        rw [show Icc (2+1) (4-1) = {3} from rfl, sum_singleton]
        show _ = 2^204*(r.D:ℝ)^2 * (24 * _ - _ - _ - LFam.Cf _
            (fun s => ck 21 80 79 12 (r.CR 0) s 0) 0 _ _)
        push_cast; ring
    softL := by
      have p : Psd 7 fun x y => 24 * ∑ i ∈ Icc 1 2, bond (1+r.ε) i x y + r.c1/2^44 * one x y
          + 24 * (2 * rgt 5 (sg1 fun x y => 1/24 * r.lL x y) x y -
          rgt 5 (lfts 2 (sq3 fun x y => 1/24 * r.lL x y)) x y) - lfts 2 r.mL x y := by
        refine Psd_wd (l := 4) (fun x hx y hy n => ?_) fun s hs t ht => ?_
        · rw [sum_eq_zero fun i hi => KE_bond (w := 6) _ (by have := mem_Icc.1 hi; omega) x hx y hy
              n, KE_one 6 x hx y hy n,
            KE_rgt' (w := 6) (v := 5) (by norm_num) (by norm_num) (KF_lfts (by norm_num) _) x hx y
                hy n, KE_rgt' (w := 6) (v := 5) (by norm_num) (by norm_num) (fun x hx y hy n => by
              rw [sg1, KF_lfts (w := 5) (by norm_num) _ x hx y hy n, mul_zero]) x hx y hy n,
                  show lfts 2 r.mL x y = 0 from KE_two 3 _ x hx y hy n]; ring
        · refine (G.softL s hs t ht).pos de2 fun x hx y hy => ?_
          have b := bns_sem (w := 320) (m := r.mm) (i := 1) (α := x) (β := y) (W := wd 4 s t) g1
              wd_inj (Int.mul (p2 88) 576) 2 fun j h1 h2 => by
            rw [wd_flip hs hx (by omega), wd_inj]
          have i4 : ∀ f : ℕ → ℝ, ∑ i ∈ Icc 1 2, f i = ∑ l ∈ range 2, f (1+l) := fun f => by
            rw [show Icc 1 2 = Ico 1 3 by rfl, sum_Ico_eq_sum_range]
          simp only [sLeft, semT]
          push_cast
          rw [b, id_sem', tG3_sem (t := t) 64 63 44 r.Λl hs hx hy,
              tM3_sem (t := t) 64 63 44 r.Λl G.yl hs hx hy, tS2_sem 64 63 44 r.SL hs hx hy, g2]
          simp only [i4, sg1_smul, sq3_smul, rgt_smul, cm, cn, p2_eq, cq_eq, mL, lL, one_wd]
          have s1 : rgt 5 (lfts 2 fun x y => (1/24:ℝ)^2 * sq3 (KitaevCut.Cert.mk 64 63 44 r.Λl) x y)
              (wd 4 s t x) (wd 4 s t y) = (1/24:ℝ)^2 * rgt 5
              (lfts 2 (sq3 (KitaevCut.Cert.mk 64 63 44 r.Λl))) (wd 4 s t x) (wd 4 s t y) := by
            rw [show (lfts 2 fun x y => (1/24:ℝ)^2 * sq3 (KitaevCut.Cert.mk 64 63 44 r.Λl) x y)
                = fun x y => (1/24:ℝ)^2 * lfts 2 (sq3 (KitaevCut.Cert.mk 64 63 44 r.Λl)) x y from
              funext fun x => funext fun y => lfts_smul _ _ _ x y, rgt_smul]
          rw [s1]
          push_cast; ring
      have q := Psd_rgt p 1
      refine Psd_congr (w := 8) (fun x hx y hy => ?_) q
      have e : ∀ M1 M2 M3 M4 M5 : Mat, ∀ u v : ℝ, rgt 7 (fun x y => 24 * ∑ i ∈ Icc 1 2,
          bond (1+r.ε) i x y + u * M2 x y + 24 * (2 * M3 x y - M4 x y) - M5 x y) x y =
          24 * ∑ i ∈ Icc 1 2, rgt 7 (bond (1+r.ε) i) x y + u * rgt 7 M2 x y
              + 24 * (2 * rgt 7 M3 x y - rgt 7 M4 x y) - rgt 7 M5 x y := by
        intros; simp only [rgt]; split_ifs
        · rfl
        · simp
      rw [e 0 _ _ _ _ _ 0, rgt_one, rgt_rgt (by norm_num), rgt_rgt (by norm_num),
          show rgt 7 (lfts 2 r.mL) x y = _ from rgt_lfts 2 5 _ x y,
        sum_congr rfl fun i hi => rgt_bond (1+r.ε) (by have := mem_Icc.1 hi; omega) x y]
    softR := by
      have p : Psd 8 fun x y => 24 * ∑ i ∈ Icc 3 6, bond (1+r.ε) i x y + (r.c2/2^44 - 24) * one x y
          + 24 * (2 * lfts 3 (LJ (3+1) fun x y => 1/24 * r.lR x y) x y -
          lfts 3 (L2 (3+1) (0+1) fun x y => 1/24 * r.lR x y) x y) + rgt 5 r.mR x y := by
        refine Psd_first (m := 7) (fun x hx y hy n => ?_) fun s hs => ?_
        · rw [sum_eq_zero fun i _ => KF_bond _ 8 i x hx y hy n, KF_one 8 x hx y hy n,
              KF_lfts (w := 8) (by norm_num) _ x hx y hy n,
              KF_lfts (w := 8) (by norm_num) _ x hx y hy n,
            show rgt 5 r.mR x y = 0 from KF_rgt (w := 8) (by norm_num) (KF_bl 3 5 _) x hx y hy
                n]; ring
        · refine (G.softR s hs).pos de2 fun x hx y hy => ?_
          have b := bns_sem (w := 320) (m := r.mm) (i := 3) (α := x) (β := y) (W := wd 6 s 0) g1
              wd_inj (Int.mul (p2 88) 576) 4 fun j h1 h2 => by
            rw [wd_flip hs hx (by omega), wd_inj]
          have i4 : ∀ f : ℕ → ℝ, ∑ i ∈ Icc 3 6, f i = ∑ l ∈ range 4, f (3+l) := fun f => by
            rw [show Icc 3 6 = Ico 3 7 by rfl, sum_Ico_eq_sum_range]
          simp only [sRight, semT]
          push_cast
          rw [b, id_sem', tRJ_sem 64 63 44 r.Λr hs hx hy, tRR_sem 64 63 44 r.Λr G.yr hs hx hy,
              tLL_ix (l := 3) 64 63 44 r.SR hs _ 0, g2]
          simp only [i4, w0, w6, LJ_smul, L2_smul, lfts_smul, cm, cn, cs, p2_eq, cq_eq, mR, lR]
          rw [show one x y = one (s+2*x) (s+2*y) from if_congr (by omega) rfl rfl]
          push_cast; ring
      have q := Psd_lfts p 1
      refine Psd_congr (w := 9) (fun x hx y hy => ?_) q
      have e : ∀ M2 M3 M4 M5 : Mat, ∀ u : ℝ, lfts 1 (fun x y => 24 * ∑ i ∈ Icc 3 6,
          bond (1+r.ε) i x y + u * M2 x y + 24 * (2 * M3 x y - M4 x y) + M5 x y) x y =
          24 * ∑ i ∈ Icc 3 6, lfts 1 (bond (1+r.ε) i) x y + u * lfts 1 M2 x y
              + 24 * (2 * lfts 1 M3 x y - lfts 1 M4 x y) + lfts 1 M5 x y := by
        intros; simp only [lfts]; split_ifs
        · rfl
        · simp
      have i5 : ∑ i ∈ Icc 3 6, bond (1+r.ε) (i+1) x y = ∑ i ∈ Icc 4 (4+3), bond (1+r.ε) i x y := by
        rw [show Icc 3 6 = Ico 3 7 by rfl, show Icc 4 (4+3) = Ico 4 8 by rfl, sum_Ico_eq_sum_range,
            sum_Ico_eq_sum_range]
        exact sum_congr rfl fun l _ => by rw [show 3+l+1 = 4+l by ring]
      rw [e, lft_one, lft_lfts, lft_lfts, lft_rgt, sum_congr rfl fun i hi =>
          lft_bond (1+r.ε) (by have := mem_Icc.1 hi; omega) x y, i5] }

end RawN
end Theory.KitaevGap.LCert
