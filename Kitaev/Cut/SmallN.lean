import Kitaev.Cut.Noise
import Kitaev.Cut.Touch

/-! The noise certificate from small matrices. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

/-- One level: the usual matrix plus `Z`. -/
theorem Fam.lvl_add {d h K k z : ℕ} (F : Fam d (h+1)) {Z A C A' C' : Mat} (p : Pos (4*d) fun α β => Z α β + F.lvl K k 1 0 0 A A C A' C' z α β) :
    Psd (h+1+k+2) fun x y => F.LV Z k x y + rgt (h+1+k+1) (F.PL A k) x y + lft (F.QR C k) x y - cut0 K (k+1) (F.PL A' (k+1)) x y -
      cut0 K (k+1) (F.QR C' (k+1)) x y := by
  refine Psd_congr (fun x hx y hy => ?_) (F.level_psd (k := k) p)
  rw [F.rgt_PL _ hx hy, F.lft_QR _ hx hy]
  by_cases c0 : k+1 < K
  · rw [cut0_lt c0, cut0_lt c0, F.PL_succ _ hx hy, F.QR_succ _ hx hy]
    simp only [Fam.LV, rd, Fam.lvl, if_pos c0, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · rw [cut0, if_neg c0, cut0, if_neg c0]
    simp only [Fam.LV, rd, Fam.lvl, if_neg c0, ← sum_add_distrib, sub_zero]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

structure SmallN {d h : ℕ} (F : Fam d (h+1)) (l q K kr r p : ℕ) (e C νq dν c0 c1 c2 : ℝ) where
  (z a : ℕ)
  hz : z < d
  ha : a < d
  hne : z ≠ a
  (S SL SR Λl Λr NN : Mat)
  (P R CL CR : ℕ → Mat)
  hl : h = l+q
  l3 : 3 ≤ l
  wid : h+kr = r+1
  hp : p+1 ≤ h
  hk : 1 ≤ kr ∧ kr ≤ K
  b0 : ∀ w < 2^(h+1), F.V 0 z w = if w = 0 then 1 else 0
  b1 : ∀ w < 2^(h+1), F.V 0 a w = if w = 1 then 1 else 0
  hR : ∀ i, i = z ∨ i = a → ∀ t < 2, ∀ o < d, F.R i t o = if t = 0 ∧ o = i then 1 else 0
  tch : ∀ x < 2^(h+1+(kr-1)+2), ∀ y < 2^(h+1+(kr-1)+2), touch (1+e) r x y ≤ F.LV NN (kr-1) x y
  bot : Psd (h+1+1) fun x y => C * bond (1+e) (p+1) x y + νq * one x y + lft S x y - rgt (h+1) S x y - F.PL (P 0) 0 x y - F.QR (R 0) 0 x y
  lev : ∀ k < K, Pos (4*d) fun α β => (if k+1 = kr then dν * Cert.dgM d z a α β - NN α β else 0) + F.lvl K k 1 0 0 (P k) (P k) (R k) (P (k+1)) (R (k+1)) z α β
  levL : ∀ k < K, Pos (2*d) (F.lvL K k (CL k) (R k) (CL (k+1)))
  levR : ∀ k < K, Pos (2*d) (F.lvR K k (CR k) (P k) (CR (k+1)))
  sl : ∀ i < 4, ∀ j < 4, Λl i j = Λl j i
  sr : ∀ i < 2^3, ∀ j < 2^3, Λr i j = Λr j i
  left : Psd (h+1) fun x y => C * ∑ i ∈ Icc 1 p, bond (1+e) i x y + S x y + rgt (l+1) SL x y + c0 * one x y - F.CF (CL 0) 0 x y
  right : Psd (h+1) fun x y => (C * ∑ i ∈ Icc (p+1) (h-1), bond (1+e) i x y - lfts q SR x y) - S x y - F.CF (CR 0) 0 x y
  softL : Psd (l+1+2) fun x y => C * ∑ i ∈ Icc 1 2, bond (1+e) i x y + c1 * one x y +
    C * (2 * rgt 4 (fun x y => sgnb x 0 * Lw Λl x y) x y - rgt 4 (fun x y => ∑ z ∈ range (2^4), Lw Λl z x * Lw Λl z y) x y) - lfts 2 SL x y
  softR : Psd (l+1+4) fun x y => C * ∑ i ∈ Icc l (l+3), bond (1+e) i x y + (c2-C) * one x y +
    C * (2 * lfts l (LJ 3 Λr) x y - lfts l (L2 3 Λr) x y) + rgt (l+1) SR x y

def SmallN.cert {d h l q K kr r p : ℕ} {F : Fam d (h+1)} {e C νq dν c0 c1 c2 : ℝ} (N : SmallN F l q K kr r p e C νq dν c0 c1 c2) :
    NoiseCert l q h K kr r p e C νq dν c0 c1 c2 where
  S := N.S
  SL := N.SL
  SR := N.SR
  Λl := N.Λl
  Λr := N.Λr
  P k := cut0 K k (F.PL (N.P k) k)
  R k := cut0 K k (F.QR (N.R k) k)
  CL k := cut0 K k (F.CF (N.CL k) k)
  CR k := cut0 K k (F.CF (N.CR k) k)
  hl := N.hl
  l3 := N.l3
  wid := N.wid
  hp := N.hp
  hk := N.hk
  P0 := cut0_K _ _
  R0 := cut0_K _ _
  L0 := cut0_K _ _
  C0 := cut0_K _ _
  bot := by
    have := N.hk
    rw [cut0_lt (by omega), cut0_lt (by omega)]; exact N.bot
  T := F.LV N.NN (kr-1)
  tch x hx y hy := by
    have := N.wid
    have := N.hk
    have e : h+1+(kr-1)+2 = r+3 := by omega
    exact N.tch x (by rw [e]; exact hx) y (by rw [e]; exact hy)
  lev k hk := by
    rw [cut0_lt hk, cut0_lt hk]
    refine Psd_congr (fun x hx y hy => ?_) (F.lvl_add (N.lev k hk))
    by_cases c : k+1 = kr
    · have w := N.wid
      have e1 := Cert.LV_dgM F N.hz N.ha N.hne (show h+1+k = r+1 by omega)
        (Cert.point_vec F N.hz (by positivity) N.b0 (N.hR _ (Or.inl rfl)) k) (Cert.point_vec F N.ha (Nat.one_lt_two_pow (by omega)) N.b1 (N.hR _ (Or.inr rfl)) k) hx hy
      have e2 : F.LV (fun α β => (if k+1 = kr then dν * Cert.dgM d N.z N.a α β - N.NN α β else 0)) k x y = dν * fullM r x y - F.LV N.NN (kr-1) x y := by
        rw [← e1, show kr-1 = k by omega]
        simp only [Fam.LV, rd, if_pos c, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [e2, if_pos c]
    · have e2 : F.LV (fun α β => (if k+1 = kr then dν * Cert.dgM d N.z N.a α β - N.NN α β else 0)) k x y = 0 := by
        simp only [Fam.LV, rd, if_neg c, zero_mul, sum_const_zero]
      rw [e2, if_neg c]
  levL k hk := by rw [cut0_lt hk, cut0_lt hk]; exact F.lvL_psd (N.levL k hk)
  levR k hk := by rw [cut0_lt hk, cut0_lt hk]; exact F.lvR_psd (N.levR k hk)
  sl := N.sl
  sr := N.sr
  left := by
    have := N.hk
    rw [cut0_lt (by omega)]; exact N.left
  right := by
    have := N.hk
    rw [cut0_lt (by omega)]; exact N.right
  softL := N.softL
  softR := N.softR

end
end Theory.KitaevCut.Window
