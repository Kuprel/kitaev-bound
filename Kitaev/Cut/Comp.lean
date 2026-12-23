import Kitaev.Cut.Hard
import Kitaev.Cut.Frame

/-! The cut certificate from small matrices: every level is one inequality of size `4d`, every closing one of size `2d`. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section
variable {d h K kc a b : ℕ} {e E d0 c : ℝ} {dr : ℕ → ℝ}

/-- Zero from level `K` on. -/
def cut0 (K k : ℕ) (M : Mat) : Mat := if k < K then M else fun _ _ => 0
theorem cut0_lt {K k : ℕ} (h : k < K) (M : Mat) : cut0 K k M = M := if_pos h
theorem cut0_K (K : ℕ) (M : Mat) : cut0 K K M = fun _ _ => 0 := if_neg (lt_irrefl _)

/-- One entry. -/
def unit (i : ℕ) : Mat := fun α β => if α = i ∧ β = i then 1 else 0

namespace Fam
variable (F : Fam d (h+1))

/-- The family vector `z` is the empty word. -/
theorem LV_unit {z k : ℕ} (hz : z < d) (e0 : ∀ w < 2^(h+1+k), F.V k z w = if w = 0 then 1 else 0) {x y : ℕ}
    (hx : x < 2^(h+1+k+2)) (hy : y < 2^(h+1+k+2)) : F.LV (unit (2*z)) k x y = zz x y := by
  obtain ⟨tx, ex, wx, -, -⟩ := parts hx
  obtain ⟨ty, ey, wy, -, -⟩ := parts hy
  have q : ∀ x, x < 2^(h+1+k+2) → ∀ i < d, (x%2*(2*d)+(2*i+x/2/2^(h+1+k)) = 2*z ↔ i = z ∧ x%2 = 0 ∧ x/2/2^(h+1+k) = 0) := by
    intro x hx i hi
    have tx := (parts hx).1
    generalize x/2/2^(h+1+k) = T at *
    rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with s | s <;> rw [s]
    · constructor
      · intro H; refine ⟨?_, rfl, ?_⟩ <;> omega
      · rintro ⟨rfl, -, H⟩; rw [H]; omega
    · constructor
      · intro H; exfalso; omega
      · rintro ⟨-, H, -⟩; omega
  have w0 : ∀ x, x < 2^(h+1+k+2) → (x = 0 ↔ (x%2 = 0 ∧ x/2/2^(h+1+k) = 0) ∧ x/2%2^(h+1+k) = 0) := by
    intro x hx
    obtain ⟨-, ex, -, -, -⟩ := parts hx
    constructor
    · rintro rfl; simp
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [h2, h3] at ex; omega
  rw [LV, rd, sum_eq_single z, sum_eq_single z]
  · rw [unit, zz, e0 _ wx, e0 _ wy]
    by_cases c1 : x = 0
    · by_cases c2 : y = 0
      · subst c1 c2; simp
      · rw [if_neg (show ¬ (x = 0 ∧ y = 0) by tauto)]
        by_cases c3 : y/2%2^(h+1+k) = 0
        · rw [if_neg, zero_mul]
          rintro ⟨-, H⟩; exact c2 ((w0 y hy).2 ⟨((q y hy z hz).1 H).2, c3⟩)
        · rw [if_neg c3, mul_zero, mul_zero]
    · rw [if_neg (show ¬ (x = 0 ∧ y = 0) by tauto)]
      by_cases c3 : x/2%2^(h+1+k) = 0
      · rw [if_neg, zero_mul]
        rintro ⟨H, -⟩; exact c1 ((w0 x hx).2 ⟨((q x hx z hz).1 H).2, c3⟩)
      · rw [if_neg c3, zero_mul, mul_zero]
  · intro j hj hne
    rw [unit, if_neg, zero_mul]
    rintro ⟨-, H⟩; exact hne ((q y hy j (mem_range.1 hj)).1 H).1
  · intro hn; exact absurd (mem_range.2 hz) hn
  · intro i hi hne
    refine sum_eq_zero fun j _ => ?_
    rw [unit, if_neg, zero_mul]
    rintro ⟨H, -⟩; exact hne ((q x hx i (mem_range.1 hi)).1 H).1
  · intro hn; exact absurd (mem_range.2 hz) hn

/-- The empty word from one step to the next. -/
theorem zero_vec {z : ℕ} (hz : z < d) (b0 : ∀ w < 2^(h+1), F.V 0 z w = if w = 0 then 1 else 0)
    (hR : ∀ t < 2, ∀ o < d, F.R z t o = if t = 0 ∧ o = z then 1 else 0) : ∀ k, ∀ w < 2^(h+1+k), F.V k z w = if w = 0 then 1 else 0
  | 0, w, hw => b0 w hw
  | k+1, w, hw => by
    have p : 0 < 2^(h+1+k) := by positivity
    have t : w/2^(h+1+k) < 2 := by rw [Nat.div_lt_iff_lt_mul p, mul_comm, ← pow_succ]; exact hw
    have l := Nat.mod_lt w p
    conv_lhs => rw [← Nat.mod_add_div w (2^(h+1+k))]
    rw [F.hR k z hz _ l _ t, sum_eq_single z]
    · rw [hR _ t z hz, zero_vec hz b0 hR k _ l]
      have := Nat.mod_add_div w (2^(h+1+k))
      by_cases c0 : w = 0
      · subst c0; simp
      · rw [if_neg c0]
        by_cases c1 : w/2^(h+1+k) = 0
        · rw [c1, mul_zero, add_zero] at this
          rw [if_neg (show ¬ w%2^(h+1+k) = 0 by rwa [this]), mul_zero]
        · rw [if_neg (by tauto), zero_mul]
    · intro o ho hne; rw [hR _ t o (mem_range.1 ho), if_neg (by tauto), zero_mul]
    · intro hn; exact absurd (mem_range.2 hz) hn

/-- The matrix of one level: `u A + v B` on the left part, `C` on the right part, minus the next level. -/
def lvl (K k : ℕ) (u v w : ℝ) (A B C A' C' : Mat) (z : ℕ) : Mat := fun α β =>
  w * unit (2*z) α β + u * oR d A α β + v * oR d B α β + oL d C α β - (if k+1 < K then F.cR A' α β + F.cL C' α β else 0)

theorem lvl_psd {k z : ℕ} {u v w : ℝ} {A B C A' C' : Mat} (hz : z < d) (e0 : ∀ x < 2^(h+1+k), F.V k z x = if x = 0 then 1 else 0)
    (p : Pos (4*d) (F.lvl K k u v w A B C A' C' z)) : Psd (h+1+k+2) fun x y => w * zz x y + u * rgt (h+1+k+1) (F.PL A k) x y +
      v * rgt (h+1+k+1) (F.PL B k) x y + lft (F.QR C k) x y - cut0 K (k+1) (F.PL A' (k+1)) x y - cut0 K (k+1) (F.QR C' (k+1)) x y := by
  refine Psd_congr (fun x hx y hy => ?_) (F.level_psd (k := k) p)
  rw [← F.LV_unit hz e0 hx hy, F.rgt_PL _ hx hy, F.rgt_PL _ hx hy, F.lft_QR _ hx hy]
  by_cases c0 : k+1 < K
  · rw [cut0_lt c0, cut0_lt c0, F.PL_succ _ hx hy, F.QR_succ _ hx hy]
    simp only [LV, rd, lvl, if_pos c0, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · rw [cut0, if_neg c0, cut0, if_neg c0]
    simp only [LV, rd, lvl, if_neg c0, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    simp only [sub_zero]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- A closing on the left. -/
def lvL (K k : ℕ) (X C X' : Mat) : Mat := fun α β => pR X α β + C α β - (if k+1 < K then F.eR X' α β else 0)
/-- A closing on the right. -/
def lvR (K k : ℕ) (X A X' : Mat) : Mat := fun α β => pL d X α β + A α β - (if k+1 < K then F.eL X' α β else 0)

theorem lvL_psd {k : ℕ} {X C X' : Mat} (p : Pos (2*d) (F.lvL K k X C X')) :
    Psd (h+1+k+1) fun x y => rgt (h+1+k) (F.CF X k) x y + F.QR C k x y - cut0 K (k+1) (F.CF X' (k+1)) x y := by
  refine Psd_congr (fun x hx y hy => ?_) (F.QR_psd (k := k) p)
  rw [F.rgt_CF _ hx hy]
  by_cases c0 : k+1 < K
  · rw [cut0_lt c0, F.CF_succ_R _ hx hy]
    simp only [QR, rd, lvL, if_pos c0, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · rw [cut0, if_neg c0]
    simp only [QR, rd, lvL, if_neg c0, ← sum_add_distrib, sub_zero]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem lvR_psd {k : ℕ} {X A X' : Mat} (p : Pos (2*d) (F.lvR K k X A X')) :
    Psd (h+1+k+1) fun x y => lft (F.CF X k) x y + F.PL A k x y - cut0 K (k+1) (F.CF X' (k+1)) x y := by
  refine Psd_congr (fun x hx y hy => ?_) (F.PL_psd (k := k) p)
  rw [F.lft_CF]
  by_cases c0 : k+1 < K
  · rw [cut0_lt c0, F.CF_succ_L _ hx hy]
    simp only [PL, rd, lvR, if_pos c0, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · rw [cut0, if_neg c0]
    simp only [PL, rd, lvR, if_neg c0, ← sum_add_distrib, sub_zero]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem CF_psd {k : ℕ} {X Y : Mat} (p : Pos d fun i j => X i j + Y i j) : Psd (h+1+k) fun x y => F.CF X k x y + F.CF Y k x y := by
  refine Psd_congr (fun x hx y hy => ?_) (rd_psd (a := fun _ i => i) (v := fun i x => F.V k i x) (fun _ _ i hi => hi) p)
  simp only [CF, rd, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
end Fam

/-- The small matrices. `u s σ`, `v s σ`: `P` at the window before, from the two ends of piece `s`. -/
structure Small (F : Fam d (h+1)) (K kc a b : ℕ) (e E d0 c : ℝ) (dr : ℕ → ℝ) (c' : ℝ) where
  z : ℕ
  hz : z < d
  S : ℕ → Mat
  Λ : ℕ → Mat
  P : ℕ → ℕ → Mat
  R : ℕ → ℕ → Mat
  CL : ℕ → Mat
  CR : ℕ → Mat
  X : ℕ → Mat
  hK : 0 < K
  b0 : ∀ w < 2^(h+1), F.V 0 z w = if w = 0 then 1 else 0
  hR : ∀ t < 2, ∀ o < d, F.R z t o = if t = 0 ∧ o = z then 1 else 0
  sΛ : ∀ q, ∀ u < 2^h, ∀ w < 2^h, Λ q u w = Λ q w u
  flatB : Psd (h+2) fun x y => bond (1+e) h x y + d0 * one x y + lft (S 0) x y - rgt (h+1) (S 0) x y - F.PL (P 0 0) 0 x y - F.QR (R 0 0) 0 x y
  flatL : ∀ k < K, Pos (4*d) (F.lvl K k 1 0 0 (P 0 k) (P 0 k) (R 0 k) (P 0 (k+1)) (R 0 (k+1)) z)
  segB : ∀ s < 2, ∀ σ < 2, Psd (h+2) fun x y =>
    (1 - ((s+σ:ℕ) * a - (if s+σ = 2 then (a:ℝ)-b else 0))/((a:ℝ)+b) + 1/((a:ℝ)+b)) * bond (1+e) h x y +
    1/((a:ℝ)+b) * (2 * LJ h (Λ (s+σ)) x y - L2 h (Λ (s+σ)) x y) +
    ((if σ = 0 then d0 else dr s) - (1+E)/((a:ℝ)+b)) * one x y + lft (S (s+σ)) x y - rgt (h+1) (S (s+σ)) x y +
    1/(if s = 0 then (a:ℝ) else b) * (rgt (h+1) (S (s+1)) x y - rgt (h+1) (S s) x y) - F.PL (P (s+σ) 0) 0 x y - F.QR (R (s+σ) 0) 0 x y
  segL : ∀ s < 2, ∀ σ < 2, ∀ k < K, Pos (4*d) (F.lvl K k (1 + (if σ = 0 then 1 else -1)/(if s = 0 then (a:ℝ) else b))
    (-((if σ = 0 then 1 else -1)/(if s = 0 then (a:ℝ) else b))) (if k+1 = kc then E/((a:ℝ)+b) else 0)
    (P (s+σ) k) (P (s+1-σ) k) (R (s+σ) k) (P (s+σ) (k+1)) (R (s+σ) (k+1)) z)
  left : Psd (h+1) fun x y => (1+e^2) * one x y - 2*e * (if y = x ^^^ 3 then 1 else 0) +
    ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y + S 0 x y - F.CF (CL 0) 0 x y
  levL : ∀ k < K, Pos (2*d) (F.lvL K k (CL k) (R 0 k) (CL (k+1)))
  right : Psd (h+1) fun x y => c * one x y - S 2 x y - F.CF (CR 0) 0 x y
  levR : ∀ k < K, Pos (2*d) (F.lvR K k (CR k) (P 2 k) (CR (k+1)))
  hard : Psd (h+1) fun x y => c' * one x y + last (1+e) h x y - S 0 x y - F.CF (X 0) 0 x y
  levX : ∀ k < K, Pos (2*d) (F.lvR K k (X k) (P 0 k) (X (k+1)))
  short : ∀ k < K, Pos d fun i j => CL k i j + X k i j

namespace Small
variable {F : Fam d (h+1)} {c' : ℝ} (C : Small F K kc a b e E d0 c dr c')

def ramp : RampCert h K kc a b e E d0 c dr where
  S := C.S
  Λ := C.Λ
  P q k := cut0 K k (F.PL (C.P q k) k)
  R q k := cut0 K k (F.QR (C.R q k) k)
  CL k := cut0 K k (F.CF (C.CL k) k)
  CR k := cut0 K k (F.CF (C.CR k) k)
  sΛ := C.sΛ
  P0 _ := cut0_K _ _
  R0 _ := cut0_K _ _
  L0 := cut0_K _ _
  C0 := cut0_K _ _
  flatB := by rw [cut0_lt C.hK, cut0_lt C.hK]; exact C.flatB
  flatL k hk := by
    rw [cut0_lt hk, cut0_lt hk]
    refine Psd_congr' (F.lvl_psd C.hz (F.zero_vec C.hz C.b0 C.hR k) (C.flatL k hk)) fun x y => ?_
    ring
  segB s hs σ hσ := by rw [cut0_lt C.hK, cut0_lt C.hK]; exact C.segB s hs σ hσ
  segL s hs σ hσ k hk := by
    rw [cut0_lt hk, cut0_lt hk, cut0_lt hk, cut0_lt hk]
    refine Psd_congr' (F.lvl_psd C.hz (F.zero_vec C.hz C.b0 C.hR k) (C.segL s hs σ hσ k hk)) fun x y => ?_
    interval_cases σ
    · simp only [add_zero, if_true, Nat.sub_zero, ite_mul, zero_mul]; ring
    · simp only [one_ne_zero, if_false, Nat.add_sub_cancel, ite_mul, zero_mul]; ring
  left := by rw [cut0_lt C.hK]; exact C.left
  levL k hk := by rw [cut0_lt hk, cut0_lt hk]; exact F.lvL_psd (C.levL k hk)
  right := by rw [cut0_lt C.hK]; exact C.right
  levR k hk := by rw [cut0_lt hk, cut0_lt hk]; exact F.lvR_psd (C.levR k hk)

def hardC : HardCert C.ramp c' where
  X k := cut0 K k (F.CF (C.X k) k)
  X0 := cut0_K _ _
  right := by rw [cut0_lt C.hK]; exact C.hard
  lev k hk := by
    show Psd (h+1+k+1) fun x y => lft (cut0 K k (F.CF (C.X k) k)) x y + cut0 K k (F.PL (C.P 0 k) k) x y - _
    rw [cut0_lt hk, cut0_lt hk]; exact F.lvR_psd (C.levX k hk)
  short k hk := by
    show Psd (h+1+k) fun x y => cut0 K k (F.CF (C.CL k) k) x y + cut0 K k (F.CF (C.X k) k) x y
    rw [cut0_lt hk, cut0_lt hk]; exact F.CF_psd (C.short k hk)
end Small

end
end Theory.KitaevCut.Window
