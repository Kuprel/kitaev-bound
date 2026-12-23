import Kitaev.Gap.LComp
import Kitaev.Gap.Hard

/-! The certificate of the odd chain from small matrices. -/

set_option autoImplicit false
namespace Theory.KitaevGap.Window
open Finset KitaevCut.Window LFam
noncomputable section
variable {h d : ℕ} {I : Lab d}

/-- `v`: entry of the vector `z` at the empty word. -/
structure SmallW (F : LFam d (h+2) I) (K kc a b : ℕ) (e E d0 c c' lam v : ℝ) (dr : ℕ → ℝ) where
  lam0 : 0 ≤ lam
  kcK : kc ≤ K
  z : ℕ
  hz : z < 2*d
  v0 : v ≠ 0
  e0 : ∀ k, ∀ w < 2^(h+2+k), F.V k z w = if w = 0 then v else 0
  S : ℕ → Mat
  Λ : ℕ → Mat
  P : ℕ → ℕ → Blk
  R : ℕ → ℕ → Blk
  CL : ℕ → Blk
  CR : ℕ → Blk
  X : ℕ → Blk
  sΛ : ∀ q, ∀ u < 2^(h+1), ∀ w < 2^(h+1), Λ q u w = Λ q w u
  kΛ : ∀ q, Keep h (Λ q)
  flatB : Psd (h+2+1) fun x y => bond (1+e) h x y + d0 * one x y + lft (S 0) x y
      - rgt (h+2) (S 0) x y - F.P (P 0 0) 0 x y - F.Q (R 0 0) 0 x y
  flatL : ∀ k ≤ K, ∀ s < 2, ∀ t < 2, Pos (2*d) (F.lvl 1 0 1 (unZ z 0) (P 0 k) (P 0 k) (R 0 k)
      (nxt lam K (P 0) k) (nxt lam K (R 0) k) s t)
  segB : ∀ s < 2, ∀ σ < 2, Psd (h+2+1) fun x y =>
    (1 - ((s+σ:ℕ) * a - (if s+σ = 2 then (a:ℝ)-b else 0))/((a:ℝ)+b) + 1/((a:ℝ)+b)) * bond (1+e) h x
        y +
    1/((a:ℝ)+b) * (2 * LJ (h+1) (Λ (s+σ)) x y - L2 (h+1) 2 (Λ (s+σ)) x y) +
    ((if σ = 0 then d0 else dr s) - E/((a:ℝ)+b)) * one x y + lft (S (s+σ)) x y
        - rgt (h+2) (S (s+σ)) x y +
    1/(if s = 0 then (a:ℝ) else b) * (rgt (h+2) (S (s+1)) x y - rgt (h+2) (S s) x y)
        - F.P (P (s+σ) 0) 0 x y - F.Q (R (s+σ) 0) 0 x y
  segL : ∀ s < 2, ∀ σ < 2, ∀ k ≤ K, ∀ s' < 2, ∀ t < 2, Pos (2*d)
      (F.lvl (if σ = 0 then 1+1/(if s = 0 then (a:ℝ) else b) else 1-1/(if s = 0 then (a:ℝ) else b))
    (if σ = 0 then -(1/(if s = 0 then (a:ℝ) else b)) else 1/(if s = 0 then (a:ℝ) else b)) 1
        (unZ z (if k+1 = kc then E/((a:ℝ)+b)/v^2 else 0))
    (P (s+σ) k) (P (s+1-σ) k) (R (s+σ) k) (nxt lam K (P (s+σ)) k) (nxt lam K (R (s+σ)) k) s' t)
  left : Psd (h+1) (up0 fun x y => e^2 * one x y - 2*e * (if y = x ^^^ 2 then 1 else 0) +
    ∑ i ∈ Icc 1 (h-1), bond (1+e) i x y + S 0 x y - F.Cf (fun s => CL 0 s 0) 0 x y)
  levL : ∀ k ≤ K, ∀ q < 3, (q = 0 ∨ k = K) → Pos (2*d) (F.lvL (CL k) (R q k) (nxt lam K CL k) 0)
  right : Psd (h+2) fun x y => c * one x y - S 2 x y - F.Cf (fun s => CR 0 s 0) 0 x y
  levR : ∀ k ≤ K, ∀ s < 2, Pos (2*d) (F.lvR (CR k) (P 2 k) (nxt lam K CR k) s)
  meet : Pos d fun p q => CL K 0 0 p q + CR K 0 0 p q
  hard : Psd (h+1) (dn1 (h+1) fun x y => c' * one x y + last (1+e) h x y - S 0 x y
      - F.C1 (X 0 0 0) 0 x y)
  levX : ∀ k ≤ K, Pos (2*d) (F.lvX (X k) (P 0 k) (nxt lam K X k))
  short : ∀ k ≤ K, ∃ T : Mat, Pos d T ∧ ∀ p < d, ∀ q < d, I.ls (I.pf 0 p) = 1 →
      I.ls (I.pf 0 q) = 1 →
    T p q = CL k 0 0 p q + X k 0 0 (I.rl (I.pf 0 p)) (I.rl (I.pf 0 q))

namespace SmallW
variable {F : LFam d (h+2) I} {K kc a b : ℕ} {e E d0 c c' lam v : ℝ} {dr : ℕ → ℝ}

theorem tail_ge {A : ℕ → Blk} {k : ℕ} (hk : K ≤ k) :
    tail lam K A k = fun s t i j => lam^(k-K) * A K s t i j := by
  funext s t i j; rw [tail, min_eq_right hk]

/-- **The certificate of the odd chain.** -/
def ramp (C : SmallW F K kc a b e E d0 c c' lam v dr) : RampCert h K kc a b e E d0 c dr where
  S := C.S
  Λ := C.Λ
  P q k := F.P (tail lam K (C.P q) k) k
  R q k := F.Q (tail lam K (C.R q) k) k
  CL k := F.Cf (fun s => tail lam K C.CL k s 0) k
  CR k := F.Cf (fun s => tail lam K C.CR k s 0) k
  sΛ := C.sΛ
  kΛ := C.kΛ
  flatB := by simp only [tail_zero]; exact C.flatB
  flatL k := by
    refine Psd_congr (fun x hx y hy => ?_) (F.lvl_tail (k := k) C.lam0 (B := C.P 0)
        (C.flatL (min k K) (min_le_right _ _)))
    rw [F.Z_unit C.hz (C.e0 k) 0 hx hy]; ring
  segB s hs σ hσ := by simp only [tail_zero]; exact C.segB s hs σ hσ
  segL s hs σ hσ k := by
    refine Psd_congr (fun x hx y hy => ?_) (F.lvl_tail (k := k) C.lam0 (B := C.P (s+1-σ))
        (C.segL s hs σ hσ (min k K) (min_le_right _ _)))
    rw [F.Z_unit C.hz (C.e0 k) _ hx hy]
    have z1 : lam^(k-K) * ((if min k K + 1 = kc then E/((a:ℝ)+b)/v^2 else 0) * v^2 * zz x y)
        = if k+1 = kc then E/((a:ℝ)+b) * zz x y else 0 := by
      have := C.kcK
      have v2 : v^2 ≠ 0 := pow_ne_zero 2 C.v0
      by_cases c1 : k+1 = kc
      · rw [if_pos c1, min_eq_left (by omega), if_pos c1, Nat.sub_eq_zero_of_le (by omega),
            pow_zero, one_mul, div_mul_cancel₀ _ v2]
      · rw
            [if_neg c1,
            if_neg
            (by rcases le_total k K with c2 | c2 <;>
                simp only [c2, min_eq_left, min_eq_right] <;> omega)]
        ring
    rw [z1]
    rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl
    · simp only [if_true, add_zero, Nat.sub_zero]; ring
    · simp only [if_neg one_ne_zero, Nat.add_sub_cancel]; ring
  left := by simp only [tail_zero]; exact C.left
  levL k q hq hk := by
    have t := C.levL (min k K) (min_le_right _ _) q hq (hk.imp_right fun h => min_eq_right h)
    refine Psd_congr (fun x hx y hy => ?_) (F.lvL_tail (k := k) C.lam0 (C := C.CL) (A := C.R q)
        (by norm_num) t)
    simp only [up0, zero_add]
  right := by simp only [tail_zero]; exact C.right
  levR k := F.lvR_tail (k := k) C.lam0 (C := C.CR) (A := C.P 2)
      (C.levR (min k K) (min_le_right _ _))
  meet k hk := by
    have m := F.meet_psd (k := k) (C := C.CL K) (A := C.CR K) (s := 0) (by norm_num) C.meet
    have w : h+2+k-1 = h+1+k := by omega
    rw [w] at m
    refine Psd_congr (fun x hx y hy => ?_) (Psd_mul (pow_nonneg C.lam0 (k-K)) m)
    simp only [up0, zero_add]
    rw [tail_ge hk, tail_ge hk, F.Cf_mul (lam^(k-K)) (C.CL K), F.Cf_mul (lam^(k-K)) (C.CR K)]; ring

/-- The hard right end. -/
def hardC (C : SmallW F K kc a b e E d0 c c' lam v dr) : HardCert C.ramp c' where
  X k := F.C1 (tail lam K C.X k 0 0) k
  right := by simp only [tail_zero]; exact C.hard
  lev k := F.lvX_tail (k := k) C.lam0 (C := C.X) (A := C.P 0) (C.levX (min k K) (min_le_right _ _))
  short k := by
    obtain ⟨T, p, e⟩ := C.short (min k K) (min_le_right _ _)
    have m := F.short_psd (k := k) (C := C.CL (min k K)) (A := C.X (min k K)) (by omega) p e
    rw [Nat.add_sub_cancel] at m
    refine Psd_congr (fun x hx y hy => ?_) (Psd_mul (pow_nonneg C.lam0 (k-K)) m)
    simp only [ud]
    show F.Cf (fun s => tail lam K C.CL k s 0) k _ _ + F.C1 (tail lam K C.X k 0 0) k _ _ = _
    have e1 : F.Cf (fun s => tail lam K C.CL k s 0) k = F.Cf
        (fun s i j => lam^(k-K) * C.CL (min k K) s 0 i j) k := rfl
    have e2 : F.C1 (tail lam K C.X k 0 0) k = F.C1 (fun i j => lam^(k-K) * C.X (min k K) 0 0 i j) k
        := rfl
    rw [e1, e2, F.Cf_mul (lam^(k-K)) (C.CL (min k K)), F.C1_mul]; ring
end SmallW
end
end Theory.KitaevGap.Window
