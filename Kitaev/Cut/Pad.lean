import Kitaev.Cut.MixN

/-! A certificate may be read as one with more levels: the new levels are zero. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

/-- `A k` up to level `K`, zero above. -/
def upto (K : ℕ) (A : ℕ → Mat) (k : ℕ) : Mat := if k ≤ K then A k else fun _ _ => 0

theorem upto_le {K k : ℕ} (A : ℕ → Mat) (h : k ≤ K) : upto K A k = A k := if_pos h
theorem upto_ge {K k : ℕ} {A : ℕ → Mat} (h0 : A K = fun _ _ => 0) (h : K ≤ k) : upto K A k = fun _ _ => 0 := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · rw [upto_le _ le_rfl, h0]
  · exact if_neg (by omega)

theorem Psd_zero {w : ℕ} {M : Mat} (h : ∀ x y, M x y = 0) : Psd w M := fun f => by simp [h]
theorem rgt_zero (w x y : ℕ) : rgt w (fun _ _ => 0) x y = 0 := by simp [rgt]
theorem lft_zero (x y : ℕ) : lft (fun _ _ => 0) x y = 0 := by simp [lft]

variable {h K kc a b : ℕ} {e E d0 c : ℝ} {dr : ℕ → ℝ}

def RampCert.pad (C : RampCert h K kc a b e E d0 c dr) (hkc : kc ≤ K) {K' : ℕ} (hK : K ≤ K') : RampCert h K' kc a b e E d0 c dr where
  S := C.S
  Λ := C.Λ
  P q := upto K (C.P q)
  R q := upto K (C.R q)
  CL := upto K C.CL
  CR := upto K C.CR
  sΛ := C.sΛ
  P0 q := upto_ge (C.P0 q) hK
  R0 q := upto_ge (C.R0 q) hK
  L0 := upto_ge C.L0 hK
  C0 := upto_ge C.C0 hK
  flatB := by rw [upto_le _ (Nat.zero_le _), upto_le _ (Nat.zero_le _)]; exact C.flatB
  flatL k _ := by
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i, upto_le _ i]; exact C.flatL k i
    · have j : K ≤ k+1 := by omega
      rw [upto_ge (C.P0 _) i, upto_ge (C.R0 _) i, upto_ge (C.P0 _) j, upto_ge (C.R0 _) j]
      exact Psd_zero fun x y => by rw [rgt_zero, lft_zero]; ring
  segB s hs σ hσ := by rw [upto_le _ (Nat.zero_le _), upto_le _ (Nat.zero_le _)]; exact C.segB s hs σ hσ
  segL s hs σ hσ k _ := by
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i.le, upto_le _ i.le, upto_le _ i, upto_le _ i]; exact C.segL s hs σ hσ k i
    · have j : K ≤ k+1 := by omega
      rw [upto_ge (C.P0 _) i, upto_ge (C.P0 _) i, upto_ge (C.P0 _) i, upto_ge (C.R0 _) i, upto_ge (C.P0 _) j, upto_ge (C.R0 _) j]
      exact Psd_zero fun x y => by rw [rgt_zero, lft_zero, if_neg (by omega)]; ring
  left := by rw [upto_le _ (Nat.zero_le _)]; exact C.left
  levL k _ := by
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i]; exact C.levL k i
    · rw [upto_ge C.L0 i, upto_ge (C.R0 _) i, upto_ge C.L0 (by omega : K ≤ k+1)]
      exact Psd_zero fun x y => by rw [rgt_zero]; ring
  right := by rw [upto_le _ (Nat.zero_le _)]; exact C.right
  levR k _ := by
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i]; exact C.levR k i
    · rw [upto_ge C.C0 i, upto_ge (C.P0 _) i, upto_ge C.C0 (by omega : K ≤ k+1)]
      exact Psd_zero fun x y => by rw [lft_zero]; ring

def HardCert.pad {C : RampCert h K kc a b e E d0 c dr} {c' : ℝ} (X : HardCert C c') (hkc : kc ≤ K) {K' : ℕ} (hK : K ≤ K') : HardCert (C.pad hkc hK) c' where
  X := upto K X.X
  X0 := upto_ge X.X0 hK
  right := by rw [upto_le _ (Nat.zero_le _)]; exact X.right
  lev k _ := by
    show Psd (h+1+k+1) fun x y => lft (upto K X.X k) x y + upto K (C.P 0) k x y - upto K X.X (k+1) x y
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i]; exact X.lev k i
    · rw [upto_ge X.X0 i, upto_ge (C.P0 _) i, upto_ge X.X0 (by omega : K ≤ k+1)]
      exact Psd_zero fun x y => by rw [lft_zero]; ring
  short k _ := by
    show Psd (h+1+k) fun x y => upto K C.CL k x y + upto K X.X k x y
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le]; exact X.short k i
    · rw [upto_ge C.L0 i, upto_ge X.X0 i]
      exact Psd_zero fun x y => by ring

def NoiseCert.pad {l q kr r p : ℕ} {C νq dν c0 c1 c2 : ℝ} (N : NoiseCert l q h K kr r p e C νq dν c0 c1 c2) {K' : ℕ} (hK : K ≤ K') :
    NoiseCert l q h K' kr r p e C νq dν c0 c1 c2 where
  S := N.S
  P := upto K N.P
  R := upto K N.R
  CL := upto K N.CL
  CR := upto K N.CR
  SL := N.SL
  SR := N.SR
  Λl := N.Λl
  Λr := N.Λr
  hl := N.hl
  l3 := N.l3
  wid := N.wid
  hp := N.hp
  hk := ⟨N.hk.1, N.hk.2.trans hK⟩
  P0 := upto_ge N.P0 hK
  R0 := upto_ge N.R0 hK
  L0 := upto_ge N.L0 hK
  C0 := upto_ge N.C0 hK
  bot := by rw [upto_le _ (Nat.zero_le _), upto_le _ (Nat.zero_le _)]; exact N.bot
  T := N.T
  tch := N.tch
  lev k _ := by
    have := N.hk
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i, upto_le _ i]; exact N.lev k i
    · have j : K ≤ k+1 := by omega
      rw [upto_ge N.P0 i, upto_ge N.R0 i, upto_ge N.P0 j, upto_ge N.R0 j]
      exact Psd_zero fun x y => by rw [rgt_zero, lft_zero, if_neg (by omega)]; ring
  levL k _ := by
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i]; exact N.levL k i
    · rw [upto_ge N.L0 i, upto_ge N.R0 i, upto_ge N.L0 (by omega : K ≤ k+1)]
      exact Psd_zero fun x y => by rw [rgt_zero]; ring
  levR k _ := by
    rcases Nat.lt_or_ge k K with i | i
    · rw [upto_le _ i.le, upto_le _ i.le, upto_le _ i]; exact N.levR k i
    · rw [upto_ge N.C0 i, upto_ge N.P0 i, upto_ge N.C0 (by omega : K ≤ k+1)]
      exact Psd_zero fun x y => by rw [lft_zero]; ring
  sl := N.sl
  sr := N.sr
  left := by rw [upto_le _ (Nat.zero_le _)]; exact N.left
  right := by rw [upto_le _ (Nat.zero_le _)]; exact N.right
  softL := N.softL
  softR := N.softR

end
end Theory.KitaevCut.Window
