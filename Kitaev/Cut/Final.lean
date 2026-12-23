import Kitaev.Cut.BaseTab
import Kitaev.Cut.Top
import Kitaev.Cut.Link

/-! Assembly at a coupling `e`: eight levels of tables, the closed form above them, and all chain lengths. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut
open Finset hiding val ext
open Window Pack BaseTab
noncomputable section

/-- Noise constants of level `j`: `K0 + K1 * cell` and the coefficient of the energy. -/
def N0 (j : ℕ) : ℝ := 13/(800*2^j)^2*(800*2^j*((dnu:ℝ)/200 + nuq + 47/800*(nuq+dnu)) + cQ)
def N1 (j : ℕ) : ℝ := 13/(800*2^j)^2*(800*2^j*((dnu:ℝ)/200))
def Nγ (j : ℕ) : ℝ := 13/(800*2^j)^2*(CQ:ℝ)

/-- Everything the kernel checks for one level. -/
structure Lev (j : ℕ) (VC WR WC VR VC' : Code) (TL WL TR WR' a0 a1 b0 b1 : ℕ) : Prop where
  hL : 0 < WL
  hR : 0 < WR'
  vV : ∀ s < 200, Row 200 (VC s)
  vR : ∀ s < 200, Row 200 (WR s)
  vC : ∀ s < 200, Row 200 (WC s)
  vV' : ∀ s < 200, Row 200 (VR s)
  cap : ∀ m < 200, ∀ q < 200, dig (VR m) q ≤ 104857
  tW : ∀ p < 200, ∀ s < 200, turn WR WC p s = true
  tV : ∀ p < 200, ∀ s < 200, turn VR VC' p s = true
  hr : ∀ p < 200, ∀ s < 200, right (pk (fun _ => 1) 200) (pk (fun _ => 2^31) 200) TR WR' a0 a1 VC WC p s = true
  hl : ∀ p < 200, ∀ s < 200, left (pk (fun _ => 1) 200) (pk (fun _ => 2^31) 200) TL WL b0 b1 VC WR VR p s = true
  sa : a0 + a1*1000 < 2^36
  sb : b0 + b1*1000 < 2^36
  ka0 : 0.6866/((WR':ℝ)/800)^2 * (5/4*N0 j) ≤ a0/2^37
  ka1 : 0.6866/((WR':ℝ)/800)^2 * (N1 j/4) ≤ a1/2^37
  kb0 : ((1+0.6866/((WL:ℝ)/800)^2*(5/4)*Nγ j) * (1+0.6866/((WR':ℝ)/800)^2*(5/4)*Nγ j) - 1) * 0.3 +
    (1+0.6866/((WR':ℝ)/800)^2*(5/4)*Nγ j) * (0.6866/((WL:ℝ)/800)^2 * (5/4*N0 j)) ≤ b0/2^37
  kb1 : (1+0.6866/((WR':ℝ)/800)^2*(5/4)*Nγ j) * (0.6866/((WL:ℝ)/800)^2 * (N1 j/4)) ≤ b1/2^37

section
variable {s B M : ℕ} {e : ℝ} {he : 0 < e} (HN : HeldN e he)

/-- The table bound of level `j` for all neighbors. -/
def Tab (e : ℝ) (he : 0 < e) (s B M j : ℕ) (VC : Code) : Prop := ∀ k : ℤ,
  (chain (1+e) (by linarith) M).Low fun x => val (dig (VC (cell 200 (con s B j (k+1) x))) (cell 200 (con s B j k x)))

include HN in
theorem level_step (hs : 4 ≤ s) (hM : s+847*B+16 = M) {j : ℕ} {VC WR WC VR VC' : Code} {TL WL TR WR' a0 a1 b0 b1 : ℕ}
    (L : Lev j VC WR WC VR VC' TL WL TR WR' a0 a1 b0 b1) (h : Tab e he s B M j VC) : Tab e he s B M (j+1) VC' := by
  intro k
  have nn : ∀ m : ℤ, (chain (1+e) (by linarith) M).Noise ((chain (1+e) (by linarith) M).var fun x => con s B j m x)
      (fun x => N0 j + N1 j * cell 200 (con s B j m x)) (Nγ j) := fun m φ hφ => by
    have := HN.nC hs hM j m φ hφ
    refine this.trans (add_le_add (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) le_rfl)
    have c := le_cell (N := 200) (by norm_num) (con_mem (s := s) (B := B) j m x).2
    push_cast at c
    simp only [κκ, N0, N1]
    have d := mul_le_mul_of_nonneg_left c dnu0
    have p : (0:ℝ) ≤ 13/(800*2^j)^2*(800*2^j) := by positivity
    have := mul_le_mul_of_nonneg_left (show (dnu:ℝ)*con s B j m x ≤ dnu/200 + dnu/200*cell 200 (con s B j m x) by linarith) p
    linarith
  have r := Pack.level (chain (1+e) (by linarith) M) (chain_pos he)
    (l₁ := fun x => con s B j (2*k) x) (l₂ := fun x => con s B j (2*k+1) x) (r₁ := fun x => con s B j (2*k+2) x) (r₂ := fun x => con s B j (2*k+3) x)
    (fun y hy x => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> exact con_mem _ _ _)
    (fun i x => two_con (by omega) M i j (by omega) x) (fun i x => two_con (by omega) M i j (by omega) x)
    (K0 := N0 j) (K1 := N1 j) (γ := Nγ j) (mul_nonneg (by positivity) CQ0) L.hL L.hR
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> exact nn _)
    L.vV L.vR L.vC L.vV' L.cap L.tW L.hr L.hl L.sa L.sb L.ka0 L.ka1 L.kb0 L.kb1
    (h (2*k)) (by have := h (2*k+2); rwa [show 2*k+2+1 = 2*k+3 by ring] at this) (by have := h (2*k+1); rwa [show 2*k+1+1 = 2*k+2 by ring] at this)
  intro ψ hψ
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (r ψ hψ)
  beta_reduce
  have eL : con s B (j+1) k x = (con s B j (2*k) x + con s B j (2*k+1) x)/2 := rfl
  have eR : con s B (j+1) (k+1) x = (con s B j (2*k+2) x + con s B j (2*k+3) x)/2 := by
    show (con s B j (2*(k+1)) x + con s B j (2*(k+1)+1) x)/2 = _
    rw [show 2*(k+1) = 2*k+2 by ring, show 2*k+2+1 = 2*k+3 by ring]
  rw [eL, eR]
  have t : dig (VR (cell 200 ((con s B j (2*k) x + con s B j (2*k+1) x)/2))) (cell 200 ((con s B j (2*k+2) x + con s B j (2*k+3) x)/2)) =
      dig (VC' (cell 200 ((con s B j (2*k+2) x + con s B j (2*k+3) x)/2))) (cell 200 ((con s B j (2*k) x + con s B j (2*k+1) x)/2)) :=
    Nat.eq_of_beq_eq_true (L.tV _ (cell_lt (by norm_num) _) _ (cell_lt (by norm_num) _))
  rw [t]
end

/-- The last table lies above the closed form `c - 4 φ(3/10 - L) - 4 φ(R - 3/10)`, `c = m / 2^17`. -/
def fitOK (VC : Code) (m p q : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.add m 65536) 10000) (Nat.add (Nat.mul (dig (VC q) p) 10000)
    (Nat.mul 131072 (Nat.add (Nat.mul (Nat.sub 59 p) (Nat.sub 59 p)) (Nat.mul (Nat.sub q 60) (Nat.sub q 60)))))

theorem fit_sound {VC : Code} {m p q : ℕ} (h : fitOK VC m p q = true) {L R : ℝ} (hL : 200*L ≤ p+1) (hR : (q:ℝ) ≤ 200*R) :
    (m:ℝ)/131072 - 4*(Tail.φ (3/10 - L) + Tail.φ (R - 3/10)) ≤ val (dig (VC q) p) := by
  have h : (m+65536)*10000 ≤ dig (VC q) p*10000 + 131072*((59-p)*(59-p) + (q-60)*(q-60)) := Nat.le_of_ble_eq_true h
  have h : ((m:ℝ)+65536)*10000 ≤ (dig (VC q) p:ℝ)*10000 + 131072*(((59-p : ℕ):ℝ)*((59-p : ℕ):ℝ) + ((q-60 : ℕ):ℝ)*((q-60 : ℕ):ℝ)) := by exact_mod_cast h
  have a : ((59-p : ℕ):ℝ)^2/40000 ≤ Tail.φ (3/10 - L) := by
    rcases Nat.lt_or_ge p 59 with c | c
    · have : ((59-p : ℕ):ℝ) = 59-p := by rw [Nat.cast_sub (by omega)]; norm_num
      have p0 : (0:ℝ) ≤ ((59-p : ℕ):ℝ) := Nat.cast_nonneg _
      rw [Tail.φ_pos (by linarith)]
      have := pow_le_pow_left₀ (show 0 ≤ ((59-p : ℕ):ℝ)/200 by positivity) (show ((59-p : ℕ):ℝ)/200 ≤ 3/10 - L by linarith) 2
      refine le_trans (le_of_eq ?_) this; ring
    · rw [show 59-p = 0 by omega]; simpa using Tail.φ_nonneg _
  have b : ((q-60 : ℕ):ℝ)^2/40000 ≤ Tail.φ (R - 3/10) := by
    rcases Nat.lt_or_ge 60 q with c | c
    · have : ((q-60 : ℕ):ℝ) = q-60 := by rw [Nat.cast_sub (by omega)]; norm_num
      have p0 : (0:ℝ) ≤ ((q-60 : ℕ):ℝ) := Nat.cast_nonneg _
      rw [Tail.φ_pos (by linarith)]
      have := pow_le_pow_left₀ (show 0 ≤ ((q-60 : ℕ):ℝ)/200 by positivity) (show ((q-60 : ℕ):ℝ)/200 ≤ R - 3/10 by linarith) 2
      refine le_trans (le_of_eq ?_) this; ring
    · rw [show q-60 = 0 by omega]; simpa using Tail.φ_nonneg _
  rw [val]
  linarith

/-- **The square of the signed charge is at least `1/1000` at every size**, from what the certificates
give and the tables. -/
theorem chain_lower {e E w₁ w₂ d0 : ℝ} (he : 0 < e) (h1 : e ≤ 31/500) (HW : HeldW e E w₁ w₂ d0) (HN : HeldN e he)
    {V0 V8 : Code} (base : ∀ s B M : ℕ, 35 ≤ s → s ≤ 881 → 1 ≤ B → s+847*B+16 = M → Tab e he s B M 0 V0)
    (up : ∀ s B M : ℕ, 4 ≤ s → s+847*B+16 = M → Tab e he s B M 0 V0 → Tab e he s B M 8 V8)
    {m : ℕ} (hm : 3600 ≤ m) (hm' : m ≤ 4000) (fit : ∀ p < 200, ∀ q < 200, fitOK V8 m p q = true)
    (n : ℕ) (v : Cube n → ℝ) : 1/1000 * (v ⬝ᵥ v) ≤ KitaevCut.q (D e n) v := by
  refine low_of_chain he (fun ψ hψ => ?_) v
  have S0 : 0 ≤ ∑ x, ψ x^2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases Nat.lt_or_ge n 6 with h6 | h6
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ S0) (tiny he (by linarith) ψ)
    have : (n:ℝ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
    nlinarith
  rcases Nat.lt_or_ge 1000 n with h7 | h7
  · obtain ⟨B, s, hs, hs', hB, hM⟩ : ∃ B s : ℕ, 35 ≤ s ∧ s ≤ 881 ∧ 1 ≤ B ∧ s+847*B+16 = n := ⟨(n-51)/847, n-16-847*((n-51)/847), by omega, by omega, by omega, by omega⟩
    have T := up s B n (by omega) hM (base s B n hs hs' hB hM)
    have m0 : (3600:ℝ) ≤ m := by exact_mod_cast hm
    have m1 : (m:ℝ) ≤ 4000 := by exact_mod_cast hm'
    have pi2 : Real.pi^2 ≤ 9.8697 := by
      have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
      refine this.trans (by norm_num)
    have K8 : κκ nuq dnu cQ 8 1 ≤ 1/172000 := by
      rw [κκ]; simp only [nuq, dnu, cQ, c12]; norm_num
    have K8' : 0 ≤ κκ (nuq:ℝ) dnu cQ 8 1 := by
      have := nuq0; have := dnu0; have := cQ0; rw [κκ]; positivity
    have C8 : 13/(800*2^8)^2*(CQ:ℝ)*((m:ℝ)/131072) ≤ 1/4000000000 := by
      have : 13/(800*2^8)^2*(CQ:ℝ) ≤ 1/130000000 := by simp only [CQ]; norm_num
      have := mul_le_mul this (show (m:ℝ)/131072 ≤ 4000/131072 by linarith) (by positivity) (by norm_num)
      refine this.trans (by norm_num)
    have C8' : 0 ≤ 13/(800*2^8)^2*(CQ:ℝ)*((m:ℝ)/131072) := by have := CQ0; positivity
    have t := tail (s := s) (B := B) (M := n) he CQ0 nuq0 dnu0 cQ0 (fun j i => HN.nC (by omega) hM j i) (by omega)
      (c := (m:ℝ)/131072) (μ := 4) (t := 3/10) (om := 1/260) (a := 1/200) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by
        have h1 : 4*(Real.pi^2/64*(1/260)) ≤ 4*(9.8697/64*(1/260)) := by linarith
        have h2 : 5/2*(Real.pi^2/(16*(1/260)))*(κκ nuq dnu cQ 8 1 + 13/(800*2^8)^2*(CQ:ℝ)*((m:ℝ)/131072)) ≤
            5/2*(9.8697/(16*(1/260)))*(1/172000+1/4000000000) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right pi2 (by norm_num)) (by norm_num)) (add_le_add K8 C8) (add_nonneg K8' C8') (by norm_num)
        refine (add_le_add h1 h2).trans (by norm_num))
      (fun k φ hφ => by
        refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (T k φ hφ)
        have a := con_mem (s := s) (B := B) 8 k x
        have b := con_mem (s := s) (B := B) 8 (k+1) x
        have a1 := le_cell (N := 200) (by norm_num) a.2
        have b1 := cell_le (N := 200) b.1
        push_cast at a1 b1
        exact fit_sound (fit _ (cell_lt (by norm_num) _) _ (cell_lt (by norm_num) _)) a1 b1)
    have r := top (by linarith) (by norm_num) (by norm_num) (by norm_num) t ψ hψ
    rw [mul_sum]
    refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) r
    linarith
  · have := HW.short h6 h7 (ext ψ)
    rw [E_ext, sum_ext']
    exact this

end
end Theory.KitaevCut
