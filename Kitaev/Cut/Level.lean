import Kitaev.Cut.PackSound

/-! One level of the recursion from a successful packed test. Cells have width `1/200`. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Pack
open Finset

theorem top_clip {W4 P M : ℕ} {z : ℝ} (hW : 0 < W4) (h : (P:ℝ) - M = W4 + 800*z) :
    top W4 (P-M) ≤ 2*W4 ∧ ((top W4 (P-M) : ℕ):ℝ)/W4 - 1 = clip (z/(W4/800)) := by
  have Wp : (0:ℝ) < W4 := by exact_mod_cast hW
  have e : z/(W4/800) = ((P:ℝ)-M)/W4 - 1 := by rw [h]; field_simp; ring
  rw [e]
  have t : top W4 (P-M) = cond (Nat.ble (P-M) (2*W4)) (P-M) (2*W4) := rfl
  rw [t]
  cases k : Nat.ble (P-M) (2*W4) with
  | true =>
    have k := Nat.le_of_ble_eq_true k
    refine ⟨k, ?_⟩
    rw [cond_true]
    rcases le_total M P with hm | hm
    · rw [Nat.cast_sub hm, clip]
      have k : (P:ℝ) - M ≤ 2*W4 := by rw [← Nat.cast_sub hm]; exact_mod_cast k
      have m : (M:ℝ) ≤ P := by exact_mod_cast hm
      have a : ((P:ℝ)-M)/W4 ≤ 2 := by rw [div_le_iff₀ Wp]; exact k
      have b : 0 ≤ ((P:ℝ)-M)/W4 := div_nonneg (by linarith) Wp.le
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [Nat.sub_eq_zero_of_le hm, clip]
      have m : (P:ℝ) ≤ M := by exact_mod_cast hm
      have b : ((P:ℝ)-M)/W4 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) Wp.le
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]; simp
  | false =>
    have k : ¬ P-M ≤ 2*W4 := fun c => by rw [Nat.ble_eq_true_of_le c] at k; cases k
    refine ⟨le_rfl, ?_⟩
    rw [cond_false, clip]
    have m : (2*W4 + M : ℕ) ≤ P := by omega
    have m : (2*W4 + M : ℝ) ≤ P := by exact_mod_cast m
    have a : 2 ≤ ((P:ℝ)-M)/W4 := by rw [le_div_iff₀ Wp]; linarith
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    push_cast; field_simp; norm_num

theorem trunc (a b : ℕ) : ((a - b : ℕ):ℝ) = max ((a:ℝ)-b) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left]; have : (b:ℝ) ≤ a := by exact_mod_cast h
    linarith
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right]; · simp
    have : (a:ℝ) ≤ b := by exact_mod_cast h
    linarith

theorem max4 (x : ℝ) : 800 * max (x/800) 0 = max x 0 := by
  rw [mul_max_of_nonneg _ _ (by norm_num)]; congr 1 <;> ring

variable {T W4 : ℕ}

theorem sq_L (hW : 0 < W4) (p s : ℕ) :
    (lo W4 (bLlo T W4 p s) : ℝ)/4096 ≤ sq (W4/800) (Tail.crd ((T:ℝ)/400-p/200) ((T:ℝ)/400-(s+1)/200)) ∧
    sq (W4/800) (Tail.crd ((T:ℝ)/400-(p+1)/200) ((T:ℝ)/400-s/200)) ≤ (hi W4 (bLhi T W4 p s) : ℝ)/4096 := by
  have h1 := top_clip (P := W4+2*T) (M := 4*s+4+(2*T-(2*(p+s)+2)))
    (z := Tail.crd ((T:ℝ)/400-p/200) ((T:ℝ)/400-(s+1)/200)) hW (by
      rw [Tail.crd, show ((T:ℝ)/400-p/200+((T:ℝ)/400-(s+1)/200))/2 = (2*T-(2*(p+s)+2))/800 by ring, mul_sub, max4]
      push_cast [trunc]; ring)
  have h2 := top_clip (P := W4+2*T) (M := 4*s+(2*T-(2*(p+s)+2)))
    (z := Tail.crd ((T:ℝ)/400-(p+1)/200) ((T:ℝ)/400-s/200)) hW (by
      rw [Tail.crd, show ((T:ℝ)/400-(p+1)/200+((T:ℝ)/400-s/200))/2 = (2*T-(2*(p+s)+2))/800 by ring, mul_sub, max4]
      push_cast [trunc]; ring)
  constructor
  · rw [sq, ← h1.2]; exact lo_le hW h1.1
  · rw [sq, ← h2.2]; exact le_hi hW h2.1

theorem sq_R (hW : 0 < W4) (p s : ℕ) :
    (lo W4 (bRlo T W4 p s) : ℝ)/4096 ≤ sq (W4/800) (Tail.crd (((s:ℝ)+1)/200-T/400) ((p:ℝ)/200-T/400)) ∧
    sq (W4/800) (Tail.crd ((s:ℝ)/200-T/400) (((p:ℝ)+1)/200-T/400)) ≤ (hi W4 (bRhi T W4 p s) : ℝ)/4096 := by
  have h1 := top_clip (P := W4+4*p) (M := 2*T+(2*(p+s)+2-2*T))
    (z := Tail.crd (((s:ℝ)+1)/200-T/400) ((p:ℝ)/200-T/400)) hW (by
      rw [Tail.crd, show (((s:ℝ)+1)/200-T/400+((p:ℝ)/200-T/400))/2 = (2*(p+s)+2-2*T)/800 by ring, mul_sub, max4]
      push_cast [trunc]; ring)
  have h2 := top_clip (P := W4+(4*p+4)) (M := 2*T+(2*(p+s)+2-2*T))
    (z := Tail.crd ((s:ℝ)/200-T/400) (((p:ℝ)+1)/200-T/400)) hW (by
      rw [Tail.crd, show ((s:ℝ)/200-T/400+(((p:ℝ)+1)/200-T/400))/2 = (2*(p+s)+2-2*T)/800 by ring, mul_sub, max4]
      push_cast [trunc]; ring)
  constructor
  · rw [sq, ← h1.2]; exact lo_le hW h1.1
  · rw [sq, ← h2.2]; exact le_hi hW h2.1

theorem top_le (W4 b : ℕ) : top W4 b ≤ 2*W4 := by
  have t : top W4 b = cond (Nat.ble b (2*W4)) b (2*W4) := rfl
  rw [t]
  cases k : Nat.ble b (2*W4) with
  | true => exact Nat.le_of_ble_eq_true k
  | false => exact le_rfl

theorem cond_split {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by
  cases a <;> simp_all

theorem pair_sound {ones HO I a c l h p s : ℕ} {O : Code} (t : cellpair ones HO O I a c l h p s = true)
    {m : ℕ} (hm : m < 200) (k : m = (p+s)/2 ∨ m = (p+s+1)/2) :
    ineq ones HO (O m) I a c l = true ∧ ineq ones HO (O m) I a c h = true := by
  have b : ∀ m, m < 200 → both ones HO O I a c l h m = true →
      ineq ones HO (O m) I a c l = true ∧ ineq ones HO (O m) I a c h = true := by
    intro m hm t
    have f : Nat.ble 200 m = false := by
      cases e : Nat.ble 200 m with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true e) (by omega)
    rw [both, f, cond_false] at t
    exact cond_split t
  have t := cond_split t
  have t1 : both ones HO O I a c l h ((p+s)/2) = true := t.1
  have t2 : cond (Nat.beq ((p+s)%2) 0) true (both ones HO O I a c l h ((p+s)/2+1)) = true := t.2
  rcases k with k | k
  · exact b m hm (by rw [k]; exact t1)
  · cases e : Nat.beq ((p+s)%2) 0 with
    | true =>
      have e := Nat.eq_of_beq_eq_true e
      exact b m hm (by rw [k, show (p+s+1)/2 = (p+s)/2 by omega]; exact t1)
    | false =>
      have e : ¬ (p+s)%2 = 0 := fun c => by rw [c] at e; cases e
      rw [show Nat.beq ((p+s)%2) 0 = false by assumption, cond_false] at t2
      exact b m hm (by rw [k, show (p+s+1)/2 = (p+s)/2+1 by omega]; exact t2)

theorem cost_ge (a0 a1 k : ℕ) : ((a0:ℝ) + a1*k)/2^37 ≤ (cost a0 a1 k : ℝ)/131072 := by
  have e : cost a0 a1 k = (a0+a1*k)/2^20 + 1 := by
    show Nat.succ ((a0+a1*k) >>> 20) = _
    rw [Nat.shiftRight_eq_div_pow]
  have h : a0+a1*k < ((a0+a1*k)/2^20 + 1)*2^20 := (Nat.div_lt_iff_lt_mul (by norm_num)).1 (Nat.lt_succ_self _)
  have h : ((a0+a1*k : ℕ):ℝ) < (((a0+a1*k)/2^20 + 1 : ℕ):ℝ)*2^20 := by exact_mod_cast h
  rw [← e] at h
  push_cast at h
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith

theorem cost_lt {a0 a1 k : ℕ} (h : a0 + a1*1000 < 2^36) (hk : k ≤ 1000) : cost a0 a1 k < 2^17 := by
  have e : cost a0 a1 k = (a0+a1*k)/2^20 + 1 := by
    show Nat.succ ((a0+a1*k) >>> 20) = _
    rw [Nat.shiftRight_eq_div_pow]
  have : a1*k ≤ a1*1000 := Nat.mul_le_mul_left _ hk
  rw [e]; omega

section
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

/-- One level of the recursion. `VC`, `WC` are columns, `WR`, `VR` are rows. -/
theorem level (pos : ∀ ψ, 0 ≤ F.E ψ) {l₁ l₂ r₁ r₂ : X → ℝ}
    (mem : ∀ y ∈ [l₁, l₂, r₁, r₂], ∀ x, 0 ≤ y x ∧ y x ≤ 1)
    (dl : ∀ k x, l₁ x = l₁ (F.σ k x) ∨ l₂ x = l₂ (F.σ k x))
    (dr : ∀ k x, r₂ x = r₂ (F.σ k x) ∨ r₁ x = r₁ (F.σ k x)) {K0 K1 γ : ℝ}
    {TL WL TR WR' a0 a1 b0 b1 : ℕ} (γ0 : 0 ≤ γ) (hL : 0 < WL) (hR : 0 < WR')
    (hn : ∀ y ∈ [l₁, l₂, r₁, r₂], F.Noise (F.var y) (fun x => K0 + K1 * cell 200 (y x)) γ)
    {VC WR WC VR : Code}
    (vV : ∀ s < 200, Row 200 (VC s)) (vR : ∀ s < 200, Row 200 (WR s)) (vC : ∀ s < 200, Row 200 (WC s))
    (vV' : ∀ s < 200, Row 200 (VR s)) (cap : ∀ m < 200, ∀ q < 200, dig (VR m) q ≤ 104857)
    (tW : ∀ p < 200, ∀ s < 200, turn WR WC p s = true)
    (hr : ∀ p < 200, ∀ s < 200, right (pk (fun _ => 1) 200) (pk (fun _ => 2^31) 200) TR WR' a0 a1 VC WC p s = true)
    (hl : ∀ p < 200, ∀ s < 200, left (pk (fun _ => 1) 200) (pk (fun _ => 2^31) 200) TL WL b0 b1 VC WR VR p s = true)
    (sa : a0 + a1*1000 < 2^36) (sb : b0 + b1*1000 < 2^36)
    (ka0 : 0.6866/((WR':ℝ)/800)^2 * (5/4*K0) ≤ a0/2^37) (ka1 : 0.6866/((WR':ℝ)/800)^2 * (K1/4) ≤ a1/2^37)
    (kb0 : ((1+0.6866/((WL:ℝ)/800)^2*(5/4)*γ) * (1+0.6866/((WR':ℝ)/800)^2*(5/4)*γ) - 1) * 0.3 +
      (1+0.6866/((WR':ℝ)/800)^2*(5/4)*γ) * (0.6866/((WL:ℝ)/800)^2 * (5/4*K0)) ≤ b0/2^37)
    (kb1 : (1+0.6866/((WR':ℝ)/800)^2*(5/4)*γ) * (0.6866/((WL:ℝ)/800)^2 * (K1/4)) ≤ b1/2^37)
    (hA : F.Low fun x => val (dig (VC (cell 200 (l₂ x))) (cell 200 (l₁ x))))
    (hC : F.Low fun x => val (dig (VC (cell 200 (r₂ x))) (cell 200 (r₁ x))))
    (hB : F.Low fun x => val (dig (VC (cell 200 (r₁ x))) (cell 200 (l₂ x)))) :
    F.Low fun x => val (dig (VR (cell 200 ((l₁ x + l₂ x)/2))) (cell 200 ((r₁ x + r₂ x)/2))) := by
  have WLp : (0:ℝ) < WL := by exact_mod_cast hL
  have WRp : (0:ℝ) < WR' := by exact_mod_cast hR
  refine table_step F (N := 200) (by norm_num) pos mem dl dr (κ := fun c => K0 + K1*c) (γ := γ)
    (tL := (TL:ℝ)/400) (wL := (WL:ℝ)/800) (tR := (TR:ℝ)/400) (wR := (WR':ℝ)/800) γ0 (by positivity) (by positivity) hn
    (V := fun p s => val (dig (VC s) p)) (W := fun q m => val (dig (WC m) q)) (V' := fun m q => val (dig (VR m) q))
    (loL := fun p s => (lo WL (bLlo TL WL p s) : ℝ)/4096) (hiL := fun p s => (hi WL (bLhi TL WL p s) : ℝ)/4096)
    (loR := fun p s => (lo WR' (bRlo TR WR' p s) : ℝ)/4096) (hiR := fun p s => (hi WR' (bRhi TR WR' p s) : ℝ)/4096)
    hA hC hB (fun p _ s _ => by exact_mod_cast sq_L hL p s) (fun p _ s _ => by exact_mod_cast sq_R hR p s) ?_ ?_
  · intro p hp s hs m hm hk q hq
    have t := pair_sound (hr p hp s hs) hm hk
    have c := cost_ge a0 a1 (4*p+s)
    have cl := cost_lt sa (show 4*p+s ≤ 1000 by omega)
    have h1 := ineq_real (l := lo WR' (bRlo TR WR' p s)) (lo_le' hR (top_le _ _)) (ineq_sound (vC m hm) (vV p hp) ((vV s hs).2 p hp) cl
      (lo_le' hR (top_le _ _)) t.1 q hq)
    have h2 := ineq_real (hi_le _ _) (ineq_sound (vC m hm) (vV p hp) ((vV s hs).2 p hp) cl (hi_le _ _) t.2 q hq)
    have k : 0.6866/((WR':ℝ)/800)^2 * (K0 + K1*(p:ℝ) + (K0 + K1*(s:ℝ))/4) ≤ (cost a0 a1 (4*p+s) : ℝ)/131072 := by
      refine le_trans ?_ c
      have := mul_le_mul_of_nonneg_right ka1 (by positivity : (0:ℝ) ≤ 4*p+s)
      push_cast
      calc _ = 0.6866/((WR':ℝ)/800)^2 * (5/4*K0) + 0.6866/((WR':ℝ)/800)^2 * (K1/4) * (4*p+s) := by ring
        _ ≤ a0/2^37 + a1/2^37*(4*p+s) := add_le_add ka0 this
        _ = _ := by ring
    exact ⟨h1.trans (sub_le_sub_left k _), h2.trans (sub_le_sub_left k _)⟩
  · intro p hp s hs m hm hk q hq
    have t := pair_sound (hl p hp s hs) hm hk
    have c := cost_ge b0 b1 (4*s+p)
    have cl := cost_lt sb (show 4*s+p ≤ 1000 by omega)
    have h1 := ineq_real (l := lo WL (bLlo TL WL p s)) (lo_le' hL (top_le _ _)) (ineq_sound (vV' m hm) (vR s hs) ((vV s hs).2 p hp) cl
      (lo_le' hL (top_le _ _)) t.1 q hq)
    have h2 := ineq_real (hi_le _ _) (ineq_sound (vV' m hm) (vR s hs) ((vV s hs).2 p hp) cl (hi_le _ _) t.2 q hq)
    have w : dig (WR s) q = dig (WC q) s := Nat.eq_of_beq_eq_true (tW s hs q hq)
    rw [w] at h1 h2
    set G := (1+0.6866/((WL:ℝ)/800)^2*(5/4)*γ) * (1+0.6866/((WR':ℝ)/800)^2*(5/4)*γ) with hG
    have G1 : 1 ≤ G := by
      have a : 1 ≤ 1+0.6866/((WL:ℝ)/800)^2*(5/4)*γ := le_add_of_nonneg_right (by positivity)
      have b : 1 ≤ 1+0.6866/((WR':ℝ)/800)^2*(5/4)*γ := le_add_of_nonneg_right (by positivity)
      exact one_le_mul_of_one_le_of_one_le a b
    have v3 : val (dig (VR m) q) ≤ 0.3 := by
      have : (dig (VR m) q : ℝ) ≤ 104857 := by exact_mod_cast cap m hm q hq
      rw [val, div_le_iff₀ (by norm_num)]; linarith
    have g := mul_le_mul_of_nonneg_left v3 (sub_nonneg.2 G1)
    have k : (G-1)*0.3 + (1+0.6866/((WR':ℝ)/800)^2*(5/4)*γ) * (0.6866/((WL:ℝ)/800)^2 * (K0 + K1*(s:ℝ) + (K0 + K1*(p:ℝ))/4)) ≤
        (cost b0 b1 (4*s+p) : ℝ)/131072 := by
      refine le_trans ?_ c
      have := mul_le_mul_of_nonneg_right kb1 (by positivity : (0:ℝ) ≤ 4*s+p)
      push_cast
      calc _ = ((G-1)*0.3 + (1+0.6866/((WR':ℝ)/800)^2*(5/4)*γ) * (0.6866/((WL:ℝ)/800)^2 * (5/4*K0))) +
            (1+0.6866/((WR':ℝ)/800)^2*(5/4)*γ) * (0.6866/((WL:ℝ)/800)^2 * (K1/4)) * (4*s+p) := by ring
        _ ≤ b0/2^37 + b1/2^37*(4*s+p) := add_le_add kb0 this
        _ = _ := by ring
    constructor <;> linarith

end
end Theory.KitaevCut.Pack
