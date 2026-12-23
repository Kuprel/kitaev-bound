import Kitaev.Gap.BaseTab
import Kitaev.Gap.Top

/-! Assembly at a coupling `e`: twelve levels of tables, the closed form above them, and all chain
lengths. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap
open Finset hiding val ext
open Window BaseTab
open KitaevCut KitaevCut.Pack
open KitaevCut.Window (emp split_high xor_mid sgnb)
noncomputable section

/-- Noise constants of level `j`: `K0 + K1 * cell` and the coefficient of the energy. -/
def N0 (j : ℕ) : ℝ := 13/(800*2^j)^2*(800*2^j*((dnu:ℝ)/200 + nuq + 21/800*(nuq+dnu)) + cQ)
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
  hr : ∀ p < 200, ∀ s < 200, right (pk (fun _ => 1) 200) (pk (fun _ => 2^31) 200) TR WR' a0 a1 VC WC
      p s = true
  hl : ∀ p < 200, ∀ s < 200, left (pk (fun _ => 1) 200) (pk (fun _ => 2^31) 200) TL WL b0 b1 VC WR
      VR p s = true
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
  (chain (1+e) (by linarith) M).Low fun x => val (dig (VC (cell 200 (con s B j (k+1) (emb M x))))
      (cell 200 (con s B j k (emb M x))))

include HN in
theorem level_step (hs : 4 ≤ s) (hM : s+821*B+16 = M) {j : ℕ} {VC WR WC VR VC' : Code}
    {TL WL TR WR' a0 a1 b0 b1 : ℕ}
    (L : Lev j VC WR WC VR VC' TL WL TR WR' a0 a1 b0 b1) (h : Tab e he s B M j VC) :
    Tab e he s B M (j+1) VC' := by
  intro k
  have M2 : 2 ≤ M := by omega
  have nn : ∀ m : ℤ, (chain (1+e) (by linarith) M).Noise
      ((chain (1+e) (by linarith) M).var fun x => con s B j m (emb M x))
      (fun x => N0 j + N1 j * cell 200 (con s B j m (emb M x))) (Nγ j) := fun m φ hφ => by
    have := HN.nC hs hM j m φ hφ
    refine this.trans (add_le_add (sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) le_rfl)
    have c := le_cell (N := 200) (by norm_num) (con_mem (s := s) (B := B) j m (emb M x)).2
    push_cast at c
    simp only [κκ, N0, N1]
    have d := mul_le_mul_of_nonneg_left c dnu0
    have p : (0:ℝ) ≤ 13/(800*2^j)^2*(800*2^j) := by positivity
    have := mul_le_mul_of_nonneg_left (show (dnu:ℝ)*con s B j m (emb M x)
        ≤ dnu/200 + dnu/200*cell 200 (con s B j m (emb M x)) by linarith) p
    linarith
  have r := Pack.level (chain (1+e) (by linarith) M) (chain_pos he.le M2)
    (l₁ := fun x => con s B j (2*k) (emb M x)) (l₂ := fun x => con s B j (2*k+1) (emb M x))
        (r₁ := fun x => con s B j (2*k+2) (emb M x)) (r₂ := fun x => con s B j (2*k+3) (emb M x))
    (fun y hy x => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> exact con_mem _ _ _)
    (fun i x => by rw [emb_σ]; exact two_con s B i j (by omega) _)
        (fun i x => by rw [emb_σ]; exact two_con s B i j (by omega) _)
    (K0 := N0 j) (K1 := N1 j) (γ := Nγ j) (mul_nonneg (by positivity) CQ0) L.hL L.hR
    (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> exact nn _)
    L.vV L.vR L.vC L.vV' L.cap L.tW L.hr L.hl L.sa L.sb L.ka0 L.ka1 L.kb0 L.kb1
    (h (2*k)) (by have := h (2*k+2); rwa [show 2*k+2+1 = 2*k+3 by ring] at this)
        (by have := h (2*k+1); rwa [show 2*k+1+1 = 2*k+2 by ring] at this)
  intro ψ hψ
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) (r ψ hψ)
  beta_reduce
  have eL : con s B (j+1) k (emb M x) = (con s B j (2*k) (emb M x) + con s B j (2*k+1) (emb M x))/2
      := rfl
  have eR : con s B (j+1) (k+1) (emb M x) = (con s B j (2*k+2) (emb M x)
      + con s B j (2*k+3) (emb M x))/2 := by
    show (con s B j (2*(k+1)) (emb M x) + con s B j (2*(k+1)+1) (emb M x))/2 = _
    rw [show 2*(k+1) = 2*k+2 by ring, show 2*k+2+1 = 2*k+3 by ring]
  rw [eL, eR]
  have t : dig (VR (cell 200 ((con s B j (2*k) (emb M x) + con s B j (2*k+1) (emb M x))/2)))
      (cell 200 ((con s B j (2*k+2) (emb M x) + con s B j (2*k+3) (emb M x))/2)) =
      dig (VC' (cell 200 ((con s B j (2*k+2) (emb M x) + con s B j (2*k+3) (emb M x))/2)))
          (cell 200 ((con s B j (2*k) (emb M x) + con s B j (2*k+1) (emb M x))/2)) :=
    Nat.eq_of_beq_eq_true (L.tV _ (cell_lt (by norm_num) _) _ (cell_lt (by norm_num) _))
  rw [t]
end

/-- The last table lies above the closed form `c - 5 φ(7/25 - L) - 5 φ(R - 7/25)`, `c = m / 2^17`.
-/
def fitOK (VC : Code) (m p q : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.add m 65536) 8000) (Nat.add (Nat.mul (dig (VC q) p) 8000)
    (Nat.mul 131072 (Nat.add (Nat.mul (Nat.sub 55 p) (Nat.sub 55 p))
        (Nat.mul (Nat.sub q 56) (Nat.sub q 56)))))

theorem fit_sound {VC : Code} {m p q : ℕ} (h : fitOK VC m p q = true) {L R : ℝ} (hL : 200*L ≤ p+1)
    (hR : (q:ℝ) ≤ 200*R) :
    (m:ℝ)/131072 - 5*(Tail.φ (7/25 - L) + Tail.φ (R - 7/25)) ≤ val (dig (VC q) p) := by
  have h : (m+65536)*8000 ≤ dig (VC q) p*8000 + 131072*((55-p)*(55-p) + (q-56)*(q-56)) :=
    Nat.le_of_ble_eq_true h
  have h : ((m:ℝ)+65536)*8000 ≤ (dig (VC q) p:ℝ)*8000 + 131072*(((55-p : ℕ):ℝ)*((55-p : ℕ):ℝ)
      + ((q-56 : ℕ):ℝ)*((q-56 : ℕ):ℝ)) := by exact_mod_cast h
  have a : ((55-p : ℕ):ℝ)^2/40000 ≤ Tail.φ (7/25 - L) := by
    rcases Nat.lt_or_ge p 55 with c | c
    · have : ((55-p : ℕ):ℝ) = 55-p := by rw [Nat.cast_sub (by omega)]; norm_num
      have p0 : (0:ℝ) ≤ ((55-p : ℕ):ℝ) := Nat.cast_nonneg _
      rw [Tail.φ_pos (by linarith)]
      have := pow_le_pow_left₀ (show 0 ≤ ((55-p : ℕ):ℝ)/200 by positivity)
          (show ((55-p : ℕ):ℝ)/200 ≤ 7/25 - L by linarith) 2
      refine le_trans (le_of_eq ?_) this; ring
    · rw [show 55-p = 0 by omega]; simpa using Tail.φ_nonneg _
  have b : ((q-56 : ℕ):ℝ)^2/40000 ≤ Tail.φ (R - 7/25) := by
    rcases Nat.lt_or_ge 56 q with c | c
    · have : ((q-56 : ℕ):ℝ) = q-56 := by rw [Nat.cast_sub (by omega)]; norm_num
      have p0 : (0:ℝ) ≤ ((q-56 : ℕ):ℝ) := Nat.cast_nonneg _
      rw [Tail.φ_pos (by linarith)]
      have := pow_le_pow_left₀ (show 0 ≤ ((q-56 : ℕ):ℝ)/200 by positivity)
          (show ((q-56 : ℕ):ℝ)/200 ≤ R - 7/25 by linarith) 2
      refine le_trans (le_of_eq ?_) this; ring
    · rw [show q-56 = 0 by omega]; simpa using Tail.φ_nonneg _
  rw [val]
  linarith

/-- One more empty site at the end costs `e²`. -/
theorem pad {e : ℝ} {n : ℕ} (hn : 2 ≤ n) {φ : ℕ → ℝ} (d : Dn n φ) :
    En (1+e) (n+1) (fun x => if 2^n ≤ x then φ (x-2^n) else 0)
    = En (1+e) n φ + e^2 * ∑ x ∈ range (2^n), φ x^2 := by
  set χ : ℕ → ℝ := fun x => if 2^n ≤ x then φ (x-2^n) else 0 with hχ
  have lo : ∀ x < 2^n, χ x = 0 := fun x hx => if_neg (by omega)
  have hi : ∀ x, χ (x+2^n*1) = φ x := fun x => by rw [hχ]; simp
  have split : ∀ f : ℕ → ℝ, (∀ x < 2^n, f x = 0) → ∑ x ∈ range (2^(n+1)), f x = ∑ x ∈ range (2^n),
      f (x+2^n*1) := fun f h => by
    rw [pow_succ, split_high, sum_range_succ, sum_range_one, sum_eq_zero fun x hx =>
        by rw [mul_zero, add_zero]; exact h x (mem_range.1 hx), zero_add]
  have sl' : ∀ k < n, ∀ x < 2^n, sl (x+2^n*1) k = sl x k := fun k hk x hx => by
    rw [sl, sl]; split_ifs with h
    · rfl
    · rw [ss, ss, sgnb_low hx (by omega), sgnb_low hx hk]
  -- all old bonds but the last
  have a : ∀ k ∈ range (n-1), hh (1+e) (n+1) k χ = hh (1+e) n k φ := fun k hk => by
    have hk := mem_range.1 hk
    rw [hh, hh, split _ fun x hx => by rw [lo x hx]; ring]
    refine sum_congr rfl fun x hx => ?_
    have hx := mem_range.1 hx
    have f : (x+2^n*1) ^^^ ((2:ℕ) <<< k) = (x ^^^ ((2:ℕ) <<< k)) + 2^n*1 := by
      have := xor_mid (lo := 0) (w := n) (u := 0) (x := x) (v := 1) (t := (2:ℕ) <<< k) (by norm_num)
          hx (two_lt (by omega))
      simpa using this
    rw [f, hi, hi, sl' k (by omega) x hx]
  -- the last one has no flip
  have b : hh (1+e) (n+1) (n-1) χ = ∑ x ∈ range (2^n), (1+e - sl x (n-1))^2 * φ x^2 := by
    rw [hh_dead _ fun x hx f => ?_, split _ fun x hx => by rw [lo x hx]; ring]
    · refine sum_congr rfl fun x hx => ?_
      rw [hi, sl' (n-1) (by omega) x (mem_range.1 hx)]
    · have l : 2^n ≤ x := by by_contra c; exact f (lo x (by omega))
      have p : 2^(n+1) = 2^n*2 := pow_succ _ _
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le l
      have hy : y < 2^n := by omega
      have := xor_high (a := n) (k := n-1) (u := y) (y := 1) hy (by omega)
      rw [two_shl, show n-1+1 = n by omega, Nat.sub_self, pow_zero, Nat.xor_self, mul_zero,
          add_zero, mul_one, add_comm y] at this
      rw [two_shl, show n-1+1 = n by omega, this]; exact lo y hy
  -- the new site is empty
  have c : ∑ x ∈ range (2^(n+1)), (1+e - sl x (n+1-1))^2 * χ x^2
      = e^2 * ∑ x ∈ range (2^n), φ x^2 := by
    rw [split _ fun x hx => by rw [lo x hx]; ring, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hx := mem_range.1 hx
    rw [hi]
    rcases eq_or_ne (φ x) 0 with z | z
    · rw [z]; ring
    · have l : 2^(n-1) ≤ x := by by_contra c; exact z (d x (by omega))
      have t : x.testBit (n-1) = true := by
        obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le l
        have p : 2^n = 2^(n-1)*2 := by rw [← pow_succ]; congr 1; omega
        rw [show 2^(n-1)+y = 2^(n-1)*1+y by ring, Nat.testBit_two_pow_mul_add _ (by omega)]; simp
      rw [Nat.add_sub_cancel, sl, if_neg (by omega), ss, sgnb_low hx (by omega),
          sgnb_high hx le_rfl, Nat.sub_self, sgnb, sgnb, t]
      norm_num
  rw [En, En, show n+1-1 = (n-1)+1 by omega, sum_range_succ, sum_congr rfl a, b, ← show n+1-1
      = (n-1)+1 by omega, c]

/-- **Lower bound for chains with an odd number of particles between empty ends**, from what the
certificates give and the tables. -/
theorem chain_lower {e E w₁ w₂ d0 κ₀ c : ℝ} (he : 0 < e) (h1 : e ≤ 31/500)
    (HW : HeldW e E w₁ w₂ d0 κ₀) (HN : HeldN e he)
    {V0 V12 : Code} (base : ∀ s B M : ℕ, 10 ≤ s → s ≤ 830 → 1 ≤ B → s+821*B+16 = M →
    Tab e he s B M 0 V0)
    (up : ∀ s B M : ℕ, 4 ≤ s → s+821*B+16 = M → Tab e he s B M 0 V0 → Tab e he s B M 12 V12)
    {m : ℕ} (hm' : m ≤ 16000) (hm : c ≤ (m:ℝ)/131072 - 1/195) (c0 : 0 ≤ c) (hκ : c + 1/40 ≤ κ₀)
    (fit : ∀ p < 200, ∀ q < 200, fitOK V12 m p q = true)
    {n : ℕ} (n2 : 2 ≤ n) (ψ : Fin (2^(n-2)) → ℝ) (hψ : ∀ x, 0 ≤ ψ x) :
    c * ∑ x, ψ x^2 ≤ (chain (1+e) (by linarith) n).E ψ := by
  have S0 : 0 ≤ ∑ x, ψ x^2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases Nat.lt_or_ge 1000 n with h7 | h7
  · obtain ⟨B, s, hs, hs', hB, hM⟩ :
        ∃ B s : ℕ, 10 ≤ s ∧ s ≤ 830 ∧ 1 ≤ B ∧ s+821*B+16 = n :=
      ⟨(n-26)/821, n-16-821*((n-26)/821), by omega, by omega, by omega, by omega⟩
    have T := up s B n (by omega) hM (base s B n hs hs' hB hM)
    have m1 : (m:ℝ) ≤ 16000 := by exact_mod_cast hm'
    have pi2 : Real.pi^2 ≤ 9.8697 := by
      have := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 2
      refine this.trans (by norm_num)
    have K8 : κκ nuq dnu cQ 12 1 ≤ 1/2941000 := by
      rw [κκ]; simp only [nuq, dnu, cQ]; norm_num
    have K8' : 0 ≤ κκ (nuq:ℝ) dnu cQ 12 1 := by
      have := nuq0; have := dnu0; have := cQ0; rw [κκ]; positivity
    have C8 : 13/(800*2^12)^2*(CQ:ℝ)*((m:ℝ)/131072) ≤ 1/1000000000 := by
      have : 13/(800*2^12)^2*(CQ:ℝ) ≤ 1/130000000 := by simp only [CQ]; norm_num
      have := mul_le_mul this (show (m:ℝ)/131072 ≤ 16000/131072 by linarith) (by positivity)
          (by norm_num)
      refine this.trans (by norm_num)
    have C8' : 0 ≤ 13/(800*2^12)^2*(CQ:ℝ)*((m:ℝ)/131072) := by have := CQ0; positivity
    have t := tail (s := s) (B := B) (M := n) he CQ0 nuq0 dnu0 cQ0
        (fun j i => HN.nC (by omega) hM j i) (by omega)
      (c := (m:ℝ)/131072) (μ := 5) (t := 7/25) (om := 1/1220) (a := 1/780) (by norm_num)
          (by norm_num) (by norm_num) (by linarith) (by
        have h1 : 5*(Real.pi^2/64*(1/1220)) ≤ 5*(9.8697/64*(1/1220)) := by linarith
        have h2 : 5/2*(Real.pi^2/(16*(1/1220)))*(κκ nuq dnu cQ 12 1
            + 13/(800*2^12)^2*(CQ:ℝ)*((m:ℝ)/131072)) ≤
            5/2*(9.8697/(16*(1/1220)))*(1/2941000+1/1000000000) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right pi2 (by norm_num))
              (by norm_num)) (add_le_add K8 C8) (add_nonneg K8' C8') (by norm_num)
        refine (add_le_add h1 h2).trans (by norm_num))
      (fun k φ hφ => by
        refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
            (T k φ hφ)
        have a := con_mem (s := s) (B := B) 12 k (emb n x)
        have b := con_mem (s := s) (B := B) 12 (k+1) (emb n x)
        have a1 := le_cell (N := 200) (by norm_num) a.2
        have b1 := cell_le (N := 200) b.1
        push_cast at a1 b1
        exact fit_sound (fit _ (cell_lt (by norm_num) _) _ (cell_lt (by norm_num) _)) a1 b1)
    have r := top (by linarith) (by norm_num) (by norm_num) (by norm_num) t ψ hψ
    rw [mul_sum]
    refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) r
    linarith
  -- short chains, padded with empty sites
  · have short : ∀ j n : ℕ, 2 ≤ n → n ≤ 1000 → 8 ≤ n+j → ∀ φ : ℕ → ℝ, Up φ → Dn n φ →
        (κ₀ - j*e^2) * ∑ x ∈ range (2^n), φ x^2 ≤ En (1+e) n φ := by
      intro j
      induction j with
      | zero => intro n h2 h h8 φ u d; have := HW.short (by omega) h φ u d; simpa using this
      | succ j ih =>
        intro n h2 h h8 φ u d
        rcases Nat.lt_or_ge n 1000 with h' | h'
        · have p := pad (e := e) h2 d
          have q := ih (n+1) (by omega) (by omega) (by omega)
              (fun x => if 2^n ≤ x then φ (x-2^n) else 0)
            (fun x hx => by
              beta_reduce; split_ifs with c
              · refine u _ ?_
                obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h2
                have : 2^(2+m) = 2*2^(1+m) := by rw [← pow_succ']; congr 1; ring
                omega
              · rfl)
            (fun x hx => by rw [Nat.add_sub_cancel] at hx; exact if_neg (by omega))
          have nn : ∑ x ∈ range (2^(n+1)), (if 2^n ≤ x then φ (x-2^n) else 0)^2 = ∑ x ∈ range (2^n),
              φ x^2 := by
            rw [pow_succ, split_high, sum_range_succ, sum_range_one, sum_eq_zero fun x hx => by
              rw [mul_zero, add_zero, if_neg (by have := mem_range.1 hx; omega)]; ring, zero_add]
            refine sum_congr rfl fun x _ => by rw [if_pos (by omega)]; congr 2; omega
          rw [p, nn] at q
          push_cast
          linarith
        · have := HW.short (by omega) h φ u d
          refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)) this
          have : 0 ≤ ((j+1 : ℕ):ℝ)*e^2 := by positivity
          linarith
    have r := short 6 n n2 h7 (by omega) (ext ψ) (ext_up ψ) (ext_dn ψ)
    rw [E_ext n2, sum_ext' n2]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)) r
    push_cast
    nlinarith

end
end Theory.KitaevGap
