import Kitaev.Gap.Noise
import Kitaev.Gap.Hard
import Kitaev.Cut.Base

/-! Blocks of 800 runs of 13 zero bits on a chain of spins, 821 apart. Blocks before the chain have
content one,
blocks behind it content zero. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Window
open Finset KitaevCut KitaevCut.Window
noncomputable section

theorem reorder (s G b t q : ℕ) : s+G*(b+t)+q = s+G*b+(G*t+q) := by ring

/-- Content of block `b`. -/
def blk (s B : ℕ) (b : ℤ) (x : ℕ) :
    ℝ := if b < 0 then 1 else if b < B then (∑ j ∈ range 800, emp (s+821*b.toNat+j) 13 x)/800 else 0
/-- Content of `2^j` blocks. -/
def con (s B : ℕ) : ℕ → ℤ → ℕ → ℝ
  | 0, i, x => blk s B i x
  | j+1, i, x => (con s B j (2*i) x + con s B j (2*i+1) x)/2

variable {s B : ℕ}

theorem blk_nat {b : ℕ} (h : b < B) (x : ℕ) :
    blk s B b x = (∑ j ∈ range 800, emp (s+821*b+j) 13 x)/800 := by
  rw [blk, if_neg (by omega), if_pos (by exact_mod_cast h), Int.toNat_natCast]

theorem blk_mem (b : ℤ) (x : ℕ) : 0 ≤ blk s B b x ∧ blk s B b x ≤ 1 := by
  rw [blk]
  split_ifs
  · norm_num
  · constructor
    · exact div_nonneg (sum_nonneg fun _ _ => emp0 _ _ _) (by norm_num)
    · rw [div_le_one (by norm_num)]
      refine (sum_le_sum fun j _ => emp1 _ _ _).trans ?_
      simp
  · norm_num

theorem con_mem : ∀ j (i : ℤ) x, 0 ≤ con s B j i x ∧ con s B j i x ≤ 1
  | 0, i, x => blk_mem i x
  | j+1, i, x => by
    have a := con_mem j (2*i) x
    have b := con_mem j (2*i+1) x
    rw [con]; constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem con_eq : ∀ j (i : ℤ) x, con s B j i x = (∑ t ∈ range (2^j), blk s B (i*2^j+t) x)/2^j
  | 0, i, x => by simp [con]
  | j+1, i, x => by
    rw [con, con_eq j, con_eq j, pow_succ 2 j, mul_two, sum_range_add]
    have e1 : ∀ t : ℕ, i*(2^j+2^j)+(t:ℤ) = 2*i*2^j+t := fun t => by ring
    have e2 : ∀ t : ℕ, i*(2^j+2^j)+((2^j+t : ℕ):ℤ) = (2*i+1)*2^j+t := fun t => by push_cast; ring
    push_cast at e2 ⊢
    simp only [pow_succ, mul_two, e1, e2]
    rw [← add_div, div_div]; congr 1; ring

theorem gaps' (f : ℕ → ℝ) {G a b : ℕ} (h : G = a+b) : ∀ m : ℕ,
    ∑ p ∈ range (G*m), f p = ∑ t ∈ range m, (∑ q ∈ range a, f (G*t+q) + ∑ q ∈ range b, f (G*t+a+q))
  | 0 => by simp
  | m+1 => by
    have e : G*(m+1) = G*m+a+b := by rw [Nat.mul_succ, add_assoc, h]
    rw [e, sum_range_add f (G*m+a) b, sum_range_add f (G*m) a, gaps' f h m, sum_range_succ _ m,
        add_assoc]

/-- A flip changes the content of at most one block. -/
theorem one_blk (s B k : ℕ) :
    ∀ b : ℤ, b ≠ ((k:ℤ)+1-s)/821 → ∀ x, blk s B b (x ^^^ ((2:ℕ) <<< k)) = blk s B b x := by
  intro b hb x
  rw [blk, blk]
  split_ifs with h1 h2
  · rfl
  · refine congrArg (fun z : ℝ => z/800) (sum_congr rfl fun j hj => ?_)
    have hj := mem_range.1 hj
    refine emp_same ?_ x
    have hb' : (b.toNat:ℤ) = b := Int.toNat_of_nonneg (by omega)
    rcases lt_or_gt_of_ne hb with h | h
    · right; omega
    · left; omega
  · rfl

theorem one_con (s B k : ℕ) :
    ∀ j (i : ℤ), i ≠ ((k:ℤ)+1-s)/821/2^j → ∀ x, con s B j i (x ^^^ ((2:ℕ) <<< k)) = con s B j i x
  | 0, i, h, x => one_blk s B k i (by simpa using h) x
  | j+1, i, h, x => by
    have e : ((k:ℤ)+1-s)/821/2^(j+1) = ((k:ℤ)+1-s)/821/2^j/2 := by
      rw [pow_succ]; exact (Int.ediv_ediv_of_nonneg (by positivity)).symm
    rw [e] at h
    rw [con, con, one_con s B k j (2*i) (by omega) x, one_con s B k j (2*i+1) (by omega) x]

theorem two_con (s B k j : ℕ) {i i' : ℤ} (h : i ≠ i') (x : ℕ) :
    con s B j i x = con s B j i (x ^^^ ((2:ℕ) <<< k)) ∨ con s B j i' x
    = con s B j i' (x ^^^ ((2:ℕ) <<< k)) := by
  by_cases c : i = ((k:ℤ)+1-s)/821/2^j
  · exact Or.inr (one_con s B k j i' (fun h' => h (c.trans h'.symm)) x).symm
  · exact Or.inl (one_con s B k j i c x).symm

/-! ### Noise of the contents -/
section noise
variable {e C νq dν c0 c1 c2 : ℝ} {M : ℕ}

/-- The noise of a content `c` made of `2^j` blocks. -/
def κκ (νq dν C' : ℝ) (j : ℕ) (c : ℝ) :
    ℝ := 13/(800*2^j)^2 * (800*2^j*(dν*c + νq + 21/800*(νq+dν)) + C')

theorem con_noise {K p : ℕ} (N : NoiseCert 4 K 9 13 p e C νq dν c0 c1 c2) (hK : K ≤ 40) (he : 0 < e)
    (hC : 0 ≤ C) (hν : 0 ≤ νq) (hd : 0 ≤ dν) (hc : 0 ≤ c0+c1+c2)
    (hs : 4 ≤ s) (hM : s+821*B+16 = M) (j : ℕ) (i : ℤ) :
    (chain (1+e) (by linarith) M).Noise ((chain (1+e) (by linarith) M).var fun x =>
    con s B j i (emb M x))
      (fun x => κκ νq dν (c0+c1+c2+9*νq) j (con s B j i (emb M x))) (13/(800*2^j)^2*C) := by
  intro ψ hψ
  set F := chain (1+e) (by linarith) M with hF
  have hφ := ext_nonneg hψ
  have E0 : 0 ≤ F.E ψ := chain_pos he.le (by omega) ψ
  have p2 : (0:ℝ) < 2^j := by positivity
  set b0 := min B (max (i*2^j) 0).toNat with hb0
  set m := min B (max (i*2^j+(2^j:ℕ)) 0).toNat - b0 with hm
  have p3 : (1:ℤ) ≤ ((2^j : ℕ):ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hm1 : b0+m ≤ B := by omega
  have hm2 : m ≤ 2^j := by omega
  -- `k` does not depend on the word
  have ce' : ∃ k : ℝ, 0 ≤ k ∧ ∀ x, con s B j i x = (k + ∑ t ∈ range m, blk s B ((b0+t : ℕ):ℤ) x)/2^j
      := by
    refine ⟨∑ t ∈ range (2^j), if i*2^j+(t:ℤ) < 0 then 1 else 0, sum_nonneg fun t _ =>
        by split_ifs <;> norm_num, fun x => ?_⟩
    have g : ∀ L : ℕ, ∑ t ∈ range L, blk s B (i*2^j+t) x
        = (∑ t ∈ range L, if i*2^j+(t:ℤ) < 0 then (1:ℝ) else 0) +
        ∑ t ∈ range (min B (max (i*2^j+L) 0).toNat - b0), blk s B ((b0+t : ℕ):ℤ) x := by
      intro L
      induction L with
      | zero => simp [hb0]
      | succ L ih =>
        rw [sum_range_succ, sum_range_succ, ih]
        generalize hA : i*2^j = a at *
        rcases lt_or_ge (a+(L:ℤ)) 0 with h | h
        · rw [show blk s B (a+L) x = 1 by rw [blk, if_pos h], if_pos h,
            show min B (max (a+(L:ℤ)) 0).toNat = min B (max (a+((L+1:ℕ):ℤ)) 0).toNat by
              push_cast; omega]
          ring
        · rcases lt_or_ge (a+(L:ℤ)) B with h2 | h2
          · rw [if_neg (by omega), show min B (max (a+((L+1:ℕ):ℤ)) 0).toNat - b0
                = (min B (max (a+(L:ℤ)) 0).toNat - b0) + 1 by push_cast; omega,
              sum_range_succ, show ((b0 + (min B (max (a+(L:ℤ)) 0).toNat - b0) : ℕ):ℤ) = a+L by
                push_cast; omega]
            ring
          · rw [if_neg (by omega),
              show blk s B (a+L) x = 0 by rw [blk, if_neg (by omega), if_neg (by omega)],
              show min B (max (a+(L:ℤ)) 0).toNat = min B (max (a+((L+1:ℕ):ℤ)) 0).toNat by
                push_cast; omega]
            ring
    rw [con_eq, g (2^j)]
  obtain ⟨k0, hk0, ce⟩ := ce'
  have bl : ∀ t < m, ∀ x, blk s B ((b0+t : ℕ):ℤ) x = (∑ q ∈ range 800,
      emp (s+821*b0+(821*t+q)) 13 x)/800 := fun t ht x => by
    rw [blk_nat (by omega)]
    exact congrArg (fun z : ℝ => z/800) (sum_congr rfl fun q _ =>
        congrArg (fun p => emp p 13 x) (reorder _ _ _ _ _))
  have K0 : ∀ x, 0 ≤ κκ νq dν (c0+c1+c2+9*νq) j (con s B j i x) := fun x => by
    have := (con_mem (s := s) (B := B) j i x).1
    rw [κκ]; positivity
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · have : F.N (F.var fun x => con s B j i (emb M x)) ψ = 0 := by
      refine sum_eq_zero fun k _ => sum_eq_zero fun x _ => ?_
      rw [Form.var, ce, ce, h0]; simp
    rw [this]
    exact add_nonneg (sum_nonneg fun x _ => mul_nonneg (K0 _) (sq_nonneg _))
        (mul_nonneg (by positivity) E0)
  · set S := s+821*b0 with hS
    have v : ∀ (k : Fin (M-2)) (x : Fin (2^(M-2))), F.var (fun x => con s B j i (emb M x)) k x ≤
        13/(800*2^j)^2 * ∑ p ∈ range (821*m), |emp (S+p) 13 (emb M x)
            - emp (S+p) 13 (emb M (F.σ k x))| := by
      intro k x'
      show (con s B j i (emb M x') - con s B j i (emb M (F.σ k x')))^2 ≤ _
      have y' : emb M (F.σ k x') = emb M x' ^^^ ((2:ℕ) <<< (k:ℕ)) := emb_σ k x'
      generalize emb M (F.σ k x') = y at *
      generalize emb M x' = x at *
      have D1 : ∑ p ∈ range (821*m), |emp (S+p) 13 x - emp (S+p) 13 y| ≤ 13 := by
        have := few (S := S) (nr := 821*m) (r := 13) (k := k) x
        rw [y']; exact this.trans (by norm_num)
      have D2 : |con s B j i x - con s B j i y| ≤ (∑ p ∈ range (821*m),
          |emp (S+p) 13 x - emp (S+p) 13 y|)/(800*2^j) := by
        have d : con s B j i x - con s B j i y = (∑ t ∈ range m, ∑ q ∈ range 800,
            (emp (S+(821*t+q)) 13 x - emp (S+(821*t+q)) 13 y))/(800*2^j) := by
          rw [ce, ce, ← sub_div, add_sub_add_left_eq_sub, ← sum_sub_distrib,
            sum_congr rfl fun t ht => by
              rw [bl t (mem_range.1 ht), bl t (mem_range.1 ht), ← sub_div, ← sum_sub_distrib],
                  ← sum_div, div_div]
        rw [d, abs_div, abs_of_pos (show (0:ℝ) < 800*2^j by positivity)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [gaps' (fun p => |emp (S+p) 13 x - emp (S+p) 13 y|) (show 821 = 800+21 from rfl)]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
        exact (abs_sum_le_sum_abs _ _).trans (le_add_of_nonneg_right
            (sum_nonneg fun _ _ => abs_nonneg _))
      set D := ∑ p ∈ range (821*m), |emp (S+p) 13 x - emp (S+p) 13 y|
      have D0 : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
      rw [← sq_abs]
      calc _ ≤ (D/(800*2^j))^2 := pow_le_pow_left₀ (abs_nonneg _) D2 2
        _ = 1/(800*2^j)^2 * (D*D) := by ring
        _ ≤ 1/(800*2^j)^2 * (13*D) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right D1 D0) (by positivity)
        _ = _ := by ring
    have h1 := F.N_mono v hψ
    rw [F.N_smul, N_runs (g := 1+e) (hg := by linarith) (by omega)] at h1
    have h2 := N.low hC (n := M) (s := S) (nr := 821*m) (by omega) (by omega) (by omega) hφ
    rw [← E_ext (hg := by linarith) (by omega)] at h2
    have h3 : dν * ∑ p ∈ range (821*m), ∑ x ∈ range (2^M),
        emp (S+p) 13 x * ext ψ x^2 + (c0+c1+c2+νq*(((821*m : ℕ):ℝ)+((9:ℕ):ℝ))) * ∑ x ∈ range (2^M),
        ext ψ x^2 ≤
        ∑ x ∈ range (2^M), (800*2^j*(dν*con s B j i x + νq + 21/800*(νq+dν)) + (c0+c1+c2+9*νq))
            * ext ψ x^2 := by
      rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [← sum_mul, ← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have o : ∑ p ∈ range (821*m), emp (S+p) 13 x ≤ 800*2^j*con s B j i x + 21*m := by
        rw [gaps' (fun p => emp (S+p) 13 x) (show 821 = 800+21 from rfl), sum_add_distrib]
        have o1 : ∑ t ∈ range m, ∑ q ∈ range 800, emp (S+(821*t+q)) 13 x ≤ 800*2^j*con s B j i x :=
          by
          rw [ce]
          have : ∑ t ∈ range m, blk s B ((b0+t : ℕ):ℤ) x
              = (∑ t ∈ range m, ∑ q ∈ range 800, emp (S+(821*t+q)) 13 x)/800 := by
            rw [sum_div]; exact sum_congr rfl fun t ht => bl t (mem_range.1 ht) x
          rw [this]; field_simp; linarith
        have o2 : ∑ t ∈ range m, ∑ q ∈ range 21, emp (S+(821*t+800+q)) 13 x ≤ 21*m := by
          refine (sum_le_sum fun t _ => sum_le_sum fun q _ => emp1 _ _ _).trans ?_
          simp; linarith
        linarith
      have mr : (m:ℝ) ≤ 2^j := by exact_mod_cast hm2
      have := mul_le_mul_of_nonneg_left o hd
      have := mul_le_mul_of_nonneg_left mr hd
      have := mul_le_mul_of_nonneg_left mr hν
      push_cast
      linarith
    have q0 : (0:ℝ) ≤ 13/(800*2^j)^2 := by positivity
    refine h1.trans ?_
    have h4 : ∑ x : Fin (2^(M-2)), κκ νq dν (c0+c1+c2+9*νq) j (con s B j i (emb M x)) * ψ x^2 =
        13/(800*2^j)^2 * ∑ x ∈ range (2^M), (800*2^j*(dν*con s B j i x + νq + 21/800*(νq+dν))
            + (c0+c1+c2+9*νq)) * ext ψ x^2 := by
      rw [sum_ext (by omega) (fun x => κκ νq dν (c0+c1+c2+9*νq) j (con s B j i x)), mul_sum]
      exact sum_congr rfl fun x _ => by rw [κκ]; ring
    rw [h4]
    have := mul_le_mul_of_nonneg_left (h2.trans (by linarith : _ ≤ C * F.E ψ +
      ∑ x ∈ range (2^M), (800*2^j*(dν*con s B j i x + νq + 21/800*(νq+dν)) + (c0+c1+c2+9*νq)) * ext
          ψ x^2)) q0
    linarith
end noise

end
end Theory.KitaevGap.Window
