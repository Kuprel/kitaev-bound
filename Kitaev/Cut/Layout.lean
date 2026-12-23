import Kitaev.Cut.Noise
import Kitaev.Cut.Hard
import Kitaev.Cut.RampSum
import Kitaev.Cut.Cut
import Kitaev.Cut.Base
import Kitaev.Cut.Form

/-! Blocks of 800 runs of length 12 on a chain, 847 sites apart. Blocks before the chain have content one,
blocks behind it content zero. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

theorem emp01 (p r x : ℕ) : emp p r x = 0 ∨ emp p r x = 1 := by unfold emp; split_ifs <;> simp
theorem emp0 (p r x : ℕ) : 0 ≤ emp p r x := by rcases emp01 p r x with h | h <;> rw [h] <;> norm_num
theorem emp1 (p r x : ℕ) : emp p r x ≤ 1 := by rcases emp01 p r x with h | h <;> rw [h] <;> norm_num

theorem reorder (s G b t q : ℕ) : s+G*(b+t)+q = s+G*b+(G*t+q) := by ring

/-- Content of block `b`. -/
def blk (s B : ℕ) (b : ℤ) (x : ℕ) : ℝ := if b < 0 then 1 else if b < B then (∑ j ∈ range 800, emp (s+847*b.toNat+j) 12 x)/800 else 0
/-- Content of `2^j` blocks. -/
def con (s B : ℕ) : ℕ → ℤ → ℕ → ℝ
  | 0, i, x => blk s B i x
  | j+1, i, x => (con s B j (2*i) x + con s B j (2*i+1) x)/2

variable {s B : ℕ}

theorem blk_nat {b : ℕ} (h : b < B) (x : ℕ) : blk s B b x = (∑ j ∈ range 800, emp (s+847*b+j) 12 x)/800 := by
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
    rw [e, sum_range_add f (G*m+a) b, sum_range_add f (G*m) a, gaps' f h m, sum_range_succ _ m, add_assoc]
/-- A flip changes at most `r+1` runs. -/
theorem few {n S nr r k : ℕ} (hS : 2 ≤ S) (x : ℕ) : ∑ p ∈ range nr, |emp (S+p) r x - emp (S+p) r (x ^^^ msk n k)| ≤ r+1 := by
  have h : ∀ p ∈ range nr, |emp (S+p) r x - emp (S+p) r (x ^^^ msk n k)| ≤ if S+p ≤ k+1 ∧ k+1 ≤ S+p+r then 1 else 0 := by
    intro p _
    split_ifs with c
    · rw [abs_le]; constructor <;> linarith [emp0 (S+p) r x, emp1 (S+p) r x, emp0 (S+p) r (x ^^^ msk n k), emp1 (S+p) r (x ^^^ msk n k)]
    · have := emp_same (n := n) (lo := S+p-2) (r := r) (k := k) (by omega) x
      rw [show S+p-2+2 = S+p by omega] at this
      rw [this, sub_self, abs_zero]
  refine (sum_le_sum h).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have : ((range nr).filter fun p => S+p ≤ k+1 ∧ k+1 ≤ S+p+r).card ≤ (range (r+1)).card := by
    refine card_le_card_of_injOn (fun p => S+p+r-(k+1)) (fun p hp => ?_) fun p hp q hq h => ?_
    · have := (mem_filter.1 hp).2
      simp only [coe_range, Set.mem_Iio]; omega
    · have h1 := (mem_filter.1 hp).2
      have h2 := (mem_filter.1 hq).2
      simp only at h; omega
  rw [card_range] at this
  exact_mod_cast this

/-- A flip changes the content of at most one block. -/
theorem one_blk (hs : 2 ≤ s) (n k : ℕ) : ∀ b : ℤ, b ≠ ((k:ℤ)+1-s)/847 → ∀ x, blk s B b (x ^^^ msk n k) = blk s B b x := by
  intro b hb x
  rw [blk, blk]
  split_ifs with h1 h2
  · rfl
  · refine congrArg (fun z : ℝ => z/800) (sum_congr rfl fun j hj => ?_)
    have hj := mem_range.1 hj
    have := emp_same (n := n) (lo := s+847*b.toNat+j-2) (r := 12) (k := k) (by
      have hb' : (b.toNat:ℤ) = b := Int.toNat_of_nonneg (by omega)
      rcases lt_or_gt_of_ne hb with h | h
      · right; omega
      · left; omega) x
    rw [show s+847*b.toNat+j-2+2 = s+847*b.toNat+j by omega] at this
    exact this
  · rfl

theorem one_con (hs : 2 ≤ s) (n k : ℕ) : ∀ j (i : ℤ), i ≠ ((k:ℤ)+1-s)/847/2^j → ∀ x, con s B j i (x ^^^ msk n k) = con s B j i x
  | 0, i, h, x => one_blk hs n k i (by simpa using h) x
  | j+1, i, h, x => by
    have e : ((k:ℤ)+1-s)/847/2^(j+1) = ((k:ℤ)+1-s)/847/2^j/2 := by
      rw [pow_succ]; exact (Int.ediv_ediv_of_nonneg (by positivity)).symm
    rw [e] at h
    rw [con, con, one_con hs n k j (2*i) (by omega) x, one_con hs n k j (2*i+1) (by omega) x]

theorem two_con (hs : 2 ≤ s) (n k j : ℕ) {i i' : ℤ} (h : i ≠ i') (x : ℕ) :
    con s B j i x = con s B j i (x ^^^ msk n k) ∨ con s B j i' x = con s B j i' (x ^^^ msk n k) := by
  by_cases c : i = ((k:ℤ)+1-s)/847/2^j
  · exact Or.inr (one_con hs n k j i' (fun h' => h (c.trans h'.symm)) x).symm
  · exact Or.inl (one_con hs n k j i c x).symm

/-! ### The chain as a form -/
section form
variable {g : ℝ} {hg : 1 ≤ g} {n : ℕ}

theorem sum_ext (V : ℕ → ℝ) (ψ : Fin (2^n) → ℝ) : ∑ x : Fin (2^n), V x * ψ x^2 = ∑ x ∈ range (2^n), V x * ext ψ x^2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun x => V x * ext ψ x^2)]
  exact sum_congr rfl fun x _ => by rw [show ext ψ x = ψ x from congrFun (ext_eq ψ) x]
theorem sum_ext' (ψ : Fin (2^n) → ℝ) : ∑ x : Fin (2^n), ψ x^2 = ∑ x ∈ range (2^n), ext ψ x^2 := by
  have := sum_ext (n := n) (fun _ => 1) ψ
  simpa using this
theorem ext_nonneg {ψ : Fin (2^n) → ℝ} (h : ∀ x, 0 ≤ ψ x) (x : ℕ) : 0 ≤ ext ψ x := by
  rw [ext]; split_ifs
  · exact h _
  · exact le_rfl

theorem N_runs {S nr r : ℕ} (hS : 2 ≤ S) (ψ : Fin (2^n) → ℝ) :
    (chain g hg n).N (fun k x => ∑ p ∈ range nr, |emp (S+p) r x - emp (S+p) r ((chain g hg n).σ k x : ℕ)|) ψ =
      ∑ p ∈ range nr, runN g n (S-2+p) r (ext ψ) := by
  have e : ∀ x : Fin (2^n), ψ x = ext ψ x := fun x => (congrFun (ext_eq ψ) x).symm
  let G : ℕ → ℕ → ℝ := fun k x => ∑ p ∈ range nr, (g - sl x k) * |emp (S+p) r x - emp (S+p) r (x ^^^ msk n k)| * (ext ψ x * ext ψ (x ^^^ msk n k))
  have a : (chain g hg n).N (fun k x => ∑ p ∈ range nr, |emp (S+p) r x - emp (S+p) r ((chain g hg n).σ k x : ℕ)|) ψ =
      ∑ k : Fin (n+1), ∑ x : Fin (2^n), G k x := by
    refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
    rw [e x, e ((chain g hg n).σ k x)]
    show 2*(g - sl x k) * (∑ p ∈ range nr, |emp (S+p) r x - emp (S+p) r (x ^^^ msk n k)|) * (ext ψ x * ext ψ (x ^^^ msk n k)) / 2 = _
    rw [mul_sum, sum_mul, sum_div]
    exact sum_congr rfl fun p _ => by ring
  have b : ∑ k : Fin (n+1), ∑ x : Fin (2^n), G k x = ∑ k ∈ range (n+1), ∑ x ∈ range (2^n), G k x := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ x ∈ range (2^n), G k x)]
    exact sum_congr rfl fun k _ => Fin.sum_univ_eq_sum_range (fun x => G k x) _
  rw [a, b]
  simp only [runN]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun p _ => ?_
  rw [show S-2+p+2 = S+p by omega]
end form

/-! ### Noise of the contents -/
section noise
variable {e C νq dν c0 c1 c2 : ℝ} {M : ℕ}

/-- The noise of a content `c` made of `2^j` blocks. -/
def κκ (νq dν C' : ℝ) (j : ℕ) (c : ℝ) : ℝ := 13/(800*2^j)^2 * (800*2^j*(dν*c + νq + 47/800*(νq+dν)) + C')

theorem con_noise {K : ℕ} (N : NoiseCert 3 1 4 K 9 12 2 e C νq dν c0 c1 c2) (hK : K ≤ 39) (he : 0 < e) (hC : 0 ≤ C) (hν : 0 ≤ νq) (hd : 0 ≤ dν) (hc : 0 ≤ c0+c1+c2)
    (hs : 4 ≤ s) (hM : s+847*B+16 = M) (j : ℕ) (i : ℤ) :
    (chain (1+e) (by linarith) M).Noise ((chain (1+e) (by linarith) M).var fun x => con s B j i x)
      (fun x => κκ νq dν (c0+c1+c2+9*νq) j (con s B j i x)) (13/(800*2^j)^2*C) := by
  intro ψ hψ
  set F := chain (1+e) (by linarith) M with hF
  have hφ := ext_nonneg hψ
  have E0 : 0 ≤ F.E ψ := chain_pos he ψ
  have p2 : (0:ℝ) < 2^j := by positivity
  set b0 := min B (max (i*2^j) 0).toNat with hb0
  set m := min B (max (i*2^j+(2^j:ℕ)) 0).toNat - b0 with hm
  have p3 : (1:ℤ) ≤ ((2^j : ℕ):ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hm1 : b0+m ≤ B := by omega
  have hm2 : m ≤ 2^j := by omega
  -- `k` does not depend on the word
  have ce' : ∃ k : ℝ, 0 ≤ k ∧ ∀ x, con s B j i x = (k + ∑ t ∈ range m, blk s B ((b0+t : ℕ):ℤ) x)/2^j := by
    refine ⟨∑ t ∈ range (2^j), if i*2^j+(t:ℤ) < 0 then 1 else 0, sum_nonneg fun t _ => by split_ifs <;> norm_num, fun x => ?_⟩
    have g : ∀ L : ℕ, ∑ t ∈ range L, blk s B (i*2^j+t) x = (∑ t ∈ range L, if i*2^j+(t:ℤ) < 0 then (1:ℝ) else 0) +
        ∑ t ∈ range (min B (max (i*2^j+L) 0).toNat - b0), blk s B ((b0+t : ℕ):ℤ) x := by
      intro L
      induction L with
      | zero => simp [hb0]
      | succ L ih =>
        rw [sum_range_succ, sum_range_succ, ih]
        generalize hA : i*2^j = a at *
        rcases lt_or_ge (a+(L:ℤ)) 0 with h | h
        · rw [show blk s B (a+L) x = 1 by rw [blk, if_pos h], if_pos h,
            show min B (max (a+(L:ℤ)) 0).toNat = min B (max (a+((L+1:ℕ):ℤ)) 0).toNat by push_cast; omega]
          ring
        · rcases lt_or_ge (a+(L:ℤ)) B with h2 | h2
          · rw [if_neg (by omega), show min B (max (a+((L+1:ℕ):ℤ)) 0).toNat - b0 = (min B (max (a+(L:ℤ)) 0).toNat - b0) + 1 by push_cast; omega,
              sum_range_succ, show ((b0 + (min B (max (a+(L:ℤ)) 0).toNat - b0) : ℕ):ℤ) = a+L by push_cast; omega]
            ring
          · rw [if_neg (by omega), show blk s B (a+L) x = 0 by rw [blk, if_neg (by omega), if_neg (by omega)],
              show min B (max (a+(L:ℤ)) 0).toNat = min B (max (a+((L+1:ℕ):ℤ)) 0).toNat by push_cast; omega]
            ring
    rw [con_eq, g (2^j)]
  obtain ⟨k0, hk0, ce⟩ := ce'
  have bl : ∀ t < m, ∀ x, blk s B ((b0+t : ℕ):ℤ) x = (∑ q ∈ range 800, emp (s+847*b0+(847*t+q)) 12 x)/800 := fun t ht x => by
    rw [blk_nat (by omega)]
    exact congrArg (fun z : ℝ => z/800) (sum_congr rfl fun q _ => congrArg (fun p => emp p 12 x) (reorder _ _ _ _ _))
  have K0 : ∀ x, 0 ≤ κκ νq dν (c0+c1+c2+9*νq) j (con s B j i x) := fun x => by
    have := (con_mem (s := s) (B := B) j i x).1
    rw [κκ]; positivity
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · have : F.N (F.var fun x => con s B j i x) ψ = 0 := by
      refine sum_eq_zero fun k _ => sum_eq_zero fun x _ => ?_
      rw [Form.var, ce, ce, h0]; simp
    rw [this]
    exact add_nonneg (sum_nonneg fun x _ => mul_nonneg (K0 x) (sq_nonneg _)) (mul_nonneg (by positivity) E0)
  · set S := s+847*b0 with hS
    have v : ∀ (k : Fin (M+1)) (x : Fin (2^M)), F.var (fun x => con s B j i x) k x ≤
        13/(800*2^j)^2 * ∑ p ∈ range (847*m), |emp (S+p) 12 x - emp (S+p) 12 (F.σ k x : ℕ)| := by
      intro k x
      set y : ℕ := (F.σ k x : ℕ) with hy
      have y' : y = x ^^^ msk M k := rfl
      have D1 : ∑ p ∈ range (847*m), |emp (S+p) 12 x - emp (S+p) 12 y| ≤ 13 := by
        have := few (n := M) (S := S) (nr := 847*m) (r := 12) (k := k) (by omega) x
        rw [y']; exact this.trans (by norm_num)
      have D2 : |con s B j i x - con s B j i y| ≤ (∑ p ∈ range (847*m), |emp (S+p) 12 x - emp (S+p) 12 y|)/(800*2^j) := by
        have d : con s B j i x - con s B j i y = (∑ t ∈ range m, ∑ q ∈ range 800, (emp (S+(847*t+q)) 12 x - emp (S+(847*t+q)) 12 y))/(800*2^j) := by
          rw [ce, ce, ← sub_div, add_sub_add_left_eq_sub, ← sum_sub_distrib,
            sum_congr rfl fun t ht => by rw [bl t (mem_range.1 ht), bl t (mem_range.1 ht), ← sub_div, ← sum_sub_distrib], ← sum_div, div_div]
        rw [d, abs_div, abs_of_pos (show (0:ℝ) < 800*2^j by positivity)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [gaps' (fun p => |emp (S+p) 12 x - emp (S+p) 12 y|) (show 847 = 800+47 from rfl)]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
        exact (abs_sum_le_sum_abs _ _).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))
      set D := ∑ p ∈ range (847*m), |emp (S+p) 12 x - emp (S+p) 12 y|
      have D0 : 0 ≤ D := sum_nonneg fun _ _ => abs_nonneg _
      show (con s B j i x - con s B j i y)^2 ≤ _
      rw [← sq_abs]
      calc _ ≤ (D/(800*2^j))^2 := pow_le_pow_left₀ (abs_nonneg _) D2 2
        _ = 1/(800*2^j)^2 * (D*D) := by ring
        _ ≤ 1/(800*2^j)^2 * (13*D) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right D1 D0) (by positivity)
        _ = _ := by ring
    have h1 := F.N_mono v hψ
    rw [F.N_smul, N_runs (by omega)] at h1
    have h2 := N.low he hC (n := M) (s := S) (nr := 847*m) (by omega) (by omega) (by omega) hφ
    rw [← E_ext (hg := by linarith)] at h2
    have h3 : dν * ∑ p ∈ range (847*m), ∑ x ∈ range (2^M), emp (S+p) 12 x * ext ψ x^2 + (c0+c1+c2+νq*(((847*m : ℕ):ℝ)+((9:ℕ):ℝ))) * ∑ x ∈ range (2^M), ext ψ x^2 ≤
        ∑ x ∈ range (2^M), (800*2^j*(dν*con s B j i x + νq + 47/800*(νq+dν)) + (c0+c1+c2+9*νq)) * ext ψ x^2 := by
      rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [← sum_mul, ← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have o : ∑ p ∈ range (847*m), emp (S+p) 12 x ≤ 800*2^j*con s B j i x + 47*m := by
        rw [gaps' (fun p => emp (S+p) 12 x) (show 847 = 800+47 from rfl), sum_add_distrib]
        have o1 : ∑ t ∈ range m, ∑ q ∈ range 800, emp (S+(847*t+q)) 12 x ≤ 800*2^j*con s B j i x := by
          rw [ce]
          have : ∑ t ∈ range m, blk s B ((b0+t : ℕ):ℤ) x = (∑ t ∈ range m, ∑ q ∈ range 800, emp (S+(847*t+q)) 12 x)/800 := by
            rw [sum_div]; exact sum_congr rfl fun t ht => bl t (mem_range.1 ht) x
          rw [this]; field_simp; linarith
        have o2 : ∑ t ∈ range m, ∑ q ∈ range 47, emp (S+(847*t+800+q)) 12 x ≤ 47*m := by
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
    have h4 : ∑ x : Fin (2^M), κκ νq dν (c0+c1+c2+9*νq) j (con s B j i x) * ψ x^2 =
        13/(800*2^j)^2 * ∑ x ∈ range (2^M), (800*2^j*(dν*con s B j i x + νq + 47/800*(νq+dν)) + (c0+c1+c2+9*νq)) * ext ψ x^2 := by
      rw [sum_ext (fun x => κκ νq dν (c0+c1+c2+9*νq) j (con s B j i x)), mul_sum]
      exact sum_congr rfl fun x _ => by rw [κκ]; ring
    rw [h4]
    have := mul_le_mul_of_nonneg_left (h2.trans (by linarith : _ ≤ C * F.E ψ +
      ∑ x ∈ range (2^M), (800*2^j*(dν*con s B j i x + νq + 47/800*(νq+dν)) + (c0+c1+c2+9*νq)) * ext ψ x^2)) q0
    linarith
end noise

end
end Theory.KitaevCut.Window
