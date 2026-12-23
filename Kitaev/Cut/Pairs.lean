import Kitaev.Cut.Layout

/-! The pairs of neighboring blocks: the cut at an empty run of the left block, and the ends of the chain. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut.Window
open Finset
noncomputable section

theorem emp_shift {P q r u y : ℕ} (hu : u < 2^P) : emp (P+q) r (u+2^P*y) = emp q r y := by
  rw [emp, emp, pow_add 2 P q, ← Nat.div_div_eq_div_mul, (low_div hu).2]

section
variable {s B M K : ℕ} {e E c c' d0 : ℝ} {dr : ℕ → ℝ} (C : RampCert 5 K 5 600 200 e E d0 c dr) (X : HardCert C c')

/-- The constant of the ramp. -/
def ww (c d0 : ℝ) (dr : ℕ → ℝ) : ℝ := c + (d0*((600:ℕ)-1)/2 + dr 0*((600:ℕ)+1)/2 + (d0*((200:ℕ)-1)/2 + dr 1*((200:ℕ)+1)/2))

include C in
/-- The first pair: nothing to the left of the first block. -/
theorem first_pair (h5 : 5 ≤ K) (h40 : K ≤ 40) (he : 0 < e) (hE : 0 ≤ E) (hd : 0 ≤ d0) (hs : 35 ≤ s) (hs' : s ≤ 881) (hB : 1 ≤ B) (hM : s+847*B+16 = M) (φ : ℕ → ℝ) :
    ∑ x ∈ range (2^M), (E*(1 - blk s B 0 x) - ww c d0 dr - 886*d0) * φ x^2 ≤ En (1+e) M φ := by
  have h := C.low he hE (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5 (n := M) (m₀ := s+5) (by omega) (by omega) φ
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h
  have b0 : blk s B 0 x = (∑ j ∈ range (600+200), emp (s+5+j-5) (5+2+5) x)/((600:ℕ)+(200:ℕ)) := by
    have := blk_nat (s := s) (B := B) (b := 0) (by omega) x
    rw [Nat.cast_zero] at this
    rw [this]
    norm_num
    exact sum_congr rfl fun j _ => congrArg (fun p => emp p 12 x) (by omega)
  rw [b0, ww]
  have : (s:ℝ) ≤ 881 := by exact_mod_cast hs'
  have := mul_le_mul_of_nonneg_left this hd
  push_cast
  linarith

include C X in
/-- The rest of the chain behind an empty run of block `b`. -/
theorem cut_pair (h5 : 5 ≤ K) (h40 : K ≤ 40) (he : 0 < e) (hE : 0 ≤ E) (hd : 0 ≤ d0) (hs : 1 ≤ s) (hM : s+847*B+16 = M)
    (hh : E + 5*d0 + 12*e^2 ≤ ww c d0 dr - c') {b : ℕ} (hb : b < B) {i : ℕ} (hi : i < 800) {φ : ℕ → ℝ} (h0 : ∀ x, emp (s+847*b+i) 12 x = 0 → φ x = 0) :
    ∑ x ∈ range (2^M), (E*(1 - blk s B ((b+1 : ℕ):ℤ) x) - (ww c d0 dr + 41*d0 - 12*e^2) - d0*(800-((i:ℝ)+1))) * φ x^2 ≤ En (1+e) M φ := by
  set P := s+847*b+i+12 with hP
  have hPM : P ≤ M := by omega
  have k := cut he (i := s+847*b+i) (r := 12) (by omega) (by norm_num) (n := M) (by omega) φ fun x hx j hj => by
    have h1 : x/2^(s+847*b+i)%2^12 = 0 := by
      by_contra H; exact hx (h0 x (if_neg H))
    have := congrArg (fun z => z.testBit j) h1
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit, decide_eq_true hj, Bool.true_and] at this
    rw [add_comm]; exact this
  refine le_trans ?_ k
  have split : ∀ f : ℕ → ℝ, ∑ x ∈ range (2^M), f x = ∑ u ∈ range (2^P), ∑ y ∈ range (2^(M-P)), f (u+2^P*y) := fun f => by
    rw [← split_pow, Nat.add_sub_cancel' hPM]
  have main : ∑ x ∈ range (2^M), (E*(1 - blk s B ((b+1 : ℕ):ℤ) x) - (ww c d0 dr + 41*d0) - d0*(800-((i:ℝ)+1))) * φ x^2 ≤
      ∑ u ∈ range (2^P), En (1+e) (M-P) (fun y => φ (u+2^P*y)) := by
    rw [split]
    refine sum_le_sum fun u hu => ?_
    have hu := mem_range.1 hu
    rcases Nat.lt_or_ge (b+1) B with h | h
    · have r := C.low he hE (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5 (n := M-P) (m₀ := 840-i) (by omega) (by omega)
        (fun y => φ (u+2^P*y))
      refine le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) r
      have b0 : blk s B ((b+1 : ℕ):ℤ) (u+2^P*y) = (∑ j ∈ range (600+200), emp (840-i+j-5) (5+2+5) y)/((600:ℕ)+(200:ℕ)) := by
        rw [blk_nat h]
        norm_num
        refine sum_congr rfl fun j _ => ?_
        rw [show s+847*(b+1)+j = P+(840-i+j-5) by omega]
        exact emp_shift hu
      rw [b0, ww]
      have : ((840-i : ℕ):ℝ) = 840-i := by rw [Nat.cast_sub (by omega)]; norm_num
      rw [this]
      push_cast
      linarith
    · have r := X.low (by norm_num) (n := M-P) (by omega) (fun y => φ (u+2^P*y))
      refine le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) r
      have b0 : blk s B ((b+1 : ℕ):ℤ) (u+2^P*y) = 0 := by
        rw [blk, if_neg (by omega), if_neg (by omega)]
      have : ((M-P : ℕ):ℝ) = 851-i := by
        rw [show M-P = 851-i by omega, Nat.cast_sub (by omega)]; norm_num
      rw [b0, this]
      push_cast
      linarith [mul_nonneg hd (sq_nonneg e), sq_nonneg e]
  have a : ∑ x ∈ range (2^M), (E*(1 - blk s B ((b+1 : ℕ):ℤ) x) - (ww c d0 dr + 41*d0 - 12*e^2) - d0*(800-((i:ℝ)+1))) * φ x^2 =
      ∑ x ∈ range (2^M), (E*(1 - blk s B ((b+1 : ℕ):ℤ) x) - (ww c d0 dr + 41*d0) - d0*(800-((i:ℝ)+1))) * φ x^2 + (12:ℕ)*e^2 * ∑ x ∈ range (2^M), φ x^2 := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by push_cast; ring
  rw [a]
  linarith

include X in
/-- Chains without blocks. -/
theorem short_chain (hd : 0 ≤ d0) {κ : ℝ} (hκ : κ ≤ -c' - 1000*d0) {n : ℕ} (h6 : 6 ≤ n) (hn : n ≤ 1000) (φ : ℕ → ℝ) :
    κ * ∑ x ∈ range (2^n), φ x^2 ≤ En (1+e) n φ := by
  refine le_trans ?_ (X.low (by norm_num) (n := n) h6 φ)
  rw [mul_sum]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have : (n:ℝ) ≤ 1000 := by exact_mod_cast hn
  have := mul_le_mul_of_nonneg_left this hd
  push_cast
  linarith
end

/-! ### The noise of one block for the base step -/
theorem blk_noise {s B M : ℕ} {e C νq dν c0 c1 c2 : ℝ} {K : ℕ} (N : NoiseCert 3 1 4 K 9 12 2 e C νq dν c0 c1 c2) (hK : K ≤ 39) (he : 0 < e) (hC : 0 ≤ C)
    (hs : 4 ≤ s) (hM : s+847*B+16 = M) {b : ℕ} (hb : b < B) :
    (chain (1+e) (by linarith) M).Noise (fun k x => ∑ i : Fin 800, |emp (s+847*b+i) 12 x - emp (s+847*b+i) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)|)
      (fun x => 800*(νq + dν*blk s B b x) + (c0+c1+c2+9*νq)) C := by
  intro ψ hψ
  have e1 : (fun (k : Fin (M+1)) (x : Fin (2^M)) => ∑ i : Fin 800, |emp (s+847*b+i) 12 x - emp (s+847*b+i) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)|) =
      fun (k : Fin (M+1)) (x : Fin (2^M)) => ∑ p ∈ range 800, |emp (s+847*b+p) 12 x - emp (s+847*b+p) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)| := by
    funext k x
    exact Fin.sum_univ_eq_sum_range (fun p => |emp (s+847*b+p) 12 x - emp (s+847*b+p) 12 ((chain (1+e) (by linarith) M).σ k x : ℕ)|) 800
  rw [e1, N_runs (by omega)]
  have h2 := N.low he hC (n := M) (s := s+847*b) (nr := 800) (by omega) (by omega) (by omega) (ext_nonneg hψ)
  rw [← E_ext (hg := by linarith)] at h2
  refine h2.trans (le_of_eq ?_)
  rw [sum_ext (fun x => 800*(νq + dν*blk s B b x) + (c0+c1+c2+9*νq)), sum_comm, mul_sum, mul_sum, add_assoc, ← sum_add_distrib, add_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, blk_nat hb]
  push_cast
  ring

theorem blk_few {s : ℕ} (hs : 2 ≤ s) (b n k x : ℕ) : ∑ i : Fin 800, |emp (s+847*b+i) 12 x - emp (s+847*b+i) 12 (x ^^^ msk n k)| ≤ 13 := by
  rw [Fin.sum_univ_eq_sum_range (fun p => |emp (s+847*b+p) 12 x - emp (s+847*b+p) 12 (x ^^^ msk n k)|) 800]
  exact (few (by omega) x).trans (by norm_num)

end
end Theory.KitaevCut.Window
