import Kitaev.Cut.Layout
import Kitaev.Cut.Level
import Kitaev.Cut.Tree

/-! Above the tables: the closed form for all further levels, the top of the tree, chains of at most five sites. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevCut
open Finset hiding val ext
open Window Pack
noncomputable section

namespace Form
variable {X K : Type} [Fintype X] [Fintype K] (F : Form X K)

/-- `2ab ≤ a² + b²` in every flip term. -/
theorem flip_le (k : K) (φ : X → ℝ) : ∑ x, F.w k x * (φ x * φ (F.σ k x)) ≤ ∑ x, F.w k x * φ x^2 := by
  have e : ∑ x, F.w k x * φ (F.σ k x)^2 = ∑ x, F.w k x * φ x^2 := by
    refine sum_nbij' (F.σ k) (F.σ k) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun x _ => F.inv k x) (fun x _ => F.inv k x) fun x _ => ?_
    rw [F.w_inv]
  have : ∑ x, F.w k x * (φ x * φ (F.σ k x)) ≤ ∑ x, (F.w k x * φ x^2 + F.w k x * φ (F.σ k x)^2)/2 := by
    refine sum_le_sum fun x _ => ?_
    nlinarith [mul_nonneg (F.w_nonneg k x) (sq_nonneg (φ x - φ (F.σ k x)))]
  rw [← sum_div, sum_add_distrib, e] at this
  linarith
end Form

/-- Short chains: every bond costs at most `2e`. -/
theorem tiny {e : ℝ} (he : 0 < e) (h1 : e ≤ 1) {n : ℕ} (ψ : Fin (2^n) → ℝ) :
    (1 - (n+1)*(2*e)) * ∑ x, ψ x^2 ≤ (chain (1+e) (by linarith) n).E ψ := by
  set F := chain (1+e) (by linarith) n with hF
  have a : ∑ k, ∑ x, F.w k x * (ψ x * ψ (F.σ k x)) ≤ ∑ k, ∑ x, F.w k x * ψ x^2 := sum_le_sum fun k _ => F.flip_le k ψ
  rw [Form.E, mul_sum]
  refine le_trans ?_ (sub_le_sub_left a _)
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have d : F.d x = 1 + ∑ k : Fin (n+1), (1+e - sl x k)^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (1+e - sl x k)^2)]; rfl
  have w : ∀ k, F.w k x = 2*(1+e - sl x k) := fun k => rfl
  have : ∑ k : Fin (n+1), (1+e - sl x k)^2 - ∑ k, F.w k x ≥ ∑ k : Fin (n+1), (-(2*e)) := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [w]
    rcases sl_sq x k with h | h <;> rw [h] <;> nlinarith
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  rw [d]; linarith

section
variable {s B M : ℕ} {e C νq dν c' : ℝ}

theorem kk_le (hν : 0 ≤ νq) (hd : 0 ≤ dν) (hc : 0 ≤ c') {y : ℝ} (hy : y ≤ 1) (i : ℕ) :
    κκ νq dν c' (8+i) y ≤ (2/3)^i * κκ νq dν c' 8 1 * (3/4)^i := by
  have q : (2/3:ℝ)^i * (3/4)^i = (1/2)^i := by rw [← mul_pow]; norm_num
  rw [mul_right_comm, q, κκ, κκ, pow_add]
  set u : ℝ := 2^i with hu
  have u1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have uh : (1/2:ℝ)^i = 1/u := by rw [hu, one_div_pow]
  rw [uh]
  have a : dν*y ≤ dν*1 := mul_le_mul_of_nonneg_left hy hd
  have up : 0 < u := by linarith
  have e1 : 13/(800*(2^8*u))^2*(800*(2^8*u)*(dν*y + νq + 47/800*(νq+dν)) + c') =
      1/u*(13/(800*2^8)^2*(800*2^8*(dν*y + νq + 47/800*(νq+dν)) + c'*(1/u))) := by
    field_simp
  rw [e1]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) ?_) (by norm_num)) (by positivity)
  exact mul_le_of_le_one_right (by linarith) (by rw [div_le_one up]; exact u1)

/-- **All levels above the eighth.** -/
theorem tail (he : 0 < e) (hC : 0 ≤ C) (hν : 0 ≤ νq) (hd : 0 ≤ dν) (hc : 0 ≤ c')
    (cn : ∀ (j : ℕ) (i : ℤ), (chain (1+e) (by linarith) M).Noise ((chain (1+e) (by linarith) M).var fun x => con s B j i x)
      (fun x => κκ νq dν c' j (con s B j i x)) (13/(800*2^j)^2*C)) (hs : 2 ≤ s) {c μ t om a : ℝ} (hμ : 0 ≤ μ) (hom : 0 < om) (ha0 : 0 ≤ a) (ha : 4*a ≤ c)
    (hloss : μ*(Real.pi^2/64*om) + 5/2*(Real.pi^2/(16*om))*(κκ νq dν c' 8 1 + 13/(800*2^8)^2*C*c) ≤ a)
    (h0 : ∀ k : ℤ, (chain (1+e) (by linarith) M).Low fun x => c - μ*(Tail.φ (t - con s B 8 k x) + Tail.φ (con s B 8 (k+1) x - t))) :
    ∀ (i : ℕ) (k : ℤ), (chain (1+e) (by linarith) M).Low fun x =>
      c - 4*a*(1-(3/4)^i) - μ*(Tail.φ (t - con s B (8+i) k x) + Tail.φ (con s B (8+i) (k+1) x - t)) := by
  set F := chain (1+e) (by linarith) M with hF
  intro i
  induction i with
  | zero => intro k; simpa using h0 k
  | succ i ih =>
    intro k ψ hψ
    set q : ℝ := (3/4)^i with hq
    have q0 : 0 < q := by positivity
    have q1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    set ci := c - 4*a*(1-q) with hci
    have ci0 : 0 ≤ ci := by nlinarith
    have cic : ci ≤ c := by nlinarith
    set κ := (2/3)^i * κκ νq dν c' 8 1 * q with hκ
    set γ := 13/(800*2^(8+i))^2*C with hγ
    have K8 : 0 ≤ κκ νq dν c' 8 1 := by rw [κκ]; positivity
    have κ0 : 0 ≤ κ := by positivity
    have γ0 : 0 ≤ γ := by positivity
    have E0 : 0 ≤ F.E ψ := chain_pos he ψ
    have w2 : √(om*q)^2 = om*q := Real.sq_sqrt (by positivity)
    have wp : 0 < √(om*q) := Real.sqrt_pos.2 (by positivity)
    have L := Tail.level F (l₁ := fun x => con s B (8+i) (2*k) x) (l₂ := fun x => con s B (8+i) (2*k+1) x)
      (r₁ := fun x => con s B (8+i) (2*k+2) x) (r₂ := fun x => con s B (8+i) (2*k+3) x)
      (fun j x => two_con (by omega) M j (8+i) (by omega) x) (fun j x => two_con (by omega) M j (8+i) (by omega) x)
      (c := ci) (μ := μ) (t := t) (w := √(om*q)) (κ := κ) (γ := γ) wp hμ
      (fun φ hφ => ih (2*k) φ hφ) (fun φ hφ => by have := ih (2*k+2) φ hφ; rwa [show 2*k+2+1 = 2*k+3 by ring] at this)
      (fun φ hφ => by have := ih (2*k+1) φ hφ; rwa [show 2*k+1+1 = 2*k+2 by ring] at this)
      (fun y hy φ hφ => by
        have nn : ∀ m : ℤ, F.N (F.var fun x => con s B (8+i) m x) φ ≤ κ * ∑ x, φ x^2 + γ * F.E φ := fun m => by
          have := cn (8+i) m φ hφ
          refine this.trans (add_le_add ?_ le_rfl)
          rw [mul_sum]
          exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (kk_le hν hd hc (con_mem _ _ _).2 i) (sq_nonneg _)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact nn _
        · exact nn _
        · exact nn _
        · exact nn _) hψ
    -- the loss of this level is at most `a q`
    have pw : (Real.pi/(4*√(om*q)))^2 = Real.pi^2/(16*om)*(1/q) := by
      rw [div_pow, mul_pow, w2]; field_simp; ring
    rw [w2, pw] at L
    set η := 5/2*(Real.pi^2/(16*om)*(1/q))*γ with hη
    have η0 : 0 ≤ η := by positivity
    have l1 : (1/q)*κ ≤ q*κκ νq dν c' 8 1 := by
      have : (2/3:ℝ)^i ≤ q := pow_le_pow_left₀ (by norm_num) (by norm_num) i
      rw [hκ, show 1/q*((2/3)^i*κκ νq dν c' 8 1*q) = (2/3)^i*κκ νq dν c' 8 1 by field_simp]
      exact mul_le_mul_of_nonneg_right this K8
    have l2 : (1/q)*γ ≤ q*(13/(800*2^8)^2*C) := by
      have e1 : γ = (1/4)^i*(13/(800*2^8)^2*C) := by
        rw [hγ, pow_add, one_div_pow, show (4:ℝ)^i = (2^i)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        field_simp
      have e2 : (1/4:ℝ)^i ≤ q*q := by rw [hq, ← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
      rw [e1, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc 1/q*(1/4)^i ≤ 1/q*(q*q) := mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = q := by field_simp
    have p0 : 0 ≤ 5/2*(Real.pi^2/(16*om)) := by positivity
    have l3 : μ*(Real.pi^2/64*(om*q)) + 5/2*(Real.pi^2/(16*om)*(1/q))*κ + η*c ≤ a*q := by
      have c0' : 0 ≤ c := by linarith
      have h1 := mul_le_mul_of_nonneg_left l1 p0
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l2 c0') p0
      have h3 := mul_le_mul_of_nonneg_right hloss q0.le
      rw [hη]
      linarith
    have cn : c - 4*a*(1-(3/4)^(i+1)) = ci - a*q := by rw [pow_succ, hci]; ring
    have eL : ∀ x, con s B (8+(i+1)) k x = (con s B (8+i) (2*k) x + con s B (8+i) (2*k+1) x)/2 := fun x => rfl
    have eR : ∀ x, con s B (8+(i+1)) (k+1) x = (con s B (8+i) (2*k+2) x + con s B (8+i) (2*k+3) x)/2 := fun x => by
      show (con s B (8+i) (2*(k+1)) x + con s B (8+i) (2*(k+1)+1) x)/2 = _
      rw [show 2*(k+1) = 2*k+2 by ring, show 2*k+2+1 = 2*k+3 by ring]
    refine le_of_mul_le_mul_left (le_trans ?_ L) (show 0 < 1+η by linarith)
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    beta_reduce
    rw [cn, eL, eR]
    set Φ := Tail.φ (t - (con s B (8+i) (2*k) x + con s B (8+i) (2*k+1) x)/2) + Tail.φ ((con s B (8+i) (2*k+2) x + con s B (8+i) (2*k+3) x)/2 - t)
    have Φ0 : 0 ≤ μ*Φ := mul_nonneg hμ (add_nonneg (Tail.φ_nonneg _) (Tail.φ_nonneg _))
    have h4 := mul_le_mul_of_nonneg_left cic η0
    have h5 : 0 ≤ η*(a*q) := by positivity
    have h6 := mul_nonneg η0 Φ0
    linarith

/-- **Top of the tree**: left of the chain the content is one, and high up the content of the chain is small. -/
theorem top {c μ t a : ℝ} (hg : 1 ≤ 1+e) (ha0 : 0 ≤ a) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (h : ∀ (i : ℕ) (k : ℤ), (chain (1+e) hg M).Low fun x =>
      c - 4*a*(1-(3/4)^i) - μ*(Tail.φ (t - con s B (8+i) k x) + Tail.φ (con s B (8+i) (k+1) x - t))) :
    (chain (1+e) hg M).Low fun _ => c - 4*a := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ((B:ℝ)/t) (show (1:ℝ) < 2 by norm_num)
  intro ψ hψ
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (h i (-1) ψ hψ)
  have L : con s B (8+i) (-1) x = 1 := by
    rw [con_eq, div_eq_one_iff_eq (by positivity)]
    have one : ∀ j ∈ range (2^(8+i)), blk s B (-1*2^(8+i)+(j:ℤ)) x = 1 := fun j hj => by
      have : (j:ℤ) < 2^(8+i) := by exact_mod_cast mem_range.1 hj
      rw [blk, if_pos (by linarith)]
    rw [sum_congr rfl one]
    simp
  have R : con s B (8+i) (-1+1) x ≤ t := by
    rw [con_eq, div_le_iff₀ (by positivity)]
    have : ∑ j ∈ range (2^(8+i)), blk s B ((-1+1)*2^(8+i)+(j:ℤ)) x ≤ ∑ j ∈ range (2^(8+i)), if j < B then (1:ℝ) else 0 := by
      refine sum_le_sum fun j _ => ?_
      split_ifs with hj
      · exact (blk_mem _ _).2
      · rw [blk, if_neg (by omega), if_neg (by omega)]
    refine this.trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have c1 : ((range (2^(8+i))).filter (· < B)).card ≤ B := by
      refine (card_le_card (t := range B) fun j hj => ?_).trans (by rw [card_range])
      exact mem_range.2 (mem_filter.1 hj).2
    have c2 : (((range (2^(8+i))).filter (· < B)).card : ℝ) ≤ B := by exact_mod_cast c1
    rw [div_lt_iff₀ ht0] at hi
    have : (2:ℝ)^i ≤ 2^(8+i) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [mul_le_mul_of_nonneg_left this ht0.le]
  rw [L, Tail.φ_neg (by linarith), Tail.φ_neg (by linarith)]
  have : (0:ℝ) < (3/4)^i := by positivity
  nlinarith
end

end
end Theory.KitaevCut
