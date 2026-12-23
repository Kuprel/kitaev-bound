import Kitaev.Gap.Layout
import Kitaev.Cut.Level
import Kitaev.Cut.Tree

/-! Above the tables: the closed form for all further levels and the top of the tree. -/

set_option autoImplicit false
set_option linter.unusedVariables false
namespace Theory.KitaevGap
open Finset hiding val ext
open Window
open KitaevCut KitaevCut.Pack
noncomputable section

section
variable {s B M : ℕ} {e C νq dν c' : ℝ}

theorem kk_le (hν : 0 ≤ νq) (hd : 0 ≤ dν) (hc : 0 ≤ c') {y : ℝ} (hy : y ≤ 1) (i : ℕ) :
    κκ νq dν c' (12+i) y ≤ (2/3)^i * κκ νq dν c' 12 1 * (3/4)^i := by
  have q : (2/3:ℝ)^i * (3/4)^i = (1/2)^i := by rw [← mul_pow]; norm_num
  rw [mul_right_comm, q, κκ, κκ, pow_add]
  set u : ℝ := 2^i with hu
  have u1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have uh : (1/2:ℝ)^i = 1/u := by rw [hu, one_div_pow]
  rw [uh]
  have a : dν*y ≤ dν*1 := mul_le_mul_of_nonneg_left hy hd
  have up : 0 < u := by linarith
  have e1 : 13/(800*(2^12*u))^2*(800*(2^12*u)*(dν*y + νq + 21/800*(νq+dν)) + c') =
      1/u*(13/(800*2^12)^2*(800*2^12*(dν*y + νq + 21/800*(νq+dν)) + c'*(1/u))) := by
    field_simp
  rw [e1]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) ?_) (by norm_num)) (by
    positivity)
  exact mul_le_of_le_one_right (by linarith) (by rw [div_le_one up]; exact u1)

/-- **All levels above the twelfth.** -/
theorem tail (he : 0 < e) (hC : 0 ≤ C) (hν : 0 ≤ νq) (hd : 0 ≤ dν) (hc : 0 ≤ c')
    (cn : ∀ (j : ℕ) (i : ℤ), (chain (1+e) (by linarith) M).Noise
    ((chain (1+e) (by linarith) M).var fun x => con s B j i (emb M x))
      (fun x => κκ νq dν c' j (con s B j i (emb M x))) (13/(800*2^j)^2*C)) (M2 : 2 ≤ M)
      {c μ t om a : ℝ} (hμ : 0 ≤ μ) (hom : 0 < om) (ha0 : 0 ≤ a) (ha : 4*a ≤ c)
    (hloss : μ*(Real.pi^2/64*om) + 5/2*(Real.pi^2/(16*om))*(κκ νq dν c' 12 1 + 13/(800*2^12)^2*C*c)
    ≤ a)
    (h0 : ∀ k : ℤ, (chain (1+e) (by linarith) M).Low fun x =>
    c - μ*(Tail.φ (t - con s B 12 k (emb M x)) + Tail.φ (con s B 12 (k+1) (emb M x) - t))) :
    ∀ (i : ℕ) (k : ℤ), (chain (1+e) (by linarith) M).Low fun x =>
      c - 4*a*(1-(3/4)^i) - μ*(Tail.φ (t - con s B (12+i) k (emb M x))
      + Tail.φ (con s B (12+i) (k+1) (emb M x) - t)) := by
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
    set κ := (2/3)^i * κκ νq dν c' 12 1 * q with hκ
    set γ := 13/(800*2^(12+i))^2*C with hγ
    have K8 : 0 ≤ κκ νq dν c' 12 1 := by rw [κκ]; positivity
    have κ0 : 0 ≤ κ := by positivity
    have γ0 : 0 ≤ γ := by positivity
    have E0 : 0 ≤ F.E ψ := chain_pos he.le M2 ψ
    have w2 : √(om*q)^2 = om*q := Real.sq_sqrt (by positivity)
    have wp : 0 < √(om*q) := Real.sqrt_pos.2 (by positivity)
    have L := Tail.level F (l₁ := fun x => con s B (12+i) (2*k) (emb M x))
        (l₂ := fun x => con s B (12+i) (2*k+1) (emb M x))
      (r₁ := fun x => con s B (12+i) (2*k+2) (emb M x)) (r₂ :=
        fun x => con s B (12+i) (2*k+3) (emb M x))
      (fun j x => by rw [emb_σ]; exact two_con s B j (12+i) (by omega) _)
          (fun j x => by rw [emb_σ]; exact two_con s B j (12+i) (by omega) _)
      (c := ci) (μ := μ) (t := t) (w := √(om*q)) (κ := κ) (γ := γ) wp hμ
      (fun φ hφ => ih (2*k) φ hφ)
          (fun φ hφ => by have := ih (2*k+2) φ hφ; rwa [show 2*k+2+1 = 2*k+3 by ring] at this)
      (fun φ hφ => by have := ih (2*k+1) φ hφ; rwa [show 2*k+1+1 = 2*k+2 by ring] at this)
      (fun y hy φ hφ => by
        have nn : ∀ m : ℤ, F.N (F.var fun x => con s B (12+i) m (emb M x)) φ ≤ κ * ∑ x,
            φ x^2 + γ * F.E φ := fun m => by
          have := cn (12+i) m φ hφ
          refine this.trans (add_le_add ?_ le_rfl)
          rw [mul_sum]
          exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
              (kk_le hν hd hc (con_mem _ _ _).2 i) (sq_nonneg _)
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
    have l1 : (1/q)*κ ≤ q*κκ νq dν c' 12 1 := by
      have : (2/3:ℝ)^i ≤ q := pow_le_pow_left₀ (by norm_num) (by norm_num) i
      rw [hκ, show 1/q*((2/3)^i*κκ νq dν c' 12 1*q) = (2/3)^i*κκ νq dν c' 12 1 by field_simp]
      exact mul_le_mul_of_nonneg_right this K8
    have l2 : (1/q)*γ ≤ q*(13/(800*2^12)^2*C) := by
      have e1 : γ = (1/4)^i*(13/(800*2^12)^2*C) := by
        rw [hγ, pow_add, one_div_pow, show (4:ℝ)^i = (2^i)^2
            by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        field_simp
      have e2 : (1/4:ℝ)^i ≤ q*q := by
        rw [hq, ← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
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
    have eL : ∀ x, con s B (12+(i+1)) k (emb M x) = (con s B (12+i) (2*k) (emb M x)
        + con s B (12+i) (2*k+1) (emb M x))/2 := fun x => rfl
    have eR : ∀ x, con s B (12+(i+1)) (k+1) (emb M x) = (con s B (12+i) (2*k+2) (emb M x)
        + con s B (12+i) (2*k+3) (emb M x))/2 := fun x => by
      show (con s B (12+i) (2*(k+1)) (emb M x) + con s B (12+i) (2*(k+1)+1) (emb M x))/2 = _
      rw [show 2*(k+1) = 2*k+2 by ring, show 2*k+2+1 = 2*k+3 by ring]
    refine le_of_mul_le_mul_left (le_trans ?_ L) (show 0 < 1+η by linarith)
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    beta_reduce
    rw [cn, eL, eR]
    set Φ := Tail.φ (t - (con s B (12+i) (2*k) (emb M x) + con s B (12+i) (2*k+1) (emb M x))/2)
        + Tail.φ ((con s B (12+i) (2*k+2) (emb M x) + con s B (12+i) (2*k+3) (emb M x))/2 - t)
    have Φ0 : 0 ≤ μ*Φ := mul_nonneg hμ (add_nonneg (Tail.φ_nonneg _) (Tail.φ_nonneg _))
    have h4 := mul_le_mul_of_nonneg_left cic η0
    have h5 : 0 ≤ η*(a*q) := by positivity
    have h6 := mul_nonneg η0 Φ0
    linarith

/-- **Top of the tree**: left of the chain the content is one, and high up the content of the chain
is small. -/
theorem top {c μ t a : ℝ} (hg : 1 ≤ 1+e) (ha0 : 0 ≤ a) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (h : ∀ (i : ℕ) (k : ℤ), (chain (1+e) hg M).Low fun x =>
      c - 4*a*(1-(3/4)^i) - μ*(Tail.φ (t - con s B (12+i) k (emb M x))
      + Tail.φ (con s B (12+i) (k+1) (emb M x) - t))) :
    (chain (1+e) hg M).Low fun _ => c - 4*a := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ((B:ℝ)/t) (show (1:ℝ) < 2 by norm_num)
  intro ψ hψ
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      (h i (-1) ψ hψ)
  have L : con s B (12+i) (-1) (emb M x) = 1 := by
    rw [con_eq, div_eq_one_iff_eq (by positivity)]
    have one : ∀ j ∈ range (2^(12+i)), blk s B (-1*2^(12+i)+(j:ℤ)) (emb M x) = 1 := fun j hj => by
      have : (j:ℤ) < 2^(12+i) := by exact_mod_cast mem_range.1 hj
      rw [blk, if_pos (by linarith)]
    rw [sum_congr rfl one]
    simp
  have R : con s B (12+i) (-1+1) (emb M x) ≤ t := by
    rw [con_eq, div_le_iff₀ (by positivity)]
    have : ∑ j ∈ range (2^(12+i)), blk s B ((-1+1)*2^(12+i)+(j:ℤ)) (emb M x)
        ≤ ∑ j ∈ range (2^(12+i)), if j < B then (1:ℝ) else 0 := by
      refine sum_le_sum fun j _ => ?_
      split_ifs with hj
      · exact (blk_mem _ _).2
      · rw [blk, if_neg (by omega), if_neg (by omega)]
    refine this.trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have c1 : ((range (2^(12+i))).filter (· < B)).card ≤ B := by
      refine (card_le_card (t := range B) fun j hj => ?_).trans (by rw [card_range])
      exact mem_range.2 (mem_filter.1 hj).2
    have c2 : (((range (2^(12+i))).filter (· < B)).card : ℝ) ≤ B := by exact_mod_cast c1
    rw [div_lt_iff₀ ht0] at hi
    have : (2:ℝ)^i ≤ 2^(12+i) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [mul_le_mul_of_nonneg_left this ht0.le]
  rw [L, Tail.φ_neg (by linarith), Tail.φ_neg (by linarith)]
  have : (0:ℝ) < (3/4)^i := by positivity
  nlinarith
end

end
end Theory.KitaevGap
