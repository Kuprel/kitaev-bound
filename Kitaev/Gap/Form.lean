import Kitaev.Gap.Hard
import Kitaev.Cut.Step

/-! The chain with both end spins fixed, the first one up and the last one down, as a `Form` on the
free spins. -/

set_option autoImplicit false
namespace Theory.KitaevGap.Window
open Finset KitaevCut KitaevCut.Window
noncomputable section
variable {g : ℝ} {hg : 1 ≤ g} {n : ℕ}

/-- The word of a chain with `n` spins from its free spins. -/
def emb (n x : ℕ) : ℕ := 2*x + 2^(n-1)

theorem emb_flip {x k : ℕ} (hn : 2 ≤ n) (hx : x < 2^(n-2)) (hk : k < n-2) :
    emb n x ^^^ ((2:ℕ) <<< k) = emb n (x ^^^ 2^k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2+m-2 = m by omega] at *
  have t : 1 <<< k < 2^m := by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) hk
  have := xor_mid (lo := 1) (w := m) (u := 0) (x := x) (v := 1) (t := 1 <<< k) (by norm_num) hx t
  have e : ∀ z, 0+2^1*(z+2^m*1) = emb (2+m) z := fun z => by
    rw [emb, show 2+m-1 = m+1 by omega, pow_succ]; ring
  rw [e, e, Nat.one_shiftLeft] at this
  rw [← this, two_shl, Nat.shiftLeft_eq, ← pow_succ]

/-- Sums over words with fixed end spins. -/
theorem sum_emb (hn : 2 ≤ n) {f : ℕ → ℝ} (h1 : ∀ x, x % 2 = 1 → f x = 0)
    (h2 : ∀ x < 2^(n-1), f x = 0) :
    ∑ x ∈ range (2^n), f x = ∑ x ∈ range (2^(n-2)), f (emb n x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2+m-1 = m+1 by omega] at h2
  have z1 : ∑ x ∈ range (2^m), f (1+2*x+2^m*2*1) = 0 := sum_eq_zero fun x _ => h1 _ (by
    rw [show 1+2*x+2^m*2*1 = 1+2*(x+2^m) by ring]; omega)
  rw [show 2+m = m+1+1 by ring, pow_succ, split_high, sum_range_succ, sum_range_one,
      sum_eq_zero fun x hx => by rw [mul_zero, add_zero]; exact h2 x (mem_range.1 hx),
    zero_add, pow_succ, split_low, sum_range_succ, sum_range_one, z1, add_zero,
    show m+1+1-2 = m by omega]
  refine sum_congr rfl fun x _ => ?_
  rw [emb, show m+1+1-1 = m+1 by omega, pow_succ]; congr 1; ring

/-- The chain as a quadratic form with flips. -/
def chain (g : ℝ) (hg : 1 ≤ g) (n : ℕ) : Form (Fin (2^(n-2))) (Fin (n-2)) where
  d x := ∑ k ∈ range (n-2), (g - sl (emb n x) k)^2 + (g - sl (emb n x) (n-2))^2
      + (g - sl (emb n x) (n-1))^2
  σ k x := ⟨x ^^^ 2^(k:ℕ), Nat.xor_lt_two_pow x.2 (Nat.pow_lt_pow_right (by norm_num) k.2)⟩
  w k x := 2*(g - sl (emb n x) k)
  inv k x := by ext; simp
  w_nonneg k x := by have := sl_le (emb n x) k; linarith
  w_inv k x := by
    show 2*(g - sl (emb n (x ^^^ 2^(k:ℕ))) k) = _
    have := k.2
    rw [← emb_flip (by omega) x.2 k.2, sl_flip]

theorem emb_σ (k : Fin (n-2)) (x : Fin (2^(n-2))) :
    emb n ((chain g hg n).σ k x) = emb n x ^^^ ((2:ℕ) <<< (k:ℕ)) := by
  have := k.2
  exact (emb_flip (by omega) x.2 k.2).symm

/-- Extension by zero. -/
def ext (ψ : Fin (2^(n-2)) → ℝ) (z : ℕ) : ℝ :=
  if h : z % 2 = 0 ∧ 2^(n-1) ≤ z ∧ (z-2^(n-1))/2 < 2^(n-2) then ψ ⟨(z-2^(n-1))/2, h.2.2⟩ else 0

theorem ext_emb (hn : 2 ≤ n) (ψ : Fin (2^(n-2)) → ℝ) (x : Fin (2^(n-2))) :
    ext ψ (emb n x) = ψ x := by
  have e : (emb n x - 2^(n-1))/2 = x := by rw [emb]; omega
  have p : emb n x % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [emb, show 2+m-1 = m+1 by omega, pow_succ]; omega
  have h : emb n x % 2 = 0 ∧ 2^(n-1) ≤ emb n x ∧ (emb n x - 2^(n-1))/2 < 2^(n-2) :=
    ⟨p, by rw [emb]; omega, by rw [e]; exact x.2⟩
  rw [ext, dif_pos h]; congr 1; ext; exact e

theorem ext_supp (hn : 2 ≤ n) {ψ : Fin (2^(n-2)) → ℝ} {z : ℕ} (h : ext ψ z ≠ 0) :
    ∃ x : Fin (2^(n-2)), z = emb n x := by
  rw [ext] at h
  split_ifs at h with c
  · refine ⟨⟨(z-2^(n-1))/2, c.2.2⟩, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨c1, c2, c3⟩ := c
    show z = 2*((z-2^(2+m-1))/2) + 2^(2+m-1)
    rw [show 2+m-1 = m+1 by omega, pow_succ] at *
    omega
  · exact absurd rfl h

theorem ext_up (ψ : Fin (2^(n-2)) → ℝ) : Up (ext ψ) := fun x h => dif_neg fun c => by omega
theorem ext_dn (ψ : Fin (2^(n-2)) → ℝ) : Dn n (ext ψ) := fun x h => dif_neg fun c => by omega

theorem ext_nonneg {ψ : Fin (2^(n-2)) → ℝ} (h : ∀ x, 0 ≤ ψ x) (x : ℕ) : 0 ≤ ext ψ x := by
  rw [ext]; split_ifs
  · exact h _
  · exact le_rfl

theorem sum_ext (hn : 2 ≤ n) (V : ℕ → ℝ) (ψ : Fin (2^(n-2)) → ℝ) :
    ∑ x : Fin (2^(n-2)), V (emb n x) * ψ x^2 = ∑ x ∈ range (2^n), V x * ext ψ x^2 := by
  rw [sum_emb hn (fun x h => by rw [ext_up ψ x h]; ring) fun x h => by rw [ext_dn ψ x h]; ring,
    ← Fin.sum_univ_eq_sum_range (fun x => V (emb n x) * ext ψ (emb n x)^2)]
  exact sum_congr rfl fun x _ => by rw [ext_emb hn]
theorem sum_ext' (hn : 2 ≤ n) (ψ : Fin (2^(n-2)) → ℝ) :
    ∑ x : Fin (2^(n-2)), ψ x^2 = ∑ x ∈ range (2^n), ext ψ x^2 := by
  have := sum_ext hn (fun _ => 1) ψ
  simpa using this

/-- The hopping part. -/
theorem sum_hop (hn : 2 ≤ n) (V : ℕ → ℕ → ℝ) (ψ : Fin (2^(n-2)) → ℝ) :
    ∑ k : Fin (n-2), ∑ x : Fin (2^(n-2)), V k (emb n x) * (ψ x * ψ ((chain g hg n).σ k x)) =
      ∑ k ∈ range (n-2), ∑ x ∈ range (2^n), V k x * (ext ψ x * ext ψ (x ^^^ ((2:ℕ) <<< k))) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ x ∈ range (2^n),
      V k x * (ext ψ x * ext ψ (x ^^^ ((2:ℕ) <<< k))))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_emb hn (fun x h => by rw [ext_up ψ x h]; ring) fun x h => by rw [ext_dn ψ x h]; ring,
    ← Fin.sum_univ_eq_sum_range (fun x => V k (emb n x) * (ext ψ (emb n x) * ext ψ
        (emb n x ^^^ ((2:ℕ) <<< (k:ℕ)))))]
  exact sum_congr rfl fun x _ => by rw [← emb_σ (g := g) (hg := hg), ext_emb hn, ext_emb hn]

theorem E_ext (hn : 2 ≤ n) (ψ : Fin (2^(n-2)) → ℝ) : (chain g hg n).E ψ = En g n (ext ψ) := by
  have dead : hh g n (n-2) (ext ψ) = ∑ x ∈ range (2^n), (g - sl x (n-2))^2 * ext ψ x^2 := by
    refine hh_dead _ fun x hx f => ext_dn ψ _ ?_
    have l : 2^(n-1) ≤ x := by by_contra c; exact f (ext_dn ψ x (by omega))
    have p : 2^n = 2^(n-1)*2 := by rw [← pow_succ]; congr 1; omega
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le l
    have hy : y < 2^(n-1) := by omega
    have := xor_high (a := n-1) (k := n-2) (u := y) (y := 1) hy (by omega)
    rw [two_shl, show n-2+1 = n-1 by omega, Nat.sub_self, pow_zero, Nat.xor_self, mul_zero,
        add_zero, mul_one, add_comm y] at this
    rw [two_shl, show n-2+1 = n-1 by omega, this]; exact hy
  have a := sum_ext hn (fun x => ∑ k ∈ range (n-2), (g - sl x k)^2 + (g - sl x (n-2))^2
      + (g - sl x (n-1))^2) ψ
  have b := sum_hop (g := g) (hg := hg) hn (fun k x => 2*(g - sl x k)) ψ
  show ∑ x : Fin (2^(n-2)), (∑ k ∈ range (n-2), (g - sl (emb n x) k)^2 + (g - sl (emb n x) (n-2))^2
      + (g - sl (emb n x) (n-1))^2) * ψ x^2 -
    ∑ k : Fin (n-2), ∑ x : Fin (2^(n-2)), 2*(g - sl (emb n x) k) * (ψ x * ψ ((chain g hg n).σ k x))
        = _
  rw [a, b, En, show n-1 = (n-2)+1 by omega, sum_range_succ, dead]
  simp only [hh, sum_sub_distrib, add_mul, sum_add_distrib, sum_mul]
  rw [sum_comm]; ring

theorem chain_pos {e : ℝ} (he : 0 ≤ e) (hn : 2 ≤ n) (ψ : Fin (2^(n-2)) → ℝ) :
    0 ≤ (chain (1+e) (by linarith) n).E ψ := by
  rw [E_ext hn]
  exact (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)).trans
      (En_pos he (by omega) _)

/-! ### Runs -/

theorem emp_same {p r k : ℕ} (h : k+1 < p ∨ p+r ≤ k+1) (x : ℕ) :
    emp p r (x ^^^ ((2:ℕ) <<< k)) = emp p r x := by
  have : (x ^^^ ((2:ℕ) <<< k))/2^p%2^r = x/2^p%2^r := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
        Nat.testBit_div_two_pow, Nat.testBit_xor, two_bit]
    by_cases c : i < r
    · rw [decide_eq_false (show ¬ i+p = k+1 by omega), Bool.xor_false]
    · rw [decide_eq_false c, Bool.false_and, Bool.false_and]
  rw [emp, emp, this]

theorem emp01 (p r x : ℕ) : emp p r x = 0 ∨ emp p r x = 1 := by unfold emp; split_ifs <;> simp
theorem emp0 (p r x : ℕ) : 0 ≤ emp p r x := by unfold emp; split_ifs <;> norm_num
theorem emp1 (p r x : ℕ) : emp p r x ≤ 1 := by unfold emp; split_ifs <;> norm_num

/-- The change of one run, on the chain. -/
def runN (g : ℝ) (n p r : ℕ) (φ : ℕ → ℝ) : ℝ := ∑ k ∈ range (n-2), ∑ x ∈ range (2^n),
  (g - sl x k) * |emp p r x - emp p r (x ^^^ ((2:ℕ) <<< k))| * (φ x * φ (x ^^^ ((2:ℕ) <<< k)))

/-- A flip changes at most `r` runs. -/
theorem few {S nr r k : ℕ} (x : ℕ) :
    ∑ p ∈ range nr, |emp (S+p) r x - emp (S+p) r (x ^^^ ((2:ℕ) <<< k))| ≤ r := by
  have h : ∀ p ∈ range nr, |emp (S+p) r x - emp (S+p) r (x ^^^ ((2:ℕ) <<< k))| ≤ if S+p ≤ k+1 ∧
      k+1 < S+p+r then 1 else 0 := by
    intro p _
    split_ifs with c
    · rw [abs_le]
      constructor <;> linarith [emp0 (S+p) r x, emp1 (S+p) r x, emp0 (S+p) r (x ^^^ ((2:ℕ) <<< k)),
          emp1 (S+p) r (x ^^^ ((2:ℕ) <<< k))]
    · rw [emp_same (by omega), sub_self, abs_zero]
  refine (sum_le_sum h).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have : ((range nr).filter fun p => S+p ≤ k+1 ∧ k+1 < S+p+r).card ≤ (range r).card := by
    refine card_le_card_of_injOn (fun p => S+p+r-(k+2)) (fun p hp => ?_) fun p hp q hq h => ?_
    · have := (mem_filter.1 hp).2
      simp only [coe_range, Set.mem_Iio]; omega
    · have h1 := (mem_filter.1 hp).2
      have h2 := (mem_filter.1 hq).2
      simp only at h; omega
  rw [card_range] at this
  exact_mod_cast this

theorem N_runs (hn : 2 ≤ n) {S nr r : ℕ} (ψ : Fin (2^(n-2)) → ℝ) :
    (chain g hg n).N (fun k x => ∑ p ∈ range nr, |emp (S+p) r (emb n x)
    - emp (S+p) r (emb n ((chain g hg n).σ k x))|) ψ =
      ∑ p ∈ range nr, runN g n (S+p) r (ext ψ) := by
  have b := sum_hop (g := g) (hg :=
    hg) hn (fun k x => ∑ p ∈ range nr, (g - sl x k) * |emp (S+p) r x
      - emp (S+p) r (x ^^^ ((2:ℕ) <<< k))|) ψ
  have a : (chain g hg n).N (fun k x => ∑ p ∈ range nr, |emp (S+p) r (emb n x)
      - emp (S+p) r (emb n ((chain g hg n).σ k x))|) ψ =
      ∑ k : Fin (n-2), ∑ x : Fin (2^(n-2)), (∑ p ∈ range nr,
          (g - sl (emb n x) k) * |emp (S+p) r (emb n x) - emp (S+p) r
          (emb n x ^^^ ((2:ℕ) <<< (k:ℕ)))|) *
        (ψ x * ψ ((chain g hg n).σ k x)) := by
    refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
    show 2*(g - sl (emb n x) k) * (∑ p ∈ range nr, |emp (S+p) r (emb n x)
        - emp (S+p) r (emb n ((chain g hg n).σ k x))|) * (ψ x * ψ ((chain g hg n).σ k x)) / 2 = _
    rw [emb_σ, ← mul_sum]; ring
  rw [a, b]
  simp only [runN, sum_mul]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_comm

end
end Theory.KitaevGap.Window
