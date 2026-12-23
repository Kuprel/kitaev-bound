import Kitaev.Gap.RSum

/-! The energy of a function on the ring, its runs of empty sites, and the certificate for the
change of the runs. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Theory.KitaevGap.Ring
open Finset Theory.ManyBitPauli KitaevPauli KitaevPauli.Ring
open KitaevCut.Window
open scoped Fin.CommRing
noncomputable section

variable {N : ℕ} [NeZero N]

/-- The energy of a real function. The term of the site `i` sees `L_i` and flips the sites `i+1`,
`i+2`. -/
def EF (g : ℝ) (f : Bits N → ℝ) :
    ℝ := ∑ i, ∑ x, ((g - Ls x i)^2 * f x^2 - 2*(g - Ls x i) * (f x * f (pairFlip (i+1) x)))

/-- One if the `r` sites from `i` on are empty. -/
def run (r : ℕ) (i : Fin N) (x : Bits N) : ℝ := if ∀ p < r, x (i + (p : Fin N)) = 1 then 1 else 0
/-- The number of places where a run of `r` empty sites starts. -/
def cnt (r : ℕ) (x : Bits N) : ℝ := ∑ i, run r i x
/-- The change of the runs under the flips. -/
def Noi (g : ℝ) (r : ℕ) (f : Bits N → ℝ) :
    ℝ := ∑ i, ∑ k, ∑ x, (g - Ls x k) * |run r i x - run r i (pairFlip (k+1) x)|
    * (f x * f (pairFlip (k+1) x))

theorem run_or (r : ℕ) (i : Fin N) (x : Bits N) : run r i x = 0 ∨ run r i x = 1 := by
  rw [run]; split_ifs <;> simp
theorem run_nonneg (r : ℕ) (i : Fin N) (x : Bits N) : 0 ≤ run r i x := by
  rcases run_or r i x with h | h <;> rw [h]; norm_num
theorem cnt_nonneg (r : ℕ) (x : Bits N) : 0 ≤ cnt r x := sum_nonneg fun i _ => run_nonneg r i x
theorem Ls_or (x : Bits N) (i : Fin N) : Ls x i = 1 ∨ Ls x i = -1 := by
  rw [Ls, z]; split_ifs <;> simp
theorem Ls_le (x : Bits N) (i : Fin N) : Ls x i ≤ 1 := by
  rcases Ls_or x i with h | h <;> rw [h]; norm_num

/-- A sum over the ring, counted from the site `j`. -/
theorem sum_from {M : Type} [AddCommMonoid M] (j : Fin N) (h : Fin N → M) :
    ∑ i, h i = ∑ p ∈ range N, h (j + (p : Fin N)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun p => h (j + (p : Fin N)))]
  refine (Fintype.sum_equiv (Equiv.addLeft j) _ _ fun i => ?_).symm
  rw [Equiv.coe_addLeft, Fin.cast_val_eq_self]

theorem pair_run {r : ℕ} (i k : Fin N) (h : ∀ p < r, i + (p : Fin N) ≠ k ∧ i + (p : Fin N) ≠ k+1)
    (x : Bits N) : run r i (pairFlip k x) = run r i x := by
  rw [run, run]
  refine if_congr (forall₂_congr fun p hp => ?_) rfl rfl
  rw [pairFlip, flip_other (h p hp).2, flip_other (h p hp).1]

theorem emp_run (j : Fin N) {lo r : ℕ} (h : lo+r ≤ N) {t : ℕ} (ht : t < 2^N) :
    emp lo r t = run r (j + (lo : Fin N)) (dec j t) := by
  rw [emp, run]
  refine if_congr ?_ rfl rfl
  have b : ∀ p < r, (dec j t (j + (lo : Fin N) + (p : Fin N)) = 1 ↔ t.testBit (lo+p) = false) :=
    fun p hp => by
    have e : (j + (lo : Fin N) + (p : Fin N) - j).val = lo+p := by
      rw [show j + (lo : Fin N) + (p : Fin N) - j = ((lo+p : ℕ) : Fin N) by push_cast; ring,
          Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [dec, e]; cases t.testBit (lo+p) <;> simp
  constructor
  · intro H p hp
    rw [b p hp]
    have := congrArg (·.testBit p) H
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit,
        decide_eq_true hp, Bool.true_and] at this
    rwa [add_comm]
  · intro H
    refine Nat.eq_of_testBit_eq fun p => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit]
    by_cases hp : p < r
    · rw [add_comm, (b p hp).1 (H p hp), Bool.and_false]
    · rw [decide_eq_false hp, Bool.false_and]

/-! ### Windows on the ring -/

theorem RQ_one {w : ℕ} (h : w ≤ N) (f : Bits N → ℝ) : RQ w one f = N * ∑ x, f x^2 := by
  have e : ∀ j : Fin N, Q N 0 w one (fr f j) = ∑ x, f x^2 :=
    fun j => (Q_one (by omega) _).trans (sum_dec j fun x => f x^2)
  rw [RQ, sum_congr rfl fun j _ => e j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem RQ_bond {w i : ℕ} (h : w ≤ N) (h1 : 1 ≤ i) (h2 : i+1 < w) (g : ℝ) (f : Bits N → ℝ) :
    RQ w (bond g i) f = EF g f := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
  have e : ∀ j : Fin N, Q N 0 w (bond g (i+1)) (fr f j) = ∑ x,
      ((g - Ls x (j + (i : Fin N)))^2 * f x^2 - 2*(g - Ls x (j + (i : Fin N)))
      * (f x * f (pairFlip (j + (i : Fin N) + 1) x))) := by
    intro j
    rw [Q_bond g (by omega) h1 h2, zero_add, hk, ← sum_dec j]
    refine sum_congr rfl fun t ht => ?_
    rw [Nat.add_sub_cancel, ← Ls_dec j t (by omega : i < N), fr, fr,
        dec_flip j t (by omega : i+1+1 < N)]
    push_cast; rw [← add_assoc]
  rw [RQ, sum_congr rfl fun j _ => e j, EF]
  exact Fintype.sum_equiv (Equiv.addRight (i : Fin N)) _ _ fun j => rfl

theorem RQ_full {r : ℕ} (h : r+3 ≤ N) (f : Bits N → ℝ) :
    RQ (r+3) (fullM r) f = ∑ x, cnt r x * f x^2 := by
  have e : ∀ j : Fin N, Q N 0 (r+3) (fullM r) (fr f j) = ∑ x, run r (j+2) x * f x^2 := by
    intro j
    rw [Q_fullM (by omega), zero_add, ← sum_dec j]
    refine sum_congr rfl fun t ht => ?_
    rw [emp_run j (by omega) (mem_range.1 ht), fr]; rfl
  simp only [RQ, e, cnt, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addRight (2 : Fin N)) _ _ fun j => rfl

theorem RQ_touch {r : ℕ} (h : r+3 ≤ N) (g : ℝ) (f : Bits N → ℝ) :
    RQ (r+3) (touch g r) f = Noi g r f := by
  have e : ∀ j : Fin N, Q N 0 (r+3) (touch g r) (fr f j) =
      ∑ k, ∑ x, (g - Ls x k) * |run r (j+2) x - run r (j+2) (pairFlip (k+1) x)|
          * (f x * f (pairFlip (k+1) x)) := by
    intro j
    rw [sum_from j]
    have sp : ∀ h' : ℕ → ℝ, ∑ p ∈ range N, h' p = ∑ p ∈ range (r+1), h' p + ∑ p ∈ range (N-(r+1)),
        h' (r+1+p) := fun h' => by
      rw [← sum_range_add, Nat.add_sub_cancel' (by omega)]
    rw [sp, sum_eq_zero (s := range (N-(r+1))) fun p hp => sum_eq_zero fun x _ => ?_, add_zero]
    · rw [Q_touch (by omega), runN]
      have z : ∀ k, (k < 1 ∨ 1+r < k) → ∑ x ∈ range (2^N),
          (g - sl x k) * |emp (0+2) r x - emp (0+2) r (x ^^^ msk N k)|
              * (fr f j x * fr f j (x ^^^ msk N k)) = 0 := fun k hk =>
        sum_eq_zero fun x _ => by rw [emp_same (by omega), sub_self, abs_zero, mul_zero, zero_mul]
      rw [show N+1 = 1+((r+1)+(N-r-1)) by omega, sum_range_add, sum_range_add _ (r+1),
        sum_eq_zero fun k hk => z k (Or.inl (mem_range.1 hk)), zero_add,
        sum_eq_zero (s := range (N-r-1)) fun k _ => z _ (Or.inr (by omega)), add_zero]
      refine sum_congr rfl fun p hp => ?_
      have hp := mem_range.1 hp
      rw [← sum_dec j]
      refine sum_congr rfl fun t ht => ?_
      have ht := mem_range.1 ht
      have q : 3 <<< (p+1) < 2^N := three_lt (by omega)
      have m : msk N (1+p) = 3 <<< (p+1) := by rw [msk, add_comm 1 p, Nat.mod_eq_of_lt q]
      have fl : dec j (t ^^^ (3 <<< (p+1))) = pairFlip (j + (p : Fin N) + 1) (dec j t) := by
        rw [dec_flip j t (by omega : p+1+1 < N)]; push_cast; rw [← add_assoc]
      rw [m, sl, if_neg (by omega), show 1+p-1 = p by omega, ← Ls_dec j t (by omega : p < N),
          emp_run j (by omega) ht,
        emp_run j (by omega) (Nat.xor_lt_two_pow ht q), fr, fr, fl]
      rfl
    · have hp := mem_range.1 hp
      rw [pair_run, sub_self, abs_zero, mul_zero, zero_mul]
      intro q hq
      have ne : ∀ a b : ℕ, a < N → b < N → a ≠ b → j + (a : Fin N) ≠ j + (b : Fin N) :=
        fun a b ha hb hab H => hab (by
        have := congrArg Fin.val (add_left_cancel H)
        rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
      have c0 : j + 2 + (q : Fin N) = j + ((q+2 : ℕ) : Fin N) := by push_cast; ring
      constructor
      · rw [c0, show j + ((r+1+p : ℕ) : Fin N) + 1 = j + ((r+1+p+1 : ℕ) : Fin N) by push_cast; ring]
        rcases Nat.lt_or_ge (r+1+p+1) N with c | c
        · exact ne _ _ (by omega) c (by omega)
        · have : r+1+p+1 = N := by omega
          rw [this, Fin.natCast_self, show (0 : Fin N) = ((0:ℕ) : Fin N) by simp]
          exact ne _ _ (by omega) (by omega) (by omega)
      · rw [c0, show j + ((r+1+p : ℕ) : Fin N) + 1 + 1 = j
            + ((r+1+p+2 : ℕ) : Fin N) by push_cast; ring]
        rcases Nat.lt_or_ge (r+1+p+2) N with c | c
        · exact ne _ _ (by omega) c (by omega)
        · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le c
          rw [show ((r+1+p+2 : ℕ) : Fin N) = ((u:ℕ) : Fin N)
              by rw [hu, Nat.cast_add N u, Fin.natCast_self, zero_add]]
          exact ne _ _ (by omega) (by omega) (by omega)
  rw [RQ, sum_congr rfl fun j _ => e j, Noi]
  exact Fintype.sum_equiv (Equiv.addRight (2 : Fin N)) _ _ fun j => rfl

/-! ### Absolute values -/

theorem abs_EF {g : ℝ} (hg : 1 ≤ g) (f : Bits N → ℝ) : EF g (fun x => |f x|) ≤ EF g f := by
  refine sum_le_sum fun i _ => sum_le_sum fun x _ => ?_
  have h1 : 0 ≤ 2*(g - Ls x i) := by have := Ls_le x i; linarith
  have h2 : f x * f (pairFlip (i+1) x) ≤ |f x| * |f (pairFlip (i+1) x)| := by
    rw [← abs_mul]; exact le_abs_self _
  rw [sq_abs]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h2 h1) _

theorem abs_Noi {g : ℝ} (hg : 1 ≤ g) (r : ℕ) (f : Bits N → ℝ) :
    Noi g r f ≤ Noi g r fun x => |f x| := by
  refine sum_le_sum fun i _ => sum_le_sum fun k _ => sum_le_sum fun x _ => ?_
  have h1 : 0 ≤ g - Ls x k := by have := Ls_le x k; linarith
  have h2 : f x * f (pairFlip (k+1) x) ≤ |f x| * |f (pairFlip (k+1) x)| := by
    rw [← abs_mul]; exact le_abs_self _
  exact mul_le_mul_of_nonneg_left h2 (mul_nonneg h1 (abs_nonneg _))

/-! ### Cutting at all runs -/

/-- One row of the energy. -/
def Fr (g : ℝ) (f : Bits N → ℝ) (x : Bits N) :
    ℝ := ∑ i, ((g - Ls x i)^2 * f x - 2*(g - Ls x i) * f (pairFlip (i+1) x))

theorem EF_row (g : ℝ) (f : Bits N → ℝ) : EF g f = ∑ x, f x * Fr g f x := by
  rw [EF, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Fr, mul_sum]; exact sum_congr rfl fun i _ => by ring

theorem Ls_pair (hN : 2 < N) (i : Fin N) (x : Bits N) : Ls (pairFlip (i+1) x) i = Ls x i := by
  have c : ∀ a : ℕ, 0 < a → a < N → i ≠ i + (a : Fin N) := fun a h0 h1 h => by
    have := congrArg Fin.val (add_eq_left.1 h.symm)
    rw [Fin.val_natCast, Nat.mod_eq_of_lt h1, Fin.val_zero] at this
    omega
  have c1 := c 1 (by norm_num) (by omega)
  have c2 := c 2 (by norm_num) hN
  rw [Nat.cast_one] at c1
  rw [show ((2:ℕ) : Fin N) = 1+1 by norm_num, ← add_assoc] at c2
  rw [Ls, Ls, pairFlip, flip_other c2, flip_other c1]

theorem pair_pair (i : Fin N) (x : Bits N) : pairFlip i (pairFlip i x) = x := by
  have flip_flip : ∀ (i j : Fin N) (x : Bits N), Ring.flip i (Ring.flip j x)
      = Ring.flip j (Ring.flip i x) := fun i j x => by
    funext k; simp only [Ring.flip]; split <;> split <;> rfl
  rw [pairFlip, pairFlip, flip_flip i (i+1), flip_twice, flip_twice]

/-- **The energies of all cut functions.** -/
theorem cut_all (hN : 2 < N) (g : ℝ) (r : ℕ) (f : Bits N → ℝ) :
    ∑ j, EF g (fun x => run r j x * f x) = ∑ x, cnt r x * (f x * Fr g f x) + Noi g r f := by
  have one_ : ∀ j i : Fin N, ∑ x, ((g - Ls x i)^2 * (run r j x * f x)^2
      - 2*(g - Ls x i) * (run r j x * f x * (run r j (pairFlip (i+1) x) * f (pairFlip (i+1) x)))) =
      ∑ x, run r j x * (f x * ((g - Ls x i)^2 * f x - 2*(g - Ls x i) * f (pairFlip (i+1) x))) +
      ∑ x, (g - Ls x i) * |run r j x - run r j (pairFlip (i+1) x)| * (f x * f (pairFlip (i+1) x)) :=
        by
    intro j i
    -- the change of a run, made symmetric
    have s : ∑ x, (g - Ls x i) * (run r j x - run r j (pairFlip (i+1) x))
        * (f x * f (pairFlip (i+1) x)) = 0 := by
      have e : ∑ x, (g - Ls x i) * (run r j (pairFlip (i+1) x) - run r j x)
          * (f (pairFlip (i+1) x) * f x) =
          ∑ x, (g - Ls x i) * (run r j x - run r j (pairFlip (i+1) x))
              * (f x * f (pairFlip (i+1) x)) :=
        Fintype.sum_bijective (pairFlip (i+1)) (Function.Involutive.bijective (pair_pair (i+1))) _ _
            fun x => by rw [pair_pair, Ls_pair hN]
      have : ∑ x, (g - Ls x i) * (run r j (pairFlip (i+1) x) - run r j x)
          * (f (pairFlip (i+1) x) * f x) =
          -∑ x, (g - Ls x i) * (run r j x - run r j (pairFlip (i+1) x))
              * (f x * f (pairFlip (i+1) x)) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by ring
      linarith
    rw [← add_zero (∑ x, run r j x * _ + _), ← s, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rcases run_or r j x with h | h <;> rcases run_or r j (pairFlip (i+1) x) with h' | h' <;>
        rw [h, h'] <;> norm_num <;> ring
  have two :
      ∀ j, ∑ i, ∑ x,
      run r j x * (f x * ((g - Ls x i)^2 * f x - 2*(g - Ls x i) * f (pairFlip (i+1) x))) = ∑ x,
      run r j x * (f x * Fr g f x) := by
    intro j
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Fr, ← mul_sum, ← mul_sum]
  simp only [EF, one_, sum_add_distrib, two]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [cnt, sum_mul]

end
end Theory.KitaevGap.Ring
