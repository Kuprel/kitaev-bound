import Mathlib

/-! Integers as rows of numbers, `w` bits per place. Entries may be negative. Bounds on the entries are carried
along, so no digit is ever read from a computed row. Kernel tests on such rows. -/

set_option autoImplicit false
namespace Theory.KitaevCut.Block
open Finset

abbrev Code := ℕ → ℕ

/-- The row `x` has entries `r 0, …, r (m-1)`, all of size at most `β`. -/
def Rep (w m : ℕ) (x : ℤ) (r : ℕ → ℤ) (β : ℤ) : Prop :=
  x = ∑ j ∈ range m, r j * 2^(w*j) ∧ ∀ j < m, |r j| ≤ β

namespace Rep
variable {w m : ℕ} {x y : ℤ} {r s : ℕ → ℤ} {β γ : ℤ}

theorem add (h : Rep w m x r β) (k : Rep w m y s γ) : Rep w m (Int.add x y) (fun j => r j + s j) (β+γ) := by
  refine ⟨?_, fun j hj => (abs_add_le _ _).trans (add_le_add (h.2 j hj) (k.2 j hj))⟩
  show x + y = _
  rw [h.1, k.1, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem sub (h : Rep w m x r β) (k : Rep w m y s γ) : Rep w m (Int.sub x y) (fun j => r j - s j) (β+γ) := by
  refine ⟨?_, fun j hj => (abs_sub _ _).trans (add_le_add (h.2 j hj) (k.2 j hj))⟩
  show x - y = _
  rw [h.1, k.1, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

theorem smul {c δ : ℤ} (hc : |c| ≤ δ) (h : Rep w m x r β) : Rep w m (Int.mul c x) (fun j => c * r j) (δ*β) := by
  refine ⟨?_, fun j hj => ?_⟩
  · show c * x = _
    rw [h.1, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  · rw [abs_mul]; exact mul_le_mul hc (h.2 j hj) (abs_nonneg _) ((abs_nonneg _).trans hc)

theorem zero : Rep w m 0 (fun _ => 0) 0 := by simp [Rep]

theorem mono (h : Rep w m x r β) (k : β ≤ γ) : Rep w m x r γ := ⟨h.1, fun j hj => (h.2 j hj).trans k⟩

theorem congr (h : Rep w m x r β) (k : ∀ j < m, r j = s j) : Rep w m x s β :=
  ⟨h.1.trans (sum_congr rfl fun j hj => by rw [k j (mem_range.1 hj)]), fun j hj => by rw [← k j hj]; exact h.2 j hj⟩

theorem single {i : ℕ} (hi : i < m) {c : ℤ} (hc : |c| ≤ β) :
    Rep w m (Int.mul c (Int.ofNat (Nat.pow 2 (Nat.mul w i)))) (fun j => if j = i then c else 0) β := by
  refine ⟨?_, fun j _ => ?_⟩
  · show c * ((2^(w*i) : ℕ):ℤ) = _
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_range, if_pos hi]; push_cast; rfl
  · show |if j = i then c else 0| ≤ β
    split_ifs
    · exact hc
    · rw [abs_zero]; exact (abs_nonneg _).trans hc
end Rep

/-- `∑ k < n, f k`, for the kernel. -/
noncomputable def total (f : ℕ → ℤ) (n : ℕ) : ℤ := Nat.rec (0:ℤ) (fun k ih => Int.add (f k) ih) n
theorem total_eq (f : ℕ → ℤ) (n : ℕ) : total f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : total f (n+1) = f n + total f n := rfl
    rw [this, ih, sum_range_succ, add_comm]
/-- The same on natural numbers. -/
noncomputable def sumN (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun k ih => Nat.add ih (f k)) n
theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : sumN f (n+1) = sumN f n + f n := rfl
    rw [this, ih, sum_range_succ]

theorem Rep.total {w m n : ℕ} {f : ℕ → ℤ} {r : ℕ → ℕ → ℤ} {β : ℤ} (h : ∀ k < n, Rep w m (f k) (r k) β) :
    Rep w m (total f n) (fun j => ∑ k ∈ range n, r k j) (n*β) := by
  induction n with
  | zero =>
    show Rep w m 0 (fun j => ∑ k ∈ range 0, r k j) _
    simpa using Rep.zero
  | succ n ih =>
    have := (h n n.lt_succ_self).add (ih fun k hk => h k (by omega))
    refine (this.mono (by push_cast; linarith)).congr fun j _ => ?_
    rw [sum_range_succ, add_comm]

/-! ### Digits -/

theorem digits (w x m : ℕ) (h : x < 2^(w*m)) : ∑ j ∈ range m, x / 2^(w*j) % 2^w * 2^(w*j) = x := by
  induction m generalizing x with
  | zero => simp at h ⊢; omega
  | succ m ih =>
    have hm : x % 2^(w*m) < 2^(w*m) := Nat.mod_lt _ (by positivity)
    have e : ∑ j ∈ range m, x / 2^(w*j) % 2^w * 2^(w*j) = ∑ j ∈ range m, x % 2^(w*m) / 2^(w*j) % 2^w * 2^(w*j) := by
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hj
      congr 1
      rw [show w*(j+c+1) = w*j + (w + w*c) by ring, pow_add, Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
    rw [sum_range_succ, e, ih _ hm, Nat.mod_eq_of_lt (a := x / 2^(w*m))]
    · exact Nat.mod_add_div' _ _
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      rwa [show w + w*m = w*(m+1) by ring]

theorem sum_digits {w m : ℕ} {z : ℕ → ℕ} (hz : ∀ j < m, z j < 2^w) : ∑ j ∈ range m, z j * 2^(w*j) < 2^(w*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := ih fun j hj => hz j (by omega)
    have b := Nat.mul_le_mul_right (2^(w*m)) (Nat.succ_le_of_lt (hz m m.lt_succ_self))
    rw [sum_range_succ, show w*(m+1) = w + w*m by ring, pow_add]
    rw [Nat.succ_mul] at b; omega

theorem digit_sum {w m : ℕ} {z : ℕ → ℕ} (hz : ∀ j < m, z j < 2^w) {i : ℕ} (hi : i < m) :
    (∑ j ∈ range m, z j * 2^(w*j)) / 2^(w*i) % 2^w = z i := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show i+c+1 = (i+1)+c by ring, sum_range_add, sum_range_succ]
  have a := sum_digits (m := i) fun j hj => hz j (by omega)
  have b : ∑ x ∈ range c, z (i+1+x) * 2^(w*(i+1+x)) = 2^(w*i) * (2^w * ∑ x ∈ range c, z (i+1+x) * 2^(w*x)) := by
    rw [mul_sum, mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [show w*(i+1+x) = w*i + (w + w*x) by ring, pow_add, pow_add]; ring
  rw [b, show ∀ a c d : ℕ, a + c*2^(w*i) + 2^(w*i)*(2^w*d) = a + 2^(w*i)*(c + 2^w*d) from fun a c d => by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt a, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hz i (by omega))]

theorem land_add {k a b c d : ℕ} (ha : a < 2^k) (hc : c < 2^k) : (a + b*2^k) &&& (c + d*2^k) = (a &&& c) + (b &&& d)*2^k := by
  have hac : a &&& c < 2^k := lt_of_le_of_lt Nat.and_le_left ha
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, show a+b*2^k = 2^k*b+a by ring, show c+d*2^k = 2^k*d+c by ring, show (a &&& c)+(b &&& d)*2^k = 2^k*(b &&& d)+(a &&& c) by ring,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_two_pow_mul_add _ hac]
  split_ifs <;> rw [Nat.testBit_and]

/-- `land` acts place by place. -/
theorem land_sum {w m : ℕ} {z μ : ℕ → ℕ} (hz : ∀ j < m, z j < 2^w) (hμ : ∀ j < m, μ j < 2^w) :
    (∑ j ∈ range m, z j * 2^(w*j)) &&& (∑ j ∈ range m, μ j * 2^(w*j)) = ∑ j ∈ range m, (z j &&& μ j) * 2^(w*j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, land_add (sum_digits fun j hj => hz j (by omega)) (sum_digits fun j hj => hμ j (by omega)),
      ih (fun j hj => hz j (by omega)) fun j hj => hμ j (by omega)]

theorem sum_square {M : Type*} [AddCommMonoid M] (a m : ℕ) (g : ℕ → M) : ∑ n ∈ range (a*m), g n = ∑ i ∈ range a, ∑ j ∈ range m, g (m*i+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_comm a m]

/-- `∑ j < m, c 2^(w j)`, by one division. -/
def geo (w c m : ℕ) : ℕ := Nat.mul c (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w m)) 1) (Nat.sub (Nat.pow 2 w) 1))
theorem geo_eq {w : ℕ} (hw : 0 < w) (c m : ℕ) : geo w c m = ∑ j ∈ range m, c * 2^(w*j) := by
  have h : 2 ≤ 2^w := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw : 2^1 ≤ 2^w)
  show c * ((2^(w*m) - 1)/(2^w - 1)) = _
  rw [pow_mul, ← Nat.geomSum_eq h, mul_sum]
  exact sum_congr rfl fun j _ => by rw [pow_mul]

/-! ### Signs of all entries at once -/

/-- All entries of a row are nonnegative. `Z` is the row with `2^(w-1)` everywhere. -/
def nonneg (Z : ℕ) (x : ℤ) : Bool := Nat.beq (Nat.land (Int.toNat (Int.add x (Int.ofNat Z))) Z) Z

theorem nonneg_sound {w m : ℕ} (hw : 0 < w) {x : ℤ} {r : ℕ → ℤ} {β : ℤ} (h : Rep w m x r β) (hβ : β < 2^(w-1))
    (t : nonneg (geo w (2^(w-1)) m) x = true) : ∀ j < m, 0 ≤ r j := by
  have e2 : 2^w = 2*2^(w-1) := by rw [← pow_succ']; congr 1; omega
  have p1 : 0 < 2^(w-1) := by positivity
  let z : ℕ → ℕ := fun j => (r j + 2^(w-1)).toNat
  have zc : ∀ j < m, (z j : ℤ) = r j + 2^(w-1) := fun j hj => Int.toNat_of_nonneg (by linarith [(abs_le.1 (h.2 j hj)).1])
  have zl : ∀ j < m, z j < 2^w := fun j hj => by
    have := zc j hj
    have b := (abs_le.1 (h.2 j hj)).2
    have : (z j : ℤ) < ((2^w : ℕ):ℤ) := by rw [e2]; push_cast; linarith
    exact_mod_cast this
  have hp : ∀ j < m, (fun _ => 2^(w-1)) j < 2^w := fun _ _ => by show 2^(w-1) < 2^w; omega
  rw [geo_eq hw] at t
  have ex : Int.toNat (Int.add x (Int.ofNat (∑ j ∈ range m, 2^(w-1) * 2^(w*j)))) = ∑ j ∈ range m, z j * 2^(w*j) := by
    have : x + ((∑ j ∈ range m, 2^(w-1) * 2^(w*j) : ℕ):ℤ) = ((∑ j ∈ range m, z j * 2^(w*j) : ℕ):ℤ) := by
      rw [h.1]; push_cast
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j hj => by rw [zc j (mem_range.1 hj)]; ring
    show (x + ((∑ j ∈ range m, 2^(w-1) * 2^(w*j) : ℕ):ℤ)).toNat = _
    rw [this, Int.toNat_natCast]
  intro i hi
  have t : (∑ j ∈ range m, z j * 2^(w*j)) &&& (∑ j ∈ range m, 2^(w-1) * 2^(w*j)) = ∑ j ∈ range m, 2^(w-1) * 2^(w*j) := by
    rw [← ex]; exact Nat.eq_of_beq_eq_true t
  rw [land_sum zl hp] at t
  have k := congrArg (fun y => y / 2^(w*i) % 2^w) t
  beta_reduce at k
  rw [digit_sum (fun j hj => lt_of_le_of_lt Nat.and_le_left (zl j hj)) hi, digit_sum hp hi] at k
  have := Nat.and_le_left (n := z i) (m := 2^(w-1))
  rw [k] at this
  have : ((2^(w-1) : ℕ):ℤ) ≤ (z i : ℤ) := by exact_mod_cast this
  rw [zc i hi] at this; push_cast at this; linarith

/-! ### The criterion -/

/-- `T` is positive if it is `∑ σ C Cᵀ + m β` up to errors `β`. -/
theorem psd {m n : ℕ} {T C : ℕ → ℕ → ℤ} {σ : ℕ → ℤ} {β : ℤ} (hβ : 0 ≤ β) (hσ : ∀ k < n, 0 ≤ σ k)
    (h : ∀ i < m, ∀ j < m, |T i j - (if j = i then m*β else 0) - ∑ k ∈ range n, σ k * (C k i * C k j)| ≤ β)
    (v : ℕ → ℝ) : 0 ≤ ∑ i ∈ range m, ∑ j ∈ range m, (T i j:ℝ) * (v i * v j) := by
  have hβ' : (0:ℝ) ≤ β := by exact_mod_cast hβ
  have cs := sq_sum_le_card_mul_sum_sq (s := range m) (f := fun i => |v i|)
  rw [card_range] at cs
  have key : ∀ i ∈ range m, ∀ j ∈ range m, (if j = i then (m:ℝ)*β * (v i * v j) else 0) +
      (∑ k ∈ range n, (σ k:ℝ) * (((C k i:ℝ) * v i) * (C k j * v j))) - β * (|v i| * |v j|) ≤ (T i j:ℝ) * (v i * v j) := by
    intro i hi j hj
    have q := h i (mem_range.1 hi) j (mem_range.1 hj)
    have q : |(T i j:ℝ) - (if j = i then (m:ℝ)*β else 0) - ∑ k ∈ range n, (σ k:ℝ) * ((C k i:ℝ) * C k j)| ≤ β := by exact_mod_cast q
    have a := neg_abs_le (((T i j:ℝ) - (if j = i then (m:ℝ)*β else 0) - ∑ k ∈ range n, (σ k:ℝ) * ((C k i:ℝ) * C k j)) * (v i * v j))
    rw [abs_mul] at a
    have b := mul_le_mul_of_nonneg_right q (abs_nonneg (v i * v j))
    rw [abs_mul (v i)] at b a
    have c : ∑ k ∈ range n, (σ k:ℝ) * (((C k i:ℝ) * v i) * (C k j * v j)) = (∑ k ∈ range n, (σ k:ℝ) * ((C k i:ℝ) * C k j)) * (v i * v j) := by
      rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
    rw [c]
    split_ifs at a b ⊢ <;> linarith
  refine le_trans ?_ (sum_le_sum fun i hi => sum_le_sum fun j hj => key i hi j hj)
  simp only [sum_sub_distrib, sum_add_distrib]
  have e1 : ∑ i ∈ range m, ∑ j ∈ range m, (if j = i then (m:ℝ)*β * (v i * v j) else 0) = β * (m * ∑ i ∈ range m, |v i|^2) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_ite_eq', if_pos hi, sq_abs]; ring
  have e2 : ∑ i ∈ range m, ∑ j ∈ range m, ∑ k ∈ range n, (σ k:ℝ) * (((C k i:ℝ) * v i) * (C k j * v j)) =
      ∑ k ∈ range n, (σ k:ℝ) * (∑ i ∈ range m, (C k i:ℝ) * v i)^2 := by
    have : ∀ k, (σ k:ℝ) * (∑ i ∈ range m, (C k i:ℝ) * v i)^2 = ∑ i ∈ range m, ∑ j ∈ range m, (σ k:ℝ) * (((C k i:ℝ) * v i) * (C k j * v j)) :=
      fun k => by rw [sq, sum_mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_sum]
    simp only [this]
    symm
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have e3 : ∑ i ∈ range m, ∑ j ∈ range m, β * (|v i| * |v j|) = β * (∑ i ∈ range m, |v i|)^2 := by
    rw [sq, sum_mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_sum]
  rw [e1, e2, e3]
  have s : 0 ≤ ∑ k ∈ range n, (σ k:ℝ) * (∑ i ∈ range m, (C k i:ℝ) * v i)^2 :=
    sum_nonneg fun k hk => mul_nonneg (by exact_mod_cast hσ k (mem_range.1 hk)) (sq_nonneg _)
  have := mul_le_mul_of_nonneg_left cs hβ'
  linarith

end Theory.KitaevCut.Block
