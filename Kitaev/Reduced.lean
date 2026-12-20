import Kitaev.Verify

/-!
# Spin certificates with a smaller endpoint matrix

Two ingredients reduce the order by a factor of four. A boundary
correction moves part of the bracket one site to the left. The
remaining matrix commutes with the last flip, whose two eigenspaces
are interchanged by parity.

The final theorem assumes two finite matrix inequalities. The
external integer checkers for those inequalities are in checks/spin.
-/

set_option autoImplicit false
namespace Theory.KitaevReduced
open Matrix Set ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
  KitaevBound KitaevLimit KitaevBlock
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Qubit (σx σz)
noncomputable section

variable {n : ℕ}

private def p : BitMat := (1/2 : ℝ) • ((1 : BitMat) + σx)
private def q : BitMat := 1-p

private theorem p_sq : p * p = p := by
  unfold p
  rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, mul_add, mul_one, sx_sq]
  module

private theorem q_sq : q * q = q := by
  rw [q, sub_mul, one_mul, mul_sub, mul_one, p_sq, sub_self, sub_zero]

private theorem p_herm : pᴴ = p := by
  rw [p, conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_one, sx_herm]

private theorem q_herm : qᴴ = q := by
  rw [q, conjTranspose_sub, conjTranspose_one, p_herm]

private theorem swap_p : σz * p * σz = q := by
  rw [q, p, mul_smul_comm, smul_mul_assoc, mul_add, mul_one, add_mul, sz_sq,
    mul_assoc, sx_sz, mul_neg, ← mul_assoc, sz_sq, one_mul]
  module

private theorem swap_q : σz * q * σz = p := by
  rw [q, mul_sub, mul_one, sub_mul, sz_sq, swap_p, q, sub_sub_cancel]

private theorem back_add_right (A : Register n) (X Y : BitMat) :
    back A (X+Y) = back A X + back A Y := by
  ext; simp [back_apply, mul_add]

private theorem back_zero_right (A : Register n) : back A 0 = 0 := by
  ext; simp [back_apply]

private def pair (A B : Register n) := back A p + back B q

private theorem pair_same (A : Register n) : pair A A = back A 1 := by
  rw [pair, ← back_add_right, q, add_sub_cancel]

private theorem pair_neg (A : Register n) : pair A (-A) = back A σx := by
  rw [pair, back_neg, ← neg_back, ← back_add_right]
  have he : p + -q = σx := by unfold q p; module
  rw [he]

private theorem pair_add (A B C D : Register n) :
    pair (A+B) (C+D) = pair A C + pair B D := by
  rw [pair, pair, pair, back_add, back_add]; abel

private theorem pair_smul (A B : Register n) (r : ℝ) :
    pair (r • A) (r • B) = r • pair A B := by
  rw [pair, back_smul, back_smul, pair, smul_add]

private theorem pair_mul (A B C D : Register n) :
    pair A B * pair C D = pair (A*C) (B*D) := by
  have hpq : p*q = 0 := by rw [q, mul_sub, mul_one, p_sq, sub_self]
  have hqp : q*p = 0 := by rw [q, sub_mul, one_mul, p_sq, sub_self]
  simp only [pair, add_mul, mul_add, back_mul, p_sq, q_sq, hpq, hqp,
    back_zero_right, add_zero, zero_add]

private theorem pair_herm {A B : Register n} (h : Aᴴ = A) (g : Bᴴ = B) :
    (pair A B)ᴴ = pair A B := by
  rw [pair, conjTranspose_add, back_star, back_star, h, g, p_herm, q_herm]

private theorem pair_mono {A B C D : Register n} (h : A ≤ C) (g : B ≤ D) :
    pair A B ≤ pair C D := by
  have hp := posSemidef_conjTranspose_mul_self p
  have hq := posSemidef_conjTranspose_mul_self q
  rw [p_herm, p_sq] at hp
  rw [q_herm, q_sq] at hq
  apply add_le_add
  · rw [← sub_nonneg, ← back_sub, nonneg_iff_posSemidef]
    exact ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).kronecker hp).submatrix _
  · rw [← sub_nonneg, ← back_sub, nonneg_iff_posSemidef]
    exact ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr g)).kronecker hq).submatrix _

private def twist (A : Register n) := parity n * A * parity n

theorem parity_herm (k : ℕ) : (parity k)ᴴ = parity k := by
  induction k with
  | zero => rw [parity_zero, conjTranspose_one]
  | succ k ih => rw [parity_back, back_star, ih, sz_herm]

private theorem twist_herm {A : Register n} (h : Aᴴ = A) :
    (twist A)ᴴ = twist A := by
  rw [twist, conjTranspose_mul, conjTranspose_mul, parity_herm, h, mul_assoc]

private theorem twist_sq (A : Register n) : twist (twist A) = A := by
  simp only [twist, ← mul_assoc, parity_sq, one_mul]
  rw [mul_assoc, parity_sq, mul_one]

private theorem twist_mul (A B : Register n) : twist (A*B) = twist A * twist B := by
  simp only [twist, mul_assoc, ← mul_assoc (parity n) (parity n), parity_sq, one_mul]

private theorem twist_add (A B : Register n) : twist (A+B) = twist A + twist B := by
  rw [twist, mul_add, add_mul]; rfl

private theorem twist_smul (A : Register n) (r : ℝ) : twist (r • A) = r • twist A := by
  rw [twist, mul_smul_comm, smul_mul_assoc]; rfl

private theorem twist_odd {A : Register n} (h : parity n * A = -(A * parity n)) :
    twist A = -A := by
  rw [twist, h, neg_mul, mul_assoc, parity_sq, mul_one]

private theorem twist_pair (A B : Register n) :
    twist (pair A B) = pair (twist B) (twist A) := by
  simp only [twist, pair, parity_back, mul_add, add_mul, back_mul, swap_p, swap_q, add_comm]

/-- The even extension of a shorter matrix, pinned to the last flip. -/
def even (A : Register n) := pair A (twist A)

/-- The odd extension of a shorter matrix, pinned to the last flip. -/
def odd (A : Register n) := pair A (-twist A)

private theorem even_herm {A : Register n} (h : Aᴴ = A) :
    (even A)ᴴ = even A := pair_herm h (twist_herm h)

private theorem odd_herm {A : Register n} (h : Aᴴ = A) :
    (odd A)ᴴ = odd A := pair_herm h (by rw [conjTranspose_neg, twist_herm h])

private theorem even_twist (A : Register n) : twist (even A) = even A := by
  rw [even, twist_pair, twist_sq]

private theorem odd_twist (A : Register n) : twist (odd A) = -(odd A) := by
  have h : twist (-twist A) = -A := by
    have h' : twist (-twist A) = -twist (twist A) := by
      simp only [twist, mul_neg, neg_mul]
    rw [h', twist_sq]
  rw [odd, twist_pair, h, pair, pair, back_neg, back_neg]
  abel

private theorem anti_of_twist {A : Register n} (h : twist A = -A) :
    parity n * A = -(A * parity n) := by
  have t := congrArg (fun X => X * parity n) h
  simpa only [twist, mul_assoc _ (parity n) (parity n), parity_sq, mul_one, neg_mul] using t

private theorem even_add (A B : Register n) : even (A+B) = even A + even B := by
  rw [even, twist_add, pair_add]; rfl

private theorem even_sub (A B : Register n) : even (A-B) = even A - even B := by
  simp only [even, pair, twist, mul_sub, sub_mul, back_sub]; abel

private theorem even_smul (A : Register n) (r : ℝ) :
    even (r • A) = r • even A := by
  rw [even, twist_smul, pair_smul]; rfl

private theorem odd_add (A B : Register n) : odd (A+B) = odd A + odd B := by
  rw [odd, twist_add, neg_add, pair_add]; rfl

private theorem even_back {A : Register n} (h : twist A = A) :
    even A = back A 1 := by rw [even, h, pair_same]

private theorem odd_back {A : Register n} (h : twist A = -A) :
    odd A = back A 1 := by rw [odd, h, neg_neg, pair_same]

private theorem even_bracket (A B : Register n) :
    even (bracket A B) = bracket (odd A) (odd B) := by
  rw [bracket, even_add]
  simp only [bracket, even, odd, pair_mul, neg_mul_neg, twist_mul]

private theorem even_front {V : BitMat} (h : σz * V * σz = V) (A : Register n) :
    even (front V A) = front V (even A) := by
  simp only [even, pair, twist, parity_front, front_mul, h, front_add, front_back]

private theorem even_mono {A B : Register n} (h : A ≤ B) : even A ≤ even B := by
  apply pair_mono h
  rw [← sub_nonneg] at h
  rw [← sub_nonneg, twist, twist, ← sub_mul, ← mul_sub, nonneg_iff_posSemidef]
  have t := (nonneg_iff_posSemidef.mp h).conjTranspose_mul_mul_same (parity n)
  rwa [parity_herm] at t

private theorem odd_head (n : ℕ) : odd (head n) = head (n+1) := by
  rw [head_back, odd_back]
  apply twist_odd
  rw [head, parity_front, front_mul, front_mul, one_mul, mul_one, sx_sz,
    neg_front, neg_neg]

private theorem twist_block (n : ℕ) (α : ℝ) : twist (block n α) = -block n α := by
  apply twist_odd
  rw [block, mul_add, add_mul, parity_line, mul_smul_comm, smul_mul_assoc,
    b, parity_odd _ _ sx_sz, smul_neg, neg_add]

/-- The charge on n+2 sites with the last flip pinned to +1. -/
def reducedCharge (n : ℕ) (α : ℝ) : Register (n+1) :=
  block n α + α • prior n + (1-α) • parity (n+1)

private theorem odd_charge (n : ℕ) (α : ℝ) :
    odd (reducedCharge n α) = block (n+1) α := by
  have hp : twist (prior n) = prior n := by
    rw [twist, prior, parity_back, back_mul, back_mul, parity_sq, one_mul,
      mul_one, sz_sq]
  have hq : twist (parity (n+1)) = parity (n+1) := by rw [twist, parity_sq, one_mul]
  rw [reducedCharge, odd_add, odd_add, odd_back (twist_block n α), block_back]
  have h (A : Register (n+1)) (e : twist A = A) (t : ℝ) :
      odd (t • A) = t • back A σx := by
    rw [odd, twist_smul, e, ← smul_neg, pair_smul, pair_neg]
  rw [h _ hp, h _ hq]

/-- The endpoint inequality of order 2^(n+2) for a block on n+4 sites.
The displayed bracket is twice the symmetric product. -/
def Reduced (α : ℝ) (U : Register (n+2)) (S b : Register (n+1)) : Prop :=
  (2 : ℝ) • (1 : Register (n+2)) ≤
    bracket (reducedCharge (n+1) α) (U + odd S) +
      α • front σz (bracket (head n) S) + (2 : ℝ) • (even b - front 1 b)

private theorem expand {U : Register (n+2)} {S b : Register (n+1)} {α : ℝ}
    (h : Reduced α U S b) (hp : parity (n+2) * U = -(U * parity (n+2))) :
    (2 : ℝ) • (1 : Register (n+3)) ≤
      bracket (block (n+2) α) (back U 1 + back (odd S) 1) +
        α • front σz (bracket (head (n+1)) (odd S)) +
        (2 : ℝ) • (back (even b) 1 - front 1 (even b)) := by
  have h₁ : twist (1 : Register (n+2)) = 1 := by rw [twist, mul_one, parity_sq]
  have h₂ : σz * σz * σz = σz := by rw [sz_sq, one_mul]
  have h₃ : σz * 1 * σz = 1 := by rw [mul_one, sz_sq]
  unfold Reduced at h
  have t := even_mono h
  rw [even_smul, even_back h₁, back_one, even_add, even_add, even_bracket, odd_charge,
    odd_add, odd_back (twist_odd hp), odd_back (odd_twist S), even_smul, even_front h₂,
    even_bracket, odd_head, even_smul, even_sub, even_back (even_twist b),
    even_front h₃] at t
  exact t


/-- The witness for the full (n+4)-site test. -/
def witness (U : Register (n+2)) (S : Register (n+1)) :=
  back (back U 1) 1 + front σz (back (odd S) 1)

/-- Put the shifted bracket into the boundary difference. -/
def boundary (α : ℝ) (S b : Register (n+1)) : Register (n+3) :=
  (1/2 : ℝ) • bracket (block (n+2) α) (back (odd S) 1) + back (even b) 1

theorem boundary_herm {S b : Register (n+1)} (α : ℝ)
    (hs : Sᴴ = S) (hb : bᴴ = b) :
    (boundary α S b)ᴴ = boundary α S b := by
  simp only [boundary, conjTranspose_add, conjTranspose_smul, star_trivial, bracket,
    conjTranspose_mul, back_star, block_herm, odd_herm hs, even_herm hb,
    conjTranspose_one, add_comm]
  abel

private theorem admit_base {U : Register (n+1)} (hu : Uᴴ = U)
    (hp : parity (n+1) * U = -(U * parity (n+1)))
    (hx : head n * U = -(U * head n)) : Admissible (back U 1) := by
  constructor
  · rw [back_star, hu, conjTranspose_one]
  · rw [parity_back, back_mul, back_mul, one_mul, mul_one, hp, back_neg]
  · rw [head_back, back_mul, back_mul, hx, back_neg]
  · rw [prior, back_mul, back_mul, hp, back_neg]

private theorem admit_extra {S : Register (n+1)} (hs : Sᴴ = S) :
    Admissible (front σz (back (odd S) 1)) := by
  have h := anti_of_twist (odd_twist S)
  constructor
  · rw [front_star, back_star, sz_herm, odd_herm hs, conjTranspose_one]
  · rw [parity_front, front_mul, front_mul, parity_back, back_mul, back_mul,
      mul_one, one_mul, h, back_neg, front_neg]
  · rw [head, front_mul, front_mul, one_mul, mul_one, sx_sz, neg_front]
  · rw [prior_front, front_mul, front_mul, prior, back_mul, back_mul, h, back_neg,
      front_neg]

theorem admissible {U : Register (n+2)} {S : Register (n+1)}
    (hu : Uᴴ = U) (hp : parity (n+2) * U = -(U * parity (n+2)))
    (hx : head (n+1) * U = -(U * head (n+1))) (hs : Sᴴ = S) :
    Admissible (witness U S) := by
  have h := (admit_base hu hp hx).right
  have g := admit_extra hs
  constructor
  · rw [witness, conjTranspose_add, h.herm, g.herm]
  · rw [witness, mul_add, h.anti, g.anti, add_mul, neg_add]
  · rw [witness, mul_add, h.incoming, g.incoming, add_mul, neg_add]
  · rw [witness, mul_add, h.outgoing, g.outgoing, add_mul, neg_add]

private theorem left_term (C : Register (n+1)) (α : ℝ) :
    bracket (block (n+2) α) (front σz (back C 1)) =
       α • back (front σz (bracket (head n) C)) 1 +
       front 1 (bracket (block (n+1) α) (back C 1)) := by
  have hz : bracket (head (n+2)) (front σz (back C 1)) = 0 := by
    apply bracket_zero
    rw [head, front_mul, front_mul, one_mul, mul_one, sx_sz, neg_front]
  rw [block_front, bracket_add, bracket_add, bracket_scale, bracket_scale, hz,
    smul_zero, zero_add, head_back]
  simp only [bracket, front_mul, back_mul, sz_sq, one_mul, mul_one, front_add,
    back_add]
  simp only [front_back]

/-- Every reduced test gives the full local inequality. -/
theorem full_test {U : Register (n+2)} {S b : Register (n+1)} {α : ℝ}
    (hu : Uᴴ = U) (hp : parity (n+2) * U = -(U * parity (n+2)))
    (hx : head (n+1) * U = -(U * head (n+1))) (h : Reduced α U S b) :
    Test α (witness U S) (boundary α S b) := by
  have t := back_mono (expand h hp)
  rw [back_smul, back_one] at t
  unfold Test
  apply le_of_le_of_eq t
  have hadd {k : ℕ} (R A B : Register k) :
      bracket R (A+B) = bracket R A + bracket R B := by
    simp only [bracket, mul_add, add_mul]; abel
  rw [witness, hadd, hadd, (admit_base hu hp hx).block_right, left_term, boundary]
  simp only [back_add, back_sub, back_smul, front_add, front_smul, front_back]
  module

/-- The two endpoint tests use the same U and S. The boundary matrices
are free to differ. This conclusion holds on the whole closed interval. -/
theorem interval_positive {U : Register (n+2)} {S b₀ b₁ : Register (n+1)} {x y α : ℝ}
    (hu : Uᴴ = U) (hp : parity (n+2) * U = -(U * parity (n+2)))
    (hx : head (n+1) * U = -(U * head (n+1))) (hs : Sᴴ = S)
    (h₀ : b₀ᴴ = b₀) (h₁ : b₁ᴴ = b₁) (lo : Reduced x U S b₀) (hi : Reduced y U S b₁)
    (hxy : x < y) (hα : α ∈ Icc 0 (1/2 : ℝ)) (h : α ∈ Icc x y) :
    0 < densityE α :=
  KitaevCheck.interval_positive (admissible hu hp hx hs)
    (boundary_herm x hs h₀) (boundary_herm y hs h₁)
    (full_test hu hp hx lo) (full_test hu hp hx hi) hxy hα h


/-! ## Identifying the matrix entries in the computational basis -/

private theorem entry_p (i j : Fin 2) : p i j = 1/2 := by
  fin_cases i <;> fin_cases j <;> norm_num [p, Qubit.σx, Matrix.one_apply]

private theorem entry_q (i j : Fin 2) : q i j = σz i i * σz j j / 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [q, entry_p, Qubit.σz, Matrix.one_apply]

private theorem twist_entry (A : Register n) (x y : Bits n) :
    twist A x y = parity n x x * A x y * parity n y y := by
  rw [twist, KitaevCheck.parity_diag, mul_diagonal, diagonal_mul, diagonal_apply_eq,
    diagonal_apply_eq]

/-- The even extension copies an entry exactly when the two states have the same parity. -/
theorem even_entry (A : Register n) (x y : Bits (n+1)) :
    even A x y =
      (1 + parity (n+1) x x * parity (n+1) y y) / 2 *
        A (fun i => x i.castSucc) (fun i => y i.castSucc) := by
  simp only [even, pair, Matrix.add_apply, parity_back, back_apply, twist_entry,
    entry_p, entry_q]
  ring

/-- The odd extension copies an entry exactly when the two states have opposite parity. -/
theorem odd_entry (A : Register n) (x y : Bits (n+1)) :
    odd A x y =
      (1 - parity (n+1) x x * parity (n+1) y y) / 2 *
        A (fun i => x i.castSucc) (fun i => y i.castSucc) := by
  simp only [odd, pair, Matrix.add_apply, parity_back, back_apply, Matrix.neg_apply,
    twist_entry, entry_p, entry_q]
  ring

end
end Theory.KitaevReduced
