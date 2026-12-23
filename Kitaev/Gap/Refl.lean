import Kitaev.PeriodicRows
import Kitaev.Half.Normalization

/-! The reflection that exchanges the two parity sectors of the ring. It turns every site test into
a bond test
and back, and commutes with the Hamiltonian. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Theory.KitaevGap.Ring
open Matrix Theory Theory.ManyBitPauli UnsolvedTargets.Kitaev KitaevBound KitaevLimit KitaevStrict
    KitaevPauli
open scoped Fin.CommRing ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section

section
variable {A : Type*} [CStarAlgebra A]

theorem half_unitary {x : A} (hx : star x = x) (sx : x*x = 1+1) : ((√2)⁻¹:ℝ) • x ∈ unitary A := by
  have h : ((√2)⁻¹:ℝ)*(√2)⁻¹ = 1/2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have e : (((√2)⁻¹:ℝ) • x) * (((√2)⁻¹:ℝ) • x) = 1 := by rw [smul_mul_smul_comm, h, sx]; module
  rw [Unitary.mem_iff, star_smul, star_trivial, hx]
  exact ⟨e, e⟩
end

variable {N : ℕ}

theorem b_swap {i j : Fin N} (h : i ≠ j) : ∃ u : unitary (Register N), ∀ k l,
    (u : Register N) * (b k * c l) = b (Equiv.swap i j k) * c l * u.val := by
  have hx : star (b i - b j) = b i - b j := by
    rw [star_sub]; exact congrArg₂ (· - ·) (b_herm i) (b_herm j)
  refine ⟨⟨_, half_unitary hx (JW.diff_square b b_sq b_anti h)⟩, fun k l => ?_⟩
  have r : (b i - b j) * b k = -(b (Equiv.swap i j k) * (b i - b j)) := JW.reflect b b_sq b_anti k
  have t : (b i - b j) * c l = -(c l * (b i - b j)) := by
    rw [sub_mul, mul_sub, bc_anti, bc_anti]; abel
  show ((√2)⁻¹:ℝ) • (b i - b j) * (b k * c l) = b (Equiv.swap i j k) * c l
      * (((√2)⁻¹:ℝ) • (b i - b j))
  rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, r, neg_mul, mul_assoc, t, mul_neg, neg_neg,
      mul_assoc]

theorem c_swap {i j : Fin N} (h : i ≠ j) : ∃ u : unitary (Register N), ∀ k l,
    (u : Register N) * (b k * c l) = b k * c (Equiv.swap i j l) * u.val := by
  have hx : star (c i - c j) = c i - c j := by
    rw [star_sub]; exact congrArg₂ (· - ·) (c_herm i) (c_herm j)
  refine ⟨⟨_, half_unitary hx (JW.diff_square c c_sq c_anti h)⟩, fun k l => ?_⟩
  have r : (c i - c j) * c l = -(c (Equiv.swap i j l) * (c i - c j)) := JW.reflect c c_sq c_anti l
  have t : (c i - c j) * b k = -(b k * (c i - c j)) := by
    rw [sub_mul, mul_sub, cb_anti, cb_anti]; abel
  show ((√2)⁻¹:ℝ) • (c i - c j) * (b k * c l) = b k * c (Equiv.swap i j l)
      * (((√2)⁻¹:ℝ) • (c i - c j))
  rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, t, neg_mul, mul_assoc, r, mul_neg, neg_neg,
      mul_assoc]

theorem b_perm (σ : Equiv.Perm (Fin N)) : ∃ u : unitary (Register N), ∀ k l,
    (u : Register N) * (b k * c l) = b (σ k) * c l * u.val := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, fun k l => by simp⟩
  | swap_mul σ i j hij ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨w, hw⟩ := b_swap hij
    refine ⟨w*u, fun k l => ?_⟩
    show w.val*u.val*(b k*c l) = b (Equiv.swap i j (σ k))*c l*(w.val*u.val)
    rw [mul_assoc, hu, ← mul_assoc, hw, mul_assoc]

theorem c_perm (τ : Equiv.Perm (Fin N)) : ∃ u : unitary (Register N), ∀ k l,
    (u : Register N) * (b k * c l) = b k * c (τ l) * u.val := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, fun k l => by simp⟩
  | swap_mul σ i j hij ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨w, hw⟩ := c_swap hij
    refine ⟨w*u, fun k l => ?_⟩
    show w.val*u.val*(b k*c l) = b k*c (Equiv.swap i j (σ l))*(w.val*u.val)
    rw [mul_assoc, hu, ← mul_assoc, hw, mul_assoc]

/-- A unitary that changes the sign of every product `b_k c_l`. -/
theorem all_signs : ∃ u : unitary (Register N), ∀ k l, (u : Register N) * (b k * c l)
    = -(b k * c l) * u.val := by
  suffices ∀ s : Finset (Fin N), ∃ u : unitary (Register N), ∀ k l,
      (u : Register N) * (b k * c l) = (if l ∈ s then -(b k * c l) else b k * c l) * u.val by
    obtain ⟨u, hu⟩ := this Finset.univ
    exact ⟨u, fun k l => by rw [hu, if_pos (Finset.mem_univ l)]⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun k l => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu⟩ := ih
    have cu : c i ∈ unitary (Register N) := by
      rw [Unitary.mem_iff, show star (c i) = c i from c_herm i, c_sq]; exact ⟨rfl, rfl⟩
    have ci : ∀ k l, c i * (b k * c l) = (if l = i then -(b k * c l) else b k * c l) * c i :=
      fun k l => by
      split_ifs with h
      · subst h; rw [← mul_assoc, cb_anti, neg_mul]
      · rw [← mul_assoc, cb_anti, neg_mul, mul_assoc, c_anti (Ne.symm h), mul_neg, neg_neg,
            mul_assoc]
    refine ⟨u*⟨c i, cu⟩, fun k l => ?_⟩
    show u.val*c i*(b k*c l) = _*(u.val*c i)
    rw [mul_assoc, ci]
    by_cases h : l = i
    · subst h
      rw [if_pos rfl, if_pos (Finset.mem_insert_self _ _), neg_mul, mul_neg, ← mul_assoc, hu,
          if_neg hi, neg_mul, mul_assoc]
    · rw [if_neg h, ← mul_assoc, hu, mul_assoc]
      simp [h]

variable [NeZero N]

/-- The reflection. -/
theorem exists_reflection : ∃ R : unitary (Register N), ∀ i : ℤ,
    R.val * JW.Z N i = JW.X N (-1-i) * R.val ∧ R.val * JW.X N i = JW.Z N (-1-i) * R.val := by
  obtain ⟨u, hu⟩ := b_perm (Equiv.neg (Fin N))
  obtain ⟨v, hv⟩ := c_perm (Equiv.subLeft (-1 : Fin N))
  obtain ⟨w, hw⟩ := all_signs (N := N)
  have key : ∀ k l, (w*(v*u)).val * (b k * c l) = -(b (-k) * c (-1-l)) * (w*(v*u)).val :=
    fun k l => by
    show w.val*(v.val*u.val)*(b k*c l) = _*(w.val*(v.val*u.val))
    rw [mul_assoc, mul_assoc, hu, ← mul_assoc v.val, hv, mul_assoc _ v.val, ← mul_assoc w.val, hw,
        mul_assoc]
    rfl
  refine ⟨w*(v*u), fun i => ⟨?_, ?_⟩⟩
  · rw [JW.Z, JW.X, JW.test, JW.test, JW.B, JW.C, JW.B, JW.C, mul_smul_comm, key, smul_mul_assoc,
        neg_mul, neg_smul, smul_neg]
    push_cast
    rw [add_zero, show (-1 - (i : Fin N) + 1) = -(i : Fin N) by ring]
  · rw [JW.Z, JW.X, JW.test, JW.test, JW.B, JW.C, JW.B, JW.C, mul_smul_comm, key, smul_mul_assoc,
        neg_mul, smul_neg, neg_smul, neg_neg]
    push_cast
    rw [add_zero, show (-((i : Fin N) + 1)) = -1 - (i : Fin N) by ring]

def refl (N : ℕ) [NeZero N] : unitary (Register N) := (exists_reflection (N := N)).choose

theorem refl_Z (i : ℤ) : (refl N).val * JW.Z N i = JW.X N (-1-i) * (refl N).val :=
  ((exists_reflection (N := N)).choose_spec i).1
theorem refl_X (i : ℤ) : (refl N).val * JW.X N i = JW.Z N (-1-i) * (refl N).val :=
  ((exists_reflection (N := N)).choose_spec i).2

/-- One term of the Hamiltonian in the two tests. -/
theorem spinTerm_eq (j : Fin N) (α : ℝ) : spinTerm j α =
    (((1-α)^2+α^2)/2) • (1 : Register N) - (α*(1-α)) • (JW.Z N j.val + JW.X N (j.val+1))
    + (α^2) • (JW.Z N j.val * JW.X N (j.val+1)) := by
  rw [site_reflection, bond_reflection, spinTerm]
  simp only [Int.cast_add, Int.cast_one, Int.cast_natCast, Fin.cast_val_eq_self, neg_mul, smul_add,
      smul_sub, smul_neg]
  abel

theorem refl_spinSum (hN : 2 < N) (α : ℝ) :
    (refl N).val * spinSum N α = spinSum N α * (refl N).val := by
  rw [spinSum, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.subLeft (-2 : Fin N)) _ _ fun j => ?_
  rw [spinTerm_eq, spinTerm_eq]
  set R := (refl N).val with hR
  have p : ∀ i k : ℤ, (i : Fin N) = k → JW.Z N i = JW.Z N k ∧ JW.X N i = JW.X N k := fun i k h => by
    constructor
    · rw [JW.Z, JW.test, JW.test, JW.B, JW.C, JW.B, JW.C]; push_cast; rw [h]
    · rw [JW.X, JW.test, JW.test, JW.B, JW.C, JW.B, JW.C]; push_cast; rw [h]
  have m : ((Equiv.subLeft (-2 : Fin N)) j) = -2 - j := rfl
  have e1 : R * JW.Z N j.val = JW.X N ((-2 - j : Fin N).val + 1) * R := by
    rw [hR, refl_Z, (p _ _ _).2]
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_add, Int.cast_natCast,
        Fin.cast_val_eq_self]
    ring
  have e2 : R * JW.X N (j.val+1) = JW.Z N ((-2 - j : Fin N).val) * R := by
    rw [hR, refl_X, (p _ _ _).1]
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_add, Int.cast_natCast,
        Fin.cast_val_eq_self]
    ring
  have cm : JW.X N ((-2 - j : Fin N).val + 1) * JW.Z N ((-2 - j : Fin N).val)
      = JW.Z N ((-2 - j : Fin N).val) * JW.X N ((-2 - j : Fin N).val + 1) :=
    (JW.ZX_far (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))).eq.symm
  have e3 : R * (JW.Z N j.val * JW.X N (j.val+1)) = JW.Z N ((-2 - j : Fin N).val) * JW.X N
      ((-2 - j : Fin N).val + 1) * R := by
    rw [← mul_assoc, e1, mul_assoc, e2, ← mul_assoc, cm]
  rw [m, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_add, e1, e2, e3,
      add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, add_mul,
    mul_one, one_mul, add_comm (JW.X N _ * R)]

/-! ### Parity -/

theorem stack_rev {y : ℤ → Register N} (h : ∀ i j, Commute (y i) (y j)) (n : ℕ) :
    ∀ m : ℕ, m ≤ n → stack y (n-m) * stack (fun i => y (n-1-i)) m = stack y n := by
  intro m
  induction m with
  | zero => intro _; simp [stack]
  | succ m ih =>
    intro hm
    rw [← ih (by omega), show n-m = (n-(m+1))+1 by omega, stack, stack, mul_assoc]
    congr 1
    have : ((n-(m+1) : ℕ):ℤ) = (n:ℤ)-1-m := by omega
    rw [this]
    exact (stackC (e := fun i => y ((n:ℤ)-1-i)) (a := y ((n:ℤ)-1-m)) (n := m) fun j _ =>
        h _ _).eq.symm

/-- The reflection exchanges the parity sectors. -/
theorem refl_parity : (refl N).val * stack (JW.Z N) N = -(stack (JW.Z N) N * (refl N).val) := by
  have a : ∀ n : ℕ, (refl N).val * stack (JW.Z N) n = stack (fun i => JW.X N (-1-i)) n
      * (refl N).val := by
    intro n
    induction n with
    | zero => simp [stack]
    | succ n ih => rw [stack, stack, ← mul_assoc, ih, mul_assoc, refl_Z, mul_assoc]
  have per : (fun i : ℤ => JW.X N (-1-i)) = fun i : ℤ => JW.X N (N-1-i) := by
    funext i
    rw [JW.X, JW.test, JW.test, JW.Bperiod (N := N) (i := -1-i+1) (j := (N:ℤ)-1-i+1),
        JW.Cperiod (N := N) (i := -1-i) (j := (N:ℤ)-1-i)]
    · exact (Int.modEq_iff_dvd.2 ⟨1, by ring⟩)
    · exact (Int.modEq_iff_dvd.2 ⟨1, by ring⟩)
  have r := stack_rev (y := JW.X N) (fun i j => JW.tt_comm _ _ i j) N N le_rfl
  rw [Nat.sub_self, stack, one_mul] at r
  rw [a, per, r, JW.parity_twist, neg_mul, neg_neg]

end
end Theory.KitaevGap.Ring
