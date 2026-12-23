import Kitaev.Cut.Site

/-! The signed charge at every size, with ground eigenvalue in `[-1,0)`. -/

set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set
noncomputable section

def Cube : ℕ → Type
  | 0 => Unit
  | n+1 => Cube n ⊕ Cube n

instance cubeFintype : ∀ n, Fintype (Cube n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeSum (Cube n) (Cube n) (cubeFintype n) (cubeFintype n)

instance cubeDec : ∀ n, DecidableEq (Cube n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 => @instDecidableEqSum (Cube n) (Cube n) (cubeDec n) (cubeDec n)

/-- The configuration without occupied bits. -/
def vac : ∀ n, Cube n
  | 0 => ()
  | n+1 => Sum.inl (vac n)

instance (n : ℕ) : Nonempty (Cube n) := ⟨vac n⟩

/-- The first end operator. -/
def T : ∀ n, Matrix (Cube n) (Cube n) ℝ
  | 0 => 1
  | n+1 => (fromBlocks 0 1 1 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)

def J : ∀ n, Matrix (Cube n) (Cube n) ℝ
  | 0 => 1
  | n+1 => (fromBlocks 0 (T n) (T n) 0 : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)

/-- The signed charge `D_n` of the paper, at `e = 1/α - 2`. -/
def D (e : ℝ) : ∀ n, Matrix (Cube n) (Cube n) ℝ
  | 0 => (e-1) • 1
  | n+1 => P e 1 (D e n) (T n)

variable {e : ℝ}

theorem site (he : 0 < e) : ∀ n, Site e (D e n) (T n) (J n)
  | 0 => by
    have sub (x y : Cube 0) : x = y := Subsingleton.elim (α := Unit) x y
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [D]
    · simp [T]
    · simp [T]
    · simp only [D, T, J, mul_one, one_mul]; module
    · intro x y; simp only [T, one_apply]; split <;> norm_num
    · intro x y; simp only [J, one_apply]; split <;> norm_num
    · intro v; simp [J]
    · intro x y hxy; exact absurd (sub x y) hxy
    · rintro S ⟨x, hx⟩ -
      exact eq_univ_of_forall fun y => sub x y ▸ hx
  | n+1 => (site he n).step he

theorem ground_sign (he : 0 < e) (h1 : e < 1) {κ : ℝ} (hκ : e^2/4 < κ)
    (low : ∀ n v, κ * (v ⬝ᵥ v) ≤ q (D e n) v) : ∀ n, ∃ u s, Good (D e n) u s ∧ s < 0
  | 0 => by
    refine ⟨fun _ => 1, e-1, ⟨fun _ => zero_le_one, ?_, ?_, fun v => ?_⟩, by linarith⟩
    · show ∑ _x : Unit, (1:ℝ)*1 = 1; simp
    · simp [D, smul_mulVec]
    · rw [q, D, smul_mulVec, one_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      exact le_of_eq (by ring)
  | n+1 => step_sign (site he n) he hκ (low n) (low (n+1)) (ground_sign he h1 hκ low n)

theorem vac_row (he : 0 < e) : ∀ n, D e n (vac n) (vac n) = e-1 ∧ ∀ y, y ≠ vac n → 0 ≤ D e n (vac n) y
  | 0 => ⟨by
      show ((e-1) • (1 : Matrix (Cube 0) (Cube 0) ℝ)) (vac 0) (vac 0) = e-1
      rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one], fun y hy => absurd (Subsingleton.elim (α := Unit) y _) hy⟩
  | n+1 => by
    obtain ⟨h1, h2⟩ := vac_row he n
    refine ⟨h1, ?_⟩
    rintro (y | y) hy
    · exact h2 y fun c => hy (by rw [c]; rfl)
    · show 0 ≤ ((1*e) • (1 : Matrix (Cube n) (Cube n) ℝ)) (vac n) y
      rw [Matrix.smul_apply, one_apply, smul_eq_mul, one_mul]
      split <;> simp [he.le]

theorem ground_ge (he : 0 < e) {n : ℕ} {u : Cube n → ℝ} {s : ℝ} (h : Good (D e n) u s) : e-1 ≤ s := by
  have hp := h.pos (site he n).neg (site he n).conn (vac n)
  obtain ⟨h1, h2⟩ := vac_row he n
  have r := congrFun h.eig (vac n)
  have m : D e n (vac n) (vac n) * u (vac n) ≤ ∑ y, D e n (vac n) y * u y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (vac n))]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun y hy =>
      mul_nonneg (h2 y (Finset.ne_of_mem_erase hy)) (h.nonneg y))
  have r' : ∑ y, D e n (vac n) y * u y = s * u (vac n) := r
  rw [r', h1] at m
  exact le_of_mul_le_mul_right m hp

/-- A unit vector on which the signed charge has norm at most one. -/
theorem small_vector (he : 0 < e) (h1 : e < 1) {κ : ℝ} (hκ : e^2/4 < κ)
    (low : ∀ n v, κ * (v ⬝ᵥ v) ≤ q (D e n) v) (n : ℕ) :
    ∃ u : Cube n → ℝ, u ⬝ᵥ u = 1 ∧ q (D e n) u ≤ 1 := by
  obtain ⟨u, s, h, hs⟩ := ground_sign he h1 hκ low n
  have := ground_ge he h
  refine ⟨u, h.unit, ?_⟩
  rw [q, h.eig, dotProduct_smul, smul_dotProduct, h.unit, smul_eq_mul, smul_eq_mul]
  nlinarith

end
end Theory.KitaevCut
