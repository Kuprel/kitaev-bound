import Kitaev.Gap.Ham
import Kitaev.Gap.Soft
import Kitaev.Cut.Ops

/-! The site operators on spin words, and both soft ends as inequalities for sums over words. -/

set_option autoImplicit false
namespace Theory.KitaevGap.Window
open Finset KitaevCut.Window
noncomputable section

/-- The flip of the spin `k+1`. -/
def Jo (k : ℕ) : Op where
  toFun φ x := φ (x ^^^ ((2:ℕ) <<< k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- The sign of site `i`. -/
def Lo (i : ℕ) : Op where
  toFun φ x := ss x (i+1) * φ x
  map_add' _ _ := by funext x; simp [mul_add]
  map_smul' _ _ := by funext x; simp; ring

theorem Jo_apply (k : ℕ) (φ : ℕ → ℝ) (x : ℕ) : Jo k φ x = φ (x ^^^ ((2:ℕ) <<< k)) := rfl
theorem Lo_apply (i : ℕ) (φ : ℕ → ℝ) (x : ℕ) : Lo i φ x = ss x (i+1) * φ x := rfl

theorem ss_mul (x i : ℕ) : ss x i * ss x i = 1 := by
  rcases ss_sq x i with h | h <;> rw [h] <;> norm_num

theorem ss_flip (x k i : ℕ) :
    ss (x ^^^ ((2:ℕ) <<< k)) (i+1) = if i = k ∨ i = k+1 then -ss x (i+1) else ss x (i+1) := by
  rw [ss, ss, sgnb_flip, sgnb_flip, Nat.add_sub_cancel]
  by_cases h1 : i = k
  · subst h1; rw [if_neg (by omega), if_pos rfl, if_pos (Or.inl rfl)]; ring
  · by_cases h2 : i = k+1
    · rw [if_pos h2, if_neg (by omega), if_pos (Or.inr h2)]; ring
    · rw [if_neg h2, if_neg (by omega), if_neg (by tauto)]

theorem LL (i : ℕ) : Lo i * Lo i = 1 := by
  ext φ x; show ss x (i+1) * (ss x (i+1) * φ x) = φ x; rw [← mul_assoc, ss_mul, one_mul]
theorem JJ (i : ℕ) : Jo i * Jo i = 1 := by
  ext φ x; show φ (x ^^^ _ ^^^ _) = φ x; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
theorem Lc (i j : ℕ) : Commute (Lo i) (Lo j) := by
  ext φ x; show ss x (i+1) * (ss x (j+1) * φ x) = ss x (j+1) * (ss x (i+1) * φ x); ring
theorem Jc (i j : ℕ) : Commute (Jo i) (Jo j) := by
  ext φ x
  show φ (x ^^^ _ ^^^ _) = φ (x ^^^ _ ^^^ _)
  rw [Nat.xor_assoc, Nat.xor_comm ((2:ℕ) <<< i), ← Nat.xor_assoc]
theorem anti (i : ℕ) : Lo i * Jo i = -(Jo i * Lo i) := by
  ext φ x
  show ss x (i+1) * φ (x ^^^ _) = -(ss (x ^^^ _) (i+1) * φ (x ^^^ _))
  rw [ss_flip, if_pos (Or.inl rfl)]; ring
theorem anti' (i : ℕ) : Lo (i+1) * Jo i = -(Jo i * Lo (i+1)) := by
  ext φ x
  show ss x (i+1+1) * φ (x ^^^ _) = -(ss (x ^^^ _) (i+1+1) * φ (x ^^^ _))
  rw [ss_flip, if_pos (Or.inr rfl)]; ring
theorem far (i j : ℕ) (h1 : j ≠ i) (h2 : j ≠ i+1) : Commute (Lo j) (Jo i) := by
  ext φ x
  show ss x (j+1) * φ (x ^^^ _) = ss (x ^^^ _) (j+1) * φ (x ^^^ _)
  rw [ss_flip, if_neg (by omega)]

theorem rel (g : ℝ) (N : ℕ) : Soft.Rel N (sc g) Lo Jo where
  gc x := Algebra.commutes g x
  LL i _ := LL i
  JJ i _ := JJ i
  Lc i _ j _ := Lc i j
  Jc i _ j _ := Jc i j
  anti i _ := anti i
  anti' i _ := anti' i
  far i _ j _ h1 h2 := far i j h1 h2

/-- The operators read from the right end, with the roles of sign and flip exchanged. -/
theorem rel' (g : ℝ) (p : ℕ) : Soft.Rel p (sc g) (fun k => Jo (p-1-k)) (fun k => Lo (p-1-k)) where
  gc x := Algebra.commutes g x
  LL i _ := JJ _
  JJ i _ := LL _
  Lc i _ j _ := Jc _ _
  Jc i _ j _ := Lc _ _
  anti i _ := by rw [anti (p-1-i), neg_neg]
  anti' i h := by
    have := anti' (p-1-(i+1))
    rw [show p-1-(i+1)+1 = p-1-i by omega] at this
    rw [this, neg_neg]
  far i _ j _ h1 h2 := (far (p-1-j) (p-1-i) (by omega) (by omega)).symm

theorem Lo_sy (n i : ℕ) : Sy n (Lo i) := fun φ ψ => sum_congr rfl fun x _ => by
  rw [Lo_apply, Lo_apply]; ring

theorem Jo_sy {n k : ℕ} (h : k+1 < n) : Sy n (Jo k) := fun φ ψ => by
  rw [← flip_sum (two_lt h)]
  refine sum_congr rfl fun x _ => ?_
  rw [Jo_apply, Jo_apply, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

section
variable {l g : ℝ} {N n : ℕ} {L J : ℕ → Op}

theorem S_sy (r : Soft.Rel N (sc g) L J) (sL : ∀ i < N, Sy n (L i)) : ∀ c ≤ N, Sy n (Soft.S L c)
  | 0, _ => Sy.one
  | c+1, h => (S_sy r sL c (by omega)).mul (sL c h) (Soft.comm_S c fun i hi =>
  r.Lc c h i (by omega)).symm

theorem B_sy (r : Soft.Rel N (sc g) L J) (sL : ∀ i < N, Sy n (L i)) (sJ : ∀ i < N, Sy n (J i)) :
    ∀ c ≤ N, Sy n (Soft.B (sc l) (sc g) L J c)
  | 0, _ => (Sy.scal l).neg
  | c+1, h => by
    have hl : ∀ x : Op, Commute (sc l) x := fun x => Algebra.commutes l x
    have jB : Commute (J c) (Soft.B (sc l) (sc g) L J c) := Soft.comm_B (hl _).symm (r.gc _).symm c
      (fun i hi => (r.far c h i (by omega) (by omega) (by omega)).symm) fun i hi =>
          r.Jc c h i (by omega)
    have jS : Commute (J c) (Soft.S L c) :=
      Soft.comm_S c fun i hi => (r.far c h i (by omega) (by omega) (by omega)).symm
    have ju : Commute (J c) (sc g - J c) := (r.gc (J c)).symm.sub_right (Commute.refl _)
    have uS : Commute (sc g - J c) (Soft.S L c) := (r.gc _).sub_left jS
    have u := (Sy.scal (n := n) g).sub (sJ c h)
    exact ((B_sy r sL sJ c (by omega)).add (u.mul (S_sy r sL c (by omega)) uS)).mul (sJ c h)
        (jB.add_right (ju.mul_right jS)).symm

theorem two_op (A : Op) (ψ : ℕ → ℝ) (y : ℕ) : (2 * A) ψ y = 2 * A ψ y := by
  rw [two_mul, two_mul]; rfl

/-- A soft end for vectors on words. -/
theorem soft_sum (r : Soft.Rel N (sc g) L J) (sL : ∀ i < N, Sy n (L i)) (sJ : ∀ i < N, Sy n (J i))
    {c : ℕ} (hc : c ≤ N) {Λ : Op}
    (sΛ : Sy n Λ) (cL : ∀ i < c, Commute Λ (L i)) (cJ : ∀ i < c, Commute Λ (J i)) (φ : ℕ → ℝ) :
    0 ≤ l^2 * ∑ x ∈ range (2^n), φ x^2 + ∑ k ∈ range c, ∑ x ∈ range (2^n),
    φ x * Soft.h (sc l) (sc g) L J k φ x +
      ∑ x ∈ range (2^n), (Λ φ x)^2 - 2 * ∑ x ∈ range (2^n), Soft.Lm (sc l) L c φ x * Λ φ x := by
  have hl : ∀ x : Op, Commute (sc l) x := fun x => Algebra.commutes l x
  have hS : Commute Λ (Soft.S L c) := Soft.comm_S c cL
  have hB : Commute Λ (Soft.B (sc l) (sc g) L J c) :=
    Soft.comm_B (hl _).symm (r.gc Λ).symm c (fun i hi => cL i (by omega)) cJ
  have key := Soft.soft hl r c hc hB hS
  have sy : Sy n (Soft.B (sc l) (sc g) L J c + Λ * Soft.S L c) :=
    (B_sy r sL sJ c hc).add (sΛ.mul (S_sy r sL c hc) hS)
  have p : 0 ≤ ∑ x ∈ range (2^n), φ x * ((Soft.B (sc l) (sc g) L J c + Λ * Soft.S L c) *
      (Soft.B (sc l) (sc g) L J c + Λ * Soft.S L c)) φ x := by
    have := sy φ ((Soft.B (sc l) (sc g) L J c + Λ * Soft.S L c) φ)
    refine le_trans ?_ (le_of_eq this)
    exact sum_nonneg fun x _ => mul_self_nonneg _
  rw [key] at p
  have e : ∀ x, φ x * (sc l * sc l + ∑ k ∈ range c, Soft.h (sc l) (sc g) L J k + Λ * Λ
      - 2 * (Λ * Soft.Lm (sc l) L c)) φ x =
      l^2 * φ x^2 + ∑ k ∈ range c, φ x * Soft.h (sc l) (sc g) L J k φ x + φ x * Λ (Λ φ) x
          - 2 * (φ x * Λ (Soft.Lm (sc l) L c φ) x) := by
    intro x
    have : (sc l * sc l + ∑ k ∈ range c, Soft.h (sc l) (sc g) L J k + Λ * Λ
        - 2 * (Λ * Soft.Lm (sc l) L c)) φ x =
        l * (l * φ x) + ∑ k ∈ range c, Soft.h (sc l) (sc g) L J k φ x + Λ (Λ φ) x
            - 2 * Λ (Soft.Lm (sc l) L c φ) x := by
      rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.add_apply, Pi.sub_apply, Pi.add_apply,
          Pi.add_apply, two_op,
        LinearMap.sum_apply, Finset.sum_apply, ← sc_apply, ← sc_apply]
      rfl
    rw [this, mul_sub, mul_add, mul_add, mul_sum]; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum] at p
  have q1 : ∑ x ∈ range (2^n), φ x * ∑ k ∈ range c, Soft.h (sc l) (sc g) L J k φ x =
      ∑ k ∈ range c, ∑ x ∈ range (2^n), φ x * Soft.h (sc l) (sc g) L J k φ x := by
    simp only [mul_sum]; exact sum_comm
  have q2 : ∑ x ∈ range (2^n), φ x * Λ (Λ φ) x = ∑ x ∈ range (2^n), (Λ φ x)^2 := by
    rw [← sΛ]; exact sum_congr rfl fun x _ => (pow_two _).symm
  have q3 : ∑ x ∈ range (2^n), φ x * Λ (Soft.Lm (sc l) L c φ) x = ∑ x ∈ range (2^n),
      Soft.Lm (sc l) L c φ x * Λ φ x := by
    rw [← sΛ]; exact sum_congr rfl fun x _ => mul_comm _ _
  rw [q1, q2, q3] at p
  exact p
end

/-- The bond `(g-J)² - 2(g-J) L`, written out. -/
theorem h_apply (l g : ℝ) (L J : ℕ → Op) (k : ℕ) (φ : ℕ → ℝ) (x : ℕ) :
    Soft.h (sc l) (sc g) L J k φ x =
    g*(g*φ x) - 2*(g*J k φ x) + (J k * J k) φ x - 2*(g * Soft.Lm (sc l) L k φ x
    - (J k * Soft.Lm (sc l) L k) φ x) := by
  have a : ∀ (ψ : ℕ → ℝ) (y : ℕ), (sc g - J k) ψ y = g*ψ y - J k ψ y := fun ψ y => by
    show sc g ψ y - J k ψ y = _; rw [sc_apply]
  show ((sc g - J k) * (sc g - J k)) φ x - (2 * ((sc g - J k) * Soft.Lm (sc l) L k)) φ x = _
  rw [two_op]
  show (sc g - J k) ((sc g - J k) φ) x - 2 * (sc g - J k) (Soft.Lm (sc l) L k φ) x = _
  rw [a, a, a]
  have : J k ((sc g - J k) φ) x = g * J k φ x - (J k * J k) φ x := by
    rw [LinearMap.sub_apply, map_sub, Pi.sub_apply]
    have : sc g φ = g • φ := funext fun y => by rw [sc_apply]; rfl
    rw [this, map_smul]; rfl
  rw [this]
  show _ = _ - 2*(g * Soft.Lm (sc l) L k φ x - J k (Soft.Lm (sc l) L k φ) x)
  ring

end
end Theory.KitaevGap.Window
