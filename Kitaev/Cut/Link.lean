import Kitaev.Cut.Cube
import Kitaev.Block

/-!
# A uniform lower bound on the signed charge gives zero density

The positive ground vector of the squared signed charge gives trial states for the chain
whose energy stays bounded as the chain grows.
-/

set_option autoImplicit false
namespace Theory.KitaevCut
open Matrix Set UnsolvedTargets UnsolvedTargets.Kitaev ManyBitPauli KitaevLimit KitaevBlock KitaevBound
open Qubit (σx σz)
open scoped ComplexOrder
noncomputable section

/-- The last end operator. -/
def L : ∀ n, Matrix (Cube n) (Cube n) ℝ
  | 0 => 1
  | n+1 => (fromBlocks (L n) 0 0 (-L n) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)

/-- The charge with both end operators restored. -/
def A (e : ℝ) (n : ℕ) : Matrix (Cube n) (Cube n) ℝ := D e n + T n + L n

variable {e α : ℝ}

theorem ends_add {ι : Type} [Fintype ι] [DecidableEq ι] (e : ℝ) (D T L : Matrix ι ι ℝ) :
    P e 1 D T + fromBlocks 0 1 1 0 + fromBlocks L 0 0 (-L) =
      fromBlocks (D + T + L - T) ((1+e) • 1) ((1+e) • 1) (-(D + T + L) - T) := by
  rw [P, fromBlocks_add, fromBlocks_add]
  congr 1 <;> module

theorem A_succ (e : ℝ) (n : ℕ) : A e (n+1) =
    (fromBlocks (A e n - T n) ((1+e) • 1) ((1+e) • 1) (-A e n - T n) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) := ends_add e (D e n) (T n) (L n)

theorem T_inl (n : ℕ) (u : Cube (n+1) → ℝ) (y : Cube n) :
    (T (n+1) *ᵥ u) (Sum.inl y : Cube n ⊕ Cube n) = u (Sum.inr y : Cube n ⊕ Cube n) := by
  refine (congrFun (fromBlocks_mulVec (0 : Matrix (Cube n) (Cube n) ℝ) (1 : Matrix (Cube n) (Cube n) ℝ)
    (1 : Matrix (Cube n) (Cube n) ℝ) (0 : Matrix (Cube n) (Cube n) ℝ) u) (Sum.inl y)).trans ?_
  simp only [Sum.elim_inl, zero_mulVec, one_mulVec, zero_add]; rfl

theorem T_inr (n : ℕ) (u : Cube (n+1) → ℝ) (y : Cube n) :
    (T (n+1) *ᵥ u) (Sum.inr y : Cube n ⊕ Cube n) = u (Sum.inl y : Cube n ⊕ Cube n) := by
  refine (congrFun (fromBlocks_mulVec (0 : Matrix (Cube n) (Cube n) ℝ) (1 : Matrix (Cube n) (Cube n) ℝ)
    (1 : Matrix (Cube n) (Cube n) ℝ) (0 : Matrix (Cube n) (Cube n) ℝ) u) (Sum.inr y)).trans ?_
  simp only [Sum.elim_inr, zero_mulVec, one_mulVec, add_zero]; rfl

theorem L_symm : ∀ n, (L n)ᵀ = L n
  | 0 => by simp [L]
  | n+1 => by
    show (fromBlocks (L n) 0 0 (-L n) : Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ)ᵀ = _
    rw [fromBlocks_transpose]; simp [L_symm n]; rfl

theorem L_sq : ∀ n, L n * L n = 1
  | 0 => by simp [L]
  | n+1 => by
    show (fromBlocks (L n) 0 0 (-L n) * fromBlocks (L n) 0 0 (-L n) :
      Matrix (Cube n ⊕ Cube n) (Cube n ⊕ Cube n) ℝ) = 1
    rw [fromBlocks_multiply]; simp [L_sq n]

/-- The sign relating the two conventions. -/
def sgn (n : ℕ) : ℝ := (-1)^n

theorem sgn_sq (n : ℕ) : sgn n * sgn n = 1 := by rw [sgn, ← mul_pow]; norm_num
theorem sgn_succ (n : ℕ) : sgn (n+1) = -sgn n := by rw [sgn, pow_succ, sgn]; ring

/-- Read a real vector as amplitudes on spins, with the last spin in the state `|+>`. -/
def Φ : ∀ n, (Cube n → ℝ) → Bits (n+1) → ℝ
  | 0, u, _ => u ()
  | n+1, u, x => if x 0 = 1 then Φ n (fun y => u (Sum.inl y)) (fun i => x i.succ)
      else -sgn n * Φ n (fun y => u (Sum.inr y)) (fun i => x i.succ)

theorem Φ_lin (a b : ℝ) : ∀ n (u v : Cube n → ℝ) (x : Bits (n+1)),
    Φ n (fun y => a * u y + b * v y) x = a * Φ n u x + b * Φ n v x
  | 0, _, _, _ => rfl
  | n+1, u, v, x => by
    simp only [Φ]
    split
    · exact Φ_lin a b n _ _ _
    · rw [Φ_lin a b n]; ring

theorem peel_symm (n : ℕ) (i : Fin 2) (y : Bits n) : (peel n).symm (i,y) = Fin.cons i y := rfl

theorem Φ_norm : ∀ n (u : Cube n → ℝ), ∑ x, Φ n u x ^ 2 = 2 * (u ⬝ᵥ u)
  | 0, u => by
    have h : u ⬝ᵥ u = u () * u () := by show ∑ y : Unit, u y * u y = _; simp
    rw [h]
    simp only [Φ, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    norm_num; ring
  | n+1, u => by
    have h : u ⬝ᵥ u = (fun y => u (Sum.inl y)) ⬝ᵥ (fun y => u (Sum.inl y)) +
      (fun y => u (Sum.inr y)) ⬝ᵥ (fun y => u (Sum.inr y)) := Fintype.sum_sum_type _
    rw [h, ← (peel (n+1)).symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    have a (y : Bits (n+1)) : Φ (n+1) u ((peel (n+1)).symm (0,y)) = -sgn n * Φ n (fun y => u (Sum.inr y)) y := by
      simp [Φ, peel_symm]
    have b (y : Bits (n+1)) : Φ (n+1) u ((peel (n+1)).symm (1,y)) = Φ n (fun y => u (Sum.inl y)) y := by
      simp [Φ, peel_symm]
    simp_rw [a, b, mul_pow, neg_sq, pow_two (sgn n), sgn_sq, one_mul]
    rw [Φ_norm n, Φ_norm n]; ring

def cast (n : ℕ) (u : Cube n → ℝ) : Bits (n+1) → ℂ := fun x => (Φ n u x : ℂ)

theorem front_vec {n : ℕ} (U : BitMat) (M : Register n) (v : Bits (n+1) → ℂ) (x : Bits (n+1)) :
    (front U M *ᵥ v) x = ∑ i, U (x 0) i * (M *ᵥ fun y => v (Fin.cons i y)) (fun i => x i.succ) := by
  rw [mulVec, dotProduct, ← (peel n).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [front_apply, peel_symm]; simp [mul_assoc]

theorem cast_cons (n : ℕ) (u : Cube (n+1) → ℝ) (i : Fin 2) : (fun y => cast (n+1) u (Fin.cons i y)) =
    if i = 1 then cast n (fun y => u (Sum.inl y)) else (-(sgn n : ℂ)) • cast n (fun y => u (Sum.inr y)) := by
  funext y
  by_cases h : i = 1
  · simp only [cast, Φ, Fin.cons_zero, Fin.cons_succ, if_pos h]
  · simp only [cast, Φ, Fin.cons_zero, Fin.cons_succ, if_neg h, Pi.smul_apply, smul_eq_mul]
    push_cast; rfl

theorem cast_at (n : ℕ) (u : Cube (n+1) → ℝ) (x : Bits (n+2)) : cast (n+1) u x =
    if x 0 = 1 then cast n (fun y => u (Sum.inl y)) (fun i => x i.succ)
      else -(sgn n : ℂ) * cast n (fun y => u (Sum.inr y)) (fun i => x i.succ) := by
  by_cases h : x 0 = 1
  · simp only [cast, Φ, if_pos h]
  · simp only [cast, Φ, if_neg h]; push_cast; rfl

theorem head_link : ∀ n (u : Cube n → ℝ), head n *ᵥ cast n u = (sgn n : ℂ) • cast n (T n *ᵥ u)
  | 0, u => by
    funext x
    rw [head, front_vec]
    have h : (T 0 *ᵥ u) = u := by simp [T]
    rw [h]
    simp only [one_mulVec, Fin.sum_univ_two, cast, Φ, sgn, pow_zero, Complex.ofReal_one, one_smul]
    generalize x 0 = i
    fin_cases i <;> simp [Qubit.σx]
  | n+1, u => by
    funext x
    have hl : (fun y => (T (n+1) *ᵥ u) (Sum.inl y)) = fun y => u (Sum.inr y) := funext (T_inl n u)
    have hr : (fun y => (T (n+1) *ᵥ u) (Sum.inr y)) = fun y => u (Sum.inl y) := funext (T_inr n u)
    have ss : (sgn n : ℂ) * sgn n = 1 := by exact_mod_cast sgn_sq n
    rw [head, front_vec, Pi.smul_apply, cast_at n (T (n+1) *ᵥ u), hl, hr, Fin.sum_univ_two, cast_cons, cast_cons, sgn_succ]
    simp only [one_mulVec]
    generalize x 0 = i
    generalize cast n (fun y => u (Sum.inl y)) = p1
    generalize cast n (fun y => u (Sum.inr y)) = p2
    fin_cases i
    · simp [Qubit.σx, ← mul_assoc, ss]
    · simp [Qubit.σx]

theorem cast_lin (n : ℕ) (a b : ℝ) (u v : Cube n → ℝ) :
    cast n (fun y => a * u y + b * v y) = (a : ℂ) • cast n u + (b : ℂ) • cast n v := by
  funext x; simp only [cast, Φ_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

theorem block_link (ha : 1-α = α*(1+e)) : ∀ n (u : Cube n → ℝ),
    block n α *ᵥ cast n u = ((sgn n * α : ℝ) : ℂ) • cast n (A e n *ᵥ u)
  | 0, u => by
    have h : A e 0 *ᵥ u = fun y => (1+e) * u y + 0 * u y := by
      have : A e 0 = (1+e) • (1 : Matrix (Cube 0) (Cube 0) ℝ) := by
        show (e-1) • (1 : Matrix (Cube 0) (Cube 0) ℝ) + 1 + 1 = _; module
      rw [this, smul_mulVec, one_mulVec]; funext y; simp
    rw [h, cast_lin, block_zero, smul_mulVec, head_link, show T 0 *ᵥ u = u by simp [T], ha]
    funext x
    simp only [sgn, pow_zero, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  | n+1, u => by
    let ul : Cube n → ℝ := fun y => u (Sum.inl y)
    let ur : Cube n → ℝ := fun y => u (Sum.inr y)
    have hA := A_succ e n
    have hl : (fun y => (A e (n+1) *ᵥ u) (Sum.inl y)) =
        fun y => 1 * (1 * (A e n *ᵥ ul) y + (-1) * (T n *ᵥ ul) y) + (1+e) * ur y := by
      funext y
      have := congrFun (fromBlocks_mulVec (A e n - T n) ((1+e) • 1) ((1+e) • 1) (-A e n - T n) u) (Sum.inl y)
      rw [hA]
      refine this.trans ?_
      simp only [Sum.elim_inl, Pi.add_apply, sub_mulVec, Pi.sub_apply, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
      show (A e n *ᵥ ul) y - (T n *ᵥ ul) y + (1+e) * ur y = _
      ring
    have hr : (fun y => (A e (n+1) *ᵥ u) (Sum.inr y)) =
        fun y => 1 * ((-1) * (A e n *ᵥ ur) y + (-1) * (T n *ᵥ ur) y) + (1+e) * ul y := by
      funext y
      have := congrFun (fromBlocks_mulVec (A e n - T n) ((1+e) • 1) ((1+e) • 1) (-A e n - T n) u) (Sum.inr y)
      rw [hA]
      refine this.trans ?_
      simp only [Sum.elim_inr, Pi.add_apply, sub_mulVec, neg_mulVec, Pi.neg_apply, Pi.sub_apply, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
      show (1+e) * ul y + (-(A e n *ᵥ ur) y - (T n *ᵥ ur) y) = _
      ring
    have hl' : (fun y => (T (n+1) *ᵥ u) (Sum.inl y)) = ur := funext (T_inl n u)
    have hr' : (fun y => (T (n+1) *ᵥ u) (Sum.inr y)) = ul := funext (T_inr n u)
    funext x
    have ss : (sgn n : ℂ) * sgn n = 1 := by exact_mod_cast sgn_sq n
    have ac : (1:ℂ) - α = α * (1+e) := by exact_mod_cast ha
    rw [block_front, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, head_link, Pi.add_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, front_vec, front_vec, cast_at n (T (n+1) *ᵥ u), cast_at n (A e (n+1) *ᵥ u)]
    simp only [cast_cons, hl, hr, hl', hr', Fin.sum_univ_two, cast_lin]
    have h1 := head_link n ul
    have h2 := head_link n ur
    have b1 := block_link ha n ul
    have b2 := block_link ha n ur
    simp only [show (fun y => u (Sum.inl y)) = ul from rfl, show (fun y => u (Sum.inr y)) = ur from rfl,
      if_true, show ((0 : Fin 2) = 1) = False by simp, if_false, mulVec_smul, h1, h2, b1, b2, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, Complex.real_smul, sgn_succ]
    push_cast
    generalize x 0 = i
    generalize cast n ul (fun i => x i.succ) = p1
    generalize cast n ur (fun i => x i.succ) = p2
    generalize cast n (A e n *ᵥ ul) (fun i => x i.succ) = p3
    generalize cast n (A e n *ᵥ ur) (fun i => x i.succ) = p4
    generalize cast n (T n *ᵥ ul) (fun i => x i.succ) = p5
    generalize cast n (T n *ᵥ ur) (fun i => x i.succ) = p6
    obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
    · simp [Qubit.σz, one_apply]
      rw [ac]; ring
    · simp [Qubit.σz, one_apply]
      rw [ac]; ring

/-! ## The energy of the open chain -/

/-- The squared norm of a complex vector. -/
def nsq {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ x, ‖v x‖^2

theorem nsq_star {ι : Type} [Fintype ι] (v : ι → ℂ) : star v ⬝ᵥ v = (nsq v : ℂ) := by
  rw [dotProduct, nsq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

theorem nsq_sub {ι : Type} [Fintype ι] (v w : ι → ℂ) : nsq (v - w) ≤ 2 * nsq v + 2 * nsq w := by
  simp only [nsq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h := norm_sub_le (v x) (w x)
  have := norm_nonneg (v x - w x)
  rw [Pi.sub_apply]
  nlinarith [sq_nonneg (‖v x‖ - ‖w x‖)]

theorem nsq_smul {ι : Type} [Fintype ι] (z : ℂ) (v : ι → ℂ) : nsq (z • v) = ‖z‖^2 * nsq v := by
  simp only [nsq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

theorem nsq_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Mat ι} (h : Qᴴ = Q) (v : ι → ℂ) :
    star v ⬝ᵥ ((Q*Q) *ᵥ v) = (nsq (Q *ᵥ v) : ℂ) := by
  rw [← nsq_star, star_mulVec, h, ← mulVec_mulVec, dotProduct_mulVec]

theorem nsq_cast (n : ℕ) (u : Cube n → ℝ) : nsq (cast n u) = 2 * (u ⬝ᵥ u) := by
  rw [← Φ_norm]
  exact Finset.sum_congr rfl fun x _ => by rw [cast, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem dot_add3 {ι : Type} [Fintype ι] (a b c : ι → ℝ) :
    (a+b+c) ⬝ᵥ (a+b+c) ≤ 3 * (a ⬝ᵥ a + b ⬝ᵥ b + c ⬝ᵥ c) := by
  simp only [dotProduct, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  nlinarith [sq_nonneg (a x - b x), sq_nonneg (b x - c x), sq_nonneg (a x - c x)]

theorem unit_image {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (h : Mᵀ = M) (h2 : M*M = 1)
    (u : ι → ℝ) : (M *ᵥ u) ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ u := by
  rw [← symm_dot h, mulVec_mulVec, h2, one_mulVec]

/-- **Zero density from a uniform bound.** If the signed charges satisfy `D^2 ≥ κ` at every size
with `κ > e^2/4`, where `e = (1-α)/α - 1`, then the density vanishes at `α`. -/
theorem density_zero (ha : 1/3 < α) (hb : α < 1/2) {κ : ℝ} (hκ : ((1-2*α)/α)^2/4 < κ)
    (low : ∀ n (v : Cube n → ℝ), κ * (v ⬝ᵥ v) ≤ q (D ((1-2*α)/α) n) v) : densityE α = 0 := by
  have h0 : 0 < α := by linarith
  have he : 0 < (1-2*α)/α := div_pos (by linarith) h0
  have h1 : (1-2*α)/α < 1 := (div_lt_one h0).mpr (by linarith)
  have hr : 1-α = α*(1+(1-2*α)/α) := by field_simp; ring
  rw [zero_iff_bounded ⟨h0.le, hb.le⟩]
  rintro (_ | n)
  · rw [line_zero]; norm_num
  obtain ⟨u, hu, hq⟩ := small_vector he h1 hκ low n
  let ψ := cast n u
  have hψ : nsq ψ = 2 := by rw [nsq_cast, hu, mul_one]
  have hA : (A ((1-2*α)/α) n *ᵥ u) ⬝ᵥ (A ((1-2*α)/α) n *ᵥ u) ≤ 9 := by
    rw [A, add_mulVec, add_mulVec]
    refine (dot_add3 _ _ _).trans ?_
    rw [unit_image (site he n).tsym (site he n).tsq, unit_image (L_symm n) (L_sq n), hu]
    have : (D ((1-2*α)/α) n *ᵥ u) ⬝ᵥ (D ((1-2*α)/α) n *ᵥ u) ≤ 1 := hq
    linarith
  have hB : nsq (block n α *ᵥ ψ) ≤ 9/2 := by
    rw [block_link hr, nsq_smul, nsq_cast, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, pow_two (sgn n), sgn_sq, one_mul]
    nlinarith [dot_self_nonneg (A ((1-2*α)/α) n *ᵥ u)]
  have hL : nsq ((1-α) • (b (Fin.last n) *ᵥ ψ)) ≤ 2 := by
    have e1 : nsq (b (Fin.last n) *ᵥ ψ) = nsq ψ := by
      have := nsq_mulVec (b_herm (Fin.last n)) ψ
      rw [b_sq, one_mulVec, nsq_star] at this
      exact_mod_cast this.symm
    have e2 : ((1-α) • (b (Fin.last n) *ᵥ ψ)) = ((1-α : ℝ) : ℂ) • (b (Fin.last n) *ᵥ ψ) := by
      rw [Complex.coe_smul]
    rw [e2, nsq_smul, e1, hψ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith
  have hQ : nsq (lineQ (n+1) α *ᵥ ψ) ≤ 13 := by
    have e : lineQ (n+1) α = block n α - (1-α) • b (Fin.last n) := by rw [block, add_sub_cancel_right]
    rw [e, sub_mulVec, smul_mulVec]
    exact (nsq_sub _ _).trans (by linarith)
  obtain ⟨hp, -⟩ := line_bottom α (n+1)
  have key := hp.dotProduct_mulVec_nonneg ψ
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, nsq_star, energy, smul_mulVec,
    dotProduct_smul, nsq_mulVec (line_herm α), hψ, smul_eq_mul, smul_eq_mul] at key
  have key' : (0:ℝ) ≤ 1/2 * nsq (lineQ (n+1) α *ᵥ ψ) - lineE α (n+1) * 2 := by
    have := (Complex.le_def.mp key).1
    simpa using this
  linarith

end
end Theory.KitaevCut
