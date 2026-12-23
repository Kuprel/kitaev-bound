import Kitaev.Half.Cells

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Rank and irreducibility from a commuting family of two-level tests -/

section Rank

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem single_from_trace {p : Mat ι} (hp : IsIdempotentElem p) (ht : p.trace = 1)
    (x : Mat ι) : ∃ c : ℂ, p*x*p=c • p := by
  let f := Matrix.toLinAlgEquiv' p
  have hf : IsIdempotentElem f := hp.map Matrix.toLinAlgEquiv'
  have ht' : LinearMap.trace ℂ _ f = 1 := (Matrix.trace_toLin'_eq p).trans ht
  have h : Module.finrank ℂ (LinearMap.range f) = 1 := by
    rw [((LinearMap.isProj_range_iff_isIdempotentElem f).mpr hf).trace] at ht'
    exact_mod_cast ht'
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show
    0 < Module.finrank ℂ (LinearMap.range f) by omega)
  have all := (finrank_eq_one_iff_of_nonzero' v hv).mp h
  let g := Matrix.toLinAlgEquiv' x
  obtain ⟨c,hc⟩ := all (f.rangeRestrict (g v))
  refine ⟨c, Matrix.toLinAlgEquiv'.injective ?_⟩
  rw [map_mul, map_mul, map_smul]
  apply LinearMap.ext
  intro w
  obtain ⟨d,hd⟩ := all (f.rangeRestrict w)
  have ed : d • (v : ι → ℂ) = f w := congrArg Subtype.val hd
  have ec : c • (v : ι → ℂ) = f (g v) := congrArg Subtype.val hc
  change f (g (f w)) = c • f w
  rw [← ed, map_smul, map_smul, ← ec, smul_comm]

end Rank

/-- A test that can be flipped does not change the norm of an operator that commutes
with the test and with the flip. -/
theorem flip_norm {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {x p u : A} (hp : IsStarProjection p)
    (su : star u = u) (f : u*p*u=1-p)
    (h : Commute p x) (g : Commute u x) : ‖x‖ ≤ ‖x*p‖ := by
  let z := star x * x
  let d := ‖x*p‖ * ‖x*p‖
  have c : Commute p z := (Commute.star_right (by rw [ps hp]; exact h)).mul_right h
  have a : Commute u z := (Commute.star_right (by rw [su]; exact g)).mul_right g
  have k : z*p = star (x*p)*(x*p) := by
    rw [star_mul, ps hp, ← mul_assoc, mul_assoc p (star x) x]
    change z*p = p*z*p
    rw [c.eq, mul_assoc z p p, pm hp]
  have m : z*p ≤ d • p := by
    apply leP _ hp (by rw [mul_assoc, pm hp]) (by rw [k, CStarRing.norm_star_mul_self])
    rw [k]
    exact IsSelfAdjoint.of_nonneg (star_mul_self_nonneg _)
  have n := star_right_conjugate_le_conjugate m u
  rw [su, ← mul_assoc, a.eq, mul_assoc z, mul_assoc z, f, mul_smul_comm, smul_mul_assoc, f] at n
  have l : z ≤ d • (1:A) := by
    simpa only [← mul_add, ← smul_add, add_sub_cancel, mul_one] using add_le_add m n
  have v := (CStarAlgebra.norm_le_iff_le_algebraMap z (show 0 ≤ d by dsimp [d]; positivity)
    (star_mul_self_nonneg _)).mpr (by rw [Algebra.algebraMap_eq_smul_one]; exact l)
  change ‖star x * x‖ ≤ ‖x*p‖ * ‖x*p‖ at v
  rw [CStarRing.norm_star_mul_self] at v
  nlinarith [norm_nonneg (x*p)]

section Stack
variable {A : Type*} [CStarAlgebra A]

def stack (e : ℤ → A) : ℕ → A
  | 0 => 1
  | k+1 => stack e k * e k

theorem stackC {e : ℤ → A} {a : A} {n : ℕ} (h : ∀ j : ℕ, j < n → Commute a (e j)) :
    Commute a (stack e n) := by
  induction n with
  | zero => exact .one_right _
  | succ n ih => exact (ih (fun j hj => h j (by omega))).mul_right (h n (by omega))

theorem stackP {e : ℤ → A} (p : ∀ i : ℤ, IsStarProjection (e i))
    (c : ∀ i j, Commute (e i) (e j)) (n : ℕ) : IsStarProjection (stack e n) := by
  induction n with
  | zero => exact .one _
  | succ n ih => exact ih.mul (p _) (stackC (fun j _ => c ..)).symm

theorem vac_eq_stack {N : ℕ} {T : Shift N A} (C : Cells T) :
    C.vac = stack C.e N := by
  suffices ∀ n, C.V 0 n = stack C.e n from this N
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Cells.VS, stack, ih, zero_add]

end Stack

/- All N independent tests have a common one-dimensional range. -/
variable {N : ℕ}

structure Tests (N : ℕ) (e u : ℤ → Register N) : Prop where
  p : ∀ i, IsStarProjection (e i)
  com : ∀ i j, Commute (e i) (e j)
  sa : ∀ i, star (u i) = u i
  sq : ∀ i, u i * u i = 1
  flip : ∀ i, u i * e i * u i = 1 - e i
  other : ∀ i j, ¬Int.ModEq N i j → Commute (u i) (e j)

namespace Tests
variable {e u : ℤ → Register N} (F : Tests N e u)
include F

theorem commute_previous {k : ℕ} (h : k < N) : Commute (u k) (stack e k) :=
  stackC fun j hj => F.other _ _ (fun he => mod_ne (by omega) (by omega) he.symm)

theorem tr_step {k : ℕ} (h : k < N) :
    (stack e (k+1)).trace + (stack e (k+1)).trace = (stack e k).trace := by
  have r : u k * stack e (k+1) * u k = stack e k - stack e (k+1) := by
    rw [stack, ← mul_assoc, (F.commute_previous h).eq, mul_assoc, mul_assoc,
      ← mul_assoc (u k) (e k), F.flip, mul_sub, mul_one]
  have t := congrArg Matrix.trace r
  rw [trace_mul_cycle, F.sq, one_mul, trace_sub] at t
  exact eq_sub_iff_add_eq.mp t

theorem tr_vac : (stack e N).trace = 1 := by
  have g (n : ℕ) (hn : n ≤ N) : 2^n * (stack e n).trace = 2^N := by
    induction n with
    | zero => simp [stack, Matrix.trace_one, Bits]
    | succ n ih =>
      rw [pow_succ, mul_assoc, two_mul, F.tr_step hn, ih (by omega)]
  exact mul_left_cancel₀ (show (2:ℂ)^N ≠ 0 by positivity) (by rw [mul_one, g N le_rfl])

theorem stack_single (x : Register N) : ∃ z : ℂ, stack e N * x * stack e N = z • stack e N :=
  single_from_trace (stackP F.p F.com N).isIdempotentElem F.tr_vac x

theorem norm_vacuum {x : Register N} (he : ∀ i, Commute (e i) x)
    (hu : ∀ i, Commute (u i) x) :
    ‖x‖ ≤ ‖x * stack e N‖ := by
  have a (k : ℕ) (hk : k ≤ N) : ‖x‖ ≤ ‖x * stack e k‖ := by
    induction k with
    | zero => rw [stack,mul_one]
    | succ k ih =>
      rw [stack, ← mul_assoc]
      exact (ih (by omega)).trans (flip_norm (F.p _) (F.sa _) (F.flip _)
        ((he k).mul_right (stackC (fun j _ => F.com ..)))
        ((hu k).mul_right (F.commute_previous hk)))
  exact a N le_rfl

theorem scalar {x : Register N} (he : ∀ i, Commute (e i) x) (hu : ∀ i, Commute (u i) x) :
    ∃ z : ℂ, x = z • (1 : Register N) := by
  obtain ⟨z,hz⟩ := F.stack_single x
  have h : Commute x (stack e N) := stackC fun j _ => (he j).symm
  rw [← h.eq, mul_assoc, pm (stackP F.p F.com _)] at hz
  have k := F.norm_vacuum (x := x-z • (1 : Register N))
    (fun i => (he i).sub_right ((Commute.one_right _).smul_right z))
    (fun i => (hu i).sub_right ((Commute.one_right _).smul_right z))
  rw [sub_mul,smul_mul_assoc,one_mul,hz,sub_self,norm_zero] at k
  exact ⟨z,sub_eq_zero.mp (norm_le_zero_iff.mp k)⟩

end Tests

end
end Theory.KitaevStrict
