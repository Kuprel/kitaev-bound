import Kitaev.Upper.Cells

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### The two families of elementary vacuum projections -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

/-- p is the empty-site test and q is the aligned-bond test. -/
structure Pair (T : Shift N A) where
  p : Cells T
  q : Cells T
  far : ∀ i j, ¬ Int.ModEq N i j → ¬ Int.ModEq N i (j+1) → Commute (p.e i) (q.e j)
  half : ∀ j, p.e (j+1) * q.e j * p.e (j+1) = (1/2 : ℝ) • p.e (j+1)
  half' : ∀ j, q.e j * p.e j * q.e j = (1/2 : ℝ) • q.e j
  flip₀ : ∀ j, ((2:ℝ) • p.e j-1)*q.e j =
    (1-q.e j)*((2:ℝ) • p.e j-1)
  flip₁ : ∀ j, ((2:ℝ) • p.e (j+1)-1)*q.e j =
    (1-q.e j)*((2:ℝ) • p.e (j+1)-1)
  twist : p.vac * q.vac = 0

namespace Pair
variable (C : Pair T)

theorem distant {i j : ℤ} (a : i < j) (b : j+1 < i+N) :
    Commute (C.p.e i) (C.q.e j) :=
  C.far i j (mod_ne a (by omega)) (mod_ne (by omega) b)

theorem behind {i j : ℤ} (a : j+1 < i) (b : i < j+N) :
    Commute (C.p.e i) (C.q.e j) :=
  C.far i j (mod_ne (by omega) b ∘ Int.ModEq.symm) (mod_ne a (by omega) ∘ Int.ModEq.symm)

theorem right_com (a : ℤ) {n : ℕ} (h : n+1 < N) :
    Commute (C.q.V a n) (C.p.e (a+n+1)) :=
  C.q.Vcom fun j hj hk => (C.behind (by omega) (by omega)).symm

/-- The two product subspaces have exponentially small overlap on an interval. -/
theorem pinch (a : ℤ) {n m : ℕ} (hm : m < N) (hn : m+1 ≤ n) :
    C.p.V a n * C.q.V a m * C.p.V a n = (1/2 : ℝ)^m • C.p.V a n := by
  induction m with
  | zero => rw [Cells.V0, mul_one, pm (C.p.vP ..), pow_zero, one_smul]
  | succ m ih =>
    let z := C.p.V a n
    let e := C.p.e (a+m+1)
    let f := C.q.V a m
    let u := C.q.e (a+m)
    have t : z * e = z := C.p.absorb (by omega) (by omega)
    have v : e * z = z := (C.p.comV a n (a+m+1)).eq.symm.trans t
    have w : z*f*e = z*f := by
      rw [mul_assoc, (C.right_com a hm).eq, ← mul_assoc, t]
    rw [Cells.VS]
    calc
      _ = z*f*u*z := by simp only [z, f, u, mul_assoc]
      _ = z*f*e*u*(e*z) := by rw [w,v]
      _ = z*f*(e*u*e)*z := by simp only [mul_assoc]
      _ = _ := by
        have he : e*u*e=(1/2 : ℝ) • e := C.half _
        have h0 : z*f*z = (1/2 : ℝ)^m • z := ih (by omega) (by omega)
        rw [he, mul_smul_comm, w, smul_mul_assoc, h0, smul_smul, pow_succ', show z=C.p.V a n from rfl]

variable [NeZero N]

def overlap (N n : ℕ) : ℝ := if n < N then (1/2:ℝ)^n else 0

theorem pinch_all (a : ℤ) (n : ℕ) :
    C.p.V a (n+1) * C.q.V a n * C.p.V a (n+1) =
      overlap N n • C.p.V a (n+1) := by
  rw [overlap]
  split_ifs with h
  · exact C.pinch _ h le_rfl
  · rw [C.p.v_full _ (by omega : N ≤ n+1), C.q.v_full _ (by omega : N ≤ n),
      C.twist, zero_mul, zero_smul]

omit [NeZero N] in
theorem overlap_le {n k : ℕ} (hk : k ≤ n) : overlap N n ≤ (1/2 : ℝ)^k := by
  rw [overlap]
  split
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  · positivity

theorem ov0 (N n : ℕ) : 0 ≤ overlap N n := by unfold overlap; split <;> positivity

theorem ov1 (N : ℕ) {n : ℕ} (hn : 1 ≤ n) : overlap N n ≤ 1/2 := by
  simpa using (overlap_le (N := N) hn)

def W (a : ℤ) (n : ℕ) := unionP (C.p.V a (n+1)) (C.q.V a n) (overlap N n)
def D (a : ℤ) (n : ℕ) := 1 - C.W a n

theorem wP (a : ℤ) {n : ℕ} (hn : 1 ≤ n) : IsStarProjection (C.W a n) :=
  u_proj (C.p.vP ..) (C.q.vP ..) (C.pinch_all a n) (lt_of_le_of_lt (ov1 N hn) (by norm_num))

theorem dP (a : ℤ) {n : ℕ} (hn : 1 ≤ n) : IsStarProjection (C.D a n) := (C.wP a hn).one_sub

theorem wacts (a : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    C.W a n * C.p.V a (n+1) = C.p.V a (n+1) ∧ C.W a n * C.q.V a n = C.q.V a n :=
  u_acts (C.p.vP ..) (C.q.vP ..) (C.pinch_all a n) (lt_of_le_of_lt (ov1 N hn) (by norm_num))

theorem w_shift (i a : ℤ) (n : ℕ) : T.t i (C.W a n) = C.W (i+a) n := by
  simp only [W, unionP, map_add, map_mul, map_sub, map_one, Shift.t_real, Cells.shiftV]

theorem d_shift (i a : ℤ) (n : ℕ) : T.t i (C.D a n) = C.D (i+a) n := by
  rw [D, D, map_sub, map_one, C.w_shift]

def groundP := C.q.vac + C.p.vac

theorem wfull (a : ℤ) {n : ℕ} (hn : N ≤ n) : C.W a n = C.groundP := by
  have u : C.q.vac * C.p.vac = 0 := by
    simpa only [star_mul, ps C.q.vP_all, ps C.p.vP_all, star_zero] using congrArg star C.twist
  rw [W, C.p.v_full _ (by omega : N ≤ n+1), C.q.v_full _ hn, unionP, overlap,
    if_neg (by omega), sub_zero, inv_one, one_smul, sub_mul, one_mul, u, sub_zero,
    mul_sub, mul_one, C.twist, sub_zero]
  rfl

theorem gp : IsStarProjection C.groundP := by
  rw [← C.wfull 0 (n := N) le_rfl]
  exact C.wP _ (NeZero.pos N)

theorem g_shift (a : ℤ) : T.t a C.groundP = C.groundP := by
  simp [groundP]

variable [PartialOrder A] [StarOrderedRing A]

theorem wq (a : ℤ) {n : ℕ} (hn : 1 ≤ n) : C.q.V a n ≤ C.W a n :=
  ((C.q.vP ..).le_iff_mul_eq_right (C.wP a hn)).mpr (C.wacts a hn).2

theorem wp (a : ℤ) {n : ℕ} (hn : 1 ≤ n) : C.p.V a (n+1) ≤ C.W a n :=
  ((C.p.vP ..).le_iff_mul_eq_right (C.wP a hn)).mpr (C.wacts a hn).1

theorem w_le {a b : ℤ} {n m : ℕ} (h : 1 ≤ m) (f : a ≤ b) (g : b+m ≤ a+n) :
    C.W a n ≤ C.W b m := by
  apply ((C.wP a (by omega : 1 ≤ n)).le_iff_mul_eq_right (C.wP b h)).mpr
  exact u_factor (pmR (C.p.vP ..) (C.wP b h)
    ((C.p.v_le f (by omega)).trans (C.wp b h)))
    (pmR (C.q.vP ..) (C.wP b h) ((C.q.v_le f g).trans (C.wq b h))) _

theorem d_le {a b : ℤ} {n m : ℕ} (h : 1 ≤ m) (f : a ≤ b) (g : b+m ≤ a+n) :
    C.D b m ≤ C.D a n := sub_le_sub_left (C.w_le h f g) _

theorem g_le (a : ℤ) {n : ℕ} (h : 1 ≤ n) : C.groundP ≤ C.W a n := by
  rw [← C.wfull a (show N ≤ N+n by omega)]
  exact C.w_le h le_rfl (by omega)

theorem kill (a : ℤ) {n : ℕ} (h : 1 ≤ n) : C.D a n * C.groundP = 0 := by
  rw [D, sub_mul, one_mul, pmR C.gp (C.wP a h) (C.g_le a h), sub_self]

theorem kill_p (a : ℤ) {n : ℕ} (h : 1 ≤ n) : C.D a n * C.p.V a (n+1) = 0 := by
  rw [D, sub_mul, one_mul, (C.wacts a h).1, sub_self]

theorem kill_q (a : ℤ) {n : ℕ} (h : 1 ≤ n) : C.D a n * C.q.V a n = 0 := by
  rw [D, sub_mul, one_mul, (C.wacts a h).2, sub_self]

theorem p_q {a b i : ℤ} {n m k : ℕ} (u : a ≤ i) (v : i + 2*k + 1 ≤ a + n)
    (w : b ≤ i) (x : i + 2*k ≤ b + m) (hk : 2*k < N) :
    ‖C.p.V a n * C.q.V b m‖ ≤ (1/2:ℝ)^k := by
  let e := C.p.V i (2*k+1)
  let f := C.q.V i (2*k)
  have hp : C.p.V a n * e = C.p.V a n :=
    pmL (C.p.vP ..) (C.p.vP ..) (C.p.v_le u (by omega))
  have hq : f * C.q.V b m = C.q.V b m :=
    pmR (C.q.vP ..) (C.q.vP ..) (C.q.v_le w (by omega))
  have he : ‖e*f‖ ≤ (1/2:ℝ)^k :=
    pqp_norm (C.p.vP ..) (C.q.vP ..) (C.pinch i hk le_rfl)
      (by positivity) (by rw [Nat.mul_comm, pow_mul]) (by positivity)
  calc
    _ = ‖C.p.V a n * (e*f) * C.q.V b m‖ := by rw [← mul_assoc, hp, mul_assoc, hq]
    _ ≤ _ := (mul_pn _ (C.q.vP ..)).trans ((pn_mul (C.p.vP ..) _).trans he)

theorem d_sum (a : ℤ) (n : ℕ) : T.S (C.D a n) = T.S (C.D 0 n) := by
  simpa only [C.d_shift, add_zero] using T.S_t a (C.D 0 n)

end Pair

end
end Theory.KitaevStrict
