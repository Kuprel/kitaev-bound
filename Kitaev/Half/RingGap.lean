import Kitaev.Half.Directed

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Periodic reference gap from two complementary arcs -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}
variable [PartialOrder A] [StarOrderedRing A]

namespace Cells
variable (C : Cells T)

/-- The first failed test of an interval is the one at position `j`. -/
def mark (a : ℤ) (j : ℕ) := C.V a j * (1-C.e (a+j))

omit [PartialOrder A] [StarOrderedRing A] in
theorem markP (a : ℤ) (j : ℕ) : IsStarProjection (C.mark a j) :=
  (C.vP ..).mul (C.proj _).one_sub (negR (C.comV ..))

omit [PartialOrder A] [StarOrderedRing A] in
theorem mark_sum (a : ℤ) (n : ℕ) : ∑ j ∈ Finset.range n, C.mark a j = 1-C.V a n := by
  convert Finset.sum_range_sub' (C.V a) n using 1
  · exact Finset.sum_congr rfl fun j _ => by rw [mark, mul_sub, mul_one, VS]
  · rw [V0]

theorem mark_compare (a : ℤ) {i j : ℕ} (h : i ≤ j) :
    T.S (C.mark a j) ≤ T.S (C.mark a i) := by
  rw [← T.S_t ((i:ℤ) - j) (C.mark a j)]
  apply T.S_mono
  rw [mark, map_mul, shiftV, map_sub, map_one, shift,
      show (i:ℤ)-j+(a+j)=a+i by omega, mark]
  exact mul_ord' (C.proj _).one_sub (negR (C.comV ..)) (negR (C.comV ..))
    (C.v_le (by omega) (by omega))

theorem mark_count (a : ℤ) (j : ℕ) :
    ((j+1:ℕ):ℝ) • T.S (C.mark a j) ≤ (N:ℝ) • (1:A) := by
  have l := Finset.sum_le_sum (s := Finset.range (j+1)) (fun i hi =>
    C.mark_compare a (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have eq : ∑ i ∈ Finset.range (j+1), T.S (C.mark a i) = T.S (1 - C.V a (j+1)) := by
    rw [← C.mark_sum]
    simp only [Shift.S, map_sum]
    rw [Finset.sum_comm]
  rw [Finset.sum_const, Finset.card_range, eq] at l
  rw [Nat.cast_smul_eq_nsmul, ← T.S_one]
  exact l.trans (T.S_mono (sub_le_self _ (C.vP ..).nonneg))

theorem mark_total (a : ℤ) (j : ℕ) (h : N ≤ 3*(j+1)) :
    T.S (C.mark a j) ≤ (3:ℝ) • (1:A) := by
  apply (smul_le_smul_iff_of_pos_left (show 0 < ((j+1:ℕ):ℝ) by positivity)).mp
  rw [smul_smul]
  exact (C.mark_count a j).trans (smul_le_smul_of_nonneg_right (by
    rw [mul_comm]
    exact_mod_cast h) zero_le_one)

theorem two_arcs [NeZero N] (m n : ℕ) (e : m+1+(n+1)=N)
    (hl : N ≤ 3*(m+1)) (hr : N ≤ 3*(n+1)) :
    T.S (C.V 0 m * C.V ↑(m+1) n) ≤ (N:ℝ) • C.vac + (6:ℝ) • (1:A) := by
  let i : ℤ := ↑(m+1)
  have h1 := ord_self (C.vP i n) ((C.comVV ..).mul_right (negR (C.comV ..)))
    (C.markP 0 m).nonneg
  have h2 := ord_self (C.vP 0 (m+1)) ((C.comVV ..).mul_right (negR (C.comV ..)))
    (C.markP i n).nonneg
  have he : C.V 0 (m+1) * C.V i (n+1) = C.vac := by
    simpa only [zero_add, i] using ((C.Vadd 0 (m+1) (n+1)).symm.trans (C.v_full _ e.ge))
  have hc : C.V 0 m * C.V i n ≤ C.vac + (C.mark 0 m + C.mark i n) := by
    apply le_trans _ (add_le_add le_rfl (add_le_add h1 h2))
    apply le_of_eq
    rw [← he, C.VS 0 m, C.VS i n, mul_sub (C.V 0 m), mul_one,
      mul_sub (C.V i n), (C.comVV i n 0 m).eq]
    rw [show C.V 0 m * C.e (0+↑m) = C.V 0 (m+1) by rfl, (C.comVV i n 0 (m+1)).eq]
    noncomm_ring
  apply (T.S_mono hc).trans
  rw [T.S_add,T.S_add,T.S_fixed C.svac]
  exact add_le_add le_rfl ((add_le_add (C.mark_total _ _ hl) (C.mark_total _ _ hr)).trans_eq
    (by module))

end Cells

theorem across {X Y P Q : A} (hX : IsStarProjection X) (hY : IsStarProjection Y)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hXY : Commute X Y)
    (hXQ : Commute X Q) (hYP : Commute Y P) (hPQ : Commute P Q)
    (hXP : ‖X*P‖ ≤ (1/2:ℝ)^11) (hYQ : ‖Y*Q‖ ≤ (1/2:ℝ)^11) :
    (997/1000:ℝ) • (1:A) - (X*Y + P*Q) ≤ (1-X)*(1-Q)+(1-Y)*(1-P) := by
  let d : ℝ := 2*(1/2:ℝ)^11
  have hx := leR (hX.isSelfAdjoint.add hP.isSelfAdjoint) (ppbound hX hP hXP)
  have hy := leR (hY.isSelfAdjoint.add hQ.isSelfAdjoint) (ppbound hY hQ hYQ)
  have hc : Commute ((1+d) • (1:A) - (X+P)) ((1+d) • (1:A) - (Y+Q)) :=
    ((Commute.one_left _).smul_left _).sub_left (((Commute.one_right _).smul_right _).sub_right
      ((hXY.add_right hXQ).add_left (hYP.symm.add_right hPQ)))
  have z := hc.mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have e : 0 ≤ d • ((X+P)+(Y+Q)) :=
    smul_nonneg (by unfold d; positivity) (add_nonneg
      (add_nonneg hX.nonneg hP.nonneg) (add_nonneg hY.nonneg hQ.nonneg))
  have v : 0 ≤ (2-(1+d)*(1+d)-997/1000) • (1:A) :=
    smul_nonneg (by unfold d; norm_num) zero_le_one
  apply sub_nonneg.mp
  apply (add_nonneg (add_nonneg z e) v).trans_eq
  simp only [sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,hYP.eq]
  module

namespace Pair
variable (C : Pair T)

theorem ordered_cost (a : ℤ) {k n : ℕ} (hn : 1 ≤ n) (hN : k+n < N) :
    (1-C.p.V a k)*(1-C.q.V (a+k) n) ≤ (660/23:ℝ) • C.H a (k+n-1) := by
  have b : C.PinnedBound (N-1) (23/660) := fun i j hj hj' =>
    C.directed_gap i j hj (by omega)
  have z := C.zone a (k:=k) (n:=n) (by omega) hn hN (by norm_num) b
  apply le_of_smul_le_smul_left _ (by norm_num : (0:ℝ)<23/660)
  rwa [smul_smul, show (23/660:ℝ)*(660/23)=1 by norm_num,one_smul]

omit [PartialOrder A] [StarOrderedRing A] in
theorem sum_h0 (a : ℤ) : T.S (C.h0 a) = T.S (C.h0 0) := by
  have e : T.t a (C.h0 0) = C.h0 a := by
    simp only [h0, map_mul, map_sub, map_one, Cells.shift, add_zero, zero_add]
  rw [← e, T.S_t]

omit [PartialOrder A] [StarOrderedRing A] in
theorem sum_H (a : ℤ) (n : ℕ) :
    T.S (C.H a n) = (n:ℝ) • T.S (C.h0 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Hs, T.S_add, ih, C.sum_h0 (a+n), Nat.cast_succ, add_smul, one_smul]

variable [NeZero N]

theorem arc (a : ℤ) {k n : ℕ} (h : k+n<N) (hn : 1 ≤ n) (hN : 2 < N) :
    Commute (C.p.V a k) (C.q.V (a+k) n) ∧
    T.S ((1-C.p.V a k)*(1-C.q.V (a+k) n)) ≤ (660/23*N:ℝ) • T.S (C.h0 0) := by
  refine ⟨C.p.Vcom (fun i hi hk => C.ep_com _ (by omega) (by omega)), ?_⟩
  have z := C.ordered_cost a hn h
  rw [mul_smul, ← C.sum_H a N, ← T.S_real]
  exact T.S_mono (z.trans (smul_le_smul_of_nonneg_left (C.H_le hN _ (by omega)) (by norm_num)))

theorem arc_total (hN : 512 < N) (m n : ℕ) (e : m+1+(n+1)=N)
    (hl : N ≤ 3*(m+1)) (hr : N ≤ 3*(n+1)) :
    ((997/1000:ℝ)*N-6) • (1:A) - (N:ℝ) • C.groundP ≤ (1320/23*N:ℝ) • T.S (C.h0 0) := by
  let i : ℤ := ↑(m+1)
  have a := C.arc (k:=m+1) (n:=n) 0 (by omega) (by omega) (by omega)
  have b := C.arc (k:=n+1) (n:=m) i (by omega) (by omega) (by omega)
  have v : C.q.V (N:ℤ) m = C.q.V 0 m := by
    simpa only [C.q.shiftV,add_zero] using (T.tn (C.q.V 0 m))
  rw [zero_add] at a
  rw [show i+↑(n+1:ℕ)=N by omega,v] at b
  have c := across (C.p.vP 0 (m+1)) (C.p.vP i (n+1)) (C.q.vP 0 m) (C.q.vP i n)
    (C.p.comVV ..) a.1 b.1 (C.q.comVV ..)
    (C.p_q (i:=0) (by omega) (by omega) (by omega) (by omega) (by omega))
    (C.p_q (i:=i) (by omega) (by omega) (by omega) (by omega) (by omega))
  have u : C.p.V 0 (m+1) * C.p.V i (n+1) = C.p.vac := by
    simpa only [zero_add, i] using ((C.p.Vadd 0 (m+1) (n+1)).symm.trans (C.p.v_full _ e.ge))
  rw [u] at c
  have r := T.S_mono c
  rw [T.S_sub,T.S_real,T.S_one,T.S_add,T.S_fixed C.p.svac,T.S_add] at r
  apply le_trans _ (r.trans ((add_le_add a.2 b.2).trans_eq (by module)))
  have s := sub_le_sub_left (add_le_add (le_refl ((N:ℝ) • C.p.vac)) (C.q.two_arcs m n e hl hr))
    ((997/1000:ℝ) • (N:ℝ) • (1:A))
  apply le_trans _ s
  exact le_of_eq (by rw [groundP]; module)

/-- Compress an arc estimate to the orthogonal complement of the two
vacua. Only the scalar inequality on the coefficients depends on the arc. -/
theorem gap_from_total (hN : 2 < N) (h : T.S (C.h0 0) * C.groundP = 0)
    {x y δ : ℝ} (r : x • (1:A) - (N:ℝ) • C.groundP ≤ y • T.S (C.h0 0))
    (hy : 0 < y) (bound : y * δ ≤ x) :
    δ • (1-C.groundP) ≤ T.S (C.h0 0) := by
  let E := 1-C.groundP
  let K := T.S (C.h0 0)
  have he : IsStarProjection E := C.gp.one_sub
  have hk : IsSelfAdjoint K :=
    (show 0 ≤ K from (T.S_zero.symm.le.trans (T.S_mono (C.h0_pos hN _)))).isSelfAdjoint
  have g := star_left_conjugate_le_conjugate r E
  have z : E * C.groundP = 0 := by dsimp [E]; rw [sub_mul, one_mul, pm C.gp, sub_self]
  have right : K * E = K := by dsimp [E, K]; rw [mul_sub, mul_one, h, sub_zero]
  have left : E * K = K := by simpa only [star_mul,hk.star_eq,ps he] using congrArg star right
  change star E * _ * E ≤ star E * (y • K) * E at g
  rw [ps he, mul_sub E, mul_smul_comm, mul_smul_comm, mul_one, z, smul_zero, sub_zero,
    smul_mul_assoc, pm he, mul_smul_comm, left, smul_mul_assoc, right] at g
  apply le_of_smul_le_smul_left _ hy
  rw [smul_smul]
  exact (smul_le_smul_of_nonneg_right bound he.nonneg).trans g

/-- The two arcs cover the periodic chain, leaving two omitted bond tests.
Averaging the cuts costs at most six identities before dividing by the length. -/
theorem ring_gap (hN : 512 < N) (h : T.S (C.h0 0) * C.groundP = 0) :
    (1/60:ℝ) • (1-C.groundP) ≤ T.S (C.h0 0) := by
  have total := C.arc_total hN (N/2-1) (N-N/2-1) (by omega) (by omega) (by omega)
  have hn : (512:ℝ) < N := by exact_mod_cast hN
  exact C.gap_from_total (by omega) h total (by positivity) (by linarith)

end Pair

end
end Theory.KitaevStrict
