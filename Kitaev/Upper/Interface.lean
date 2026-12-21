import Kitaev.Upper.PinLift

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Directed interface cost on an arbitrary interval -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}
variable [PartialOrder A] [StarOrderedRing A]

namespace Pair
variable (C : Pair T) [NeZero N]

theorem ordered_cost (a : ℤ) {k n : ℕ} (hn : 1 ≤ n) (hN : k+n < N) :
    (1-C.p.V a k)*(1-C.q.V (a+k) n) ≤ (8000/991:ℝ) • C.H a (k+n-1) := by
  have b : C.PinnedBound (N-1) (991/8000) := fun i j hj hj' =>
    C.pin_gap_strong i j hj (by omega)
  have z := C.zone a (k:=k) (n:=n) (by omega) hn hN (by norm_num) b
  apply le_of_smul_le_smul_left _ (by norm_num : (0:ℝ)<991/8000)
  rwa [smul_smul, show (991/8000:ℝ)*(8000/991)=1 by norm_num,one_smul]

theorem zone_any {k n w : ℕ} (h : k+n ≤ w+128) (hn : 1 ≤ n) (hN : w+128 < N) :
    (1-C.p.V 0 k)*(1-C.q.V k n) ≤ (8000/991:ℝ) • C.H 0 (w+127) := by
  have z := C.ordered_cost 0 hn (show k+n < N by omega)
  rw [zero_add] at z
  exact z.trans (smul_le_smul_of_nonneg_left (C.H_le (by omega) 0 (by omega)) (by norm_num))

theorem wide_com {k n : ℕ} (h : k+n < N) : Commute (C.p.V 0 k) (C.q.V k n) :=
  C.p.Vcom fun i hi hk => C.ep_com _ (by omega) (by omega)

variable (w : ℕ)
/-- Even the untranslated local comparison suffices, up to a difference of
endpoint projections and a tiny scalar. -/
theorem mid_cost (hw : 1 ≤ w) (hN : w+128 < N) :
    C.D 64 w ≤ (C.p.V 0 64 - C.p.V 0 (w+65)) +
        (8000/991:ℝ) • C.H 0 (w+127) := by
  let L := C.p.V 0 64
  let Z := C.p.V 64 (w+1)
  let X := C.q.V 64 w
  let E := C.D 64 w
  have hx : Commute L X := C.wide_com (k:=64) (n:=w) (by omega)
  have hz : Commute L Z := C.p.comVV ..
  have he : Commute L E :=
    negR (hx.add_right ((((negR hx).mul_right hz).mul_right (negR hx)).smul_right _))
  have hL : IsStarProjection L := C.p.vP ..
  have ez : E ≤ 1-Z := sub_le_sub_left (C.wp 64 hw) _
  have ex : E ≤ 1-X := sub_le_sub_left (C.wq 64 hw) _
  have cl := mul_ord hL he (negR hz) ez
  have cr := mul_ord hL.one_sub (negL he) (negLR hx) ex
  have t : L * Z = C.p.V 0 (w+65) := by
    unfold L Z; rw [show w+65 = 64+(w+1) by omega, C.p.Vadd 0 64 (w+1)]; norm_num
  rw [mul_sub, mul_one, t] at cl
  calc
    _ = L * E + (1-L) * E := by rw [sub_mul, one_mul, add_sub_cancel]
    _ ≤ _ := add_le_add cl (cr.trans (C.zone_any (k:=64) (n:=w) (by omega) hw hN))

theorem end_cost (hN : w+128 < N) :
    C.p.V ↑(w+65:ℕ) 64 ≤ C.p.V 0 (w+65) +
        ((8000/991:ℝ) • C.H 0 (w+127) + (2*(1/2:ℝ)^31) • (1:A)) := by
  let R := C.p.V ↑(w+65:ℕ) 64
  let F := C.q.V ↑(w+65:ℕ) 63
  let L := C.p.V 0 (w+65)
  have hR : IsStarProjection R := C.p.vP ..
  have hF : IsStarProjection F := C.q.vP ..
  have hL : IsStarProjection L := C.p.vP ..
  have g : Commute L F := C.wide_com (by omega)
  have h : Commute L R := C.p.comVV ..
  have c : ‖R*F‖ ≤ (1/2:ℝ)^31 :=
    C.p_q (i:=↑(w+65:ℕ)) (by omega) (by omega) (by omega) (by omega) (by omega)
  have e := leR (hR.isSelfAdjoint.add hF.isSelfAdjoint) (ppbound hR hF c)
  have e' : R ≤ (1-F)+(2*(1/2:ℝ)^31) • (1:A) := by
    apply (le_sub_iff_add_le.mpr e).trans_eq
    module
  have k := mul_ord hL.one_sub (negL h)
    ((negLR g).add_right ((Commute.one_right _).smul_right _)) e'
  rw [mul_add,mul_smul_comm,mul_one] at k
  have z := C.zone_any (k:=w+65) (n:=63) (by omega) (by omega) hN
  have r : L * R ≤ L := h.eq.le.trans (ord_self hR h.symm hL.nonneg)
  calc
    _ = L * R + (1-L) * R := by rw [sub_mul,one_mul,add_sub_cancel]
    _ ≤ _ := add_le_add r (k.trans (add_le_add z
      (smul_le_smul_of_nonneg_left hL.one_sub.le_one (by positivity))))

def endpoint := C.p.V 0 64 - C.p.V ↑(w+65:ℕ) 64
def remainder := (C.endpoint w) - C.D 0 (w+128) * (C.endpoint w) * C.D 0 (w+128)

theorem local_upper (hw : 1 ≤ w) (hN : w+128 < N) :
    C.D 64 w ≤ (C.endpoint w) + (16000/991:ℝ) • C.H 0 (w+127) +
       (2*(1/2:ℝ)^31) • (1:A) := by
  have f := C.end_cost w hN
  apply (C.mid_cost w hw hN).trans
  have k := sub_le_sub_left (sub_le_iff_le_add.mpr f) (C.p.V 0 64)
  apply (add_le_add k le_rfl).trans_eq
  unfold endpoint
  module

theorem annih_open (hN : w+128 < N) : C.H 0 (w+127) * C.W 0 (w+128) = 0 := by
  rw [H, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  have ih := Finset.mem_range.mp hi
  unfold W h0
  apply u_zero
  · have h : Commute (1-C.p.e (0+i)) (1-C.q.e (0+i+1)) :=
      negLR (C.distant (by omega) (by omega))
    rw [h.eq, mul_assoc, sub_mul _ _ (C.p.V ..), one_mul,
        pmR (C.p.vP ..) (C.p.proj _) (C.p.v_le_e (by omega) (by omega)), sub_self, mul_zero]
  · rw [mul_assoc, sub_mul _ _ (C.q.V ..), one_mul,
        pmR (C.q.vP ..) (C.q.proj _) (C.q.v_le_e (by omega) (by omega)), sub_self, mul_zero]

theorem compress (hw : 1 ≤ w) (hN : w+128 < N) :
    C.D 64 w ≤ (0-(C.remainder w))+(C.endpoint w) + (16000/991:ℝ) • C.H 0 (w+127) +
       (2*(1/2:ℝ)^31) • C.D 0 (w+128) := by
  let P := C.D 0 (w+128)
  let Y := C.H 0 (w+127)
  have hp : IsStarProjection P := C.dP _ (by omega)
  have he : IsStarProjection (C.D 64 w) := C.dP _ (by omega)
  have le : C.D 64 w ≤ P := C.d_le (by omega) (by omega) (by omega)
  have hy : Y * P = Y := by rw [show P = 1-C.W 0 (w+128) from rfl, mul_sub, mul_one, C.annih_open w hN, sub_zero]
  have h' : P * Y = Y := by
    have hs : IsSelfAdjoint Y := IsSelfAdjoint.of_nonneg (C.H_pos (by omega) 0 (w+127))
    simpa only [star_mul, ps hp, hs.star_eq] using congrArg star hy
  have u := star_left_conjugate_le_conjugate (C.local_upper w hw hN) P
  rw [ps hp, pmR he hp le, pmL he hp le, mul_add, mul_add, mul_smul_comm, h',
    mul_smul_comm, mul_one, add_mul, add_mul, smul_mul_assoc, hy, smul_mul_assoc,
    pm hp] at u
  rw [remainder, zero_sub, neg_sub, sub_add_cancel]
  exact u

theorem end_shift : T.S (C.endpoint w) = 0 := by
  have h := T.S_t ↑(w+65:ℕ) (C.p.V 0 64)
  rw [Cells.shiftV, add_zero] at h
  rw [endpoint, Shift.S_sub, h, sub_self]

theorem rem_sum : T.S (C.remainder w) * C.groundP = 0 := by
  rw [remainder, Shift.S_sub, C.end_shift, zero_sub, neg_mul, Shift.S, Finset.sum_mul]
  rw [Finset.sum_eq_zero, neg_zero]
  intro i _
  rw [← C.g_shift (i : ℤ), ← map_mul, mul_assoc, C.kill _ (by omega), mul_zero, map_zero]

theorem rem_self : IsSelfAdjoint (C.remainder w) := by
  have h : IsSelfAdjoint (C.endpoint w) := (C.p.vP ..).isSelfAdjoint.sub (C.p.vP ..).isSelfAdjoint
  have p := C.dP 0 (by omega : 1 ≤ w+128)
  apply h.sub
  rw [isSelfAdjoint_iff, star_mul, star_mul, h.star_eq, ps p, mul_assoc]

theorem rem_norm (hN : w+128 < N) : ‖(C.remainder w)‖ ≤ (1/2:ℝ)^26 := by
  let W := C.W 0 (w+128)
  let B := (C.endpoint w)
  have a : B * C.p.V 0 (w+128+1) = 0 := by
    have x := pmR (C.p.vP 0 (w+128+1)) (C.p.vP 0 64) (C.p.v_le (by omega) (by omega))
    have y := pmR (C.p.vP 0 (w+128+1)) (C.p.vP ↑(w+65:ℕ) 64) (C.p.v_le (by omega) (by omega))
    unfold B
    rw [endpoint, sub_mul, x, y, sub_self]
  have b : ‖B * C.q.V 0 (w+128)‖ ≤ 2 * (1/2:ℝ)^31 := by
    unfold B endpoint
    rw [sub_mul, two_mul]
    exact (norm_sub_le ..).trans (add_le_add
      (C.p_q (i:=0) (by omega) (by omega) (by omega) (by omega) (by omega))
      (C.p_q (i:=↑(w+65:ℕ)) (by omega) (by omega) (by omega) (by omega) (by omega)))
  have v : ‖B*W‖ ≤ 5 * (2 * (1/2:ℝ)^31) :=
    u_small (C.q.vP ..) (ov0 _ _) (ov1 _ (by omega : 1 ≤ w+128))
      (by rw [a,norm_zero]; positivity) b (C.p.vP ..)
  have hp : IsStarProjection W := C.wP _ (by omega)
  have hs : IsSelfAdjoint B := (C.p.vP ..).isSelfAdjoint.sub (C.p.vP ..).isSelfAdjoint
  have t : ‖W*B‖ = ‖B*W‖ := by simpa only [star_mul, ps hp, hs.star_eq] using norm_star (B*W)
  have e : (C.remainder w) = W*B + (1-W)*(B*W) := by
    change B - (1-W)*B*(1-W) = _
    noncomm_ring
  rw [e]
  exact (norm_add_le ..).trans ((add_le_add (t.le.trans v)
    ((pn_mul hp.one_sub _).trans v)).trans (by norm_num))

theorem sum_h0 (a : ℤ) : T.S (C.h0 a) = T.S (C.h0 0) := by
  have e : T.t a (C.h0 0) = C.h0 a := by
    simp only [h0, map_mul, map_sub, map_one, Cells.shift, add_zero, zero_add]
  rw [← e, T.S_t]

theorem sum_H (a : ℤ) (n : ℕ) :
    T.S (C.H a n) = (n:ℝ) • T.S (C.h0 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Hs, T.S_add, ih, C.sum_h0 (a+n), Nat.cast_succ, add_smul, one_smul]

/-- Remainder after compressing the telescoping endpoint difference. -/
def defect := (2*(1/2:ℝ)^31) • C.D 0 (w+128) - C.remainder w

theorem defect_self : IsSelfAdjoint (C.defect w) :=
  ((IsSelfAdjoint.all _).smul (C.dP 0 (by omega)).isSelfAdjoint).sub (C.rem_self w)

theorem defect_norm (hN : w+256 < N) : ‖C.defect w‖ ≤ (1/2:ℝ)^25 := by
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (pn (C.dP _ (by omega))) (by positivity))
    (C.rem_norm w (by omega))).trans (by norm_num)

theorem defect_sum : T.S (C.defect w) * C.groundP = 0 := by
  rw [defect,T.S_sub,sub_mul,C.rem_sum,sub_zero,T.S_real,smul_mul_assoc,Shift.S,Finset.sum_mul]
  rw [Finset.sum_eq_zero, smul_zero]
  intro i _
  rw [← C.g_shift (i:ℤ),← map_mul,C.kill _ (by omega),map_zero]

theorem block_cost (hw : 1 ≤ w) (hN : w+256 < N) :
    T.S (C.D 0 w) ≤ T.S (C.defect w) + (16000/991*(↑(w+127:ℕ):ℝ)) • T.S (C.h0 0) := by
  have f := T.S_mono (C.compress w hw (by omega))
  rw [T.S_add,T.S_add,T.S_add,T.S_sub,T.S_zero,zero_sub,C.end_shift,add_zero,
    T.S_real, T.S_real, sum_H,C.d_sum] at f
  rw [defect,T.S_sub,T.S_real]
  exact f.trans_eq (by module)

end Pair

end
end Theory.KitaevStrict
