import Kitaev.Upper.Normalization

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### An almost full arc with a separate boundary test -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}
variable [PartialOrder A] [StarOrderedRing A]

namespace Cells
variable (C : Cells T)


theorem missing_tests [NeZero N] (a : ℤ) (m k : ℕ) (h : N ≤ 3*(m+1)) (hk : m+k=N) :
    T.S (C.V a m) ≤ (N:ℝ) • C.vac + (3*k:ℝ) • (1:A) := by
  have u : T.S (C.V a m) ≤ T.S (C.V a (m+k)) + (3*k:ℝ) • (1:A) := by
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      have z := C.mark_total a (m+k) (by omega)
      rw [mark,mul_sub,mul_one,← VS,T.S_sub] at z
      apply ih.trans
      apply le_trans (add_le_add (sub_le_iff_le_add.mp z) le_rfl)
      exact le_of_eq (by rw [Nat.cast_succ,Nat.add_succ]; module)
  rw [C.v_full _ hk.ge,T.S_fixed C.svac] at u
  exact u

end Cells

namespace Pair
variable (C : Pair T) [NeZero N]

theorem ordered_cost (a : ℤ) {k n : ℕ} (hn : 1 ≤ n) (hN : k+n < N) :
    (1-C.p.V a k)*(1-C.q.V (a+k) n) ≤ (29:ℝ) • C.H a (k+n-1) := by
  have b : C.PinnedBound (N-1) (1/29) := by
    intro i j hj hj'
    exact (smul_le_smul_of_nonneg_right (by norm_num : (1/29:ℝ) ≤ 23/660)
      (C.q.vP ..).one_sub.nonneg).trans (C.directed_gap i j hj (by omega))
  have z := C.zone a (k:=k) (n:=n) (by omega) hn hN (by norm_num) b
  apply le_of_smul_le_smul_left _ (by norm_num : (0:ℝ)<1/29)
  rwa [smul_smul, show (1/29:ℝ)*29=1 by norm_num,one_smul]

end Pair

section Estimates
variable {t x l u h : A}

theorem conditioned_cost (pt : IsStarProjection t) (px : IsStarProjection x)
    (pl : IsStarProjection l) (tx : Commute t x) (tl : Commute t l) (xl : Commute x l)
    (th : Commute t h) (b : (1-x)*(1-l) ≤ h) : t ≤ x+t*l+t*h := by
  have r := mul_ord pt ((negR tx).mul_right (negR tl)) th b
  have z := ((tx.mul_right tl).mul_nonneg pt.nonneg (xl.mul_nonneg px.nonneg pl.nonneg))
  have e := ord_self pt tx px.nonneg
  rw [mul_sub (1-x),mul_one,sub_mul 1 x,mul_sub t,mul_sub t,mul_sub t,one_mul,mul_one] at r
  apply sub_nonneg.mp
  apply (add_nonneg (sub_nonneg.mpr r) (add_nonneg z (sub_nonneg.mpr e))).trans_eq
  abel

theorem bump (pt : IsStarProjection t) (tl : Commute t l) (tu : Commute t u)
    (b : l ≤ u+(1/1024:ℝ) • (1:A)) : t*l ≤ t*u+(1/1024:ℝ) • (1:A) := by
  have a := mul_ord pt tl (tu.add_right ((Commute.one_right _).smul_right _)) b
  rw [mul_add,mul_smul_comm,mul_one] at a
  exact a.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_left pt.le_one (by norm_num)))

theorem nearly_disjoint (px : IsStarProjection x) (pl : IsStarProjection l)
    (c : ‖x*l‖ ≤ (1/2:ℝ)^11) : x ≤ (1-l)+(1/1024:ℝ) • (1:A) := by
  have r := leR (px.isSelfAdjoint.add pl.isSelfAdjoint) (ppbound px pl c)
  apply (le_sub_iff_add_le.mpr r).trans_eq
  module

end Estimates

namespace Pair
variable (C : Pair T) [NeZero N]

/-- The projection on the short interval decides which direction is charged.
The mismatches are bounded using only short pieces of the Hamiltonian. -/
theorem mismatch (n : ℕ) (h : n+193=N) :
    C.p.V (-64) 64 * C.q.V (n+64) 64 + (1-C.p.V (-64) 64) * C.p.V 0 64 ≤
      (29:ℝ) • C.H (n+64) 127 + (29:ℝ) • C.H (-64) 126 +
      (3/1024:ℝ) • (1:A) := by
  let T₀ := C.p.V (-64) 64
  let R := C.p.V 0 64
  let L := C.q.V (n+64) 64
  let B := C.p.V (n+64) 65
  let D := C.q.V (n+129) 63
  let E := C.q.V 0 63
  have pt : IsStarProjection T₀ := C.p.vP ..
  have pb : IsStarProjection B := C.p.vP ..
  have pl : IsStarProjection L := C.q.vP ..
  have pr : IsStarProjection R := C.p.vP ..
  have pd : IsStarProjection D := C.q.vP ..
  have pe : IsStarProjection E := C.q.vP ..
  have lt' : Commute T₀ L := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have bd : Commute B D := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have te : Commute T₀ E := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have tb : Commute T₀ B := C.p.comVV ..
  have f : ‖B*L‖ ≤ (1/2:ℝ)^11 :=
    C.p_q (i:=n+64) (by omega) (by omega) (by omega) (by omega) (by omega)
  have f' : ‖L*B‖ ≤ (1/2:ℝ)^11 := by
    rw [← norm_star,star_mul,ps pb,ps pl]; exact f
  have k : ‖T₀*D‖ ≤ (1/2:ℝ)^11 := by
    have eq : T₀ = C.p.V (n+129) 64 := by
      unfold T₀
      rw [← T.tn (C.p.V (-64) 64),C.p.shiftV,show (N:ℤ)+(-64)=n+129 by omega]
    rw [eq]
    exact C.p_q (i:=n+129) (by omega) (by omega) (by omega) (by omega) (by omega)
  have v : ‖R*E‖ ≤ (1/2:ℝ)^11 :=
    C.p_q (i:=0) (by omega) (by omega) (by omega) (by omega) (by omega)
  have a := bump pt lt' (negR tb) (nearly_disjoint pl pb f')
  have b := bump pb.one_sub (negL tb.symm) (negLR bd) (nearly_disjoint pt pd k)
  rw [(negR tb).eq] at a
  have c := bump pt.one_sub (negL (show Commute T₀ R from C.p.comVV ..)) (negLR te)
    (nearly_disjoint pr pe v)
  have l : (1-B)*(1-D) ≤ (29:ℝ) • C.H (n+64) 127 := by
    have e := C.ordered_cost (↑n+64) (k:=65) (n:=63) (by omega) (by omega)
    rw [show (n:ℤ)+64+↑(65:ℕ)=n+129 by omega] at e
    exact e
  have r : (1-T₀)*(1-E) ≤ (29:ℝ) • C.H (-64) 126 := by
    have e := C.ordered_cost (-64) (k:=64) (n:=63) (by omega) (by omega)
    rw [show (-64:ℤ)+↑(64:ℕ)=0 by omega] at e
    exact e
  exact (add_le_add (a.trans (add_le_add (b.trans (add_le_add l le_rfl)) le_rfl))
    (c.trans (add_le_add r le_rfl))).trans_eq (by module)

theorem long_arc (n : ℕ) (h : n+193=N) (hn : 1 ≤ n) :
    (1:A) ≤ C.p.V 64 n + C.q.V 64 n +
      ((29:ℝ) • C.H (n+64) 127 + (29:ℝ) • C.H (-64) 126 +
      (3/1024:ℝ) • (1:A)) + (29:ℝ) • C.H 0 (n+127) := by
  let t := C.p.V (-64) 64
  let x := C.p.V 64 n
  let y := C.q.V 64 n
  let l := C.q.V (n+64) 64
  let r := C.p.V 0 64
  let H := (29:ℝ) • C.H 0 (n+127)
  have pt : IsStarProjection t := C.p.vP ..
  have px : IsStarProjection x := C.p.vP ..
  have py : IsStarProjection y := C.q.vP ..
  have pl : IsStarProjection l := C.q.vP ..
  have pr : IsStarProjection r := C.p.vP ..
  have tl : Commute t l := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have xl : Commute x l := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have ty : Commute t y := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have ry : Commute r y := C.p.Vcom (fun i hi hk => C.ep_com i (by omega) (by omega))
  have th : Commute t H :=
    (C.p.Vcom (fun i hi hk => C.eh_com i (by omega) (by omega))).smul_right _
  have a : (1-x)*(1-l) ≤ H := by
    have e := C.ordered_cost 64 (k:=n) (n:=64) (by omega) (by omega)
    rw [add_comm (64:ℤ)] at e
    apply e.trans
    apply smul_le_smul_of_nonneg_left _ (by norm_num)
    rw [show n+127=64+(n+64-1) by omega,C.Ha 0 64]
    norm_num
    exact C.H_pos (by omega) ..
  have b : (1-y)*(1-r) ≤ H := by
    have e := C.ordered_cost 0 (k:=64) (n:=n) hn (by omega)
    rw [zero_add] at e
    rw [(negLR ry.symm).eq]
    exact e.trans (smul_le_smul_of_nonneg_left (C.H_le (by omega) _ (by omega)) (by norm_num))
  have u := conditioned_cost pt px pl (C.p.comVV ..) tl xl th a
  have v := conditioned_cost pt.one_sub py pr (negL ty) (negL (C.p.comVV ..)) ry.symm (negL th) b
  apply le_trans _ (add_le_add (add_le_add le_rfl (C.mismatch n h)) le_rfl)
  apply le_trans _ ((add_le_add u v).trans_eq _)
  · exact le_of_eq (by abel)
  · rw [sub_mul _ _ H,one_mul]
    abel

theorem long_total (hN : 65536 ≤ N) (n : ℕ) (h : n+193=N) :
    ((1021/1024:ℝ)*N-1158) • (1:A) - (N:ℝ) • C.groundP ≤
      (29*((N:ℝ)+187)) • T.S (C.h0 0) := by
  have a := T.S_mono (C.long_arc n h (by omega))
  simp only [T.S_add,T.S_real,T.S_one,C.sum_H] at a
  have b := C.p.missing_tests 64 n 193 (by omega) h
  have c := C.q.missing_tests 64 n 193 (by omega) h
  have k := a.trans (add_le_add (add_le_add (add_le_add b c) le_rfl) le_rfl)
  have e : (N:ℝ) = (n:ℝ) + 193 := by exact_mod_cast h.symm
  apply sub_nonneg.mp
  apply (sub_nonneg.mpr k).trans_eq
  rw [groundP,e]
  push_cast
  module

/-- At large ring sizes the loss at the ends of the long arc is small. -/
theorem ring_gap_long (hN : 65536 ≤ N) (h : T.S (C.h0 0) * C.groundP = 0) :
    (1/30:ℝ) • (1-C.groundP) ≤ T.S (C.h0 0) := by
  let E := 1-C.groundP
  let K := T.S (C.h0 0)
  have he : IsStarProjection E := C.gp.one_sub
  have hk : IsSelfAdjoint K :=
    (show 0 ≤ K from (T.S_zero.symm.le.trans (T.S_mono (C.h0_pos (by omega) _)))).isSelfAdjoint
  have r := C.long_total hN (N-193) (by omega)
  have g := star_left_conjugate_le_conjugate r E
  have z : E * C.groundP = 0 := by rw [show E=1-C.groundP by rfl,sub_mul,one_mul,pm C.gp,sub_self]
  have right : K * E = K := by rw [show E=1-C.groundP by rfl,mul_sub,mul_one,
    show K*C.groundP=0 from h,sub_zero]
  have left : E * K = K := by simpa only [star_mul,hk.star_eq,ps he] using congrArg star right
  change star E * _ * E ≤ star E * ((29*(N+187):ℝ) • K) * E at g
  rw [ps he,mul_sub E,mul_smul_comm,mul_smul_comm,mul_one,z,smul_zero,sub_zero,smul_mul_assoc,
    pm he,mul_smul_comm,left,smul_mul_assoc,right] at g
  apply le_of_smul_le_smul_left _ (by positivity : (0:ℝ)<29*(N+187))
  rw [smul_smul]
  apply le_trans _ g
  have hn : (65536:ℝ) ≤ N := by exact_mod_cast hN
  exact smul_le_smul_of_nonneg_right (by linarith) he.nonneg

end Pair

namespace JW
variable [NeZero N]

theorem reference_long (hN : 65536 ≤ N) : (1/30:ℝ) • (1-P N) ≤ H N 0 := by
  rw [H_0 (by omega)]
  apply (system (show 1 < N by omega)).ring_gap_long hN
  rw [← H_0]
  exact annihilate (by omega)

end JW

end
end Theory.KitaevStrict

