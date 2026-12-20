import Kitaev.Upper.Cancellation

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Passing from cancellation on a ring to a relative bound -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

variable [NeZero N] [PartialOrder A] [StarOrderedRing A]

namespace System
variable (S : System T)

/-- Local approximations, centered at the reference cell. -/
def Trunc (y : A) (r : ℕ) (K : ℝ) : Prop :=
  ∀ m : ℕ, r ≤ m → ∃ x : A, IsSelfAdjoint x ∧ S.Near (-m:ℤ) (2*m) x ∧
                    ‖x-y‖ ≤ K / (m:ℝ)^8

theorem tail_bound {C : Cells T} (hc : S.IsOne C)
    {K : ℝ} (hK : 0 ≤ K) {r : ℕ} (hr : 1 ≤ r) {x y : A}
    (a : S.Trunc y r K) (h : S.Near (-r:ℤ) (2*r) x) (b : ‖x-y‖ ≤ K / (r:ℝ)^8) :
    ‖C.detect 0 (x-y)‖ ≤ 16*(r:ℝ)*(K/(r:ℝ)^8) := by
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  by_cases q : N ≤ 16*r
  · exact (C.detect_global 0 _).trans
      (mul_le_mul (by exact_mod_cast q) b (norm_nonneg _) (by positivity))
  obtain ⟨z,_,hz,hz'⟩ := a (2*r) (by omega)
  have az : S.Trunc y (2*r) K := fun m hm => a m (by omega)
  have ih := tail_bound hc hK (by omega : 1 ≤ 2*r) az hz hz'
  let d := K/(r:ℝ)^8
  have ee : K / (↑(2*r):ℝ)^8 = d / 256 := by
    unfold d
    push_cast
    rw [mul_pow]
    ring
  rw [ee] at ih hz'
  have hj : S.Near (-(2*r:ℕ):ℤ) (2*(2*r)) (x-z) :=
    (h.mono (by omega) (by omega)).sub hz
  have hloc (i : ℤ) (hi : ¬inside N (-(2*r:ℕ):ℤ) (2*(2*r)) i) : Commute (C.e i) (x-z) := by
    rcases hc with rfl|rfl
    · exact (hj i hi).1
    · exact (hj i hi).2.1
  have k := C.detect_local hloc 0
  have hxz : ‖x-z‖ ≤ d+d/256 := (norm_sub_le_norm_sub_add_norm_sub x y z).trans
    (add_le_add b ((norm_sub_rev ..).le.trans hz'))
  have p := k.trans (mul_le_mul_of_nonneg_left hxz (by positivity))
  rw [show x-y = (x-z)+(z-y) by abel, C.detect_add]
  apply (norm_add_le ..).trans
  apply (add_le_add p ih).trans
  push_cast
  change _ ≤ 16*(r:ℝ)*d
  have hd : 0 ≤ d := by dsimp [d]; positivity
  nlinarith
termination_by N-r
decreasing_by omega

theorem flex_tiny {D : ℝ} (h : 0 ≤ D) {r : ℕ} (hr : 1024 ≤ r) :
    D*(r:ℝ)^7/65536/(r:ℝ)^8 + 16*r*(D*(r:ℝ)^7/65536/(r:ℝ)^8) ≤ D/3000 := by
  have a : (1024:ℝ) ≤ r := by exact_mod_cast hr
  have rp : (0:ℝ) < r := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left a h]

theorem flex_bound {D : ℝ} (hd : 0 ≤ D) {r : ℕ} (hr : 1024 ≤ r) (hN : 16*r+256 < N)
    {x y : A} (hs : IsSelfAdjoint x) (hx : S.Near (-r:ℤ) (2*r) x)
    (hy : T.S y*S.groundP = 0) (nx : ‖x‖ ≤ 101/100*D)
    (ha : S.Trunc y r (D*(r:ℝ)^7/65536)) (e : ‖x-y‖ ≤ D*(r:ℝ)^7/65536/(r:ℝ)^8) :
    ‖(y-x)+(S.L r x-S.part r x+S.rebate r D)‖ ≤ D / 128 := by
  have t := flex_tiny hd hr
  have tiny : ‖x-y‖ ≤ D/3000 := e.trans ((le_add_of_nonneg_right (by positivity)).trans t)
  have f (C : Cells T) (hc : S.IsOne C) : ‖S.L r x*C.vac‖ ≤ D / 2048 := by
    apply (S.Lvac hr (by omega) hx hy hc).trans
    have d := S.tail_bound hc (by positivity) (by omega : 1 ≤ r) ha hx e
    have small := (add_le_add e d).trans t
    have prod := mul_le_mul (poly_exp hr) nx (norm_nonneg _) (by norm_num)
    linarith
  exact (norm_add_le ..).trans ((add_le_add ((norm_sub_rev ..).le.trans tiny)
    ((norm_add_le ..).trans (add_le_add (S.Lerr hr hs hx f)
      (S.rebate_norm hN hd)))).trans (by linarith))

theorem flex_approx {D : ℝ} (hd : 0 ≤ D) {r : ℕ} (hr : 1024 ≤ r) {x y : A}
    (hs : IsSelfAdjoint x) (hx : S.Near (-r:ℤ) (2*r) x)
    (ha : S.Trunc y r (D*(r:ℝ)^7/65536)) :
    S.Trunc ((y-x)+(S.L r x-S.part r x+S.rebate r D)) (16*r) (D/128 * (↑(16*r):ℝ)^7/65536) := by
  intro m hm
  obtain ⟨z,hz,loc,nz⟩ := ha m (by omega)
  refine ⟨(z-x)+(S.L r x-S.part r x+S.rebate r D),
    (hz.sub hs).add (((S.Lsa _ hs).sub (S.part_sa _ (by omega) hs)).add (S.rebate_sa ..)), ?_, ?_⟩
  · apply Near.add (loc.sub (hx.mono (by omega) (by omega)))
    apply Near.add _ ((S.rebate_near hr D).mono (by omega) (by omega))
    exact ((S.Lnear (by omega) hx).mono (by omega) (by omega)).sub
      ((S.part_near (by omega) hx).mono (by omega) (by omega))
  · rw [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
    apply nz.trans (div_le_div_of_nonneg_right _ (by positivity))
    push_cast
    linarith [show 0 ≤ D*(r:ℝ)^7 by positivity]

/-- A density annihilating the two vacua after summing translates is controlled
by the reference Hamiltonian.  The coefficient is independent of ring size. -/
theorem relative (large : 512 < N) (ann : T.S (S.h0 0) * S.groundP = 0)
    {D : ℝ} (hd : 0 ≤ D) {r : ℕ} (hr : 1024 ≤ r) {y : A}
    (hs : IsSelfAdjoint y) (hy : T.S y*S.groundP = 0) (ny : ‖y‖ ≤ D)
    (ha : S.Trunc y r (D*(r:ℝ)^7/65536)) :
    T.S y ≤ (3500 * (r:ℝ) * D) • T.S (S.h0 0) := by
  have pos : 0 ≤ T.S (S.h0 0) := T.S_zero.symm.le.trans (T.S_mono (S.h0_pos (by omega) _))
  by_cases hN : N ≤ 16*r+256
  · have p : T.S y * (1-S.groundP) = T.S y := by rw [mul_sub,mul_one,hy,sub_zero]
    have k : IsSelfAdjoint (T.S y) := by
      rw [isSelfAdjoint_iff,Shift.S,star_sum]
      exact Finset.sum_congr rfl fun j _ => (hs.map _).star_eq
    have b := leP k S.gp.one_sub p ((T.S_norm y).trans
      (mul_le_mul_of_nonneg_left ny (by positivity)))
    have q := smul_le_smul_of_nonneg_left (S.ring_gap large ann)
      (show 0 ≤ 60*(N:ℝ)*D by positivity)
    rw [smul_smul,show 60*(N:ℝ)*D*(1/60)=N*D by ring] at q
    apply (b.trans q).trans
    have c : (N:ℝ) ≤ 17*r := by exact_mod_cast (by omega : N ≤ 17*r)
    exact smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α:=ℝ) r]) hd) pos
  obtain ⟨x,hx,hnear,he⟩ := ha r le_rfl
  have nx : ‖x‖ ≤ 101/100 * D := by
    have hx' := he.trans ((le_add_of_nonneg_right (by positivity)).trans (flex_tiny hd hr))
    have hb := norm_add_le (x-y) y
    rw [sub_add_cancel] at hb
    linarith
  have hpart := S.part_cost (by omega) (by omega) hx nx (r := r)
  have heq : T.S ((y-x)+(S.L r x-S.part r x+S.rebate r D)) =
      T.S y - (T.S (S.part r x) - T.S (S.rebate r D)) := by
    rw [T.S_add,T.S_sub,T.S_add,T.S_sub,S.Lsum (by omega)]
    abel
  have annih : T.S ((y-x)+(S.L r x-S.part r x+S.rebate r D)) * S.groundP = 0 := by
    rw [heq,sub_mul,hy,sub_mul,S.part_acts _ (by omega),S.rebate_acts,sub_self,sub_self]
  have hrec := relative large ann (D := D/128) (by positivity) (r := 16*r) (by omega)
    ((hs.sub hx).add (((S.Lsa _ hx).sub (S.part_sa _ (by omega) hx)).add (S.rebate_sa ..)))
    annih (S.flex_bound hd hr (by omega) hx hnear hy nx ha he)
    (S.flex_approx hd hr hx hnear ha)
  rw [heq] at hrec
  apply (sub_le_iff_le_add.mp hrec).trans
  apply (add_le_add le_rfl (sub_le_iff_le_add'.mpr hpart)).trans
  rw [← add_smul]
  apply smul_le_smul_of_nonneg_right _ pos
  push_cast
  linarith [show 0 ≤ (r:ℝ)*D by positivity]
termination_by N-r
decreasing_by omega

end System

end
end Theory.KitaevStrict
