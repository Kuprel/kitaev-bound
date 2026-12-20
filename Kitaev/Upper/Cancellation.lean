import Kitaev.Upper.RingGap

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### A Hermitian correction for the two vacua simultaneously -/

variable {A : Type*} [CStarAlgebra A] {N : ℕ} {T : Shift N A}

variable [NeZero N] [PartialOrder A] [StarOrderedRing A]

namespace Cells
variable (C : Cells T)

def raw (r : ℕ) (x : A) := C.mover (-(r:ℤ)) (2*r) x

def buffer (r : ℕ) := C.V (2*r) r

def adjust (r : ℕ) (x : A) :=
  C.buffer r * (C.raw r x + star (C.raw r x)) * C.buffer r

theorem bufP (r : ℕ) : IsStarProjection (C.buffer r) := C.vP ..

theorem adjust_sa (r : ℕ) (x : A) : IsSelfAdjoint (C.adjust r x) := by
  rw [isSelfAdjoint_iff,adjust,star_mul,star_mul,star_add,star_star,ps (C.bufP r),
    add_comm (star (C.raw r x)),mul_assoc]

theorem raw_norm (r : ℕ) (x : A) :
    ‖C.raw r x + star (C.raw r x)‖ ≤ 4*(r:ℝ) * ‖x‖ := by
  apply (norm_add_le ..).trans
  rw [norm_star]
  have t : ‖C.raw r x‖ ≤ (↑(2*r):ℝ) * ‖x‖ := C.mover_bound _ _ _
  push_cast at t
  linarith

theorem adjust_bound (r : ℕ) (x : A) :
    ‖C.adjust r x‖ ≤ 4*(r:ℝ)*‖x‖ :=
  (mul_pn _ (C.bufP r)).trans ((pn_mul (C.bufP r) _).trans (C.raw_norm ..))

theorem adjust_far {p : A} (r : ℕ) (x : A) {d : ℝ} (hd : ‖C.buffer r * p‖ ≤ d) :
    ‖C.adjust r x * p‖ ≤ (4*(r:ℝ)*‖x‖)*d := by
  rw [adjust, mul_assoc _ (C.buffer r) p]
  exact (norm_mul_le ..).trans (mul_le_mul ((pn_mul (C.bufP r) _).trans (C.raw_norm ..))
    hd (norm_nonneg _) (by positivity))

theorem adjust_vac {r : ℕ} {x : A} (h : Commute (C.buffer r) (C.raw r x)) :
    C.adjust r x * C.vac = C.raw r x * C.vac := by
  have v : C.buffer r * C.vac = C.vac := C.v_vac _ _
  have t : star (C.raw r x) * C.vac = 0 := by
    simpa only [raw,star_mul, ps C.vP_all, star_zero] using congrArg star (C.mover_zero (-(r:ℤ)) (2*r) x)
  rw [adjust,mul_assoc _ (C.buffer r),v,mul_assoc,add_mul,t,add_zero,
    ← mul_assoc,h.eq,mul_assoc,v]

theorem difference (r : ℕ) (x : A) {p : A} (hp : T.t 1 p = p)
    {d : ℝ} (hd : ‖C.buffer r * p‖ ≤ d) :
    ‖(C.adjust r x - T.t 1 (C.adjust r x))*p‖ ≤ 2*((4*(r:ℝ)*‖x‖)*d) := by
  rw [sub_mul,two_mul]
  apply (norm_sub_le ..).trans
  have v := C.adjust_far r x hd
  apply add_le_add v
  rwa [← hp, ← map_mul, T.norm_t]

end Cells

namespace System
variable (S : System T)

theorem near_raw {r : ℕ} (hr : 1 ≤ r) {x : A} (hx : S.Near (-r:ℤ) (2*r) x)
    {C : Cells T} (k : S.IsOne C) : S.Near (-4*r) (6*r) (C.raw r x) := by
  unfold Cells.raw Cells.mover
  apply Near.sum
  intro j hj
  have a := Finset.mem_range.mp hj
  apply Near.sum
  intro i hi
  have b := Finset.mem_range.mp hi
  have h : S.Near (-r-1:ℤ) (2*r+2) (C.mark (-r:ℤ) j * x) := by
    apply Near.mul _ (hx.mono (by omega) (by omega))
    apply Near.mul (S.near_cells k (by omega) (by omega))
    exact Near.one.sub (S.near_cell k (by omega) (by omega))
  exact (h.shift _).mono (by omega) (by omega)

theorem raw_com {r : ℕ} (hr : 1 ≤ r) (hN : 16*r ≤ N) {x : A}
    (hx : S.Near (-r:ℤ) (2*r) x) {C : Cells T} (k : S.IsOne C) :
    Commute (C.buffer r) (C.raw r x) := by
  apply C.Vcom
  intro i hi hk
  have l := S.near_raw hr hx k i (out_after (by omega) (by omega))
  rcases k with rfl|rfl
  · exact l.1
  · exact l.2.1

theorem near_adjust {r : ℕ} (hr : 1 ≤ r) {x : A} (hx : S.Near (-r:ℤ) (2*r) x)
    {C : Cells T} (k : S.IsOne C) : S.Near (-4*r) (8*r) (C.adjust r x) := by
  have z : S.Near (-4*r) (8*r) (C.raw r x) := (S.near_raw hr hx k).mono le_rfl (by omega)
  have u : S.Near (-4*r) (8*r) (C.buffer r) :=
    S.near_cells k (by omega) (by omega)
  exact (u.mul (z.add z.adj)).mul u

theorem qbuffer {r : ℕ} (hr : 1024 ≤ r) (hN : 16*r ≤ N) :
    ‖S.q.buffer r * S.p.vac‖ ≤ (1/2:ℝ)^(r/4) := by
  rw [← norm_star, star_mul, ps (S.q.bufP _), ps S.p.vP_all, Cells.vac, Cells.buffer]
  exact S.p_q (i := 2*r) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem pbuffer {r : ℕ} (hr : 1024 ≤ r) (hN : 16*r ≤ N) :
    ‖S.p.buffer r * S.q.vac‖ ≤ (1/2:ℝ)^(r/4) := by
  rw [Cells.vac, Cells.buffer]
  exact S.p_q (i := 2*r) (by omega) (by omega) (by omega) (by omega) (by omega)

def B (r : ℕ) (x : A) := S.p.adjust r x + S.q.adjust r x
def rawL (r : ℕ) (x : A) := x + (S.B r x - T.t 1 (S.B r x))

theorem rawLsa (r : ℕ) {x : A} (h : IsSelfAdjoint x) : IsSelfAdjoint (S.rawL r x) := by
  have f : IsSelfAdjoint (S.B r x) := (S.p.adjust_sa r x).add (S.q.adjust_sa r x)
  exact h.add (f.sub (f.map _))

theorem rawLsum (r : ℕ) (x : A) : T.S (S.rawL r x) = T.S x := by
  rw [rawL,T.S_add,T.S_sub,T.S_t,sub_self,add_zero]

theorem rawLnear {r : ℕ} (hr : 1 ≤ r) {x : A} (hx : S.Near (-r:ℤ) (2*r) x) :
    S.Near (-4*r) (8*r+1) (S.rawL r x) := by
  have z : S.Near (-4*r) (8*r) (S.B r x) :=
    (S.near_adjust hr hx (Or.inl rfl)).add (S.near_adjust hr hx (Or.inr rfl))
  exact (hx.mono (by omega) (by omega)).add ((z.mono (by omega) (by omega)).sub
    ((z.shift 1).mono (by omega) (by omega)))

theorem Zkill {x : A} (h : T.S x * S.groundP = 0) :
    T.S x * S.p.vac = 0 ∧ T.S x * S.q.vac = 0 := by
  have g : S.q.vac * S.p.vac = 0 := by
    simpa only [star_mul, ps S.p.vP_all, ps S.q.vP_all, star_zero] using congrArg star S.twist
  constructor
  · have e := congrArg (fun y : A => y*S.p.vac) h
    simpa only [Pair.groundP, mul_assoc, add_mul, g, zero_add, pm S.p.vP_all, zero_mul] using e
  · have e := congrArg (fun y : A => y*S.q.vac) h
    simpa only [Pair.groundP, mul_assoc, add_mul, S.twist, add_zero, pm S.q.vP_all, zero_mul] using e

theorem d_action {C : Cells T} (k : S.IsOne C) {r : ℕ} (hr : 1 ≤ r)
    (hN : 16*r ≤ N) {x : A} (hx : S.Near (-r:ℤ) (2*r) x) :
    (C.adjust r x - T.t 1 (C.adjust r x))*C.vac =
        (C.raw r x - T.t 1 (C.raw r x))*C.vac := by
  have h := C.adjust_vac (S.raw_com hr hN hx k)
  have f := congrArg (T.t 1) h
  rw [map_mul, map_mul, C.svac] at f
  rw [sub_mul,h,f,sub_mul]

theorem rawLvac {r : ℕ} (hr : 1024 ≤ r) (hN : 16*r ≤ N)
    {x y : A} (hx : S.Near (-r:ℤ) (2*r) x) (hy : T.S y * S.groundP = 0)
    {C : Cells T} (k : S.IsOne C) :
    ‖S.rawL r x * C.vac‖ ≤ ‖x-y‖ + ‖C.detect 0 (x-y)‖ +
      2*((4*(r:ℝ)*‖x‖)*(1/2:ℝ)^(r/4)) := by
  have he (z w : A) : x + (z+w - T.t 1 (z+w)) =
      (x + (z-T.t 1 z)) + (w-T.t 1 w) := by rw [map_add]; abel
  rcases k with rfl|rfl
  · rw [rawL,B,he,add_mul,add_mul,S.d_action (Or.inl rfl) (by omega) hN hx, ← add_mul]
    exact (norm_add_le ..).trans (add_le_add
      (S.fz.anchor_bound (a:=-r) (n:=2*r) (fun i h => (hx i h).1) (by omega) (S.Zkill hy).1)
      (S.q.difference r x (S.p.svac 1) (S.qbuffer hr hN)))
  · rw [rawL,B,add_comm (S.p.adjust r x),he,add_mul,add_mul,
      S.d_action (Or.inr rfl) (by omega) hN hx, ← add_mul]
    exact (norm_add_le ..).trans (add_le_add
      (S.fx.anchor_bound (a:=-r) (n:=2*r) (fun i h => (hx i h).2.1) (by omega) (S.Zkill hy).2)
      (S.p.difference r x (S.q.svac 1) (S.pbuffer hr hN)))

theorem poly_exp {r : ℕ} (hr : 1024 ≤ r) :
    2*(8*(r:ℝ)^2)*(1/2:ℝ)^(r/4) ≤ (1/2:ℝ)^36 := by
  have alg (n : ℕ) (hn : 256 ≤ n) :
      (n:ℝ)^2*(1/2:ℝ)^n ≤ (1/2:ℝ)^48 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ (1/2:ℝ),Nat.cast_succ]
      have f : (256:ℝ) ≤ n := by exact_mod_cast hn
      apply le_trans _ ih
      rw [← mul_assoc, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have g := alg (r/4) (by omega)
  have e : (r:ℝ) ≤ 5*↑(r/4:ℕ) := by exact_mod_cast (show r ≤ 5*(r/4) by omega)
  have f := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 2)
    (show 0 ≤ (1/2:ℝ)^(r/4) by positivity)
  linarith

/-- Averaging the divergence over a window of length 8r cancels all the
interior terms.  The resulting local representative has bounded norm. -/
def L (r : ℕ) (x : A) : A :=
  (↑(8*r):ℝ)⁻¹ • ∑ j ∈ Finset.range (8*r), T.t ((j:ℤ)-4*r) (S.rawL r x)

theorem Lsa (r : ℕ) {x : A} (h : IsSelfAdjoint x) : IsSelfAdjoint (S.L r x) := by
  rw [isSelfAdjoint_iff, L, star_smul, star_trivial, star_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => ((S.rawLsa r h).map _).star_eq)

theorem Lsum {r : ℕ} (hr : 1 ≤ r) (x : A) : T.S (S.L r x) = T.S x := by
  have sw (f : ℕ → A) : T.S (∑ j ∈ Finset.range (8*r), f j) =
      ∑ j ∈ Finset.range (8*r), T.S (f j) := by
    simp only [Shift.S, map_sum]
    rw [Finset.sum_comm]
  rw [L,T.S_real,sw]
  simp only [T.S_t, S.rawLsum, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (by positivity) _

theorem Lnear {r : ℕ} (hr : 1 ≤ r) {x : A} (hx : S.Near (-r:ℤ) (2*r) x) :
    S.Near (-8*r) (16*r) (S.L r x) := by
  apply Near.real
  apply Near.sum
  intro j hj
  have := Finset.mem_range.mp hj
  exact ((S.rawLnear hr hx).shift _).mono (by omega) (by omega)

theorem Lvac {r : ℕ} (hr : 1024 ≤ r) (hN : 16*r ≤ N)
    {x y : A} (hx : S.Near (-r:ℤ) (2*r) x) (hy : T.S y * S.groundP = 0)
    {C : Cells T} (k : S.IsOne C) :
    ‖S.L r x * C.vac‖ ≤ ‖x-y‖ + ‖C.detect 0 (x-y)‖ +
      2*((8*(r:ℝ)^2*‖x‖)*(1/2:ℝ)^(r/4)) := by
  have e : (0:ℝ) < ↑(8*r : ℕ) := by positivity
  rw [L, smul_mul_assoc, Finset.sum_mul, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ e]
  apply (norm_sum_le ..).trans
  have t (j : ℤ) : ‖T.t j (S.rawL r x) * C.vac‖ = ‖S.rawL r x * C.vac‖ := by
    rw [← T.norm_t j (S.rawL r x * C.vac), map_mul, C.svac]
  simp only [t, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ e.le
  apply (S.rawLvac hr hN hx hy k).trans
  have g : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have f : 4*(r:ℝ) ≤ 8*(r:ℝ)^2 := by nlinarith
  gcongr

theorem Lnorm {r : ℕ} (hr : 1 ≤ r) (x : A) :
    ‖S.L r x‖ ≤ 3*‖x‖ := by
  have e : (0:ℝ) < ↑(8*r : ℕ) := by positivity
  have k : ‖S.B r x‖ ≤ 8*(r:ℝ)*‖x‖ :=
    (norm_add_le ..).trans ((add_le_add (S.p.adjust_bound r x) (S.q.adjust_bound r x)).trans
      (by linarith))
  have sw : (∑ j ∈ Finset.range (8*r), T.t ((j:ℤ)-4*r) (S.B r x - T.t 1 (S.B r x))) =
      T.t ((0:ℤ)-4*r) (S.B r x) - T.t (↑(8*r:ℕ)-4*r) (S.B r x) := by
    convert Finset.sum_range_sub' (fun k : ℕ => T.t ((k:ℤ)-4*r) (S.B r x)) (8*r) using 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [map_sub,T.add, show (j:ℤ)-4*r+1=↑(j+1:ℕ)-4*r by omega]
    · simp
  rw [L, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ e]
  simp only [rawL,map_add,Finset.sum_add_distrib,sw]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_sum_le ..) (norm_sub_le ..)).trans
  simp only [Shift.norm_t, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  linarith

/-- The compressed contribution annihilates both product sectors exactly. -/
def cut (r : ℕ) := S.D (-8*r) (16*r)
def part (r : ℕ) (x : A) := S.cut r * S.L r x * S.cut r

theorem cutP {r : ℕ} (hr : 1 ≤ r) : IsStarProjection (S.cut r) :=
  S.dP _ (by omega)

theorem part_sa (r : ℕ) (hr : 1 ≤ r) {x : A} (h : IsSelfAdjoint x) :
    IsSelfAdjoint (S.part r x) := by
  rw [isSelfAdjoint_iff, part, star_mul, star_mul, ps (S.cutP hr), (S.Lsa r h).star_eq, mul_assoc]

theorem part_acts (r : ℕ) (hr : 1 ≤ r) (x : A) : T.S (S.part r x) * S.groundP = 0 := by
  have e : S.part r x * S.groundP = 0 := by
    rw [part,mul_assoc,cut,S.kill _ (by omega),mul_zero]
  rw [Shift.S, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [← S.g_shift i, ← map_mul, e, map_zero]

theorem part_near {r : ℕ} (hr : 1 ≤ r) {x : A} (hx : S.Near (-r:ℤ) (2*r) x) :
    S.Near (-(16*r:ℕ) : ℤ) (2*(16*r)) (S.part r x) := by
  have k : S.Near (-(16*r:ℕ) : ℤ) (2*(16*r)) (S.cut r) := S.near_D (by omega) (by omega)
  exact (k.mul ((S.Lnear hr hx).mono (by omega) (by omega))).mul k

theorem Lerr {r : ℕ} (hr : 1024 ≤ r) {x : A} (hs : IsSelfAdjoint x)
    (hx : S.Near (-r:ℤ) (2*r) x) {b : ℝ} (hv : ∀ C, S.IsOne C → ‖S.L r x * C.vac‖ ≤ b) :
    ‖S.L r x - S.part r x‖ ≤ 10*b := by
  let Y := S.L r x
  let E := S.cut r
  let W := S.W (-8*r) (16*r)
  have hp := S.cutP (by omega : 1 ≤ r)
  have f := S.Lnear (by omega) hx
  have z : ‖Y*S.p.V (-8*r) (16*r+1)‖ ≤ b := by
    have k : S.Near (-8*r) (16*r+1) Y := f.mono le_rfl (by omega)
    exact (S.fz.to_vac k.z).trans (hv _ (Or.inl rfl))
  have q : ‖Y*S.q.V (-8*r) (16*r)‖ ≤ b :=
    (S.fx.to_vac f.X).trans (hv _ (Or.inr rfl))
  have a : ‖Y*W‖ ≤ 5*b := u_small (S.q.vP ..) (Pair.ov0 _ _)
    (Pair.ov1 _ (by omega)) z q (S.p.vP ..)
  have hW : star W = W := ps (S.wP _ (by omega))
  have hY : star Y = Y := S.Lsa r hs
  have e : ‖W*Y‖ = ‖Y*W‖ := by simpa only [star_mul,hW,hY] using norm_star (Y*W)
  have id : S.L r x - S.part r x = W*Y+E*(Y*W) := by
    change Y - (1-W)*Y*(1-W) = W*Y+(1-W)*(Y*W)
    noncomm_ring
  rw [id]
  exact (norm_add_le ..).trans ((add_le_add (e.le.trans a) ((pn_mul hp _).trans a)).trans
    (by linarith))

/-- The small endpoint error stays in the next local window. -/
def rebate (r : ℕ) (b : ℝ) : A :=
  (31/10*b) • T.t (-8*r) (S.defect (16*r))

theorem rebate_sa (r : ℕ) (b : ℝ) : IsSelfAdjoint (S.rebate r b) :=
  (IsSelfAdjoint.all _).smul ((S.defect_self _).map _)

theorem rebate_acts (r : ℕ) (b : ℝ) : T.S (S.rebate r b) * S.groundP = 0 := by
  rw [rebate,T.S_real,T.S_t,smul_mul_assoc,S.defect_sum,smul_zero]

theorem rebate_near {r : ℕ} (hr : 1024 ≤ r) (b : ℝ) :
    S.Near (-(16*r:ℕ):ℤ) (2*(16*r)) (S.rebate r b) :=
  (((S.near_defect (w:=16*r)).shift (-8*r)).mono (by omega) (by omega)).real _

theorem rebate_norm {r : ℕ} (hN : 16*r+256 < N) {b : ℝ} (hb : 0 ≤ b) :
    ‖S.rebate r b‖ ≤ b / 65536 := by
  rw [rebate,norm_smul,T.norm_t,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (S.defect_norm _ hN) (by positivity : 0 ≤ 31/10*b)).trans
    (by linarith)

theorem part_cost {r : ℕ} (hr : 1024 ≤ r) (hN : 16*r+256 < N) {x : A} (hs : IsSelfAdjoint x)
    {b : ℝ} (hx : ‖x‖ ≤ 101/100*b) :
    T.S (S.part r x) ≤ T.S (S.rebate r b) + (3000*(r:ℝ)*b) • T.S (S.h0 0) := by
  have hp := S.cutP (show 1 ≤ r by omega)
  have hb : 0 ≤ b := by linarith [norm_nonneg x]
  have hn : ‖S.part r x‖ ≤ 31/10*b :=
    (mul_pn _ hp).trans ((pn_mul hp _).trans ((S.Lnorm (by omega : 1 ≤ r) _).trans
      (by linarith)))
  have a := leP (S.part_sa r (by omega) hs) hp (by rw [part, mul_assoc _ (S.cut r), pm hp]) hn
  have t := T.S_mono a
  rw [T.S_real, cut, S.d_sum] at t
  have c := S.block_cost (16*r) (by omega) hN
  apply (t.trans (smul_le_smul_of_nonneg_left c (by positivity : 0 ≤ 31/10*b))).trans
  rw [smul_add,smul_smul,rebate,T.S_real,T.S_t]
  apply add_le_add le_rfl
  have h : (1024:ℝ) ≤ r := by exact_mod_cast hr
  apply smul_le_smul_of_nonneg_right _ (T.S_zero.symm.le.trans (T.S_mono (S.h0_pos (by omega) _)))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h hb]

end System

end
end Theory.KitaevStrict
