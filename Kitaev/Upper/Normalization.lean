import Kitaev.Upper.Square

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

/-! ### Identification with the catalogue's unmodified ring operator -/

namespace JW
open scoped Fin.CommRing
variable {N : ℕ} [NeZero N]

theorem local_rescale (s α : ℝ) (e : 2*(1+s)*α = 1) :
    (2*α:ℝ) • r N s 0 = (1-(α:ℂ)) • B N 1 +
      (Complex.I * α) • (B N 0 * B N (0+1) * C N 0) := by
  have e' : 2*(1+(s:ℂ))*α=1 := by exact_mod_cast e
  have g : (p N).e 0 = (1/2:ℝ) • (1+Complex.I • (B N 0 * C N 0)) := by
    simp [p,plusP,Z,test]
  rw [r,a,g,zero_add,add_mul,sub_mul,smul_mul_assoc,one_mul,add_mul,one_mul,smul_mul_assoc,
    smul_mul_assoc,one_mul,mul_assoc,CB,mul_neg,← mul_assoc]
  simp only [← Complex.coe_smul,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [show (1:ℂ)-α = 2*(1+(s:ℂ))*α-α by rw [e']]
  module

theorem charge_rescale (s α : ℝ) (e : 2*(1+s)*α = 1) :
    charge N α = (2*α:ℝ) • R N s := by
  rw [R, ← Shift.S_real,local_rescale s α e,Shift.S_add]
  have u : (shift N).S ((1-(α:ℂ)) • B N 1) = (shift N).S ((1-(α:ℂ)) • B N 0) := by
    simpa using (shift N).S_t 1 ((1-(α:ℂ)) • B N 0)
  rw [u, ← Shift.S_add,Shift.S, Finset.sum_range,charge]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [map_add,map_smul,map_mul,tB,tC,add_zero]
  simp [B,C]

theorem ham_rescale (hN : 2 < N) (s α : ℝ) (e : 2*(1+s)*α = 1) :
    hamiltonian N α = ((2*α)^2) • H N s := by
  rw [hamiltonian,charge_rescale s α e, pow_two, smul_mul_smul_comm,← square hN,
    show (1/2:ℂ)=((1/2:ℝ) : ℂ) by norm_num,Complex.coe_smul,smul_comm,pow_two]

def P (N : ℕ) [NeZero N] := (q N).vac + (p N).vac

theorem proj (hN : 1 < N) : IsStarProjection (P N) := (system hN).gp

theorem tr_p : (p N).vac.trace = 1 := by
  rw [vac_eq_stack]
  exact Ztests.tr_vac

theorem tr_q : (q N).vac.trace = 1 := by
  rw [vac_eq_stack]
  exact Xtests.tr_vac

theorem pne : (p N).vac ≠ 0 := by
  intro e
  have := tr_p (N := N)
  rw [e,trace_zero] at this
  exact zero_ne_one this

theorem qne : (q N).vac ≠ 0 := by
  intro e
  have := tr_q (N := N)
  rw [e,trace_zero] at this
  exact zero_ne_one this

theorem tpq : (p N).vac * (q N).vac = 0 := twist _ _ (fun _ => rfl) (fun _ => rfl)

theorem tqp : (q N).vac * (p N).vac = 0 := by
  simpa only [star_mul,ps (p N).vP_all,ps (q N).vP_all,star_zero] using
    congrArg star (tpq (N := N))

@[simp] theorem tP (i : ℤ) : (shift N).t i (P N) = P N := by simp [P]

theorem cmp (hN : 2 < N) : Commute (1-(p N).e 0) (1-(q N).e 1) :=
  negLR ((system (show 1 < N by omega)).distant (i := 0) (j := 1) (by omega) (by omega))

theorem h_0 : h N 0 = (1-(p N).e 0)*(1-(q N).e 1) := by simp [h]

theorem H_0 (hN : 1 < N) : H N 0 = (shift N).S ((system hN).h0 0) := by
  rw [H,h_0]
  rfl

theorem annihilate (hN : 2 < N) : H N 0 * P N = 0 := by
  rw [H,← Shift.S_mul _ _ _ tP,h_0,P,mul_add,mul_assoc,sub_mul _ _ (q N).vac,one_mul,
    Cells.a_vac,sub_self,mul_zero, (cmp hN).eq,mul_assoc,sub_mul _ _ (p N).vac,one_mul, Cells.a_vac,sub_self,
    mul_zero,zero_add,Shift.S_zero]

theorem reference (hN : 512 < N) : (1/60:ℝ) • (1-P N) ≤ H N 0 := by
  rw [H_0 (by omega)]
  apply (system (show 1 < N by omega)).ring_gap hN
  rw [← H_0]
  exact annihilate (by omega)

def parityOp (N : ℕ) [NeZero N] := stack (Z N) N

theorem Pi_self : star (parityOp N) = parityOp N := by
  suffices ∀ n, star (stack (Z N) n) = stack (Z N) n from this _
  intro n
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    rw [stack,star_mul,ih,Zs]
    exact stackC fun _ _ => tt_comm ..

theorem PiP : parityOp N * (p N).vac = (p N).vac ∧ (p N).vac * parityOp N = (p N).vac :=
  fixed_vac (p N) (fun _ => rfl) Zsq

theorem PiQ : parityOp N * (q N).vac = -(q N).vac ∧ (q N).vac * parityOp N = -(q N).vac := by
  rw [parityOp,parity_twist,neg_mul,mul_neg]
  obtain ⟨a,b⟩ := fixed_vac (q N) (fun _ => rfl) Xsq
  rw [a,b]
  exact ⟨rfl,rfl⟩

theorem PiB (j : ℤ) : B N j * parityOp N = -(parityOp N * B N j) := by
  obtain ⟨i,hi,hj,he⟩ := inside_full (N := N) (i := j) (a := 0)
  rw [Bperiod he,parityOp]
  suffices ∀ n : ℕ, i < n → n ≤ N →
      B N i * stack (Z N) n = -(stack (Z N) n * B N i) from this N (by omega) le_rfl
  intro n hn h
  induction n with
  | zero => omega
  | succ n ih =>
    rw [stack, ← mul_assoc]
    by_cases a : i = n
    · subst i
      have w : Commute (B N n) (stack (Z N) n) := stackC fun k hk =>
        B_test (mod_ne (by omega) (by omega) ∘ Int.ModEq.symm) _
      have v : B N n * Z N n = -(Z N n * B N n) := by
        simpa [Z] using (B_anti (N := N) 0 n Complex.I)
      rw [w.eq,mul_assoc,v,mul_neg,mul_assoc]
    · have w : Commute (B N i) (Z N n) := B_test (mod_ne (by omega) (by omega)) _
      rw [ih (by omega) (by omega),neg_mul,mul_assoc,w.eq,mul_assoc]

theorem PiZ (j : ℤ) : Commute (parityOp N) (Z N j) := (stackC fun _ _ => tt_comm ..).symm

theorem PiR (s : ℝ) : R N s * parityOp N = -(parityOp N * R N s) := by
  rw [R, Shift.S, Finset.sum_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have m : Commute (parityOp N) (a N s j) :=
    (negR (((Commute.one_right _).add_right (PiZ j)).smul_right _)).add_right
      ((Commute.one_right _).smul_right _)
  rw [tr,add_zero,r,mul_assoc,PiB,mul_neg,← mul_assoc,← m.eq,mul_assoc]

theorem PiH (hN : 2 < N) (s : ℝ) : Commute (parityOp N) (H N s) := by
  rw [← square hN]
  apply Commute.smul_right
  show parityOp N * _ = _ * parityOp N
  rw [mul_assoc (R N s), PiR, mul_neg, ← mul_assoc (R N s), PiR,neg_mul,neg_neg,mul_assoc]

end JW

end
end Theory.KitaevStrict
