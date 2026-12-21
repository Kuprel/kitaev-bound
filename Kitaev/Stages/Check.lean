import Kitaev.Stages.ProofData
import Kitaev.Stages.Continue

/-!
# Exact checking of a list of stages

Coordinates are integers in units of 10⁻⁹ for s, 10⁻⁵ for the filter
scale, 10⁻⁶ for the first three accumulated costs, 10⁻¹² for
the seventeenth moment and 10⁻⁸ for the retained coefficient.
All denominator clearing is justified below. A row can round its cost
up and its retained coefficient down.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Cert

def Mark.eval (x : Mark) : Node :=
  ⟨x.s/10^9,x.a/10^5,x.j/10^6,x.l/10^6,x.u/10^6,x.v/10^12,x.k/10^8⟩

theorem charge_exact (B : TaperBlock) {d : ℕ} (hd : 210 ≤ d) (t : ℕ) :
    charge B d ((t:ℝ)/10^9) = (chargeNumerator d t B.half:ℝ)/(12000*d^2*10^27*(2*B.half)^2) := by
  have hp : (0:ℝ) < B.half := by exact_mod_cast (show 0 < B.half by have := B.lo;omega)
  have p : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold charge drift curvature penalty size chargeNumerator
  push_cast
  field_simp
  ring

theorem radius_reserve (c d : ℕ)
    (h : d*(51*105127^c+171*10^7*100000^c) ≤ 20*10^6*105127^c) :
    d*(51/10^9+171/100*exp (-(c/20))) ≤ 20/1000 := by
  have k : 105127/100000 ≤ exp (1/20) := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have f : exp (-(c/20)) ≤ ((105127:ℝ)/100000)⁻¹^c := by
    rw [exp_neg,show (c:ℝ)/20 = c*(1/20) by ring,exp_nat_mul,inv_pow]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    exact pow_le_pow_left₀ (by norm_num) k c
  have g := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at g
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left f (by norm_num))) (by positivity))
  rw [inv_div,div_pow]
  field_simp
  linarith only [g]

set_option maxHeartbeats 850000 in
theorem accepts_step (x : Mark) (w : Row) (h : accepts x w = true) :
    ∃ B, Step x.eval w.out.eval w.d ((w.t:ℝ)/10^9) w.r B := by
  simp only [accepts,decide_eq_true_eq] at h
  obtain ⟨hs,hh,ht,ha,hap,ha',hw,hj,hl,hu,hv,hlo,hhi,hr,hr',hb,hc,hf,hd,hd',hk,he,hp⟩ := h
  have cast {m n : ℕ} (h : m ≤ n) : (m:ℝ) ≤ n := by exact_mod_cast h
  let B : TaperBlock := ⟨w.b,hlo,hhi⟩
  refine ⟨B,by positivity,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hr,hr',?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have z := cast hh
    push_cast at z
    linarith only [z]
  · have z := cast hs
    push_cast at z
    simp only [Mark.eval]
    linarith
  · have z := congrArg (Nat.cast (R:=ℝ)) ht
    push_cast at z
    simp only [Mark.eval]
    linarith
  · exact div_le_div_of_nonneg_right (cast ha) (by positivity)
  · have z := cast ha'
    push_cast at z
    simp only [Mark.eval]
    linarith
  · have z := cast hw
    push_cast at z
    simp only [Mark.eval,exposure]
    linarith only [z]
  · have z := cast hj
    push_cast at z
    simp only [Mark.eval,baseCost,transportJ]
    linarith only [z]
  · have z := cast hl
    push_cast at z
    simp only [Mark.eval,extraCost,transportK]
    linarith only [z]
  · have z := cast hu
    push_cast at z
    simp only [Mark.eval,fifthCost,transportU]
    linarith only [z]
  · have z := cast hv
    push_cast at z
    simp only [Mark.eval,seventeenthCost,transportV]
    linarith only [z]
  · have z := cast hb
    push_cast at z
    simp only [Mark.eval,B]
    push_cast
    linarith only [z]
  · refine ⟨w.c/20,?_,radius_reserve _ _ hf⟩
    have z := cast hc
    push_cast at z
    have pa : (0:ℝ) < w.out.a := by exact_mod_cast (show 0 < w.out.a by omega)
    simp only [Mark.eval,B]
    push_cast
    field_simp
    linarith only [z]
  · exact_mod_cast hd
  · exact_mod_cast hd'
  · simp only [Mark.eval]; positivity
  · exact div_le_div_of_nonneg_right (cast hk) (by positivity)
  · have z := cast he
    push_cast at z
    simp only [Mark.eval,target,gap]
    linarith only [z]
  · have z := cast hp
    push_cast at z
    have dp : (0:ℝ) < w.d := by exact_mod_cast (show 0 < w.d by omega)
    have bp : (0:ℝ) < w.b := by exact_mod_cast (show 0 < w.b by omega)
    rw [charge_exact B hd]
    simp only [Mark.eval,factor,B]
    field_simp
    linarith only [z]

variable {N : ℕ} [NeZero N] {x y : Mark}

theorem check_covers (hn : 1073741824 ≤ N) (hx : Covers N x.eval)
    {rows : List Row} (h : check x y rows = true) : Covers N y.eval := by
  induction rows generalizing x with
  | nil =>
    have e : x = y := of_decide_eq_true h
    exact e ▸ hx
  | cons w ws ih =>
    rw [check,Bool.and_eq_true] at h
    obtain ⟨_,e⟩ := accepts_step x w h.1
    exact ih (e.covers hn hx) h.2

theorem initial (hn : 1073741824 ≤ N) : Covers N first.eval := by
  have e : first.eval = origin := by norm_num [Mark.eval,first,origin]
  rw [e]
  exact start hn

theorem covers_stop4998 {N : ℕ} [NeZero N] (hn : 1073741824 ≤ N) :
    Covers N stop4998.eval :=
  check_covers hn (initial hn) valid_stop4998

theorem covers_stop4997 {N : ℕ} [NeZero N] (hn : 1073741824 ≤ N) :
    Covers N stop4997.eval :=
  check_covers hn (covers_stop4998 hn) valid_stop4997

theorem covers_stop4996 {N : ℕ} [NeZero N] (hn : 1073741824 ≤ N) :
    Covers N stop4996.eval :=
  check_covers hn (covers_stop4997 hn) valid_stop4996

theorem covers_stop4995 {N : ℕ} [NeZero N] (hn : 1073741824 ≤ N) :
    Covers N stop4995.eval :=
  check_covers hn (covers_stop4996 hn) valid_stop4995

theorem covers_stop4994 {N : ℕ} [NeZero N] (hn : 1073741824 ≤ N) :
    Covers N stop4994.eval :=
  check_covers hn (covers_stop4995 hn) valid_stop4994

theorem covers_stop4993 {N : ℕ} [NeZero N] (hn : 1073741824 ≤ N) :
    Covers N stop4993.eval :=
  check_covers hn (covers_stop4994 hn) valid_stop4993

theorem covers_stop49925 {N : ℕ} [NeZero N] (hn : 1073741824 ≤ N) :
    Covers N stop49925.eval :=
  check_covers hn (covers_stop4993 hn) valid_stop49925

theorem covers_stop499247 {N : ℕ} [NeZero N] (hn : 1073741824 ≤ N) :
    Covers N stop499247.eval :=
  check_covers hn (covers_stop49925 hn) valid_stop499247

theorem covers_stop4992 {N : ℕ} [NeZero N] (hn : 1073741824 ≤ N) :
    Covers N stop4992.eval :=
  check_covers hn (covers_stop499247 hn) valid_stop4992

end Cert

end
end Theory.KitaevStrict.JW.Stages
