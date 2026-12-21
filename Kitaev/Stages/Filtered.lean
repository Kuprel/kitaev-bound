import Kitaev.Stages.Average
import Kitaev.Upper.BlendWeight

/-!
# The transported low-frequency map

The localization radius for a supported block grows with physical
time inside the filter. Only the excess radius enters the error.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {u x : Register N} {a b q t J K U V : ℝ} {m R B : ℕ}

def widthAt (q v : ℝ) := ⌊100*q+39/10*|v|⌋₊

theorem width_exp (hq : 1 ≤ q) (v : ℝ) :
    17/2*6*exp (573/250*|v|) ≤
      1/10^15 / q^16 * (9/5)^(widthAt q v+1) := by
  have hp : 0 < q := one_pos.trans_le hq
  have f : 100*q + 39/10*|v| ≤ (widthAt q v:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have h : (17/2*6*10^15:ℝ) ≤ exp 50 := by
    rw [show (50:ℝ)=↑(50:ℕ)*1 by norm_num,exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 50)
    norm_num
  have d : q^16 ≤ exp (↑(16:ℕ)*(q-1)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ hp.le (by linarith [add_one_le_exp (q-1)]) _
  have e : 573/250*|v| + 50 + ↑(16:ℕ)*(q-1) ≤ ↑(widthAt q v+1:ℕ)*log (9/5) := by
    push_cast
    linarith [abs_nonneg v,mul_le_mul_of_nonneg_left Half.rate_log
      (by positivity : 0 ≤ (widthAt q v:ℝ)+1)]
  have w := exp_le_exp.mpr e
  rw [exp_add,exp_add,exp_nat_mul (log (9/5)),exp_log (by norm_num : (0:ℝ) < 9/5)] at w
  have z := (mul_le_mul (mul_le_mul_of_nonneg_left h (exp_pos (573/250*|v|)).le)
    d (by positivity) (by positivity)).trans w
  generalize exp (573/250*|v|) = y at z ⊢
  field_simp
  linarith

theorem Reachable.range (p : Reachable u a b J K U V R B) : b ∈ Icc 0 (1/620) :=
  ⟨p.start,p.stop.trans (by norm_num)⟩

theorem Reachable.block_localized (p : Reachable u a b J K U V R B) (hn : 4 < N) (hq : 1 ≤ q)
    (hm : (m:ℝ) = R*q^2) (hx : Off 0 (B+2) x) (nx : ‖x‖ ≤ 103/100)
    (t : ℝ) :
    tail (m-1) (adj u (evolve (scaled N a b) (timeScale*t) x)) ≤
      (17/10^13 + 33/10^14*timeWeight q t)/q^16 := by
  have hN : 2 < N := by omega
  have hp := one_pos.trans_le hq
  rw [scaled,evolve_scaled]
  let v := a*(timeScale*t)
  obtain ⟨y,hy,dy⟩ := closest (B+widthAt q v) (evolve (H N b) v x)
  have hv : |v| = a*(400*|t|) := by
    rw [show v = a*(timeScale*t) from rfl,abs_mul,abs_of_pos p.pos,abs_mul,
      abs_of_pos timeScale_pos,timeScale]
  have hyb : (↑(B+widthAt q v:ℕ):ℝ) ≤ (100+B)*q + 1560*a*|t| := by
    have w : (widthAt q v:ℝ) ≤ 100*q + 39/10*|v| := Nat.floor_le (by positivity)
    rw [hv] at w
    push_cast
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) B) hq]
  have k : 6 ≤ widthAt q v := Nat.le_floor (by push_cast;linarith [abs_nonneg v])
  have da : ‖evolve (H N b) v x-y‖ ≤ 1/10^15/q^16 := by
    rw [dy]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (9/5)^(widthAt q v+1))
    exact (Half.block_light hn p.range hx (nx.trans (by norm_num : (103:ℝ)/100 ≤ 6)) k v).trans
      (width_exp hq v)
  have ny : ‖y‖ ≤ 104/100 := by
    have l := (evolve_norm (Hself hN b) x v).le.trans nx
    have z : (1:ℝ)/10^15/q^16 ≤ 1/100 := (div_le_iff₀ (by positivity)).mpr
      (by linarith [one_le_pow₀ hq (n:=16)])
    rw [norm_sub_rev] at da
    exact (norm_le_norm_sub_add y _).trans ((add_le_add (da.trans z) l).trans (by norm_num))
  have z := tail_compare (m-1) (adj u (evolve (H N b) v x)) (adj u y)
  rw [← adj_sub,adj_norm p.unit] at z
  apply (sub_le_iff_le_add.mp (z.trans da)).trans
  apply (add_le_add le_rfl (p.spatial hq hm hyb hy ny)).trans
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem Reachable.block_filtered (p : Reachable u a b J K U V R B) (hn : 4 < N) (hq : 1 ≤ q)
    (hm : (m:ℝ) = R*q^2) (hx : Off 0 (B+2) x) (nx : ‖x‖ ≤ 103/100) :
    tail (m-1) (adj u (low (scaled N a b) x)) ≤ 25/10^13/q^16 := by
  have hN : 2 < N := by omega
  let L := (insideSpace N (m-1)).mkQL.comp
    (autoL (innerAut p.unit))
  have el (y : Register N) : ‖L y‖ = tail (m-1) (adj u y) := by
    rw [← innerAut_apply p.unit]
    rfl
  rw [← el,low,← L.integral_comp_comm (low_int (scaled_sa hN _ _) x)]
  simp only [map_smul]
  apply average_tail hq
  · intro t
    rw [el]
    apply (tail_norm ..).trans
    rw [adj_norm p.unit,evolve_norm (scaled_sa hN _ _)]
    exact nx.trans (by norm_num)
  intro t _
  rw [el]
  exact p.block_localized hn hq hm hx nx t

end
end Theory.KitaevStrict.JW.Stages
