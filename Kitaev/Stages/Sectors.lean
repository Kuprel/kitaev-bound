import Kitaev.Stages.Relative
import Kitaev.Upper.Site

/-!
# The two parity sectors in a moving frame

Separation is tested after scaling, but both the energy and the odd
matrix element here are in the original normalization.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {u : Register N} {a b J K U V : ℝ} {r₀ B : ℕ}

def Safe (u : Register N) (a b : ℝ) :=
  Commute (P N) (F u b) ∧ Separated (P N) (a • F u b)

def corner (u : Register N) (b : ℝ) := (p N).vac * O u b * (q N).vac
def energy (u : Register N) (b : ℝ) := (1/2:ℝ)*‖corner u b‖^2

theorem energy_nn : 0 ≤ energy u b := by unfold energy; positivity

theorem scaled_F_sa (hn : 2 < N) (u : Register N) (a b : ℝ) : IsSelfAdjoint (a • F u b) :=
  (IsSelfAdjoint.all _).smul (F_sa hn _ _)

theorem Frame.diagonal (f : Frame u) (hn : 2 < N) (k : Safe u a b) :
    F u b * P N = energy u b • P N := by
  have hp := proj (show 1 < N by omega)
  have c : Commute (P N) (O u b) :=
    separated_commute hp (scaled_F_sa hn u a b) k.2 (k.1.smul_right a)
      (O_sa hn _ _) ((f.O_comm hn b).smul_right a)
  have l : (p N).vac * O u b * (p N).vac = 0 := odd_zero (f.O_parity b) PiP.2 PiP.1
  have r : (q N).vac * O u b * (q N).vac = 0 :=
    odd_zero (d := -parityOp N) (by rw [mul_neg,f.O_parity,neg_mul])
      (by rw [mul_neg,PiQ.2,neg_neg]) (by rw [neg_mul,PiQ.1,neg_neg])
  have e : O u b * P N = corner u b + star (corner u b) := by
    have t : star (corner u b) = (q N).vac * O u b * (p N).vac := by
      rw [corner,star_mul,star_mul,ps (q N).vP_all,ps (p N).vP_all,O_sa hn,mul_assoc]
    have y : P N * O u b * P N = O u b * P N := by rw [c.eq,mul_assoc,pm hp]
    rw [← y,t,corner,P,add_mul,add_mul,mul_add,mul_add,l,r,zero_add,add_zero,add_comm]
  have v := vacua_square hn (v:=corner u b)
    (by rw [corner,← mul_assoc,← mul_assoc,pm (p N).vP_all])
    (by rw [corner,mul_assoc,pm (q N).vP_all])
  rw [f.square_eq hn,smul_mul_assoc,show O u b * O u b * P N =
    O u b * P N * (O u b * P N) by
      rw [← mul_assoc,mul_assoc _ (P N) (O u b),c.eq,← mul_assoc,mul_assoc _ (P N) (P N),pm hp],
    e,v,smul_smul,energy]

theorem Frame.corner_sum (f : Frame u) (b : ℝ) :
    corner u b = -(shift N).S ((p N).vac * adj u (r N b 0 * parityOp N) * (q N).vac) := by
  have e (x : Register N) : (shift N).S (-x) = -(shift N).S x := by simp [Shift.S]
  rw [adj_mul f.unit,adj_fixed f.unit f.even,
    mul_assoc _ (_ * parityOp N),mul_assoc _ (parityOp N),PiQ.1,mul_neg,mul_neg,e,neg_neg,
    Shift.mul_S _ _ _ (Cells.svac _),Shift.S_mul _ _ _ (Cells.svac _)]
  rw [f.translate,corner,O,JW.R,mul_assoc]

theorem Reachable.corner_bound (f : Reachable u a b J K U V r₀ B) (hn : 2 < N)
    {m : ℕ} (hm : r₀ ≤ m) (h : 3*m ≤ N) :
    ‖corner u b‖ ≤ (N:ℝ) * (61/10^12*(r₀:ℝ)^8/(m:ℝ)^8 + 4*(1/2:ℝ)^(m/4)) := by
  have z : ‖r N b 0 * parityOp N‖ ≤ 104/100 := by
    apply (normR _ Pi_norm).trans
    rw [r]
    apply (normR _ (siteB _).norm).trans
    rw [JW.a]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_one,Real.norm_eq_abs,abs_of_nonneg f.start]
    linarith [pn ((p N).proj 0).one_sub,f.stop]
  have t := f.edge hm (offr b) z
  rw [f.corner_sum,norm_neg]
  exact ((shift N).S_norm _).trans (mul_le_mul_of_nonneg_left
    (local_corner (by omega) (by have := f.small;omega) h t
      ((adj_norm f.unit _).le.trans (z.trans (by norm_num)))) (by positivity))

theorem Reachable.corner_decay (f : Reachable u a b J K U V r₀ B) (hn : 1073741824 ≤ N) :
    (N:ℝ)*‖corner u b‖ ≤ (1/2:ℝ)^24 := by
  let m := N/3
  have hm : 1024 ≤ m := by dsimp [m];omega
  have v : (357913941:ℝ) ≤ m := by exact_mod_cast (by dsimp [m];omega : 357913941 ≤ m)
  have y : (r₀:ℝ) ≤ 2700000 := by exact_mod_cast f.large
  have p : 0 < (m:ℝ) := by linarith
  have e : (N:ℝ) ≤ 4*m := by exact_mod_cast (by dsimp [m];omega : N ≤ 4*m)
  have z := f.corner_bound (show 2 < N by omega) (m:=m)
    (by have := f.large;dsimp [m];omega) (by dsimp [m];omega)
  apply (mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _)).trans
  rw [← mul_assoc, ← pow_two]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 2)
    (by positivity)).trans
  have k : (m:ℝ)^2 * (61/10^12*(r₀:ℝ)^8/(m:ℝ)^8) ≤ (1/2:ℝ)^31 := by
    have q := pow_le_pow_left₀ (by norm_num) v 6
    have t := pow_le_pow_left₀ (by positivity) y 8
    field_simp
    linarith
  have w := System.poly_exp hm
  linarith

theorem Reachable.tiny (f : Reachable u a b J K U V r₀ B) (hn : 1073741824 ≤ N) :
    (N:ℝ)^2 * energy u b ≤ (1/2:ℝ)^49 := by
  have v := pow_le_pow_left₀ (by positivity) (f.corner_decay hn) 2
  rw [mul_pow] at v
  unfold energy
  linarith

end
end Theory.KitaevStrict.JW.Stages
