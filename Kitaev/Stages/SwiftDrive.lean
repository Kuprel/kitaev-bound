import Kitaev.Stages.SwiftAverage

/-!
# Propagation estimates with the secondary time cutoff
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Burst

variable {N : ℕ} [NeZero N] {a l s D : ℝ} {m : ℕ} {x : Register N}

theorem Q_rate (cert : Bounds) (hN : 18 < N) (w : Window a 1 l) (hs : s ∈ Icc 0 (1/620)) :
    (expWeight (allowed w)).Rate ((9/10:ℝ) • Q N a (2/3) s) (transportShort a l - (625*a+1470*a^2/l)) := by
  rw [Q,← Shift.S_real]
  apply rate_of_cut (allowed w)
  intro x D hx k
  have p := cut_probe (allowed w) hx k
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  apply (mul_le_mul_of_nonneg_left (scale_test _ w.pos s _) (by norm_num : (0:ℝ) ≤ 9/10)).trans
  rw [portion_test _ (by omega)]
  have h := mean cert w.ratio (mul_nonneg w.pos.le p.pos)
    (mul_nonneg w.slack p.pos) (central w p hN hs)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h w.pos.le)
    (by norm_num : (0:ℝ) ≤ 9/10)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right w.short_price p.pos)
  exact le_of_eq (by ring)

theorem Q_sides (cert : Bounds) {M : ℕ} (hm : 12*M ≤ N) (hN : 18 < N) (w : Window a 1 l) (hs : s ∈ Icc 0 (1/620)) :
    Side.Rate (narrow l) M ((9/10:ℝ) • Q N a (2/3) s) (transportShort a l - (625*a+1470*a^2/l)) := by
  intro x A B hx k hk i hi
  have p := Side.probe hx (allowed w) hm hk hi
  rw [Q,← Shift.S_real,Shift.t_S]
  change ‖cutL k ((shift N).t i x) ((9/10:ℝ) • truncG N a (2/3) s)‖ ≤ _
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  apply (mul_le_mul_of_nonneg_left (scale_test _ w.pos s _) (by norm_num : (0:ℝ) ≤ 9/10)).trans
  rw [portion_test _ (by omega)]
  have h := mean cert w.ratio (mul_nonneg w.pos.le p.pos)
    (mul_nonneg w.slack p.pos) (central w p hN hs)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h w.pos.le)
    (by norm_num : (0:ℝ) ≤ 9/10)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right w.short_price p.pos)
  exact le_of_eq (by ring)

theorem Q_error (hN : 18 < N) (w : Window a 1 l) (hs : s ∈ Icc 0 (1/620))
    (hm : (m:ℝ) ≤ 1800000) (dx : ‖x‖ ≤ D)
    (hx : (expWeight (allowed w)).Has x (D*(expWeight (allowed w)).w m)) :
    ‖br (carrier N a s - Q N a (2/3) s) x‖ ≤ 249/10^7*D*a := by
  have p := full_probe (allowed w) dx hx
  have e : a • grouped N a s - truncG N a (2/3) s =
      a • (1+5/3* |s|)⁻¹ • portion N a s (box (2/3))ᶜ := by
    rw [grouped,truncG,abs_of_nonneg hs.1,← smul_sub,← smul_sub]
    unfold drive
    rw [← integral_add_compl (s:=box (2/3)) measurableSet_Ioc
      (drive_int (scaled_sa (show 2 < N by omega) a s) (Rotor.Feed.packet N s))]
    unfold portion
    rw [add_sub_cancel_left]
  rw [carrier,Q,← Shift.S_sub,e,br_rev,norm_neg]
  change ‖fullL x (_ • _)‖ ≤ _
  apply (scale_test _ w.pos s _).trans
  rw [portion_test _ (by omega)]
  have h := late_mean p.pos
    (probe_int _ (by omega) a s) (fun _ => outside w p hN hs hm)
  apply (mul_le_mul_of_nonneg_left h w.pos.le).trans_eq
  ring

end Burst

end
end Theory.KitaevStrict.JW.Stages
