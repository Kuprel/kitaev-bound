import Kitaev.Stages.BareCost
import Kitaev.Stages.AngleOutside
import Kitaev.Stages.SwiftDrive

/-!
# Rates for the combined generator
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N M m : ℕ} [NeZero N] {q l a s A : ℝ} {x : Register N}

theorem Side.Rate.add {G H : Register N} {I J : ℝ}
    (h : Side.Rate q M G I) (k : Side.Rate q M H J) :
    Side.Rate q M (G+H) (I+J) := by
  intro x A B hx m hm i hi
  rw [map_add,br_add,map_add,add_mul]
  exact (norm_add_le ..).trans (add_le_add (h hx hm hi) (k hx hm hi))

namespace Rotor

omit [NeZero N] in
private theorem reduced_error (g x : Register N) :
    ‖br ((9/10:ℝ) • g) x‖ ≤ ‖br g x‖ := by
  rw [br_rev x,norm_neg,br_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),
    br_rev x g,norm_neg]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)


theorem long_rate (hn : 18 < N) (w : Window a q l) (hs : s ∈ Icc 0 (1/620)) :
    (expWeight w.allowed).Rate (cut N a q s) (transportLong a l) := by
  rw [show transportLong a l = transportLong a l - (640*a+630*a^2/l) + (640*a+630*a^2/l) by ring]
  apply (Q_rate hn w hs).add
  apply rate_of_cut w.allowed
  intro x A hx k
  have p := cut_probe w.allowed hx k
  exact (Feed.with_bare p w.allowed w.lo (primary_average w p (by omega) hs)).trans_eq (by ring)

theorem long_sides (hm : 12*M ≤ N) (hn : 18 < N) (w : Window a q l) (hs : s ∈ Icc 0 (1/620)) :
    Side.Rate (width l q) M (cut N a q s) (transportLong a l) := by
  rw [show transportLong a l = transportLong a l - (640*a+630*a^2/l) + (640*a+630*a^2/l) by ring]
  refine Side.Rate.add (Q_sides hm hn w hs) ?_
  intro x A B hx k hk i hi
  rw [Shift.t_S]
  have p := Side.probe hx w.allowed hm hk hi
  exact (Feed.with_bare p w.allowed w.lo (primary_average w p (by omega) hs)).trans_eq (by ring)

theorem long_error (hn : 18 < N) (w : Window a q l) (hs : s ∈ Icc 0 (1/620))
    (hm : (m:ℝ) ≤ 1800000*q^2) (dx : ‖x‖ ≤ A)
    (hx : (expWeight w.allowed).Has x (A*(expWeight w.allowed).w m)) :
    ‖br (gauged N a s - cut N a q s) x‖ ≤ 23/10^9*A*a/q^16 := by
  have p := full_probe w.allowed dx hx
  rw [gauged_sub (by omega) a _ hs,br_add']
  apply (norm_add_le ..).trans
  rw [br_rev x ((shift N).S _),norm_neg]
  exact (add_le_add ((reduced_error _ _).trans (Q_error hn w hs hm dx hx)) (primary_outside w p (by omega) hs hm)).trans_eq (by ring)

theorem rapid_rate (cert : Burst.Bounds) (hn : 18 < N) (w : Window a 1 l) (hs : s ∈ Icc 0 (1/620)) :
    (expWeight (Burst.allowed w)).Rate (cut N a (2/3) s)
      (transportShort a l) := by
  rw [show transportShort a l =
    transportShort a l - (625*a+1470*a^2/l) + (625*a+1470*a^2/l) by ring]
  apply (Burst.Q_rate cert hn w hs).add
  apply rate_of_cut (Burst.allowed w)
  intro x A hx k
  have p := cut_probe (Burst.allowed w) hx k
  exact (Feed.with_bare p (Burst.allowed w) w.lo (brief_average cert w p (by omega) hs)).trans_eq (by ring)

theorem rapid_sides (cert : Burst.Bounds) (hm : 12*M ≤ N)
    (hn : 18 < N) (w : Window a 1 l) (hs : s ∈ Icc 0 (1/620)) :
    Side.Rate (Burst.narrow l) M (cut N a (2/3) s)
      (transportShort a l) := by
  rw [show transportShort a l =
    transportShort a l - (625*a+1470*a^2/l) + (625*a+1470*a^2/l) by ring]
  refine Side.Rate.add (Burst.Q_sides cert hm hn w hs) ?_
  intro x A B hx k hk i hi
  rw [Shift.t_S]
  have p := Side.probe hx (Burst.allowed w) hm hk hi
  exact (Feed.with_bare p (Burst.allowed w) w.lo (brief_average cert w p (by omega) hs)).trans_eq (by ring)

theorem rapid_error (hn : 18 < N) (w : Window a 1 l) (hs : s ∈ Icc 0 (1/620))
    (hm : (m:ℝ) ≤ 1800000) (dx : ‖x‖ ≤ A)
    (hx : (expWeight (Burst.allowed w)).Has x (A*(expWeight (Burst.allowed w)).w m)) :
    ‖br (gauged N a s - cut N a (2/3) s) x‖ ≤ 25/10^6*A*a := by
  have p := full_probe (Burst.allowed w) dx hx
  rw [gauged_sub (by omega) a _ hs,br_add']
  apply (norm_add_le ..).trans
  rw [br_rev x ((shift N).S _),norm_neg]
  exact (add_le_add ((reduced_error _ _).trans (Burst.Q_error hn w hs hm dx hx)) (brief_outside w p (by omega) hs hm)).trans_eq (by ring)

end Rotor

end
end Theory.KitaevStrict.JW.Stages
