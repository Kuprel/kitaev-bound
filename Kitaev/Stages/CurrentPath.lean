import Kitaev.Stages.CurrentSum

/-!
# A local representative for the corrected driving term

The auxiliary angle is separated off before estimating propagation.
The only change to the drive, apart from its commutator, is a linear
combination of the Hamiltonian and the identity. Clipping the parameter
keeps the estimates uniform on the real line for continuity arguments.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
variable {N : ℕ} [NeZero N]

namespace Feed
open Formula

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

def bare (N : ℕ) [NeZero N] : Register N :=
  if 9 ≤ N then (-Complex.I) • ((1/256:ℝ) • part N 0) else 0

def angle (N : ℕ) [NeZero N] := (-Complex.I) • W N

theorem angle_D (x : Register N) : Complex.I • br x (angle N) = D x := by
  rw [angle,br,mul_smul_comm,smul_mul_assoc,← smul_sub,smul_smul,mul_neg,
    Complex.I_mul_I,neg_neg,one_smul,D]

theorem bare_sum (hn : 9 ≤ N) : (shift N).S (bare N) = angle N := by
  rw [bare,if_pos hn,angle,W,← Shift.S_real]
  simp [Shift.S,Finset.smul_sum]

theorem bare_sa : IsSelfAdjoint (bare N) := by
  unfold bare
  split
  · rename_i h
    rw [isSelfAdjoint_iff,← identified (by omega),star_smul,star_smul,skew h]
    simp
  · exact IsSelfAdjoint.zero _

theorem bare_even : EvenOp (bare N) := by
  unfold bare
  split
  · exact ((part_even _).smul_right _).smul_right _
  · exact Commute.zero_right _

theorem bare_off : Off 0 4 (bare N) := by
  unfold bare
  intro i g hg hi
  split
  · exact (((part_here 0).off (by omega) (by omega) i g hg hi).smul_right _).smul_right _
  · exact Commute.zero_right _

theorem bare_bound : ‖bare N‖ ≤ 7/20 := by
  unfold bare
  split
  · rename_i h
    rw [← identified (by omega),norm_smul,norm_neg,Complex.norm_I,one_mul,norm_smul,
      Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have a := auxCell.size (N:=N) 0
    rw [show auxCell.mass = 89 by decide +kernel] at a
    push_cast at a
    linarith
  · norm_num

theorem translated {a b : ℤ} {x : Register N} (hx : Within a b x) (i : ℤ) :
    Within (i+a) (i+b) ((shift N).t i x) := by
  intro j g hg hh
  have e := hx (-i+j) _ (hg.shift (-i)) (by
    intro k l u h
    apply hh (i+k) (by omega) (by omega)
    simpa only [add_neg_cancel_left] using h.add_left i)
  change g*_ = _*g
  simpa only [map_mul,Shift.add,add_neg_cancel,Shift.t0] using congrArg ((shift N).t i) e.eq

def raw (N : ℕ) [NeZero N] (s : ℝ) :=
  (1/122880000:ℝ) • current.op N 0 +
  (5/3*s/1024) • shortFixed.op N 0 + (s*(1+5/3*s)/512) • shortLinear.op N 0

def clip (s : ℝ) := min (1/620) |s|

def packet (N : ℕ) [NeZero N] (s : ℝ) : Register N :=
  if 9 ≤ N then (10/9:ℝ) • (shift N).t (-4) (raw N (clip s)) else 0

theorem packet_cont (N : ℕ) [NeZero N] : Continuous (packet N) := by
  by_cases h : 9 ≤ N
  · unfold packet
    simp only [if_pos h]
    exact (continuous_const (y:=(10/9:ℝ))).smul ((autoL ((shift N).t (-4))).continuous.comp
      (by unfold raw clip;fun_prop : Continuous fun s => raw N (clip s)))
  · unfold packet
    simp only [if_neg h]
    exact continuous_const

theorem even {x : Formula} (h : x.homogeneous = true) (e : x.degree = 1) :
    EvenOp (x.op N 0) := by
  have a := x.parity (N:=N) 0 h
  rw [e,one_smul] at a
  exact a

theorem packet_even (s : ℝ) : EvenOp (packet N s) := by
  unfold packet
  split
  · obtain ⟨_,h,e⟩ := current_prop
    obtain ⟨_,g,f,_⟩ := shortFixed_prop
    obtain ⟨_,u,v,_⟩ := shortLinear_prop
    apply Commute.smul_right
    apply EvenOp.shift
    exact (((even h e).smul_right _).add_right ((even g f).smul_right _)).add_right
      ((even u v).smul_right _)
  · exact Commute.zero_right _

theorem packet_off (s : ℝ) : Off 0 4 (packet N s) := by
  unfold packet
  split
  · obtain ⟨a,h,e⟩ := current_prop
    obtain ⟨b,g,f,_⟩ := shortFixed_prop
    obtain ⟨c,u,v,_⟩ := shortLinear_prop
    have r : Within 0 9 (raw N (clip s)) :=
      (((current.here (n:=9) (by omega) h e).real _).add
        ((shortFixed.here (n:=9) (by omega) g f).real _)).add
        ((shortLinear.here (n:=9) (by omega) u v).real _)
    exact ((translated r (-4)).real _).off (by omega) (by omega)
  · exact fun _ _ _ _ => Commute.zero_right _

theorem current_sum (hn : 9 ≤ N) :
    (shift N).S (current.op N 0) = (122880000:ℝ) • totalV N -
      (204800000:ℝ) • H N 0 + (122880000:ℝ) • D (H N 0) -
      (9311813*(N:ℝ)) • (1:Register N) := by
  rw [current,op,Shift.S_add,op,Shift.S_add,Formula.scalar,Formula.scalar,op,Shift.S_add,Formula.scalar,op,
    Shift.S_add,Formula.scalar,total_balance,op,S_one,linear_eq,Shift.S_sub,Shift.S_real,
    S_one,total_fixed,mixed_fixed hn,show (shift N).S (V N) = totalV N from rfl]
  push_cast
  module

theorem packet_sum (hn : 9 ≤ N) {s : ℝ} (hs : s ∈ Icc 0 (1/620)) :
    (shift N).S (packet N s) = (10/9:ℝ) •
      ((1+5/3*s) • (totalV N + D (H N s)) +
       ((-5/3:ℝ) • H N s + ((-9311813/122880000+5/3*s^2/2)*N) • (1:Register N))) := by
  rw [packet,if_pos hn,clip,abs_of_nonneg hs.1,min_eq_right hs.2,Shift.S_real,
    Shift.S_t,raw,Shift.S_add,Shift.S_add,Shift.S_real,Shift.S_real,Shift.S_real,
    current_sum hn,mixed_fixed hn,mixed_linear hn,H_form s,D_add,D_add,D_scale,
    D_scale,D_one,smul_zero]
  module

end Feed
end Rotor
end
end Theory.KitaevStrict.JW.Stages
