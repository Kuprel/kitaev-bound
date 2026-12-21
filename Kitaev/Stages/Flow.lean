import Kitaev.Stages.CutGauge
import Kitaev.Upper.Leakage

/-!
# Starting the spectral flow in an arbitrary frame

The frame records the symmetries that are preserved under composition.
A stage starts at b, runs for time t and uses the scale a.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {u v : Register N} {a b q t : ℝ}

structure Frame (u : Register N) : Prop where
  unit : u ∈ unitary (Register N)
  fixed : ∀ j, (shift N).t j u = u
  even : EvenOp u

theorem Frame.initial : Frame (1:Register N) :=
  ⟨one_mem _,fun _ => map_one _,Commute.one_right _⟩

theorem Frame.multiply (h : Frame u) (k : Frame v) : Frame (u*v) :=
  ⟨mul_mem h.unit k.unit,fun i => by rw [map_mul,h.fixed,k.fixed],h.even.mul_right k.even⟩

theorem Frame.translate (h : Frame u) (x : Register N) :
    (shift N).S (adj u x) = adj u ((shift N).S x) := by
  rw [adj,Shift.S_mul _ _ _ h.fixed,Shift.mul_S _ _ _ (by intro i; rw [map_star,h.fixed])]
  rfl

def F (u : Register N) (s : ℝ) := adj u (H N s)
def O (u : Register N) (s : ℝ) := adj u (R N s)

theorem F_sa (hN : 2 < N) (u : Register N) (s : ℝ) : IsSelfAdjoint (F u s) :=
  adj_sa _ (Hself hN _)

theorem Frame.square_eq (h : Frame u) (hN : 2 < N) (s : ℝ) :
    F u s = (1/2:ℝ) • (O u s * O u s) := by
  rw [F,← square hN,adj_smul,adj_mul h.unit]
  rfl

theorem O_sa (hN : 2 < N) (u : Register N) (s : ℝ) : star (O u s) = O u s := by
  rw [O,adj_star,Rself hN]

theorem Frame.F_pos (h : Frame u) (hN : 2 < N) (s : ℝ) : 0 ≤ F u s := by
  rw [h.square_eq hN]
  exact smul_nonneg (by norm_num) (by simpa only [O_sa hN] using star_mul_self_nonneg (O u s))

theorem Frame.O_comm (h : Frame u) (hN : 2 < N) (s : ℝ) : Commute (O u s) (F u s) := by
  rw [h.square_eq hN]
  exact ((Commute.refl _).mul_right (Commute.refl _)).smul_right _

theorem Frame.O_parity (h : Frame u) (s : ℝ) :
    O u s * parityOp N = -(parityOp N * O u s) := by
  have e := congrArg (adj u) (PiR (N:=N) s)
  have j : ∀ x, adj u (-x) = -adj u x := by intro x; simp [adj]
  rw [j,adj_mul h.unit,adj_mul h.unit,adj_fixed h.unit h.even] at e
  exact e

def pathGen (N : ℕ) [NeZero N] (a b t : ℝ) := Rotor.gauged N a (b+t)
def skewGen (N : ℕ) [NeZero N] (a b t : ℝ) := Complex.I • pathGen N a b t
def flow (N : ℕ) [NeZero N] (a b : ℝ) := Ordered.solve (skewGen N a b)

theorem skewGen_cont (hN : 2 < N) (a b : ℝ) : Continuous (skewGen N a b) :=
  (continuous_const (y:=Complex.I)).smul ((Rotor.gauged_cont hN a).comp (continuous_const.add continuous_id))

theorem skewGen_bound (hN : 2 < N) (a b t : ℝ) :
    ‖skewGen N a b t‖ ≤ ‖a‖*(‖totalV N‖*timeScale*3)+‖Rotor.angle N‖ := by
  rw [skewGen,norm_smul,Complex.norm_I,one_mul]
  exact Rotor.gauged_norm hN _ _

theorem evolution (hN : 2 < N) (a b : ℝ) :
    Evolution (pathGen N a b) (flow N a b) := by
  have c := skewGen_cont hN a b
  have d := skewGen_bound hN a b
  apply Evolution.of_deriv (Ordered.solve_zero c d) (fun _ => Rotor.gauged_sa hN a _)
  intro s
  rw [← smul_mul_assoc]
  exact Ordered.solve_deriv c d _

theorem flow_frame (hN : 2 < N) (a b t : ℝ) : Frame (flow N a b t) := by
  have e := evolution hN a b
  refine ⟨e.unit _,fun j => ?_,e.conserved (fun _ => Rotor.gauged_even hN a _) _⟩
  exact Ordered.solve_fixed (skewGen_cont hN a b) (skewGen_bound hN a b) ((shift N).t j)
    (fun _ => by rw [skewGen,map_smul,pathGen,Rotor.gauged_t hN]) _

def cutGen (N : ℕ) [NeZero N] (a b q t : ℝ) := Rotor.cut N a q (b+t)
def cutSkew (N : ℕ) [NeZero N] (a b q t : ℝ) := Complex.I • cutGen N a b q t
def cutFlow (N : ℕ) [NeZero N] (a b q : ℝ) := Ordered.solve (cutSkew N a b q)

theorem cutEvolution (hN : 2 < N) (a b q : ℝ) :
    Evolution (cutGen N a b q) (cutFlow N a b q) := by
  have c : Continuous (cutSkew N a b q) :=
    (continuous_const (y:=Complex.I)).smul
      ((Rotor.cut_cont hN a q).comp (continuous_const.add continuous_id))
  have d (t : ℝ) : ‖cutSkew N a b q t‖ ≤ N*(‖a‖*(203/800*timeScale*64))+N*(7/20+‖Rotor.piece N‖) := by
    rw [cutSkew,norm_smul,Complex.norm_I,one_mul]
    exact Rotor.cut_norm hN _ _ _
  apply Evolution.of_deriv (Ordered.solve_zero c d) (fun _ => Rotor.cut_sa hN a q _)
  intro s
  rw [← smul_mul_assoc]
  exact Ordered.solve_deriv c d _

def along (u : Register N) (a b t : ℝ) := flow N a b t * u

theorem Frame.along_frame (h : Frame u) (hN : 2 < N) (a b t : ℝ) :
    Frame (along u a b t) := (flow_frame hN a b t).multiply h

theorem along_zero (hN : 2 < N) (u : Register N) (a b : ℝ) : along u a b 0 = u := by
  rw [along,(evolution hN a b).init,one_mul]

theorem along_cont (hN : 2 < N) (u : Register N) (a b : ℝ) :
    Continuous (along u a b) := (evolution hN a b).cont.mul continuous_const

theorem along_F_cont (hN : 2 < N) (u : Register N) (a b : ℝ) :
    Continuous (fun t => F (along u a b t) (b+t)) := by
  have c := along_cont hN u a b
  exact (c.star.mul (continuous_H.comp (continuous_const.add continuous_id))).mul c

theorem Frame.derivative (h : Frame u) (hN : 2 < N) (a b t : ℝ) :
    HasDerivAt (fun z => F (along u a b z) (b+z))
      (low (a • F (along u a b t) (b+t)) (adj (along u a b t) (totalV N + Rotor.D (H N (b+t)))) +
        ((b+t)*N) • (1:Register N)) t := by
  have e := evolution hN a b
  have d : HasDerivAt (fun z => H N (b+z))
      (totalV N + ((b+t)*N) • (1:Register N)) t := by
    simpa only [Function.comp_def,one_smul] using
      (H_deriv (N:=N) (b+t)).scomp t ((hasDerivAt_id' t).const_add b)
  have v := (((e.derivative d).const_mul (star u)).mul_const u)
  change HasDerivAt (fun z => adj u (adj (flow N a b z) (H N (b+z))))
    (adj u (adj (flow N a b t)
      (totalV N + ((b+t)*N) • (1:Register N) + Complex.I • br (H N (b+t)) (Rotor.gauged N a (b+t))))) t at v
  have k := (h.along_frame hN a b t).unit
  unfold along at k
  simp only [adj_comp] at v
  rw [add_right_comm,Rotor.gauged_F hN,adj_add,low_adj (scaled_sa hN _ _) k,
    scaled,adj_smul,adj_smul,adj_fixed k (Commute.one_left _)] at v
  exact v

end
end Theory.KitaevStrict.JW.Stages
