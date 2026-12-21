import Kitaev.Stages.Profile
import Kitaev.Stages.CurrentPath
import Kitaev.Upper.Centered
import Kitaev.Upper.Shells

/-!
# Exact recombination of the corrected generator

The added commutator in the driving term gives the filtered auxiliary
angle minus the unfiltered one. The remaining terms commute with the
Hamiltonian and disappear under the drive.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {a q l s D : ℝ} {m : ℕ} {x : Register N}

def scaled (N : ℕ) [NeZero N] (a s : ℝ) := a • H N s

theorem scaled_sa (hN : 2 < N) (a s : ℝ) : IsSelfAdjoint (scaled N a s) :=
  (IsSelfAdjoint.all _).smul (Hself hN _)

theorem scaled_t (a s : ℝ) (j : ℤ) : (shift N).t j (scaled N a s) = scaled N a s := by
  rw [scaled,Shift.t_real,H,Shift.t_S]

theorem scaled_cont (a : ℝ) : Continuous (scaled N a) :=
  (continuous_const (y:=a)).smul continuous_H

def G (N : ℕ) [NeZero N] (a s : ℝ) := a • drive (scaled N a s) (totalV N)

theorem G_cont (hN : 2 < N) (a : ℝ) : Continuous (G N a) :=
  (continuous_const (y:=a)).smul (drive_cont (scaled_cont a) (scaled_sa hN a) _)

theorem G_sa (hN : 2 < N) (a s : ℝ) : IsSelfAdjoint (G N a s) :=
  (IsSelfAdjoint.all _).smul (drive_sa (scaled_sa hN a _) vself)

theorem G_norm (hN : 2 < N) (a s : ℝ) :
    ‖G N a s‖ ≤ ‖a‖*(‖totalV N‖*timeScale*3) := by
  rw [G,norm_smul]
  exact mul_le_mul_of_nonneg_left (drive_tight (scaled_sa hN _ _) _) (norm_nonneg _)

theorem G_sum (hN : 2 < N) (a s : ℝ) :
    G N a s = (shift N).S (a • drive (scaled N a s) (V N)) := by
  rw [Shift.S_real,drive_translate _ (scaled_sa hN _ _) (scaled_t _ _)]
  rfl

theorem G_t (hN : 2 < N) (a s : ℝ) (j : ℤ) : (shift N).t j (G N a s) = G N a s := by
  rw [G_sum hN,Shift.t_S]

theorem G_even (hN : 2 < N) (a s : ℝ) : EvenOp (G N a s) := by
  rw [G_sum hN,Shift.S]
  have h : EvenOp (drive (scaled N a s) (V N)) :=
    drive_comm (scaled_sa hN _ _) ((PiH hN s).smul_right _) PiV
  apply Commute.sum_right
  exact fun j _ => EvenOp.shift (h.smul_right a) j

open Rotor

def grouped (N : ℕ) [NeZero N] (a s : ℝ) :=
  (1+5/3*s)⁻¹ • drive (scaled N a s) (Feed.packet N s)

def carrier (N : ℕ) [NeZero N] (a s : ℝ) :=
  (shift N).S (a • grouped N a s)

theorem drive_angle (hN : 2 < N) (a s : ℝ) :
    a • drive (scaled N a s) (Feed.D (H N s)) =
      low (scaled N a s) (Feed.angle N) - Feed.angle N := by
  have h := scaled_sa hN a s
  let L : Register N →L[ℝ] Register N := Complex.I • bracketL (H N s)
  have v : L (drive (scaled N a s) (Feed.angle N)) = drive (scaled N a s) (Feed.D (H N s)) := by
    apply drive_cov L h
    intro t
    have c : Commute (H N s) (scaled N a s) := (Commute.refl _).smul_right a
    have e : adj (star (wave (scaled N a s) t)) (H N s) = H N s :=
      adj_fixed (adj_star_mem (wave_unit h _)) (by rw [wave_star h];exact wave_comm c _)
    change Complex.I • br (H N s) (evolve _ t (Feed.angle N)) = _
    rw [← Feed.angle_D,evolve,evolve,adj_c,adj_br (adj_star_mem (wave_unit h _)),e]
  change Complex.I • br (H N s) (drive (scaled N a s) (Feed.angle N)) = _ at v
  have b (x : Register N) : br (scaled N a s) x = a • br (H N s) x := by
    rw [scaled,br,smul_mul_assoc,mul_smul_comm,← smul_sub,br]
  rw [← drive_identity h,b,smul_comm Complex.I a,v,add_sub_cancel_left]

theorem carrier_eq (hn : 9 ≤ N) (hs : s ∈ Icc 0 (1/620)) (a : ℝ) :
    (9/10:ℝ) • carrier N a s =
      G N a s + (low (scaled N a s) (Feed.angle N) - Feed.angle N) := by
  let Y := (-5/3:ℝ) • H N s + ((-9311813/122880000+5/3*s^2/2)*N) • (1:Register N)
  have cy : Commute Y (scaled N a s) :=
    (((Commute.refl _).smul_left _).add_left ((Commute.one_left _).smul_left _)).smul_right _
  have k := scaled_sa (show 2 < N by omega) a s
  have t : 1+5/3*s ≠ 0 := by linarith [hs.1]
  rw [carrier,grouped,Shift.S_real,Shift.S_real,drive_translate _ k (scaled_t _ _),
    Feed.packet_sum hn hs,drive_real,drive_add k,drive_zero_comm k cy,add_zero,drive_real,
    smul_comm (10/9:ℝ) (1+5/3*s),inv_smul_smul₀ t,smul_comm a (10/9:ℝ),smul_smul,
    show (9/10:ℝ)*(10/9) = 1 by norm_num,one_smul,drive_add k,smul_add,
    drive_angle (by omega),G]

theorem packet_window (a t : ℝ) :
    Continuous fun s => window (scaled N a s) (Feed.packet N s) t := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun s u => evolve (scaled N a s) u (Feed.packet N s)) _ continuous_const
  let +nondep : NormedAlgebra ℚ (Register N) := NormedAlgebra.restrictScalars ℚ ℂ _
  have g : Continuous fun z : ℝ × ℝ => wave (scaled N a z.1) z.2 :=
    NormedSpace.exp_continuous.comp
      (continuous_snd.smul ((continuous_const (y:=Complex.I)).smul ((scaled_cont (N:=N) a).comp continuous_fst)))
  exact (g.star.star.mul ((Feed.packet_cont N).comp continuous_fst)).mul g.star

end
end Theory.KitaevStrict.JW.Stages
