import Kitaev.Stages.CorrectedDrive
import Kitaev.Stages.AngleBlock
import Kitaev.Upper.FilterMap
import Kitaev.Upper.Site

/-!
# Adding the filtered rotation to the evolution

Since physical time evolution fixes H, its commutator commutes with
the low-frequency map. This lets the additional term use precisely
the same filter as the tangent of the path.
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

def gauged (N : ℕ) [NeZero N] (a s : ℝ) :=
  G N a s + low (scaled N a s) (angle N)

theorem gauged_cont (hn : 2 < N) (a : ℝ) : Continuous (gauged N a) :=
  (G_cont hn a).add (low_cont (scaled_cont a) (scaled_sa hn _) _)

theorem gauged_sa (hn : 2 < N) (a s : ℝ) : IsSelfAdjoint (gauged N a s) :=
  (G_sa hn _ _).add (low_sa (scaled_sa hn _ _) (angle_sa hn))

theorem gauged_norm (hn : 2 < N) (a s : ℝ) :
    ‖gauged N a s‖ ≤ ‖a‖*(‖totalV N‖*timeScale*3)+‖angle N‖ :=
  (norm_add_le ..).trans (add_le_add (G_norm hn _ _) (low_norm (scaled_sa hn _ _) _))

theorem gauged_even (hn : 2 < N) (a s : ℝ) : EvenOp (gauged N a s) :=
  (G_even hn _ _).add_right (low_comm (scaled_sa hn _ _) ((PiH hn _).smul_right _) angle_even)

theorem gauge_sum (hn : 9 ≤ N) (a s : ℝ) :
    (shift N).S (low (scaled N a s) (piece N)) =
      low (scaled N a s) (angle N) - low (scaled N a s) (Feed.angle N) := by
  have h := scaled_sa (show 2 < N by omega) a s
  rw [low_translate _ h (scaled_t _ _),piece_sum hn]
  exact map_sub (lowL h) _ _

theorem gauged_t (hn : 2 < N) (a s : ℝ) (j : ℤ) :
    (shift N).t j (gauged N a s) = gauged N a s := by
  rw [gauged,map_add,G_t hn]
  congr 1
  apply low_cov (autoL ((shift N).t j)) (scaled_sa hn _ _)
  intro t
  change (shift N).t j (evolve _ t _) = _
  rw [evolve_map,scaled_t,angle,map_smul,W_fixed]

theorem gauge_F (hn : 2 < N) (a s : ℝ) :
    Complex.I • br (H N s) (low (scaled N a s) (angle N)) =
      low (scaled N a s) (D (H N s)) := by
  let L : Register N →L[ℝ] Register N := Complex.I • bracketL (H N s)
  have h := scaled_sa hn a s
  change L (low _ _) = _
  apply low_cov L h
  intro t
  have c : Commute (H N s) (scaled N a s) := (Commute.refl _).smul_right a
  have e : adj (star (wave (scaled N a s) t)) (H N s) = H N s :=
    adj_fixed (adj_star_mem (wave_unit h _)) (by rw [wave_star h];exact wave_comm c _)
  change Complex.I • br (H N s) (evolve _ t (angle N)) = _
  rw [← angle_D,evolve,evolve,adj_c,adj_br (adj_star_mem (wave_unit h _)),e]

theorem gauged_F (hn : 2 < N) (a s : ℝ) :
    totalV N + Complex.I • br (H N s) (gauged N a s) =
      low (scaled N a s) (totalV N + D (H N s)) := by
  have h (x : Register N) : br (scaled N a s) x = a • br (H N s) x := by
    rw [scaled,br,smul_mul_assoc,mul_smul_comm,← smul_sub,br]
  have z := scaled_sa hn a s
  change _ = (lowL z) (_ + _)
  rw [map_add]
  change _ = low _ _ + low _ _
  rw [gauged,G,br_add,smul_add,gauge_F hn,br_smul,← drive_identity z (totalV N),h,add_assoc]
end Rotor

end
end Theory.KitaevStrict.JW.Stages
