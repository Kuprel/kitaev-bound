import Kitaev.Stages.PatchSquare
import Kitaev.Stages.Centered

/-!
# Transporting a corrected density

The additional four sites are included in the initial radius of each
block. Centering and rescaling put the operator in the norm ball of
the spatial estimate.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

open Rotor
variable {N R m : ℕ} [NeZero N] {u : Register N} {p : Ends N}
  {a b J K U V r k : ℝ} {B : TaperBlock}

theorem Reachable.patch_tail (h : Reachable u a b J K U V R (B.half+4))
    (hp : p.Valid) (hn : size B < N) (hm : R ≤ m) (w : Allowed b r k) :
    tail (m-1) (adj u (low (scaled N a b) (patch p B b r k))) ≤
      13/10^13*(R:ℝ)^8/(m:ℝ)^8 := by
  obtain ⟨q,hq,eq⟩ := radius_factor h.small hm
  have hn' : 9 ≤ N := by have := size_min B; omega
  let z := patch p B b r k
  let y := centered z (106/100-2*penalty B)
  have hy : Off 0 (B.half+4+2) ((100/103:ℝ) • y) :=
    fun i g hg hi => (centered_off (patch_off hp hn' w B) (106/100-2*penalty B) i g hg hi).smul_right _
  have nz := guarded_bound hp hn w
  have ny : ‖(100/103:ℝ) • y‖ ≤ 103/100 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    have e : y = centered (guarded p B b r k) (106/100) := by
      unfold y z guarded centered
      module
    rw [e]
    linarith [centered_norm (guarded_pos hp hn w) nz]
  have t := h.block_filtered (by omega) hq eq hy ny
  change tail _ (adj u ((lowL (scaled_sa (by omega) a b)) _)) ≤ _ at t
  rw [map_smul,adj_smul,tail_smul (by norm_num : (0:ℝ) ≤ 100/103)] at t
  rw [← radius_power h.small eq]
  change tail _ (adj u ((lowL (scaled_sa (by omega) a b)) z)) ≤ _
  have p1 : lowL (scaled_sa (show 2 < N by omega) a b) (1:Register N) = 1 :=
    low_fixed (scaled_sa (by omega) a b) (Commute.one_left _)
  have py : lowL (scaled_sa (show 2 < N by omega) a b) y =
      centered (lowL (scaled_sa (show 2 < N by omega) a b) z) (106/100-2*penalty B) := by
    rw [show y = centered z (106/100-2*penalty B) from rfl,centered,map_sub,map_smul,map_smul,p1,centered]
  rw [py,adj_centered h.unit,tail_centered] at t
  have hq' : 0 < q := by linarith
  field_simp at t ⊢
  linarith

end
end Theory.KitaevStrict.JW.Stages
