import Kitaev.Stages.Filtered
import Kitaev.Stages.MixedBounds

/-!
# A centered source of variable length

The centered linear term allows a smaller scalar correction.
Each step selects its own block length to balance the boundary
correction against the cost of enlarging the support.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

open Taper
variable {N : ℕ} [NeZero N] {u x : Register N} {a b q v J K U V : ℝ} {m R L : ℕ}

structure TaperBlock where
  half : ℕ
  lo : 400 ≤ half
  hi : half ≤ 22000

def size (B : TaperBlock) := 2*B.half
def penalty (B : TaperBlock) := (5/16)/(size B:ℝ)^2

variable {B : TaperBlock}

theorem size_lb (B : TaperBlock) : 2 ≤ size B := by unfold size;have := B.lo;omega
theorem size_min (B : TaperBlock) : 800 ≤ size B := by unfold size;have := B.lo;omega

theorem local_below (hN : size B < N) (hs : v ∈ Icc 0 (1/96)) :
    (-penalty B) • (1:Register N) ≤ Midpoint.density N v (size B) := by
  have a := (Midpoint.budget (size_min B) hs).2
  have t := Midpoint.pos ((size_lb B).trans_lt hN) hN (Midpoint.tilt (size B) v)
  rw [Midpoint.density,neg_smul,le_sub_iff_add_le,neg_add_eq_sub,← sub_smul]
  exact (smul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) zero_le_one).trans
    (smul_nonneg (by have := (bounds (size_lb B)).1;positivity) t)

def source (N : ℕ) [NeZero N] (B : TaperBlock) (v : ℝ) :=
  (shift N).t (-(B.half:ℤ)) (Midpoint.density N v (size B))

theorem scaled_below (hN : 2 < N) {d : ℝ} (hx : d • (1:Register N) ≤ x)
    (a b : ℝ) : d • (1:Register N) ≤ low (scaled N a b) x := by
  let y := d • (1:Register N)
  have h := scaled_sa (by omega) a b
  have e (t : ℝ) : y ≤ evolve (scaled N a b) t x := by
    have p : adj (star (wave (scaled N a b) t)) y = y := by
      rw [adj_fixed (adj_star_mem (wave_unit h t)) ((Commute.one_left _).smul_left _)]
    rw [← p]
    exact star_left_conjugate_le_conjugate hx _
  have k := integral_mono (f_int.smul_const y) (low_int h x)
    (fun t => smul_le_smul_of_nonneg_left (e _) (f_nn t))
  rw [integral_smul_const,f_total,one_smul] at k
  exact k

end
end Theory.KitaevStrict.JW.Stages
