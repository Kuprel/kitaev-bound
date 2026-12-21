import Kitaev.Upper.EndTerms

/-!
A cut remains admissible when only two sites separate the ends.
The short pieces outside the cut commute with the inside observable.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Half
variable {N : ℕ} [NeZero N] {a b : ℤ} {x : Register N} {s : ℝ}

theorem near_piece {F : ℤ → Register N} {r : ℤ}
    (hf : ∀ i j, (shift N).t i (F j) = F (i+j))
    (hf' : ∀ i, Within i (i+r) (F i)) (ef : ∀ i, EvenOp (F i))
    (hr : 1 ≤ r) (hu : r ≤ 3) (lo : a+2 ≤ b) (hi : b+2 ≤ a+N) (u : Within a b x) :
    br (piece F a (a+N)) x =
      br (piece F a (b+2-(r-1))) x + br (piece F (a-2) (b-(r-1))) x -
      br (piece F a (b-(r-1))) x := by
  let l := b+2-(r-1)
  have outside (d : ℤ) (hd : b ≤ d) (hv : d+r-1 ≤ a+N) :
      br (piece F a d) x = br (piece F a b) x := by
    have m : Within b (a+N) (piece F b d) := piece_within hf' le_rfl hv
    rw [piece_split F (b:=b) (by omega) hd,br_add',br_eq (m.right (piece_even ef _ _) u le_rfl le_rfl),add_zero]
  rw [piece_split F (b:=a-2+N) (by omega) (by omega),periodic_piece hf,
    piece_split F (a:=a-2) (b:=a) (c:=b-(r-1)) (by omega) (by omega),
    br_add' (piece F a (a-2+N)),br_add' (piece F (a-2) a),
    outside (a-2+N) (by omega) (by omega),outside l (by dsimp [l];omega) (by dsimp [l];omega)]
  abel

theorem near_pair (lo : a+2 ≤ b) (hi : b+2 ≤ a+N) (u : Within a b x) :
    br (H N s - restricted N s a b) x =
      br (restricted N s a (b+2) - restricted N s a b) x +
      br (restricted N s (a-2) b - restricted N s a b) x := by
  have t := near_piece (site_t (s:=s)) site_here site_even (by omega) (by omega) lo hi u
  have q := near_piece (bond_t (s:=s)) bond_here bond_even (by omega) (by omega) lo hi u
  have v := near_piece triple_t triple_here triple_even (by omega) (by omega) lo hi u
  norm_num only [sub_self,sub_zero,show (2:ℤ)-1=1 by norm_num,show (3:ℤ)-1=2 by norm_num] at t q v
  rw [full_split a]
  simp only [restricted,br_sub',br_add',t,q,v]
  abel

end Half

end
end Theory.KitaevStrict.JW.Stages
