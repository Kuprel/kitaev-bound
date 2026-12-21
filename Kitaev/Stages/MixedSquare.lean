import Kitaev.Stages.Midpoint

/-!
# Expansion of the centered square

Only coincident and consecutive indices survive. The two scalar parts
of their contributions share the square of the linear coefficient.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Midpoint
open Taper

variable {N : ℕ} [NeZero N] {L : ℕ}

def single (N : ℕ) [NeZero N] (c : ℝ) :=
  (1/4+c^2/2) • (1:Register N) - (c/2) • (Z N 0 + X N 0)

def link (N : ℕ) [NeZero N] (c : ℝ) :=
  (1/2:ℝ) • (Z N 0 * X N 1) - (c/2) • (Z N 0 + X N 1) + (c^2/2) • (1:Register N)

theorem cell (c : ℝ) :
    a N (c-1/2) 0 = c • (1:Register N) - (1/2:ℝ) • Z N 0 := by
  change 1-plusP (Z N 0)+(c-1/2) • (1:Register N) = _
  rw [plusP];module

theorem single_eq (hn : 1 < N) (c : ℝ) :
    mixed N c 0 * mixed N c 0 = single N c := by
  have e : ac (B N 0) (B N 1) = 0 := bb (mod_ne (by omega) (by omega))
  have k : ac (B N 1) (B N 0) = 0 := (flip _ _).trans e
  have v := expand (r N (c-1/2) 0) (B N 0-B N 1)
    (r N (c-1/2) 0) (B N 0-B N 1) (c/2)
  rw [subR,subL,subR,subL,subL,flip (B N 0) (r N _ 0),flip (B N 1) (r N _ 0),
    br_left hn,show (1:ℤ) = 0+1 by decide,br_right hn,zero_add,cell,e,k] at v
  rw [ac,ac,r_sq hn,ac,Bsq,ac,Bsq,
    show (p N).e 0=(1/2:ℝ) • (1+Z N 0) from rfl] at v
  apply smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [mixed,zero_add,two_smul,v,single]
  module

theorem link_eq (hn : 2 < N) (c : ℝ) :
    ac (mixed N c 0) (mixed N c 1) = link N c := by
  have s : ac (r N (c-1/2) 0) (r N (c-1/2) 1) = -(a N (c-1/2) 0 * X N 1) :=
    r_next hn _
  have ij : ¬ Int.ModEq N (0:ℤ) 1 := mod_ne (by omega) (by omega)
  have ik : ¬ Int.ModEq N (0:ℤ) (1+1) := mod_ne (by omega) (by omega)
  have jk : ¬ Int.ModEq N (1:ℤ) (1+1) := mod_ne (by omega) (by omega)
  have p : ac (r N (c-1/2) 0) (B N 1) = (2:ℝ) • a N (c-1/2) 0 := by
    simpa only [zero_add] using br_right (show 1 < N by omega) (c-1/2) 0
  rw [mixed,mixed,zero_add,expand,s,subR,subL,subR,subL,subL,p,
    br_far (ik ∘ Int.ModEq.symm) (by rw [zero_add];exact jk ∘ Int.ModEq.symm),
    flip (B N 0) (r N _ 1),flip (B N 1) (r N _ 1),br_far ij ik,br_left (by omega),
    cell,bb ij,bb ik,bb jk,ac,Bsq,link,sub_mul,smul_mul_assoc,one_mul,smul_mul_assoc]
  module

def test (N : ℕ) [NeZero N] (c : ℝ) (L : ℕ) :=
  blend L (diagWt L) (single N c) + blend L (pairWt L) (link N c)

theorem test_eq (hN : 2 < N) (hL : L < N) (c : ℝ) :
    let u := Taper.block (w L) (fun i => mixed N c i) L
    u*u = test N c L := by
  let R := fun i : ℕ => mixed N c i
  have p (i j : ℕ) (v : i+1 < j) (u : j < L) : R i*R j + R j*R i = 0 :=
    apart c (by omega) (by omega)
  have t : (∑ i ∈ Finset.range (L-1), pair (w L) R i) = ∑ i ∈ Finset.range L, pair (w L) R i := by
    cases L with
    | zero => rfl
    | succ k => rw [Finset.sum_range_succ _ k]; simp [pair,end_zero]
  dsimp only
  rw [Taper.expand p,t,test,blend,blend,← single_eq (by omega),← link_eq hN]
  simp only [Taper.diagonal,diagWt,R,map_mul,moved,add_zero,pair,pairWt,map_add,Nat.cast_succ,ac]

theorem pos (hN : 2 < N) (hL : L < N) (c : ℝ) : 0 ≤ test N c L := by
  let u := Taper.block (w L) (fun i => mixed N c i) L
  have e : star u = u := by simp [u,Taper.block,star_sum,symm (show 1 < N by omega)]
  exact (star_mul_self_nonneg u).trans_eq ((congrArg (· * u) e).trans (test_eq hN hL c))

end Midpoint

end
end Theory.KitaevStrict.JW.Stages
