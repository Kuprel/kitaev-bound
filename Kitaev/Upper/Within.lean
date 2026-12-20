import Kitaev.Upper.Wave

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval



/-! ### Spatial support on oriented intervals of a periodic chain -/

namespace JW
variable {N : ℕ} [NeZero N] {x y : Register N} {a b c d : ℤ}

def Within (a b : ℤ) (x : Register N) : Prop :=
  ∀ i g, Site N i g → (∀ j : ℤ, a ≤ j → j < b → ¬Int.ModEq N i j) → Commute g x

theorem Within.mono (hx : Within a b x) (l : c ≤ a) (r : b ≤ d) : Within c d x :=
  fun i g h e => hx i g h (fun j u v => e j (l.trans u) (v.trans_le r))

theorem Within.add (hx : Within a b x) (hy : Within a b y) : Within a b (x+y) :=
  fun i g h e => (hx i g h e).add_right (hy i g h e)

theorem Within.mul (hx : Within a b x) (hy : Within a b y) : Within a b (x*y) :=
  fun i g h e => (hx i g h e).mul_right (hy i g h e)

theorem Within.real (hx : Within a b x) (z : ℝ) : Within a b (z • x) :=
  fun i g h e => (hx i g h e).smul_right _

theorem Within.one : Within a b (1 : Register N) := fun _ _ _ _ => Commute.one_right _

theorem Within.flow (hx : Within a b x) (hy : Within a b y) (h : IsSelfAdjoint x) (t : ℝ) :
    Within a b (evolve x t y) := fun i g v e => evolve_comm h (hx i g v e) (hy i g v e) t

theorem Within.right (hy : Within c d y) (e : EvenOp y) (hx : Within a b x)
    (h : b ≤ c) (u : d ≤ a+N) : Commute y x := by
  apply commute_of_even e
  intro i g hg
  by_cases k : ∀ j : ℤ, c ≤ j → j < d → ¬Int.ModEq N i j
  · exact Or.inl (hy i g hg k)
  push Not at k
  obtain ⟨j,hj,hk,he⟩ := k
  exact Or.inr (hx i g hg fun l hl ht v => mod_ne (by omega : l < j) (by omega) (v.symm.trans he))

theorem Within.left (hy : Within c d y) (e : EvenOp y) (hx : Within a b x)
    (h : d ≤ a) (u : b ≤ c+N) : Commute y x := by
  apply commute_of_even e
  intro i g hg
  by_cases k : ∀ j : ℤ, c ≤ j → j < d → ¬Int.ModEq N i j
  · exact Or.inl (hy i g hg k)
  push Not at k
  obtain ⟨j,hj,hk,he⟩ := k
  exact Or.inr (hx i g hg fun l hl ht v => mod_ne (by omega : j < l) (by omega) (he.symm.trans v))

theorem Within.off {m : ℕ} (hx : Within a b x) (l : -(m:ℤ) ≤ a) (r : b ≤ m+1) :
    Off 0 m x := by
  intro i g h e
  rw [zero_sub,rd_neg] at e
  exact hx i g h fun j u v k => (not_le_of_gt e) ((rd_le k).trans (by omega))

theorem Off.base (hx : Off 0 2 x) : Within (-2) 3 x := by
  intro i g h e
  apply hx i g h
  rw [zero_sub,rd_neg]
  obtain ⟨j,hj,v⟩ := rd_repr N i
  by_contra! k
  exact e j (by omega) (by omega) hj

def piece (F : ℤ → Register N) (a b : ℤ) :=
  ∑ i ∈ Finset.range (b-a).toNat, F (a+i)

theorem piece_split {a b c : ℤ} (F : ℤ → Register N) (h : a ≤ b) (k : b ≤ c) :
    piece F a c = piece F a b + piece F b c := by
  unfold piece
  rw [show (c-a).toNat=(b-a).toNat+(c-b).toNat by omega,Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ => congrArg F (by omega)

theorem piece_one {a b : ℤ} (F : ℤ → Register N) (h : b=a+1) : piece F a b = F a := by
  rw [piece,show (b-a).toNat=1 by omega]
  simp

theorem piece_self (F : ℤ → Register N) (hf : ∀ i, IsSelfAdjoint (F i)) (a b : ℤ) :
    IsSelfAdjoint (piece F a b) := by
  rw [isSelfAdjoint_iff,piece,star_sum]
  exact Finset.sum_congr rfl fun _ _ => (hf _).star_eq

theorem piece_within {F : ℤ → Register N} {r : ℤ} (hf : ∀ i, Within i (i+r) (F i))
    (l : c ≤ a) (u : b+r-1 ≤ d) : Within c d (piece F a b) := by
  intro i g h e
  apply Commute.sum_right
  intro j hj
  have := Finset.mem_range.mp hj
  exact ((hf _).mono (by omega : c ≤ a+j) (by omega : a+(j:ℤ)+r ≤ d)) i g h e

theorem piece_even {F : ℤ → Register N} (hf : ∀ i, EvenOp (F i)) (a b : ℤ) :
    EvenOp (piece F a b) := Commute.sum_right _ _ _ fun _ _ => hf _

end JW

end
end Theory.KitaevStrict

