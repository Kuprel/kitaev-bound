import Kitaev.Upper.Within

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped BigOperators Interval


namespace JW
variable {N : ℕ} [NeZero N] {s : ℝ} {a b : ℤ}

/-! ### Decomposition by interaction length -/

def onsite (N : ℕ) [NeZero N] (s : ℝ) (i : ℤ) :=
  (1/4+s/2+s^2/2) • (1:Register N) - (1/4+s/2) • Z N i

def bond (N : ℕ) [NeZero N] (s : ℝ) (i : ℤ) :=
  (-(1/4+s/2)) • X N i

def triple (N : ℕ) [NeZero N] (i : ℤ) :=
  (1/4:ℝ) • (Z N i * X N (i+1))

def restricted (N : ℕ) [NeZero N] (s : ℝ) (a b : ℤ) :=
  piece (onsite N s) a b + piece (bond N s) a (b-1) + piece (triple N) a (b-2)

theorem z_here (i : ℤ) : Within i (i+1) (Z N i) := by
  intro j g h e
  rcases h with rfl|rfl
  · exact B_test (e _ (by omega) (by omega)) _
  · exact C_test (e _ (by omega) (by omega)) _ _

theorem x_here (i : ℤ) : Within i (i+2) (X N i) := by
  intro j g h e
  rcases h with rfl|rfl
  · exact B_test (e _ (by omega) (by omega)) _
  · exact C_test (e _ (by omega) (by omega)) _ _

theorem site_here (i : ℤ) : Within i (i+1) (onsite N s i) := by
  intro j g h e
  exact ((Commute.one_right _).smul_right _).sub_right (((z_here i) j g h e).smul_right _)

theorem bond_here (i : ℤ) : Within i (i+2) (bond N s i) := (x_here _).real _

theorem triple_here (i : ℤ) : Within i (i+3) (triple N i) :=
  (((z_here _).mono le_rfl (by omega)).mul ((x_here _).mono (by omega) (by omega))).real _

theorem restricted_here : Within a b (restricted N s a b) :=
  ((piece_within site_here le_rfl (by omega)).add
    (piece_within bond_here le_rfl (by omega))).add (piece_within triple_here le_rfl (by omega))

theorem x_even (i : ℤ) : EvenOp (X N i) := by
  have e := (show EvenOp (X N 1) from PiX).shift (i-1)
  rwa [tX,sub_add_cancel] at e

theorem site_even (i : ℤ) : EvenOp (onsite N s i) :=
  ((Commute.one_right _).smul_right _).sub_right ((PiZ i).smul_right _)

theorem bond_even (i : ℤ) : EvenOp (bond N s i) :=
  (show Commute _ _ from x_even i).smul_right _

theorem triple_even (i : ℤ) : EvenOp (triple N i) :=
  ((PiZ i).mul_right (x_even _)).smul_right _

theorem restricted_sa (hN : 2 < N) : IsSelfAdjoint (restricted N s a b) := by
  have z (i : ℤ) : IsSelfAdjoint (onsite N s i) := by
    simp only [isSelfAdjoint_iff,onsite,star_smul,star_trivial,star_sub,star_one,Zs]
  have y (i : ℤ) : IsSelfAdjoint (bond N s i) := by
    simp only [isSelfAdjoint_iff,bond,star_smul,star_trivial,Xs]
  have v (i : ℤ) : IsSelfAdjoint (triple N i) := by
    have c : Commute (Z N i) (X N (i+1)) :=
      ZX_far (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
    rw [isSelfAdjoint_iff,triple,star_smul,star_trivial,star_mul,Xs,Zs,c.eq]
  exact ((piece_self _ z _ _).add (piece_self _ y _ _)).add (piece_self _ v _ _)

theorem z_unit (i : ℤ) : ‖Z N i‖ ≤ 1 := by
  have z : ‖star (Z N i)*Z N i‖ = ‖Z N i‖ * ‖Z N i‖ := CStarRing.norm_star_mul_self
  rw [Zs,Zsq,norm_one] at z
  nlinarith

theorem x_unit (i : ℤ) : ‖X N i‖ ≤ 1 := by
  have z : ‖star (X N i)*X N i‖ = ‖X N i‖ * ‖X N i‖ := CStarRing.norm_star_mul_self
  rw [Xs,Xsq,norm_one] at z
  nlinarith

theorem bond_small (hs : s ∈ Icc 0 (1/96)) (i : ℤ) : ‖bond N s i‖ ≤ 13/50 := by
  rw [bond,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos (by linarith [hs.1])]
  exact (mul_le_of_le_one_right (by linarith [hs.1]) (x_unit _)).trans (by linarith [hs.2])

theorem triple_small (i : ℤ) : ‖triple N i‖ ≤ 1/4 := by
  rw [triple,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  exact mul_le_of_le_one_right (by norm_num) ((normL (z_unit _) _).trans (x_unit _))

theorem site_t (i j : ℤ) : (shift N).t i (onsite N s j) = onsite N s (i+j) := by
  simp [onsite]

theorem bond_t (i j : ℤ) : (shift N).t i (bond N s j) = bond N s (i+j) := by
  simp [bond]

theorem triple_t (i j : ℤ) : (shift N).t i (triple N j) = triple N (i+j) := by
  simp [triple,add_assoc]

theorem local_split : h N s = onsite N s 0 + bond N s 1 + triple N 0 := by
  have r : (p N).e 0 = (1/2:ℝ) • (1+Z N 0) := rfl
  have u : (q N).e 1 = (1/2:ℝ) • (1+X N 1) := rfl
  rw [h,r,u,onsite,bond,triple,zero_add]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_add,add_mul,one_mul,mul_one]
  module

theorem piece_total {F : ℤ → Register N} (h : ∀ i j, (shift N).t i (F j) = F (i+j))
    (i a : ℤ) : (shift N).S (F i) = piece F a (a+N) := by
  have e : (shift N).S (F i) = (shift N).S (F a) := by
    rw [← Shift.S_t _ (a-i) (F i), h,sub_add_cancel]
  rw [e,piece,show (a+(N:ℤ)-a).toNat=N by omega,Shift.S]
  exact Finset.sum_congr rfl fun j _ => (h _ _).trans (congrArg F (add_comm _ _))

theorem full_split (a : ℤ) :
    H N s = piece (onsite N s) a (a+N) + piece (bond N s) a (a+N) +
      piece (triple N) a (a+N) := by
  rw [H,local_split,Shift.S_add,Shift.S_add,piece_total site_t _ a,
    piece_total bond_t _ a,piece_total triple_t _ a]

end JW

end
end Theory.KitaevStrict

