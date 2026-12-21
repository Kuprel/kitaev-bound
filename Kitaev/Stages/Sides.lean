import Kitaev.Upper.CutRate

/-!
# Separate estimates at the two ends of a cut

We estimate the tails of every translate, always at the origin. At a cut
of radius m the two ends are at distances m+1-i and m+1+i from a source
translated by i. We keep a separate term for the far side of the ring,
where the two estimates cease to be independent.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Side

def edge (q : ℝ) (m : ℕ) (i : ℤ) : ℝ := exp (((i:ℝ)-m-1)/(1300*q))
def fence (q : ℝ) (M : ℕ) : ℝ := edge q M 0
def spread (q : ℝ) (m : ℕ) (i : ℤ) := edge q m i + edge q m (-i)
def barrier (q : ℝ) (M : ℕ) (A B : ℝ) (m : ℕ) (i : ℤ) :=
  A*spread q m i + 2*B*fence q M
def side (q : ℝ) (M : ℕ) (A B : ℝ) (m : ℕ) (i : ℤ) :=
  A*edge q m i + 4*B*fence q M
def slopeBound (q : ℝ) (M : ℕ) (A B : ℝ) (m : ℕ) (i : ℤ) :=
  A/2*spread q m i + 4*B*fence q M

variable {N : ℕ} [NeZero N] {M m n r : ℕ} {A B q : ℝ} {i : ℤ} {x : Register N}

structure Has (q : ℝ) (M : ℕ) (x : Register N) (A B : ℝ) : Prop where
  norm : ‖x‖ ≤ A
  le : A ≤ B
  shifted : ∀ (m : ℕ), m ≤ M → ∀ i : ℤ,
    tail m ((shift N).t i x) ≤ barrier q M A B m i

theorem edge_pos (q : ℝ) (m : ℕ) (i : ℤ) : 0 < edge q m i := exp_pos _
theorem spread_pos (q : ℝ) (m : ℕ) (i : ℤ) : 0 < spread q m i :=
  add_pos (edge_pos ..) (edge_pos ..)
theorem fence_pos (q : ℝ) (M : ℕ) : 0 < fence q M := edge_pos ..

theorem outside (hq : 1/8 ≤ q) (h : m < i.natAbs) : 1 ≤ spread q m i := by
  have hp : 0 < q := by linarith
  have a (j : ℤ) (u : (m:ℤ)+1 ≤ j) : 1 ≤ edge q m j := by
    have v : (m:ℝ)+1 ≤ j := by exact_mod_cast u
    exact one_le_exp_iff.mpr (div_nonneg (by linarith) (by positivity))
  unfold spread
  rcases le_total 0 i with hi|hi
  · exact (a i (by omega)).trans (le_add_of_nonneg_right (edge_pos ..).le)
  · exact (a (-i) (by omega)).trans (le_add_of_nonneg_left (edge_pos ..).le)

theorem Has.of_off (hq : 1/8 ≤ q) (hx : Off 0 n x) (hd : ‖x‖ ≤ A) (M : ℕ) :
    Has q M x (A * (expWeight hq).w n) (A * (expWeight hq).w n) := by
  have p := (norm_nonneg _).trans hd
  have hp : 0 < q := by linarith
  have hw := (expWeight hq).lo n
  have a := hd.trans (le_mul_of_one_le_right p hw)
  refine ⟨a,le_rfl,?_⟩
  intro m hm i
  apply le_trans _ (le_add_of_nonneg_right (show 0 ≤
    2*(A*(expWeight hq).w n)*fence q M from
      mul_nonneg (mul_nonneg (by norm_num) ((norm_nonneg _).trans a)) (fence_pos ..).le))
  by_cases h : rd N i+n ≤ m
  · have b := tail_le (x:=(shift N).t i x) (interior (hx.shift i) h)
    rw [sub_self,norm_zero] at b
    exact b.trans (mul_nonneg ((norm_nonneg _).trans a) (spread_pos ..).le)
  have v (j : ℤ) (hj : (m:ℤ)+1 ≤ n+j) : 1 ≤ (expWeight hq).w n * edge q m j := by
    have hi : (m:ℝ)+1 ≤ n+j := by exact_mod_cast hj
    simp only [expWeight,edge,← exp_add,one_le_exp_iff,← add_div]
    exact div_nonneg (by linarith) (by positivity)
  have l : 1 ≤ (expWeight hq).w n * spread q m i := by
    rw [spread,mul_add]
    have := rd_abs N i
    rcases le_total 0 i with hi|hi
    · exact (v i (by omega)).trans (le_add_of_nonneg_right
        (mul_nonneg ((expWeight hq).pos _).le (edge_pos ..).le))
    exact (v (-i) (by omega)).trans (le_add_of_nonneg_left
      (mul_nonneg ((expWeight hq).pos _).le (edge_pos ..).le))
  rw [mul_assoc]
  exact (tail_norm ..).trans ((Shift.norm_t ..).le.trans (hd.trans (le_mul_of_one_le_right p l)))

theorem Has.nonneg (h : Has q M x A B) : 0 ≤ A := (norm_nonneg _).trans h.norm

theorem Has.mono (h : Has q M x A B) {C D : ℝ} (hc : A ≤ C) (hd : B ≤ D) (e : C ≤ D) :
    Has q M x C D := by
  refine ⟨h.norm.trans hc,e,?_⟩
  intro m hm i
  exact (h.shifted m hm i).trans (add_le_add
    (mul_le_mul_of_nonneg_right hc (spread_pos ..).le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (fence_pos ..).le))

theorem Has.single (h : Has q M x A B) (hq : 1/8 ≤ q) {j : ℤ} (hj : 0 ≤ j) :
    tail M ((shift N).t j x) ≤ A*edge q M j + 4*B*fence q M := by
  have hp : 0 < q := by linarith
  have hn := h.nonneg
  have t : edge q M (-j) ≤ fence q M := by
    unfold fence edge
    rw [exp_le_exp]
    push_cast
    gcongr
    exact neg_nonpos.mpr (by exact_mod_cast hj)
  have f := fence_pos q M
  apply (h.shifted _ le_rfl j).trans
  unfold barrier spread
  linarith [mul_le_mul_of_nonneg_left t hn,
    mul_le_mul_of_nonneg_right h.le f.le,mul_nonneg (hn.trans h.le) f.le]

end Side

end
end Theory.KitaevStrict.JW.Stages
