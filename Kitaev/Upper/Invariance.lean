import Kitaev.Upper.SpectralBlocks

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory
open scoped Interval
open Band

/-! ### Uniqueness of the transported block, without a choice of eigenvectors along the path -/

section Compression
variable {A : Type*} [CStarAlgebra A] {p E : A}

def block (p E : A) := p*E*p+(1-p)*E*(1-p)

theorem block_sa (hp : IsStarProjection p) (h : IsSelfAdjoint E) :
    IsSelfAdjoint (block p E) := by
  show star _ = _
  simp only [block,star_add,star_mul,ps hp,ps hp.one_sub,h.star_eq,mul_assoc]

theorem block_left (hp : IsStarProjection p) (E : A) : p*block p E=p*E*p := by
  simp only [block,mul_add,← mul_assoc,pm hp,
    show p*(1-p)=0 by rw [mul_sub,mul_one,pm hp,sub_self],zero_mul,add_zero]

theorem block_right (hp : IsStarProjection p) (E : A) : (1-p)*block p E=(1-p)*E*(1-p) := by
  simp only [block,mul_add,← mul_assoc,pm hp.one_sub,
    show (1-p)*p=0 by rw [sub_mul,one_mul,pm hp,sub_self],zero_mul,zero_add]

theorem block_comm (hp : IsStarProjection p) (E : A) : Commute p (block p E) := by
  show _*_=_*_
  rw [block_left hp]
  simp only [block,add_mul,mul_assoc, pm hp,show (1-p)*p=0 by rw [sub_mul,one_mul,pm hp,sub_self],
    mul_zero,add_zero]

theorem br_proj (hp : IsStarProjection p) (E : A) : ‖br p E‖ ≤ 2*‖E‖ :=
  (br_norm ..).trans (by nlinarith [mul_le_mul_of_nonneg_right (pn hp) (norm_nonneg E)])

theorem block_diff (hp : IsStarProjection p) (E : A) : ‖E-block p E‖ ≤ 2*‖br p E‖ := by
  have v : E-block p E = br p (br p E) := by
    rw [block,br,br,mul_sub p (p*E),sub_mul _ (E*p) p,← mul_assoc p p E,pm hp,
      mul_assoc E p p,pm hp]
    noncomm_ring
  rw [v]
  exact br_proj hp _

variable [PartialOrder A] [StarOrderedRing A]

theorem block_separated (hp : IsStarProjection p) (v : Separated p E) :
    Separated p (block p E) := by
  constructor
  · rw [block_left hp,mul_assoc _ p p,pm hp];exact v.small
  · rw [block_right hp,mul_assoc _ (1-p) (1-p),pm hp.one_sub];exact v.large

end Compression

section Uniqueness
variable [SpectralWeight]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p E x : Mat ι}

theorem commutator_control (hp : IsStarProjection p) (h : IsSelfAdjoint E)
    (v : Separated p E) (hx : IsSelfAdjoint x) :
    ‖br p (low E x)‖ ≤ (8 * ‖x‖ * timeScale * 64) * ‖br p E‖ := by
  have c := low_split hp (block_sa hp h) (block_separated hp v) (block_comm hp E) hx
  have e := br_proj hp (low E x-low (block p E) x)
  rw [br_sub,br_eq c,sub_zero] at e
  apply e.trans
  have a := timeScale_pos
  have k := (low_diff h (block_sa hp h) x).trans
    (mul_le_mul_of_nonneg_left (block_diff hp E) (by positivity))
  exact (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Uniqueness

namespace JW
variable {N : ℕ} [NeZero N]

def Good (N : ℕ) [NeZero N] (s : ℝ) :=
  Commute (P N) (moved N s) ∧ Separated (P N) (moved N s)

theorem stable_block (hN : 2 < N) {a b : ℝ} (hab : a ≤ b)
    (ha : Commute (P N) (moved N a)) (h : ∀ t ∈ Icc a b, Separated (P N) (moved N t)) :
    Commute (P N) (moved N b) := by
  let Y (t : ℝ) := br (P N) (moved N t)
  let d (t : ℝ) := br (P N) (low (moved N t) (tangent N t))
  let C := 8 * ‖totalV N‖ * timeScale * 64
  have hd (t : ℝ) : HasDerivAt Y (d t) t := by
    have u := moved_deriv hN t
    have k := (u.const_mul (P N)).sub (u.mul_const (P N))
    have c : br (P N) (low (moved N t) (tangent N t) + (t*N) • (1:Register N)) = d t := by
      rw [br_add,br_eq ((Commute.one_right (P N)).smul_right (t*N)),add_zero]
    rw [← c]
    exact k
  have v (t : ℝ) (ht : t ∈ Ico a b) : ‖d t‖ ≤ C * ‖Y t‖ + 0 := by
    have k := commutator_control (proj (show 1 < N by omega)) (moved_sa hN t)
      (h t ⟨ht.1,ht.2.le⟩) (adj_sa (U N t) vself)
    rw [adj_norm ((path hN).unit _)] at k
    rw [add_zero]
    exact k
  have y : ‖Y a‖ ≤ 0 := by simp [Y,br_eq ha]
  have w := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := Y) (f' := d) (K := C)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) y v b (right_mem_Icc.mpr hab)
  have e : gronwallBound 0 C 0 (b-a) = 0 := by simp [gronwallBound]
  rw [e] at w
  exact sub_eq_zero.mp (norm_le_zero_iff.mp w)

theorem good_closed (hN : 2 < N) : IsClosed {s : ℝ | Good N s} := by
  have h := moved_cont hN
  have k (p : Register N) : Continuous (fun s => p*moved N s*p) :=
    (continuous_const.mul h).mul continuous_const
  have v := (isClosed_eq ((continuous_const (y := P N)).mul h)
    (h.mul (continuous_const (y := P N)))).inter
    ((isClosed_le (k (P N)) (continuous_const (y := (gap/10000) • P N))).inter
    (isClosed_le (continuous_const (y := (100001/10000*gap) • (1-P N))) (k (1-P N))))
  convert v using 1
  ext s
  exact ⟨fun u => ⟨u.1,u.2.small,u.2.large⟩,
    fun u => ⟨u.1,⟨u.2.1,u.2.2⟩⟩⟩

end JW

end
end Theory.KitaevStrict
