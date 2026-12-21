import Kitaev.Stages.Half

/-!
# Estimates for the terms at intermediate cuts

The scalar part of an onsite term drops out of the commutator.
An extra bond at the end of a partial interval still commutes
with the next bond and with the separated triple.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

variable {N : ℕ} [NeZero N] {i j : ℤ}

def term (N : ℕ) [NeZero N] (i : ℤ) := Z N i * X N (i+1)

theorem term_sq (hn : 2 < N) (i : ℤ) : term N i * term N i = 1 := by
  have e : Commute (Z N i) (X N (i+1)) :=
    ZX_far (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
  rw [term,mul_assoc,← mul_assoc (X N (i+1)),← e.eq,mul_assoc,Xsq,mul_one,Zsq]

theorem term_anti (hn : 4 < N) (h : j = i+1 ∨ j = i+2) :
    term N i * term N j = -(term N j * term N i) := by
  have a : Commute (Z N i) (X N (j+1)) :=
    ZX_far (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))
  have b : X N (i+1) * Z N j = -(Z N j * X N (i+1)) := by
    rcases h with rfl|rfl
    · exact XZ_same (by omega)
    rw [show i+2=i+1+1 by omega,ZX_right (by omega),neg_neg]
  have c : Commute (X N (i+1)) (X N (j+1)) := tt_comm ..
  have d : Commute (Z N i) (Z N j) := tt_comm ..
  rw [term,term,mul_assoc,← mul_assoc (X N (i+1)),b,neg_mul,mul_neg,
    mul_assoc (Z N j),c.eq,← mul_assoc, d.eq,mul_assoc (Z N j),
    ← mul_assoc (Z N i),a.eq,mul_assoc,← mul_assoc (Z N j)]

namespace Half
variable {N : ℕ} [NeZero N] {s D : ℝ} {a b : ℤ} {x y z : Register N} {m : ℕ}

theorem region {w : ℕ} (hx : Off 0 (w+2) x) : Within (-(w:ℤ)-2) ((w:ℤ)+3) x := by
  intro i g h e
  apply hx i g h
  rw [zero_sub,rd_neg]
  obtain ⟨j,hj,v⟩ := rd_repr N i
  by_contra! k
  exact e j (by omega) (by omega) hj

theorem sa_site (i : ℤ) : IsSelfAdjoint (onsite N s i) := by
  simp only [isSelfAdjoint_iff,onsite,star_smul,star_trivial,star_sub,star_one,Zs]

theorem sa_bond (i : ℤ) : IsSelfAdjoint (bond N s i) := by
  simp only [isSelfAdjoint_iff,bond,star_smul,star_trivial,Xs]

theorem bb (i j : ℤ) : Commute (bond N s i) (bond N s j) :=
  ((show Commute (X N i) (X N j) from tt_comm ..).smul_left _).smul_right _

theorem tb {i j : ℤ} (h : i < j) (k : j+1 < i+N) :
    Commute (triple N i) (bond N s j) := by
  have c : Commute (Z N i) (X N j) :=
    ZX_far (mod_ne h (by omega)) (mod_ne (by omega) (by omega))
  exact ((c.mul_left (show Commute (X N (i+1)) (X N j) from tt_comm ..)).smul_left _).smul_right _

theorem site_close (hs : s ∈ Icc 0 (1/640)) {i : ℤ} (hz : Commute (onsite N s i) z) :
    ‖br (onsite N s i) y‖ ≤ 321/640*‖z-y‖ := by
  let Q := (1/4+s/2) • Z N i
  have e (w : Register N) : br (onsite N s i) w = -br Q w := by
    rw [onsite,br_sub',br_eq ((Commute.one_left _).smul_left _),zero_sub]
  have h := br_eq hz
  rw [e,neg_eq_zero] at h
  have k : Commute Q z := sub_eq_zero.mp h
  have b : ‖Q‖ ≤ 321/1280 := by
    unfold Q
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [hs.1])]
    exact (mul_le_of_le_one_right (by linarith [hs.1]) (z_unit _)).trans (by linarith [hs.2])
  rw [e,norm_neg]
  exact (br_close k).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem bond_close (hs : s ∈ Icc 0 (1/640)) {i : ℤ} (hz : Commute (bond N s i) z) :
    ‖br (bond N s i) y‖ ≤ 321/640*‖z-y‖ := by
  have b : ‖bond N s i‖ ≤ 321/1280 := by
    rw [bond,norm_smul,norm_neg,Real.norm_eq_abs,abs_of_pos (by linarith [hs.1])]
    exact (mul_le_of_le_one_right (by linarith [hs.1]) (x_unit _)).trans (by linarith [hs.2])
  exact (br_close hz).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem triple_close {i : ℤ} (hz : Commute (triple N i) z) :
    ‖br (triple N i) y‖ ≤ 1/2*‖z-y‖ :=
  (br_close hz).trans (mul_le_mul_of_nonneg_right
    (by linarith [triple_small (N:=N) i]) (norm_nonneg _))

theorem adjacent_norm (hN : 4 < N) (h : j = i+1 ∨ i = j+1)
    {p q d : ℝ} (hd : 0 ≤ d) (hk : p^2+q^2 ≤ 4*d^2) :
    2*‖p • triple N i + q • triple N j‖ ≤ d := by
  have a (k : ℤ) : IsSelfAdjoint (triple N k) := by
    have e : Commute (X N (k+1)) (Z N k) :=
      (ZX_far (mod_ne (by omega) (by omega)) (mod_ne (by omega) (by omega))).symm
    rw [isSelfAdjoint_iff,triple,star_smul,star_trivial,star_mul,Xs,Zs,e.eq]
  let r := p • triple N i + q • triple N j
  have u : IsSelfAdjoint r := ((IsSelfAdjoint.all _).smul (a i)).add ((IsSelfAdjoint.all _).smul (a j))
  have b : term N i * term N j = -(term N j * term N i) := by
    rcases h with h|h
    · exact term_anti hN (Or.inl h)
    · rw [term_anti hN (Or.inl h),neg_neg]
  have e : star r*r = ((p^2+q^2)/16) • (1:Register N) := by
    rw [u.star_eq]
    change (p • ((1/4:ℝ) • term N i) + q • ((1/4:ℝ) • term N j)) *
      (p • ((1/4:ℝ) • term N i) + q • ((1/4:ℝ) • term N j)) = _
    simp only [add_mul,mul_add,smul_smul,smul_mul_smul_comm,b,term_sq (by omega : 2 < N)]
    module
  have z := CStarRing.norm_star_mul_self (x:=r)
  rw [e,norm_smul,norm_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at z
  change 2*‖r‖ ≤ _
  nlinarith [norm_nonneg r]

/-- Split both triples between the two comparisons. Anticommutation
gives a Euclidean norm on each of the two pairs of coefficients. -/
theorem paired (hN : 4 < N) (h : j = i+1 ∨ i = j+1) {u v w : Register N}
    (c : Commute (triple N i) u) (c' : Commute (triple N j) u) (e : Commute (triple N j) v) :
    ‖br (triple N i) w + br (triple N j) w‖ ≤
      42352/100000*‖u-w‖ + 113/1000*‖u-v‖ + 347/1000*‖v-w‖ := by
  let A := (387/500:ℝ) • triple N i + (172/500:ℝ) • triple N j
  let B := (113/500:ℝ) • triple N i + (328/500:ℝ) • triple N j
  have p : br (triple N i) w + br (triple N j) w =
      (br A w + (113/500:ℝ) • br (triple N i) v) - br B (v-w) := by
    unfold A B
    rw [br_sub,br_add',br_add',br_add']
    have q := e.eq
    simp only [br,smul_mul_assoc,mul_smul_comm,q]
    module
  have z : ‖br B (v-w)‖ ≤ 347/1000*‖v-w‖ :=
    (br_norm ..).trans (mul_le_mul_of_nonneg_right
      (adjacent_norm hN h (by norm_num) (by norm_num)) (norm_nonneg _))
  have a : ‖br A w‖ ≤ 42352/100000*‖u-w‖ :=
    (br_close ((c.smul_left _).add_left (c'.smul_left _))).trans (mul_le_mul_of_nonneg_right
      (adjacent_norm hN h (by norm_num) (by norm_num)) (norm_nonneg _))
  rw [p]
  apply (norm_sub_le ..).trans
  apply add_le_add _ z
  apply (norm_add_le ..).trans
  apply add_le_add a
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<113/500)]
  linarith only [triple_close (y:=v) c]

end Half

end
end Theory.KitaevStrict.JW.Stages
