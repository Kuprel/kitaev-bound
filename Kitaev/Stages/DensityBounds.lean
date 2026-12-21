import Kitaev.Stages.LocalSquare
import Kitaev.Stages.Overlaps
import Kitaev.Stages.Interpolation

/-!
# Commutators of the local source

All estimates are uniform in the length of the taper. They are applied
before summing over translations.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section
namespace Rotor
variable {N : ℕ} [NeZero N]

variable {v : ℝ} {B : TaperBlock}

theorem V_here : Within 0 3 (V N) := by
  intro i g hg hi
  exact V_comm ((z_here _).mono le_rfl (by omega) i g hg hi)
    ((x_here _).mono (by omega) (by omega) i g hg hi)

theorem h0_nn (hN : 2 < N) : 0 ≤ h N 0 := by
  rw [h_0]
  exact (system (show 1 < N by omega)).h0_pos hN 0

theorem h0_bound : ‖h N 0‖ ≤ 1 := by
  rw [h_0]
  exact (norm_mul_le ..).trans ((mul_le_mul (pn ((p N).proj _).one_sub)
    (pn ((q N).proj _).one_sub) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem DV_bound (hN : 5 ≤ N) : ‖D (V N)‖ ≤ 5/4 := by
  have h : V N = (1/2:ℝ) • ((1:Register N)-Z N 0-X N 1) := by
    rw [V,show (p N).e 0=(1/2:ℝ) • (1+Z N 0) from rfl,
      show (q N).e 1=(1/2:ℝ) • (1+X N 1) from rfl]
    module
  have u := D_size (a:=0) (n:=1) (by decide) (x:=Z N 0) (by simpa using z_here 0) (by omega)
  have v := D_size (a:=1) (n:=2) (by decide) (x:=X N 1) (by simpa using x_here 1) (by omega)
  norm_num at u v
  rw [h,D_scale,D_sub,D_sub,D_one,zero_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (by norm_num : (0:ℝ) ≤ 1/2)).trans
  rw [norm_neg]
  linarith only [u,v,z_unit (N:=N) 0,x_unit (N:=N) 1]

theorem DV_off (hN : 5 ≤ N) : Off 0 6 (D (V N)) :=
  (D_here (a:=0) (n:=3) (by decide) (x:=V N)
    (by norm_num;exact V_here) hN).off (by omega) (by omega)

theorem source_sa (hN : size B < N) (v : ℝ) : IsSelfAdjoint (source N B v) :=
  (Midpoint.sa ((size_lb B).trans_lt hN) hN _).map _

theorem source_lower (hN : size B < N) (hv : v ∈ Icc 0 (1/96)) :
    (-penalty B) • (1:Register N) ≤ source N B v := by
  have t := (shift N).t_mono (-(B.half:ℤ)) (local_below hN hv)
  rwa [Shift.t_real,map_one] at t

theorem source_sum (v : ℝ) (B : TaperBlock) : (shift N).S (source N B v) = H N v := by
  rw [source,Shift.S_t,Midpoint.total (size_lb B)]

theorem once (hN : 9 ≤ N) (hv : v ∈ Icc 0 (1/96)) (B : TaperBlock) :
    ‖D (source N B v)‖ ≤ 19/10 := by
  rw [source,← D_shift,Shift.norm_t]
  apply le_trans (Midpoint.narrow_estimate (F:=DL N) (size_min B) hv
    (by norm_num : (0:ℝ) ≤ 11/6) ?_) (by norm_num)
  intro y hy ny i _
  change ‖D ((shift N).t i y)‖ ≤ _
  rw [← D_shift,Shift.norm_t]
  have u := D_size (a:=0) (n:=3) (by decide) (x:=y) (by norm_num;exact hy) (by omega)
  norm_num at u
  linarith

theorem twice (hN : 9 ≤ N) (hv : v ∈ Icc 0 (1/96)) (B : TaperBlock) :
    ‖D (D (source N B v))‖ ≤ 5 := by
  rw [source,← D_shift,← D_shift,Shift.norm_t]
  apply le_trans (Midpoint.narrow_estimate (F:=(DL N).comp (DL N)) (size_min B) hv
    (by norm_num : (0:ℝ) ≤ 46/10) ?_) (by norm_num)
  intro y hy ny i _
  change ‖D (D ((shift N).t i y))‖ ≤ _
  rw [← D_shift,← D_shift,Shift.norm_t]
  have u := D_two (a:=0) (n:=3) (by decide) (x:=y) (by norm_num;exact hy) (by omega)
  norm_num at u
  linarith

open Taper
/-- The scalar in each part of the density drops out of a commutator.
Count the one-site, two-site and three-site terms separately. -/
theorem third_pieces (hN : 9 ≤ N) :
    ‖rounds N 3 (Z N 0)‖ ≤ 413/100 ∧ (∀ i, ‖rounds N 3 (X N i)‖ ≤ 648/100) ∧
    ‖rounds N 3 (Z N 0 * X N 1)‖ ≤ 10 := by
  have u := count_bound 3 (a:=0) (n:=1) (by decide) (x:=Z N 0) (by simpa using z_here 0) (by omega)
  have z : Within 0 (0+↑(3:ℕ)) (Z N 0 * X N 1) :=
    ((z_here _).mono le_rfl (by omega)).mul ((x_here _).mono (by omega) (by omega))
  have w := count_bound 3 (by decide) z hN
  rw [counts.1] at u
  rw [counts.2.2] at w
  norm_num at u w
  refine ⟨by linarith only [u,z_unit (N:=N) 0],?_,?_⟩
  · intro i
    have v := count_bound 3 (a:=i) (n:=2) (by decide) (x:=X N i) (by simpa using x_here i) (by omega)
    rw [counts.2.1] at v
    norm_num at v
    linarith only [v,x_unit (N:=N) i]
  · linarith only [w,(normR (Z N 0) (x_unit 1)).trans (z_unit 0)]

theorem third_density {L : ℕ} (hN : 9 ≤ N) (hL : 800 ≤ L) (hv : v ∈ Icc 0 (1/96)) :
    ‖rounds N 3 (Midpoint.density N v L)‖ ≤ 21/4 := by
  let F := rounds N 3
  have t : F 1 = 0 := by
    change D (D (D (1:Register N))) = _
    simp [D_one,show D (0:Register N) = 0 by simp [D] ]
  have sh (x : Register N) (i : ℤ) : ‖F ((shift N).t i x)‖ = ‖F x‖ := by
    change ‖D (D (D ((shift N).t i x)))‖ = ‖D (D (D x))‖
    rw [← D_shift,← D_shift,← D_shift,Shift.norm_t]
  obtain ⟨z,w,g⟩ := third_pieces hN
  let c := Midpoint.tilt L v
  obtain ⟨a,b⟩ := Midpoint.tilt_bound hL hv
  have pair (i : ℤ) : ‖F ((c/2) • (Z N 0 + X N i))‖ ≤ 68/25 := by
    rw [map_smul,map_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by unfold c;positivity)]
    apply (mul_le_mul_of_nonneg_left (norm_add_le ..) (by unfold c;positivity : 0 ≤ c/2)).trans
    change c/2*(‖rounds N 3 (Z N 0)‖+‖rounds N 3 (X N i)‖) ≤ _
    apply (mul_le_mul (div_le_div_of_nonneg_right b (by norm_num : (0:ℝ) ≤ 2))
      (add_le_add z (w i)) (by positivity) (by norm_num)).trans
    norm_num
  have s (i : ℕ) (_ : i < L) : ‖F ((shift N).t i (Midpoint.single N c))‖ ≤ 68/25 := by
    rw [sh,Midpoint.single,map_sub,map_smul,t,smul_zero,zero_sub,norm_neg]
    exact pair 0
  have l (i : ℕ) (_ : i < L) : ‖F ((shift N).t i (Midpoint.link N c))‖ ≤ 193/25 := by
    rw [sh,Midpoint.link,map_add,map_smul F (c^2/2),t,smul_zero,add_zero,map_sub]
    apply (norm_sub_le ..).trans
    apply (add_le_add le_rfl (pair 1)).trans
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    change 1/2*‖rounds N 3 (Z N 0 * X N 1)‖+68/25 ≤ _
    linarith
  have u := blend_bound s (c:=diagWt L) (fun i _ => sq_nonneg _)
  have m := blend_bound l (c:=pairWt L) (fun i _ => mul_nonneg (nn (by omega)) (nn (by omega)))
  have u' : ‖F (Midpoint.test N c L)‖ ≤ A L*(68/25) + Bsum L*(193/25) := by
    rw [Midpoint.test,map_add]
    exact (norm_add_le ..).trans (add_le_add u m)
  obtain ⟨p,_,_⟩ := bounds (show 2 ≤ L by omega)
  have h : A L ≤ (1001/1000)*Bsum L := by
    have r := (Midpoint.rho_bound hL).2.1
    unfold Midpoint.rho at r
    linarith [mul_le_mul_of_nonneg_right r p.le]
  change ‖F _‖ ≤ _
  rw [Midpoint.density,map_sub,map_smul,map_smul,t,smul_zero,sub_zero,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact u'.trans (by linarith only [h,p])

theorem thrice (hN : 9 ≤ N) (hv : v ∈ Icc 0 (1/96)) (B : TaperBlock) :
    ‖D (D (D (source N B v)))‖ ≤ 21/4 := by
  rw [source,← D_shift,← D_shift,← D_shift,Shift.norm_t]
  exact third_density hN (size_min B) hv

end Rotor

end
end Theory.KitaevStrict.JW.Stages
