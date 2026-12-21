import Kitaev.Upper.Doublet

open Matrix Filter Set Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict
open KitaevBound KitaevLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Band
namespace JW
set_option exponentiation.threshold 2048
variable {N : ℕ} [NeZero N] {s : ℝ}

/-! ### Suppression of the matrix element between the two vacua -/

theorem cross (hN : 1 < N) {m : ℕ} (hm : 1024 ≤ m) (hn : 3*m ≤ N)
    {x : Register N} (h : (system hN).Near (-m:ℤ) (2*m) x) :
    ‖(p N).vac*x*(q N).vac‖ ≤ ‖x‖*(1/2:ℝ)^(m/4) := by
  have u : Commute ((p N).V m m) x := by
    apply Cells.Vcom
    intro i hi hk
    exact (h i (out_after (by omega) (by omega))).1
  have z : (p N).vac * (p N).V m m = (p N).vac :=
    pmL (p N).vP_all ((p N).vP ..) ((p N).vac_le _ _)
  have e : (p N).vac*x*(q N).vac =
      (p N).vac * (x * ((p N).V m m * (q N).vac)) := by
    rw [← mul_assoc x,← u.eq,← mul_assoc,← mul_assoc,z]
  rw [e]
  apply (pn_mul (p N).vP_all _).trans
  have bb : ‖(p N).V m m * (q N).vac‖ ≤ (1/2:ℝ)^(m/4) := by
    change ‖(system hN).p.V m m * (system hN).q.V 0 N‖ ≤ _
    exact (system hN).p_q (i:=m) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact (norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_left bb (norm_nonneg _))

theorem local_corner {D : ℝ} (hN : 1 < N) {m : ℕ} (hm : 1024 ≤ m) (hn : 3*m ≤ N)
    {x : Register N} (dx : tail (m-1) x ≤ D) (nx : ‖x‖ ≤ 2) :
    ‖(p N).vac*x*(q N).vac‖ ≤ D + 4*(1/2:ℝ)^(m/4) := by
  obtain ⟨y,hy,t⟩ := closest (m-1) x
  have dy := t.le.trans dx
  have ny : ‖y‖ ≤ 4 := by
    linarith [norm_le_norm_sub_add y x, norm_sub_rev x y, tail_norm (m-1) x]
  apply (norm_le_norm_sub_add _ ((p N).vac*y*(q N).vac)).trans
  apply add_le_add
  · rw [← sub_mul,← mul_sub]
    exact (mul_pn _ (q N).vP_all).trans ((pn_mul (p N).vP_all _).trans dy)
  · exact (cross hN hm hn (hy.near hN (by omega))).trans
      (mul_le_mul_of_nonneg_right ny (by positivity))

theorem cross_approx (hN : 1 < N) {m : ℕ} (hm : 1024 ≤ m) (hn : 3*m ≤ N)
    {x : Register N} (dx : tail (m-1) x ≤ 2/10^11*(radius:ℝ)^8/(m:ℝ)^8) (nx : ‖x‖ ≤ 2) :
    ‖(p N).vac*x*(q N).vac‖ ≤ 2/10^11*(radius:ℝ)^8/(m:ℝ)^8 + 4*(1/2:ℝ)^(m/4) :=
  local_corner hN hm hn dx nx

theorem edge_sum (hN : 2 < N) (s : ℝ) :
    edge N s = -(shift N).S ((p N).vac * adj (U N s) (r N s 0 * parityOp N) * (q N).vac) := by
  have e (x : Register N) : (shift N).S (-x) = -(shift N).S x := by simp [Shift.S]
  rw [adj_mul ((path hN).unit _),adj_fixed ((path hN).unit _) (PiU hN s),
    mul_assoc _ (_ * parityOp N),mul_assoc _ (parityOp N),PiQ.1,mul_neg,mul_neg,e,neg_neg,
    Shift.mul_S _ _ _ (Cells.svac _),Shift.S_mul _ _ _ (Cells.svac _)]
  rw [translate_adj hN,edge,odd,R,mul_assoc]

theorem edge_bound (hN : 2 < N) (hs : s ∈ Icc 0 stepSize)
    {m : ℕ} (hm : radius ≤ m) (hn : 3*m ≤ N) :
    ‖edge N s‖ ≤ (N:ℝ) * (2/10^11*(radius:ℝ)^8/(m:ℝ)^8 + 4*(1/2:ℝ)^(m/4)) := by
  have z : ‖r N s 0 * parityOp N‖ ≤ 2 := (normR _ Pi_norm).trans (nr (short hs))
  obtain ⟨q,hq,eq⟩ := radius_scale hm
  have t := moved_tail hN hs hq eq (by push_cast;linarith) (offr s) z
  rw [path_power eq] at t
  rw [edge_sum hN,norm_neg]
  exact ((shift N).S_norm _).trans (mul_le_mul_of_nonneg_left
    (cross_approx (by omega) (by have := radius_big;omega) hn t ((adj_norm ((path hN).unit _) _).le.trans z))
    (by positivity))

theorem edge_decay (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) :
    (N:ℝ)*‖edge N s‖ ≤ (1/2:ℝ)^24 := by
  let m := N/3
  have hm : 1024 ≤ m := by dsimp [m];omega
  have v : (357913941:ℝ) ≤ m := by
    exact_mod_cast (by dsimp [m]; omega : 357913941 ≤ m)
  have p : 0 < (m:ℝ) := by linarith
  have e : (N:ℝ) ≤ 4*m := by exact_mod_cast (by dsimp [m];omega : N ≤ 4*m)
  have a := edge_bound (show 2 < N by omega) hs (m:=m) (by unfold radius m;omega) (by dsimp [m];omega)
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)).trans
  rw [← mul_assoc, ← pow_two]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 2)
    (by positivity)).trans
  have b : (m:ℝ)^2 * (2/10^11*(radius:ℝ)^8/(m:ℝ)^8) ≤ (1/2:ℝ)^31 := by
    have f := pow_le_pow_left₀ (by norm_num) v 6
    field_simp
    norm_num [radius] at f ⊢
    linarith
  have k := System.poly_exp hm
  linarith

theorem level_small (hN : 1073741824 ≤ N) (hs : s ∈ Icc 0 stepSize) :
    level N s ≤ gap/20000 := by
  have n : (16:ℝ) ≤ N := by exact_mod_cast (by omega : 16 ≤ N)
  have a : ‖edge N s‖ ≤ (1/2:ℝ)^26 := by
    linarith [edge_decay hN hs,mul_le_mul_of_nonneg_right n (norm_nonneg (edge N s))]
  rw [level,gap]
  nlinarith [norm_nonneg (edge N s)]

end JW


end
end Theory.KitaevStrict
