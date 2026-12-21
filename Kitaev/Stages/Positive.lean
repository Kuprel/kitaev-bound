import Kitaev.Stages.SquareAverage
import Kitaev.Stages.Increment

/-!
# The positive part of a stage

Apply the two order estimates first to the frequency average, and
then to the increment along the path. Only a scalar multiple of the
identity separates this positive part from the negative deviation.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Band Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

open Rotor
variable {L : Tier}
variable {N : ℕ} [NeZero N] {u x : Register N} {a b d t v J K U V : ℝ} {R : ℕ} {B : TaperBlock}

theorem Focus.source_local (p : Focus L u a b J K U V d R (B.half+6)) (cert : Burst.Bounds) (hn : 1073741824 ≤ N)
    (hv : Allowed b v (curvature d)) : Approx L (R-65)
      (adj u (low (scaled N a b) (patch (ends N) B b v (curvature d))) + penalty B • (1:Register N)) ((L.χ*(1521/4000))/d^2) := by
  have hs := scaled_sa (show 2 < N by omega) a b
  let M := lowL hs
  have k : M (1:Register N)=1 := low_fixed hs (Commute.one_left _)
  have e : adj u (low (scaled N a b) (guarded (ends N) B b v (curvature d))) =
      adj u (low (scaled N a b) (patch (ends N) B b v (curvature d))) + penalty B • (1:Register N) := by
    change adj u (M (_ + _)) = _
    rw [map_add,map_smul,k,adj_add,adj_smul,adj_fixed p.unit (Commute.one_left _)]
    rfl
  rw [← e]
  obtain ⟨y,sy,dy,hy,ny,py⟩ := square_guarded (ends_ok (by omega)) (size_ok B hn) hv
  let F := autoL (innerAut p.unit)
  have z (t : ℝ) := p.localized_square cert hn hy sy ny py t
  have g := low_int hs (y*y)
  rw [← dy,← innerAut_apply p.unit]
  change Approx L _ (F (∫ t, f t • evolve (scaled N a b) (timeScale*t) (y*y))) _
  rw [← F.integral_comp_comm g]
  apply Approx.mono _ (div_le_div_of_nonneg_right (squareMajor_total L cert) (sq_nonneg d))
  rw [← integral_div]
  apply Approx.integrate (F.integrable_comp g) ((squareMajor_integrable L).div_const _)
  apply Eventually.of_forall
  intro s
  rw [map_smul]
  change Approx L _ (f s • innerAut p.unit _) _
  rw [innerAut_apply]
  exact z s

def positivePart (B : TaperBlock) (u : Register N) (a b d t : ℝ) :=
  changeAt B u a b d t + (d*penalty B*t) • (1:Register N)

theorem part_local (cert : Burst.Bounds) (hn : 1073741824 ≤ N) (hd : 210 ≤ d) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hh : t ≤ 1/1000000) (phase : ∀ z ∈ Icc 0 t, Focus L (along u a b z) a (b+z) J K U V d R (B.half+6)) :
    Approx L (R-65) (positivePart B u a b d t) ((L.χ*(1521/4000))/d^2*d*t) := by
  let C := (d*penalty B) • (1:Register N)
  let Y := fun z => termAt B u a b d z + C
  have hN : 2 < N := by omega
  have it : IntegrableOn (termAt B u a b d) (Ioc 0 t) := (termAt_cont hN u a b d).integrableOn_Ioc
  have ic : IntegrableOn (fun _ => C) (Ioc 0 t) := continuous_const.integrableOn_Ioc ..
  have iy : IntegrableOn Y (Ioc 0 t) := it.add ic
  have e : positivePart B u a b d t = ∫ z in Ioc 0 t, Y z := by
    rw [positivePart,changeAt,intervalIntegral.integral_of_le ht]
    unfold Y
    rw [integral_add it ic,← intervalIntegral.integral_of_le (f:=fun _ => C) ht,intervalIntegral.integral_const,
      sub_zero]
    unfold C
    rw [smul_smul,mul_comm t]
  have g : (L.χ*(1521/4000))/d^2*d*t = ∫ _z in Ioc 0 t, d*((L.χ*(1521/4000))/d^2) := by
    rw [← intervalIntegral.integral_of_le ht,intervalIntegral.integral_const,
      smul_eq_mul,sub_zero]
    ring
  rw [e,g]
  apply Approx.integrate iy (continuous_const.integrableOn_Ioc ..)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=t))] with z hz
  have p := phase z ⟨hz.1.le,hz.2⟩
  have h := (p.source_local cert hn (sample_range hb hz.1.le p.stop hd (hz.2.trans hh))).scale (by linarith : 0 ≤ d)
  rw [smul_add,smul_smul] at h
  exact h

end
end Theory.KitaevStrict.JW.Stages
