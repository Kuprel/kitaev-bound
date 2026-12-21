import Kitaev.Stages.HalfTerms

/-!
# Combining two boundary triples

Measure their common effect on the last increment once. The same
algebra applies to the two directions of propagation.
-/

open Matrix Set Filter Theory Theory.ManyBitPauli UnsolvedTargets UnsolvedTargets.Kitaev
open scoped ComplexOrder Topology Real Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace Theory.KitaevStrict.JW.Stages
open KitaevBound KitaevLimit Real MeasureTheory
open scoped Interval

set_option autoImplicit false
noncomputable section

namespace Half

variable {N : ℕ} [NeZero N] {i j : ℤ} {x B H K L U V Z : Register N} {t : ℝ}

theorem inside_one {w : ℕ} (hx : Off 0 (w+1) x) : Within (-((w:ℤ)-1)-2) (((w:ℤ)-1)+3) x := by
  intro i g h e
  apply hx i g h
  rw [zero_sub,rd_neg]
  obtain ⟨j,hj,v⟩ := rd_repr N i
  by_contra! k
  exact e j (by omega) (by omega) hj


theorem double_flux (hN : 4 < N) (h : j = i+1 ∨ i = j+1)
    (hk : K-H = B + triple N i)
    (hl : br (L-K) (evolve H t x) = br (triple N j) (evolve H t x))
    (hb : ‖br B (evolve H t x)‖ ≤ 321/640*distAt x Z H t)
    (c : Commute (triple N i) (evolve U t x))
    (c' : Commute (triple N j) (evolve U t x))
    (e : Commute (triple N j) (evolve V t x)) :
    fluxAt x H L t ≤
      321/640*distAt x Z H t + 42352/100000*distAt x U H t +
      113/1000*distAt x U V t + 347/1000*distAt x V H t := by
  rw [fluxAt,show L-H = K-H + (L-K) by abel,br_add',hl,hk,br_add',add_assoc]
  apply (norm_add_le ..).trans
  apply (add_le_add hb (paired hN h c c' e)).trans_eq
  unfold distAt
  ring

theorem launch (hs : IsSelfAdjoint H) (hk : K-H = B + triple N i)
    (hl : br (L-K) (evolve H t x) = br (triple N j) (evolve H t x))
    (hb : ‖br B (evolve H t x)‖ ≤ 321/640*‖evolve H t x‖) :
    fluxAt x H K t ≤ 641/640*‖x‖ ∧ fluxAt x H L t ≤ 961/640*‖x‖ := by
  have v (i : ℤ) : ‖br (triple N i) (evolve H t x)‖ ≤ 1/2*‖x‖ := by
    simpa only [zero_sub,norm_neg,evolve_norm hs] using
      triple_close (y:=evolve H t x) (Commute.zero_right (triple N i))
  rw [evolve_norm hs] at hb
  have u : fluxAt x H K t ≤ 641/640*‖x‖ := by
    rw [fluxAt,hk,br_add']
    apply (norm_add_le ..).trans
    linarith [v i]
  refine ⟨u,?_⟩
  rw [fluxAt,show L-H = K-H + (L-K) by abel,br_add',hl]
  apply (norm_add_le ..).trans
  unfold fluxAt at u
  linarith [v j]

theorem launch_next (hs : IsSelfAdjoint H) (hk : K-H = B + triple N i)
    (hl : br (L-K) (evolve H t x) = br (triple N j) (evolve H t x))
    (hb : ‖br B (evolve H t x)‖ ≤ 321/640*distAt x Z H t)
    (e : Commute (triple N j) (evolve U t x)) :
    fluxAt x H K t ≤ 1/2*‖x‖ + 321/640*distAt x Z H t ∧
    fluxAt x H L t ≤ 1/2*‖x‖ + 321/640*distAt x Z H t + 1/2*distAt x U H t := by
  have v : ‖br (triple N i) (evolve H t x)‖ ≤ 1/2*‖x‖ := by
    simpa only [zero_sub,norm_neg,evolve_norm hs] using
      triple_close (y:=evolve H t x) (Commute.zero_right (triple N i))
  have u : fluxAt x H K t ≤ 1/2*‖x‖ + 321/640*distAt x Z H t := by
    rw [fluxAt,hk,br_add']
    apply (norm_add_le ..).trans
    linarith only [hb,v]
  refine ⟨u,?_⟩
  rw [fluxAt,show L-H = K-H + (L-K) by abel,br_add',hl]
  exact (norm_add_le ..).trans (add_le_add u (triple_close e))

end Half

end
end Theory.KitaevStrict.JW.Stages
