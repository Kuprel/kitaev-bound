import Kitaev.Stages.Physical
import Kitaev.Stages.Check

/-!
# Nine gap bounds in the physical normalization

A proof of `Span left δ` gives the finite-ring energy and gap estimates on
`[left, 1/2]`. The same proof gives zero density (`Span.zero`), an upper bound
for the first zero (`Span.least`), a statement in Pauli variables (`Span.pauli`)
and a positive uniform gap for all sizes at least three (`Span.all_sizes`).
The exact rational endpoints lie strictly below the decimals in the names.
-/

set_option autoImplicit false

namespace Theory.KitaevStrict
open JW.Stages JW.Stages.Cert

theorem span_4998 : Span (2000000/4001601) 0.10160 := by
  apply span_of_cover (X := stop4998.eval) _ _ _ _ _ (fun _ _ hn => covers_stop4998 hn) <;>
    norm_num [Mark.eval, stop4998]

theorem span_4997 : Span (1000000/2001201) 0.08922 := by
  apply span_of_cover (X := stop4997.eval) _ _ _ _ _ (fun _ _ hn => covers_stop4997 hn) <;>
    norm_num [Mark.eval, stop4997]

theorem span_4996 : Span (2000000/4003203) 0.07598 := by
  apply span_of_cover (X := stop4996.eval) _ _ _ _ _ (fun _ _ hn => covers_stop4996 hn) <;>
    norm_num [Mark.eval, stop4996]

theorem span_4995 : Span (400000/800801) 0.06174 := by
  apply span_of_cover (X := stop4995.eval) _ _ _ _ _ (fun _ _ hn => covers_stop4995 hn) <;>
    norm_num [Mark.eval, stop4995]

theorem span_4994 : Span (1000000/2002403) 0.04627 := by
  apply span_of_cover (X := stop4994.eval) _ _ _ _ _ (fun _ _ hn => covers_stop4994 hn) <;>
    norm_num [Mark.eval, stop4994]

theorem span_4993 : Span (10000000/20028041) 0.02887 := by
  apply span_of_cover (X := stop4993.eval) _ _ _ _ _ (fun _ _ hn => covers_stop4993 hn) <;>
    norm_num [Mark.eval, stop4993]

theorem span_49925 : Span (10000000/20030047) 0.01887 := by
  apply span_of_cover (X := stop49925.eval) _ _ _ _ _ (fun _ _ hn => covers_stop49925 hn) <;>
    norm_num [Mark.eval, stop49925]

theorem span_499247 : Span (10000000/20030167) 0.01822 := by
  apply span_of_cover (X := stop499247.eval) _ _ _ _ _ (fun _ _ hn => covers_stop499247 hn) <;>
    norm_num [Mark.eval, stop499247]

theorem span_4992 : Span (2500000/5008013) 0.00656 := by
  apply span_of_cover (X := stop4992.eval) _ _ _ _ _ (fun _ _ hn => covers_stop4992 hn) <;>
    norm_num [Mark.eval, stop4992]

/-- Keep earlier numerical gap estimates available to downstream results. -/
theorem JW.Stages.Span.lower_gap {p d e : ℝ} (x : Span p d) (he : 0 < e) (h : e ≤ d) : Span p e := by
  refine ⟨x.pos, x.half, he, ?_⟩
  intro a ha N inst hn E hE
  obtain ⟨v, w, g⟩ := x.ring a ha N hn E hE
  exact ⟨v, w, fun l hl hL => lt_of_le_of_lt (by linarith only [h] : E + e ≤ E + d) (g l hl hL)⟩

end Theory.KitaevStrict
