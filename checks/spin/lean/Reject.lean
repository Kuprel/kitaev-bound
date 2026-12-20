import BatchHi45900
import Cache

/-! Regression tests on the first reduced certificate. Test one real row before
perturbing its layout, witness, coupling, boundary, Gram factor and cache. -/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

namespace Theory.Batched45900
open KitaevBatch

example : endpointRow 9 p w hi 45900 0 = true := by decide +kernel
example : quickRow 9 p w hi 45900 hi.g.cache 0 = true := by decide +kernel

example : layoutTest 9 {p with rotate := []} = false := by decide +kernel
example : layoutTest 9 {p with par := fun _ => ⟨0, 0⟩} = false := by decide +kernel
example : witnessRow 9 p {w with d := fun i => w.d i + 1} 0 = false := by decide +kernel
example : endpointRow 9 p w hi 45901 0 = false := by decide +kernel
example : endpointRow 9 p w {hi with b := fun i => hi.b i + radix} 45900 0 = false :=
  by decide +kernel
example : endpointRow 9 p w {hi with g := .one (bias * ones 512)} 45900 0 = false :=
  by decide +kernel
example : (Columns.one 0).valid 512 = false := by decide +kernel
example : quickRow 9 p w hi 45900 {hi.g.cache with dot := fun _ => 0} 0 = false :=
  by decide +kernel

end Theory.Batched45900
