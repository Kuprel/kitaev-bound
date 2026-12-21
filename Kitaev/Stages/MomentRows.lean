import Kitaev.Stages.Profile

/-!
# Lower rectangles for four moments of the pulse
-/

namespace Theory.KitaevStrict.JW.Stages.Pulse
open Theory.KitaevStrict.Band

set_option autoImplicit false

def momentRow (e i : ℕ) : ℕ := lower i*i^e

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem floor_sum1 :
    1814*603*(512*precision*512^1) ≤ 20000000*tally (momentRow 1) 640 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem floor_sum2 :
    509*603*(512*precision*512^2) ≤ 20000000*tally (momentRow 2) 640 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem floor_sum3 :
    176*603*(512*precision*512^3) ≤ 20000000*tally (momentRow 3) 640 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem floor_sum4 :
    70*603*(512*precision*512^4) ≤ 20000000*tally (momentRow 4) 640 := by decide +kernel

end Theory.KitaevStrict.JW.Stages.Pulse
