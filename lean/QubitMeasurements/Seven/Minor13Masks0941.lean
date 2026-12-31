import QubitMeasurements.Seven.Minor13Pack0941

/-!
# Mask and slot checks using the verified supply length

Thirteen contacts, local ID 941, key K720857421848776385.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

open Minor

set_option maxRecDepth 65536
set_option maxHeartbeats 28000000

theorem fullMask0941 :
    (1 <<< (Split.supply test0941 checked0941.family.directions).length) - 1 = mask0941 := by
  rw [layout0941.1]
  decide +kernel

theorem admissible0941 : slots0941 &&& mask0941 = slots0941 := by
  decide +kernel

end QubitSettings.Seven.Census.Thirteen.Ordinary
