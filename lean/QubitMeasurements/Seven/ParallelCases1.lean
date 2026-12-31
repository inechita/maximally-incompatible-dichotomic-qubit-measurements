import QubitMeasurements.Seven.ParallelBridge

/-!
# Shared perpendicular pairs at fourteen contacts, part 1
-/

namespace QubitSettings.Seven.Census.Fourteen.Perpendicular

-- Fourteen contacts, ID 41, K702311075083
def test041 : Parallel.Test :=
  ⟨1, 2, ![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, -1], 4, (-1), 1, 1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem valid041 : test041.Valid checked041.family.directions := by
  decide +kernel

-- Fourteen contacts, ID 69, K5507229173043
def test069 : Parallel.Test :=
  ⟨3, 4, ![0, 0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 0, 0, 0], 1, (-1), (-1), (-1)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem valid069 : test069.Valid checked069.family.directions := by
  decide +kernel

end QubitSettings.Seven.Census.Fourteen.Perpendicular
