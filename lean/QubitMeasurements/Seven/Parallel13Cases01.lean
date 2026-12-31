import QubitMeasurements.Seven.Parallel13Bridge

/-!
# Thirteen-contact parallelism certificates, part 1
-/

namespace QubitSettings.Seven.Census.Thirteen.Perpendicular

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

-- (13,3) K12348060967, 15 rays
def test0003 : Parallel.Test :=
  ⟨3, 4, ![0, 0, 0, 0, 0, 1, 1], ![1, -1, 0, 0, 0, 0, 0], 2, (-1), (-1), (-1)⟩

theorem valid0003 : test0003.WithProbe checked0003.family.directions := by
  decide +kernel

theorem screen0003 : Parallel.screen (literal (12348060967, 0, 540923)) = true := by
  decide +kernel

def proof0003 : Proof :=
  ⟨⟨12348060967, 0, 540923, _, recipe0003, checked0003⟩,
    test0003, valid0003, screen0003⟩

def part01 : List (ℕ × Proof) :=
  [(3, proof0003)]

end QubitSettings.Seven.Census.Thirteen.Perpendicular
