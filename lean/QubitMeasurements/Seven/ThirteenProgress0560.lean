import QubitMeasurements.Seven.ThirteenProgress0440
import QubitMeasurements.Seven.ThirteenNext0440
import QubitMeasurements.Seven.ThirteenNext0460
import QubitMeasurements.Seven.ThirteenNext0480
import QubitMeasurements.Seven.ThirteenNext0500
import QubitMeasurements.Seven.ThirteenNext0520
import QubitMeasurements.Seven.ThirteenNext0540

/-!
# Certified thirteen-contact records 440 through 559

The new block is compared with the precise front of the preceding tail.
-/

namespace QubitSettings.Seven.Census.Thirteen

namespace Progress

def block0560 : List Packet :=
  packetsFrom0440To0459 ++
  packetsFrom0460To0479 ++
  packetsFrom0480To0499 ++
  packetsFrom0500To0519 ++
  packetsFrom0520To0539 ++
  packetsFrom0540To0559

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem match0560 :
    block0560.map Packet.triple = step0440.todo.take block0560.length := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem size0560 :
    block0560.length = 120 ∧ (block0560.map Packet.n).sum = 1212 := by
  decide +kernel

def step0560 := step0440.extend block0560 match0560

theorem counts0560 : step0560.done.length = 560 ∧ step0560.todo.length = 867 := by
  have h : step0560.done.length = 560 := by
    change (step0440.done ++ block0560).length = 560
    rw [List.length_append, size0560.1, counts0440.1]
  have hs := step0560.count
  exact ⟨h, by omega⟩

theorem listed0560 {p : Packet} (hp : p ∈ block0560) : p.triple ∈ keys13 :=
  step0560.listed (List.mem_append.mpr (Or.inr hp))

end Progress

end QubitSettings.Seven.Census.Thirteen
