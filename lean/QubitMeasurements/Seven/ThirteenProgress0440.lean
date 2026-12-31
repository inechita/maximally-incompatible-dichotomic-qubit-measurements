import QubitMeasurements.Seven.ThirteenProgress0320
import QubitMeasurements.Seven.ThirteenNext0320
import QubitMeasurements.Seven.ThirteenNext0340
import QubitMeasurements.Seven.ThirteenNext0360
import QubitMeasurements.Seven.ThirteenNext0376
import QubitMeasurements.Seven.ThirteenNext0394
import QubitMeasurements.Seven.ThirteenNext0412
import QubitMeasurements.Seven.ThirteenNext0428

/-!
# Certified thirteen-contact records 320 through 439

The new block is compared with the precise front of the preceding tail.
-/

namespace QubitSettings.Seven.Census.Thirteen

namespace Progress

def block0440 : List Packet :=
  packetsFrom0320To0339 ++
  packetsFrom0340To0359 ++
  packetsFrom0360To0375 ++
  packetsFrom0376To0393 ++
  packetsFrom0394To0411 ++
  packetsFrom0412To0427 ++
  packetsFrom0428To0439

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem match0440 :
    block0440.map Packet.triple = step0320.todo.take block0440.length := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem size0440 :
    block0440.length = 120 ∧ (block0440.map Packet.n).sum = 1299 := by
  decide +kernel

def step0440 := step0320.extend block0440 match0440

theorem counts0440 : step0440.done.length = 440 ∧ step0440.todo.length = 987 := by
  have h : step0440.done.length = 440 := by
    change (step0320.done ++ block0440).length = 440
    rw [List.length_append, size0440.1, counts0320.1]
  have hs := step0440.count
  exact ⟨h, by omega⟩

theorem listed0440 {p : Packet} (hp : p ∈ block0440) : p.triple ∈ keys13 :=
  step0440.listed (List.mem_append.mpr (Or.inr hp))

end Progress

end QubitSettings.Seven.Census.Thirteen
