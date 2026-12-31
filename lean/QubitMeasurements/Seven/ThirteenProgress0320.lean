import QubitMeasurements.Seven.ThirteenProgress0200
import QubitMeasurements.Seven.ThirteenNext0200
import QubitMeasurements.Seven.ThirteenNext0220
import QubitMeasurements.Seven.ThirteenNext0240
import QubitMeasurements.Seven.ThirteenNext0260
import QubitMeasurements.Seven.ThirteenNext0275
import QubitMeasurements.Seven.ThirteenNext0292
import QubitMeasurements.Seven.ThirteenNext0311

/-!
# Certified thirteen-contact records 200 through 319

The new block is compared with the precise front of the preceding tail.
-/

namespace QubitSettings.Seven.Census.Thirteen

namespace Progress

def block0320 : List Packet :=
  packetsFrom0200To0219 ++
  packetsFrom0220To0239 ++
  packetsFrom0240To0259 ++
  packetsFrom0260To0274 ++
  packetsFrom0275To0291 ++
  packetsFrom0292To0310 ++
  packetsFrom0311To0319

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem match0320 :
    block0320.map Packet.triple = step0200.todo.take block0320.length := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem size0320 :
    block0320.length = 120 ∧ (block0320.map Packet.n).sum = 1241 := by
  decide +kernel

def step0320 := step0200.extend block0320 match0320

theorem counts0320 : step0320.done.length = 320 ∧ step0320.todo.length = 1107 := by
  have h : step0320.done.length = 320 := by
    change (step0200.done ++ block0320).length = 320
    rw [List.length_append, size0320.1, counts0200.1]
  have hs := step0320.count
  exact ⟨h, by omega⟩

theorem listed0320 {p : Packet} (hp : p ∈ block0320) : p.triple ∈ keys13 :=
  step0320.listed (List.mem_append.mpr (Or.inr hp))

end Progress

end QubitSettings.Seven.Census.Thirteen
