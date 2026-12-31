import QubitMeasurements.Seven.ThirteenProgress1280
import QubitMeasurements.Seven.ThirteenNext1280
import QubitMeasurements.Seven.ThirteenNext1300
import QubitMeasurements.Seven.ThirteenNext1320
import QubitMeasurements.Seven.ThirteenNext1340
import QubitMeasurements.Seven.ThirteenNext1360
import QubitMeasurements.Seven.ThirteenNext1380
import QubitMeasurements.Seven.ThirteenNext1400
import QubitMeasurements.Seven.ThirteenNext1420

/-!
# Certified thirteen-contact records 1280 through 1426

The new block is compared with the precise front of the preceding tail.
-/

namespace QubitSettings.Seven.Census.Thirteen

namespace Progress

def block1427 : List Packet :=
  packetsFrom1280To1299 ++
  packetsFrom1300To1319 ++
  packetsFrom1320To1339 ++
  packetsFrom1340To1359 ++
  packetsFrom1360To1379 ++
  packetsFrom1380To1399 ++
  packetsFrom1400To1419 ++
  packetsFrom1420To1426

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem match1427 :
    block1427.map Packet.triple = step1280.todo.take block1427.length := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem size1427 :
    block1427.length = 147 ∧ (block1427.map Packet.n).sum = 1460 := by
  decide +kernel

def step1427 := step1280.extend block1427 match1427

theorem counts1427 : step1427.done.length = 1427 ∧ step1427.todo.length = 0 := by
  have h : step1427.done.length = 1427 := by
    change (step1280.done ++ block1427).length = 1427
    rw [List.length_append, size1427.1, counts1280.1]
  have hs := step1427.count
  exact ⟨h, by omega⟩

theorem listed1427 {p : Packet} (hp : p ∈ block1427) : p.triple ∈ keys13 :=
  step1427.listed (List.mem_append.mpr (Or.inr hp))

end Progress

end QubitSettings.Seven.Census.Thirteen
