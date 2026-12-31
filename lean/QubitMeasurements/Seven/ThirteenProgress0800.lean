import QubitMeasurements.Seven.ThirteenProgress0680
import QubitMeasurements.Seven.ThirteenNext0680
import QubitMeasurements.Seven.ThirteenNext0700
import QubitMeasurements.Seven.ThirteenNext0715
import QubitMeasurements.Seven.ThirteenNext0730
import QubitMeasurements.Seven.ThirteenNext0750
import QubitMeasurements.Seven.ThirteenNext0769
import QubitMeasurements.Seven.ThirteenNext0789

/-!
# Certified thirteen-contact records 680 through 799

The new block is compared with the precise front of the preceding tail.
-/

namespace QubitSettings.Seven.Census.Thirteen

namespace Progress

def block0800 : List Packet :=
  packetsFrom0680To0699 ++
  packetsFrom0700To0714 ++
  packetsFrom0715To0729 ++
  packetsFrom0730To0749 ++
  packetsFrom0750To0768 ++
  packetsFrom0769To0788 ++
  packetsFrom0789To0799

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem match0800 :
    block0800.map Packet.triple = step0680.todo.take block0800.length := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem size0800 :
    block0800.length = 120 ∧ (block0800.map Packet.n).sum = 1266 := by
  decide +kernel

def step0800 := step0680.extend block0800 match0800

theorem counts0800 : step0800.done.length = 800 ∧ step0800.todo.length = 627 := by
  have h : step0800.done.length = 800 := by
    change (step0680.done ++ block0800).length = 800
    rw [List.length_append, size0800.1, counts0680.1]
  have hs := step0800.count
  exact ⟨h, by omega⟩

theorem listed0800 {p : Packet} (hp : p ∈ block0800) : p.triple ∈ keys13 :=
  step0800.listed (List.mem_append.mpr (Or.inr hp))

end Progress

end QubitSettings.Seven.Census.Thirteen
