import QubitMeasurements.Seven.ThirteenStage
import QubitMeasurements.Seven.ThirteenNext0092
import QubitMeasurements.Seven.ThirteenNext0100
import QubitMeasurements.Seven.ThirteenNext0112
import QubitMeasurements.Seven.ThirteenNext0124
import QubitMeasurements.Seven.ThirteenNext0136
import QubitMeasurements.Seven.ThirteenNext0152
import QubitMeasurements.Seven.ThirteenNext0168
import QubitMeasurements.Seven.ThirteenNext0184

/-!
# Certified thirteen-contact records 92 through 199

The new block is compared with the precise front of the preceding tail.
-/

namespace QubitSettings.Seven.Census.Thirteen

namespace Progress

def block0200 : List Packet :=
  packetsFrom0092To0099 ++
  packetsFrom0100To0111 ++
  packetsFrom0112To0123 ++
  packetsFrom0124To0135 ++
  packetsFrom0136To0151 ++
  packetsFrom0152To0167 ++
  packetsFrom0168To0183 ++
  packetsFrom0184To0199

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem match0200 :
    block0200.map Packet.triple = Stage.initial.todo.take block0200.length := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem size0200 :
    block0200.length = 108 ∧ (block0200.map Packet.n).sum = 1152 := by
  decide +kernel

def step0200 := Stage.initial.extend block0200 match0200

theorem counts0200 : step0200.done.length = 200 ∧ step0200.todo.length = 1227 := by
  have h : step0200.done.length = 200 := by
    change (Stage.initial.done ++ block0200).length = 200
    rw [List.length_append, size0200.1, show Stage.initial.done.length = 92 from packet_count]
  have hs := step0200.count
  exact ⟨h, by omega⟩

theorem listed0200 {p : Packet} (hp : p ∈ block0200) : p.triple ∈ keys13 :=
  step0200.listed (List.mem_append.mpr (Or.inr hp))

end Progress

end QubitSettings.Seven.Census.Thirteen
