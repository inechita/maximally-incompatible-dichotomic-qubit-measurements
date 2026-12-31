import QubitMeasurements.Seven.ThirteenProgress1040
import QubitMeasurements.Seven.ThirteenNext1040
import QubitMeasurements.Seven.ThirteenNext1059
import QubitMeasurements.Seven.ThirteenNext1079
import QubitMeasurements.Seven.ThirteenNext1099
import QubitMeasurements.Seven.ThirteenNext1116
import QubitMeasurements.Seven.ThirteenNext1136
import QubitMeasurements.Seven.ThirteenNext1156

/-!
# Certified thirteen-contact records 1040 through 1159

The new block is compared with the precise front of the preceding tail.
-/

namespace QubitSettings.Seven.Census.Thirteen

namespace Progress

def block1160 : List Packet :=
  packetsFrom1040To1058 ++
  packetsFrom1059To1078 ++
  packetsFrom1079To1098 ++
  packetsFrom1099To1115 ++
  packetsFrom1116To1135 ++
  packetsFrom1136To1155 ++
  packetsFrom1156To1159

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem match1160 :
    block1160.map Packet.triple = step1040.todo.take block1160.length := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem size1160 :
    block1160.length = 120 ∧ (block1160.map Packet.n).sum = 1237 := by
  decide +kernel

def step1160 := step1040.extend block1160 match1160

theorem counts1160 : step1160.done.length = 1160 ∧ step1160.todo.length = 267 := by
  have h : step1160.done.length = 1160 := by
    change (step1040.done ++ block1160).length = 1160
    rw [List.length_append, size1160.1, counts1040.1]
  have hs := step1160.count
  exact ⟨h, by omega⟩

theorem listed1160 {p : Packet} (hp : p ∈ block1160) : p.triple ∈ keys13 :=
  step1160.listed (List.mem_append.mpr (Or.inr hp))

end Progress

end QubitSettings.Seven.Census.Thirteen
