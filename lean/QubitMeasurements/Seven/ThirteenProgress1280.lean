import QubitMeasurements.Seven.ThirteenProgress1160
import QubitMeasurements.Seven.ThirteenNext1160
import QubitMeasurements.Seven.ThirteenNext1180
import QubitMeasurements.Seven.ThirteenNext1199
import QubitMeasurements.Seven.ThirteenNext1219
import QubitMeasurements.Seven.ThirteenNext1239
import QubitMeasurements.Seven.ThirteenNext1259
import QubitMeasurements.Seven.ThirteenNext1279

/-!
# Certified thirteen-contact records 1160 through 1279

The new block is compared with the precise front of the preceding tail.
-/

namespace QubitSettings.Seven.Census.Thirteen

namespace Progress

def block1280 : List Packet :=
  packetsFrom1160To1179 ++
  packetsFrom1180To1198 ++
  packetsFrom1199To1218 ++
  packetsFrom1219To1238 ++
  packetsFrom1239To1258 ++
  packetsFrom1259To1278 ++
  packetsFrom1279To1279

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem match1280 :
    block1280.map Packet.triple = step1160.todo.take block1280.length := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem size1280 :
    block1280.length = 120 ∧ (block1280.map Packet.n).sum = 1242 := by
  decide +kernel

def step1280 := step1160.extend block1280 match1280

theorem counts1280 : step1280.done.length = 1280 ∧ step1280.todo.length = 147 := by
  have h : step1280.done.length = 1280 := by
    change (step1160.done ++ block1280).length = 1280
    rw [List.length_append, size1280.1, counts1160.1]
  have hs := step1280.count
  exact ⟨h, by omega⟩

theorem listed1280 {p : Packet} (hp : p ∈ block1280) : p.triple ∈ keys13 :=
  step1280.listed (List.mem_append.mpr (Or.inr hp))

end Progress

end QubitSettings.Seven.Census.Thirteen
