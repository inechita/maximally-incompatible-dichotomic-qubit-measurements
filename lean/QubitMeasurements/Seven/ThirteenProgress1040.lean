import QubitMeasurements.Seven.ThirteenProgress0920
import QubitMeasurements.Seven.ThirteenNext0920
import QubitMeasurements.Seven.ThirteenNext0940
import QubitMeasurements.Seven.ThirteenNext0959
import QubitMeasurements.Seven.ThirteenNext0979
import QubitMeasurements.Seven.ThirteenNext0995
import QubitMeasurements.Seven.ThirteenNext1015
import QubitMeasurements.Seven.ThirteenNext1035

/-!
# Certified thirteen-contact records 920 through 1039

The new block is compared with the precise front of the preceding tail.
-/

namespace QubitSettings.Seven.Census.Thirteen

namespace Progress

def block1040 : List Packet :=
  packetsFrom0920To0939 ++
  packetsFrom0940To0958 ++
  packetsFrom0959To0978 ++
  packetsFrom0979To0994 ++
  packetsFrom0995To1014 ++
  packetsFrom1015To1034 ++
  packetsFrom1035To1039

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem match1040 :
    block1040.map Packet.triple = step0920.todo.take block1040.length := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem size1040 :
    block1040.length = 120 ∧ (block1040.map Packet.n).sum = 1250 := by
  decide +kernel

def step1040 := step0920.extend block1040 match1040

theorem counts1040 : step1040.done.length = 1040 ∧ step1040.todo.length = 387 := by
  have h : step1040.done.length = 1040 := by
    change (step0920.done ++ block1040).length = 1040
    rw [List.length_append, size1040.1, counts0920.1]
  have hs := step1040.count
  exact ⟨h, by omega⟩

theorem listed1040 {p : Packet} (hp : p ∈ block1040) : p.triple ∈ keys13 :=
  step1040.listed (List.mem_append.mpr (Or.inr hp))

end Progress

end QubitSettings.Seven.Census.Thirteen
