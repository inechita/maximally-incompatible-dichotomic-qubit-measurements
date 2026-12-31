import QubitMeasurements.Seven.ThirteenProgress0800
import QubitMeasurements.Seven.ThirteenNext0800
import QubitMeasurements.Seven.ThirteenNext0820
import QubitMeasurements.Seven.ThirteenNext0840
import QubitMeasurements.Seven.ThirteenNext0860
import QubitMeasurements.Seven.ThirteenNext0880
import QubitMeasurements.Seven.ThirteenNext0897
import QubitMeasurements.Seven.ThirteenNext0917

/-!
# Certified thirteen-contact records 800 through 919

The new block is compared with the precise front of the preceding tail.
-/

namespace QubitSettings.Seven.Census.Thirteen

namespace Progress

def block0920 : List Packet :=
  packetsFrom0800To0819 ++
  packetsFrom0820To0839 ++
  packetsFrom0840To0859 ++
  packetsFrom0860To0879 ++
  packetsFrom0880To0896 ++
  packetsFrom0897To0916 ++
  packetsFrom0917To0919

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem match0920 :
    block0920.map Packet.triple = step0800.todo.take block0920.length := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem size0920 :
    block0920.length = 120 ∧ (block0920.map Packet.n).sum = 1218 := by
  decide +kernel

def step0920 := step0800.extend block0920 match0920

theorem counts0920 : step0920.done.length = 920 ∧ step0920.todo.length = 507 := by
  have h : step0920.done.length = 920 := by
    change (step0800.done ++ block0920).length = 920
    rw [List.length_append, size0920.1, counts0800.1]
  have hs := step0920.count
  exact ⟨h, by omega⟩

theorem listed0920 {p : Packet} (hp : p ∈ block0920) : p.triple ∈ keys13 :=
  step0920.listed (List.mem_append.mpr (Or.inr hp))

end Progress

end QubitSettings.Seven.Census.Thirteen
