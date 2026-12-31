import QubitMeasurements.Seven.ThirteenProgress0560
import QubitMeasurements.Seven.ThirteenNext0560
import QubitMeasurements.Seven.ThirteenNext0580
import QubitMeasurements.Seven.ThirteenNext0600
import QubitMeasurements.Seven.ThirteenNext0620
import QubitMeasurements.Seven.ThirteenNext0640
import QubitMeasurements.Seven.ThirteenNext0654
import QubitMeasurements.Seven.ThirteenNext0670

/-!
# Certified thirteen-contact records 560 through 679

The new block is compared with the precise front of the preceding tail.
-/

namespace QubitSettings.Seven.Census.Thirteen

namespace Progress

def block0680 : List Packet :=
  packetsFrom0560To0579 ++
  packetsFrom0580To0599 ++
  packetsFrom0600To0619 ++
  packetsFrom0620To0639 ++
  packetsFrom0640To0653 ++
  packetsFrom0654To0669 ++
  packetsFrom0670To0679

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem match0680 :
    block0680.map Packet.triple = step0560.todo.take block0680.length := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem size0680 :
    block0680.length = 120 ∧ (block0680.map Packet.n).sum = 1238 := by
  decide +kernel

def step0680 := step0560.extend block0680 match0680

theorem counts0680 : step0680.done.length = 680 ∧ step0680.todo.length = 747 := by
  have h : step0680.done.length = 680 := by
    change (step0560.done ++ block0680).length = 680
    rw [List.length_append, size0680.1, counts0560.1]
  have hs := step0680.count
  exact ⟨h, by omega⟩

theorem listed0680 {p : Packet} (hp : p ∈ block0680) : p.triple ∈ keys13 :=
  step0680.listed (List.mem_append.mpr (Or.inr hp))

end Progress

end QubitSettings.Seven.Census.Thirteen
