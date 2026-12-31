import QubitMeasurements.Seven.Minor13Packing1154
import QubitMeasurements.Seven.Minor13SupplyTail1154
import QubitMeasurements.Seven.Minor13Demand1154

/-!
# Composition for the positive minor on rows 0236 and columns 0456

Thirteen contacts, local ID 1154, key K4665729248320819655. The dominant side is positive.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

open Minor

theorem certificate1154 :
    verify test1154 checked1154.family.directions slots1154 order1154 = true :=
  (Split.verify_iff _ _ packed1154 fullMask1154).mpr
    ⟨⟨admissible1154, scanSupply1154⟩, scanDemand1154⟩

def proof1154 : Proof :=
  ⟨⟨4665729248320819655, 1, 2958992, _, recipe1154, checked1154⟩,
    primes11, verify_balanced certificate1154⟩

def part197 : List (ℕ × Proof) :=
  [(1154, proof1154)]

end QubitSettings.Seven.Census.Thirteen.Ordinary
