import QubitMeasurements.Seven.Minor13Pack0941
import QubitMeasurements.Seven.Minor13Masks0941
import QubitMeasurements.Seven.Minor13Supply0941
import QubitMeasurements.Seven.Minor13Demand0941

/-!
# Composition of the ordinary minor certificate

Thirteen contacts, local ID 941, key K720857421848776385.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

open Minor

theorem certificate0941 :
    verify test0941 checked0941.family.directions slots0941 order0941 = true :=
  (Split.verify_iff _ _ packed0941 fullMask0941).mpr
    ⟨⟨admissible0941, scanSupply0941⟩, scanDemand0941⟩

def proof0941 : Proof :=
  ⟨⟨720857421848776385, 1, 1395849, _, recipe0941, checked0941⟩,
    primes11, verify_balanced certificate0941⟩

def part157 : List (ℕ × Proof) :=
  [(941, proof0941)]

end QubitSettings.Seven.Census.Thirteen.Ordinary
