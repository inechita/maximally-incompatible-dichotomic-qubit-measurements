import QubitMeasurements.Seven.Minor13Proof

/-!
# Ordinary signed minors with thirteen contacts, part 1
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

open Minor

-- (13,0) K6444729575
def test0000 : Test 13 :=
  ⟨![0, 1, 2, 6], ![3, 4, 5, 6], true, ![0, 5, 9, 11], []⟩

def slots0000 : ℕ := 0xfcc1cffcffcffffffffcfcf0cfcfccfc3f0ff3fff9ffe7ffff3ffff9ff
def order0000 : ℕ := 0x6f03703441a002d016031418808f04701ec0f409504a024c12404902401fc0fc06d03601ac0d406303101840c008d046035c1ac08704301e40f007703b01cc0e404001f80f807a03201880c005e03c017000c0aa002025838c1c40a5052033c19c0cd066032c1940df06f028c14402601283041800bf05f016c0b402b01500900460b905c007403805902c00a405002201082d416801b00d01440a001600a803c01c0b1058002000e04f027005002600d00602b4158006002825c12c0e7073020c1040e5072034c1a4065032031c18c0a1050027c13c02701002a803201800b827413809b04d00480160a8002000414e000053015c0ac05402681300940c306102ec1740b705b02ac02201005982c815e0ae0548204100047023011408804301d80e807203801b80d806a0d8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0000 :
    verify test0000 checked0000.family.directions slots0000 order0000 = true := by
  decide +kernel

def proof0000 : Proof :=
  ⟨⟨6444729575, 0, 541673, _, recipe0000, checked0000⟩,
    primes13, verify_balanced certificate0000⟩

def part001 : List (ℕ × Proof) :=
  [(0, proof0000)]

end QubitSettings.Seven.Census.Thirteen.Ordinary
