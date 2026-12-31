import QubitMeasurements.Seven.Minor13Cases042

/-!
# Ordinary signed minors with thirteen contacts, part 43
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

open Minor

-- (13,295) K8813274279475
def test0295 : Test 10 :=
  ⟨![0, 1, 2, 3], ![3, 4, 5, 6], false, ![0, 3, 5, 7], []⟩

def slots0295 : ℕ := 0x6f77bffffef7027cde9f330b1fc7c3c010fff2001007
def order0295 : ℕ := 0x4d026413009704b0254128093049024401805900e016011805300c81400ec06405702b409803f05501d40e80a905401cc0e40a505201bc0dc0270130008048023011000400009c04d81740b80a603c82740ce0ab01f00e407003701b007c11e01e043012c090049043823410a084025011c08c08a0448204100042020810014406c05001a804a021010022c104051048023803a0a1035827c0d206303101840c002c

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0295 :
    verify test0295 checked0295.family.directions slots0295 order0295 = true := by
  decide +kernel

def proof0295 : Proof :=
  ⟨⟨8813274279475, 1, 85667, _, recipe0295, checked0295⟩,
    primes10, verify_balanced certificate0295⟩

def part043 : List (ℕ × Proof) :=
  [(295, proof0295)]

end QubitSettings.Seven.Census.Thirteen.Ordinary
