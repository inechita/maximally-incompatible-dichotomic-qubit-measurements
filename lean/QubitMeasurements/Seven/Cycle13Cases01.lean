import QubitMeasurements.Seven.Cycle13Bridge

/-!
# Signed walks on thirteen-contact direction families, part 1

Each step gives its edge certificate and destination. The last
destination must agree with the starting node.
-/

namespace QubitSettings.Seven.Census.Thirteen.Cycles

open QubitSettings.Seven.Census.Cycle

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

-- (13,15) K16106448643, 13 rays
def walk0015 : Walk 13 where
  start := ⟨2, 6, .add⟩
  steps := [
    (⟨false, ![.ray 8, .ray 9, .ray 11],
      [26381, 27347, 29233, 31487, 34891, 34891, 38663, 50209, 55637], 0x900f00e00c00b00a00800700600400300200001200101301100d017016010005015014⟩, ⟨14, 0, .plain⟩),
    (⟨false, ![.ray 6, .ray 8, .ray 9],
      [12121, 12673, 13547, 14467, 16031, 16169, 17917, 19343, 20677, 20677, 22103, 24679, 26381, 27347, 29233, 39353, 42067], 0x100001100d01000c00f00b00e00a009008005004007006003002⟩, ⟨9, 0, .plain⟩),
    (⟨true, ![.ray 4, .ray 6, .ray 8],
      [4807, 5083, 5681, 6647, 7337, 7429, 7429, 7843, 8303, 8671, 9269, 11339, 12121, 12673, 13547, 27761, 31027], 0x1101000f00b00e00a00d00900700c003006008002005001004000⟩, ⟨31, 0, .plain⟩),
    (⟨false, ![.ray 4, .ray 8, .ray 9],
      [7843, 8671, 9269], 0xd00c00b00a01000e00900800600400200000300101501301100f014012007005⟩, ⟨2, 6, .add⟩)]

theorem valid0015 :
    walk0015.check (Ordinary.primes 13) checked0015.family.directions = true := by
  decide +kernel

def proof0015 : Proof :=
  ⟨⟨16106448643, 0, 544361, _, recipe0015, checked0015⟩,
    walk0015, Ordinary.primes13, valid0015⟩

def part01 : List (ℕ × Proof) :=
  [(15, proof0015)]

end QubitSettings.Seven.Census.Thirteen.Cycles
