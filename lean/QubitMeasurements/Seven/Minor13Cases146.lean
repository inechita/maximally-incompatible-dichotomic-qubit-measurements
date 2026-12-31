import QubitMeasurements.Seven.Minor13Cases145

/-!
# Ordinary signed minors with thirteen contacts, part 146
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

open Minor

-- (13,893) K576470661933844817
def test0893 : Test 9 :=
  ⟨![0, 1, 2, 4], ![0, 3, 5, 6], true, ![0, 1, 1, 2], []⟩

def slots0893 : ℕ := 0x1e7c607c71cea3a8a80a0ea3ee28002218f7b0
def order0893 : ℕ := 0xec09303a82440e808b04a024811c08d046022810c08503781b80f407e03e81f00f601903380500a605502e812c09200f01f802800a02d01580740d4069032815c0c005f02d804c08404101e80380120370198034010036019003000e03501881ac0c204301c80e0008070

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0893 :
    verify test0893 checked0893.family.directions slots0893 order0893 = true := by
  decide +kernel

def proof0893 : Proof :=
  ⟨⟨576470661933844817, 1, 2700301, _, recipe0893, checked0893⟩,
    primes9, verify_balanced certificate0893⟩

def part146 : List (ℕ × Proof) :=
  [(893, proof0893)]

end QubitSettings.Seven.Census.Thirteen.Ordinary
