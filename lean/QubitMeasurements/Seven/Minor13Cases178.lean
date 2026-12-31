import QubitMeasurements.Seven.Minor13Head1050

/-!
# Ordinary signed minors with thirteen contacts, part 178
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

open Minor

-- (13,1051) K2882315878158828051
def test1051 : Test 10 :=
  ⟨![0, 1, 2, 6], ![2, 3, 4, 5], true, ![0, 1, 2, 4], []⟩

def slots1051 : ℕ := 0x1ffffffffd47ffa3fff0024001ff407bf8e3d
def order1051 : ℕ := 0x20810208003f81f80fa07c00d01e802e07800a00b00ea090047823811a08c0458228112088043821810a084041802c0a8064031814c0a405100280ac004028027013409807403981c80e207003781b80be05e02e81700b605503281880c206003b012c054029025009c04c02501201ec03201803c812002a07700980480d806a01e80e80b204f011012402201000781980140090280010006000

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1051 :
    verify test1051 checked1051.family.directions slots1051 order1051 = true := by
  decide +kernel

def proof1051 : Proof :=
  ⟨⟨2882315878158828051, 0, 545871, _, recipe1051, checked1051⟩,
    primes10, verify_balanced certificate1051⟩

-- (13,1052) K2882338945942028343
def test1052 : Test 10 :=
  ⟨![0, 1, 2, 4], ![0, 1, 5, 6], true, ![0, 1, 6, 9], []⟩

def slots1052 : ℕ := 0x800000
def order1052 : ℕ := 0x17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1052 :
    verify test1052 checked1052.family.directions slots1052 order1052 = true := by
  decide +kernel

def proof1052 : Proof :=
  ⟨⟨2882338945942028343, 1, 910480, _, recipe1052, checked1052⟩,
    primes10, verify_balanced certificate1052⟩

-- (13,1054) K2882339014778945559
def test1054 : Test 9 :=
  ⟨![0, 2, 5, 6], ![2, 3, 4, 6], false, ![1, 3, 5, 5], []⟩

def slots1054 : ℕ := 0x36200000440
def order1054 : ℕ := 0xa40500260128084014006

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1054 :
    verify test1054 checked1054.family.directions slots1054 order1054 = true := by
  decide +kernel

def proof1054 : Proof :=
  ⟨⟨2882339014778945559, 1, 640163, _, recipe1054, checked1054⟩,
    primes9, verify_balanced certificate1054⟩

def part178 : List (ℕ × Proof) :=
  [(1050, proof1050), (1051, proof1051), (1052, proof1052), (1054, proof1054)]

end QubitSettings.Seven.Census.Thirteen.Ordinary
