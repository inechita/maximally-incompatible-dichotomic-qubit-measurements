import QubitMeasurements.Seven.Minor13Cases007

/-!
# Ordinary signed minors with thirteen contacts, part 8
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

open Minor

-- (13,48) K58267312907
def test0048 : Test 12 :=
  ⟨![0, 1, 2, 4], ![0, 3, 5, 6], true, ![1, 4, 5, 11], []⟩

def slots0048 : ℕ := 0xfff0fb6fff87c008000001ffe1f24fff0f92111005a4bc83e415f41f20001000a800080000efef0000020f020f00000000fcc3fcc3000000
def order0048 : ℕ := 0x1a20d0863833e19e0ce86703361af0d706b43581920c8864031e1bf0df060c3781bb0dd06803701680b3825c2ca0bf05e81c41e814b0a5023c21a06b03501a40d01b70db069436819a0cc866032e1600af85382ba0bb05581841d81430a104c428005b02d01640b01a908c069822a1a308906ac2341a808b86d424815407e82581f415e083824c12008e06e85041d41640b184dc2901470a3022c1e01580ab855820213b09d04e41c8161086038021414407782201da15508003fc1fc13807183881c21660a8825421e14904902341e416209a024421614504502241dc03701b00d404e02601280d0066032012008c0441bd09606e425002f017007c03c02901400640300cc

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0048 :
    verify test0048 checked0048.family.directions slots0048 order0048 = true := by
  decide +kernel

def proof0048 : Proof :=
  ⟨⟨58267312907, 1, 607897, _, recipe0048, checked0048⟩,
    primes12, verify_balanced certificate0048⟩

-- (13,51) K73232551101
def test0051 : Test 12 :=
  ⟨![0, 3, 4, 5], ![0, 1, 2, 6], false, ![2, 5, 5, 10], []⟩

def slots0051 : ℕ := 0xf2e3757f5e00033fcc775f5
def order0051 : ℕ := 0x25028805c02c00e023006c08400a01f002007403801b007403804400d00d4024011008012409000d006009008003d01e001c00c005002014c08205201f808404001f00f0134098055025016c0b405902c0008000037

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0051 :
    verify test0051 checked0051.family.directions slots0051 order0051 = true := by
  decide +kernel

def proof0051 : Proof :=
  ⟨⟨73232551101, 0, 167139, _, recipe0051, checked0051⟩,
    primes12, verify_balanced certificate0051⟩

-- (13,52) K73752914725
def test0052 : Test 9 :=
  ⟨![0, 1, 2, 4], ![2, 3, 5, 6], false, ![0, 0, 5, 6], []⟩

def slots0052 : ℕ := 0x7ff2c33ff00e0bfc01ff80003
def order0052 : ℕ := 0x3206103001180bc05d02e016c0b4059024810006e01c00981540a605202c013409801500a017c08a044021810808202d01600ac054029014009c04c01b00d018803001700b012008e03601a800400002f

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0052 :
    verify test0052 checked0052.family.directions slots0052 order0052 = true := by
  decide +kernel

def proof0052 : Proof :=
  ⟨⟨73752914725, 0, 615509, _, recipe0052, checked0052⟩,
    primes9, verify_balanced certificate0052⟩

def part008 : List (ℕ × Proof) :=
  [(48, proof0048), (51, proof0051), (52, proof0052)]

end QubitSettings.Seven.Census.Thirteen.Ordinary
