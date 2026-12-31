import QubitMeasurements.Seven.Minor13Cases242

/-!
# Ordinary signed minors with thirteen contacts, part 243
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

open Minor

-- (13,1409) K13874464569243860999
def test1409 : Test 9 :=
  ⟨![0, 2, 3, 4], ![0, 1, 5, 6], false, ![0, 4, 6, 7], []⟩

def slots1409 : ℕ := 0xffffffffc3ffc3ffc7ffff33f33c033f33f33f3ffb8ee3b7ade358d6b5ad6fbfff7e54b421084231
def order1409 : ℕ := 0x8704082080dc09b04c824411e07d03b81e00c812d09604ac2540a104e02d4168097049023411008503881ec0ce09f04002e40ec09e03602e00c405a02c014009c0a405003a41ba0e506c82941460f507403c41c80bd05e03d01b80f006c017c0ba105082040c2040c906403141880c106003841c011108784ec2740b105801540a60a905403b41d80f907c046422e0eb06f82100e012508a84d424813408a03cc1e4098049848c22613309104c82240ef077023811212909384e425013708c03dc1d40a203f848423e13109004bc2200c305b81e80cc13809304fc26c13e08b03d81bc09d03584c023c13d09704f021c0c205b01d40c20d506a042420e108083034c1a405c02b82b415810107f84001fc0ab055014809a009002007407401301880b8058027011001400003c02380c807603e01c812807002a024809409002401f810009601801e80d406c03400700cc08804502181080820fa

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1409 :
    verify test1409 checked1409.family.directions slots1409 order1409 = true := by
  decide +kernel

def proof1409 : Proof :=
  ⟨⟨13874464569243860999, 1, 1390089, _, recipe1409, checked1409⟩,
    primes9, verify_balanced certificate1409⟩

-- (13,1410) K13883753234910217219
def test1410 : Test 9 :=
  ⟨![0, 1, 2, 4], ![0, 3, 5, 6], true, ![0, 1, 4, 8], []⟩

def slots1410 : ℕ := 0x34094a4000a000072c0
def order1410 : ℕ := 0x49023012004603a01080fc078035019002401c00d006001c00c037

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1410 :
    verify test1410 checked1410.family.directions slots1410 order1410 = true := by
  decide +kernel

def proof1410 : Proof :=
  ⟨⟨13883753234910217219, 1, 640149, _, recipe1410, checked1410⟩,
    primes9, verify_balanced certificate1410⟩

-- (13,1411) K14169450671211807783
def test1411 : Test 10 :=
  ⟨![0, 1, 2, 4], ![0, 3, 5, 6], false, ![1, 4, 5, 6], []⟩

def slots1411 : ℕ := 0x3bfff7eaff82
def order1411 : ℕ := 0x4c052011014003401801500f007404e00f00c806002e016012008c044021010007c034025000801c01400900400b405802b013007001600e

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1411 :
    verify test1411 checked1411.family.directions slots1411 order1411 = true := by
  decide +kernel

def proof1411 : Proof :=
  ⟨⟨14169450671211807783, 1, 2179576, _, recipe1411, checked1411⟩,
    primes10, verify_balanced certificate1411⟩

-- (13,1413) K14414966876054884373
def test1413 : Test 9 :=
  ⟨![0, 1, 2, 3], ![1, 4, 5, 6], false, ![0, 2, 3, 6], []⟩

def slots1413 : ℕ := 0x27838304db4130286
def order1413 : ℕ := 0x3e01e80f00580260088040034014011808806a02000f80d003a01c01980ec082009001000400e02d

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1413 :
    verify test1413 checked1413.family.directions slots1413 order1413 = true := by
  decide +kernel

def proof1413 : Proof :=
  ⟨⟨14414966876054884373, 1, 885923, _, recipe1413, checked1413⟩,
    primes9, verify_balanced certificate1413⟩

-- (13,1414) K14555641692242839123
def test1414 : Test 11 :=
  ⟨![1, 2, 4, 5], ![0, 1, 3, 6], true, ![1, 2, 7, 9], []⟩

def slots1414 : ℕ := 0x2033ce030001b6fffc300070c000000
def order1414 : ℕ := 0x1700e006b03500c40da06701801b00cc04102000fc07c03d01e008407403901000dc06c065026012c0f2049024017408c045038810c08403b01c006c034022

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1414 :
    verify test1414 checked1414.family.directions slots1414 order1414 = true := by
  decide +kernel

def proof1414 : Proof :=
  ⟨⟨14555641692242839123, 1, 93955, _, recipe1414, checked1414⟩,
    primes11, verify_balanced certificate1414⟩

-- (13,1415) K14988156581261095307
def test1415 : Test 10 :=
  ⟨![0, 2, 3, 4], ![0, 1, 5, 6], false, ![0, 1, 5, 7], []⟩

def slots1415 : ℕ := 0x628e67ac0c0
def order1415 : ℕ := 0x2a0130038018054011012807c02801d00c803c01c02900d008c02c01e

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1415 :
    verify test1415 checked1415.family.directions slots1415 order1415 = true := by
  decide +kernel

def proof1415 : Proof :=
  ⟨⟨14988156581261095307, 1, 85771, _, recipe1415, checked1415⟩,
    primes10, verify_balanced certificate1415⟩

-- (13,1416) K15024009250261176523
def test1416 : Test 11 :=
  ⟨![0, 1, 2, 3], ![3, 4, 5, 6], true, ![0, 1, 3, 8], []⟩

def slots1416 : ℕ := 0x3ffff77feabffffcfffbbff7f7fffff3d0c3fc030
def order1416 : ℕ := 0xac14002a04f026413009704b00a4110028043009413802404d0254128093049008c108022041005402804903b004c02404103901c40e006f03701b40d806b035004402004802f003c01c04002d013c09c04d026012c08807702f815c08c045025010c08407302d814c07c03d01e00ec07403901900dc06c03501a00cc07003101800bc05c02d01601440a001b048823803408d04502401180a104f8274136089043821410608103f81f40f600500201a40d0063031019c0cc07903c01d40e806103001740b805902c01540a8020

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1416 :
    verify test1416 checked1416.family.directions slots1416 order1416 = true := by
  decide +kernel

def proof1416 : Proof :=
  ⟨⟨15024009250261176523, 0, 2231383, _, recipe1416, checked1416⟩,
    primes11, verify_balanced certificate1416⟩

-- (13,1417) K15564440312265049115
def test1417 : Test 9 :=
  ⟨![0, 1, 3, 5], ![0, 2, 4, 6], true, ![0, 1, 3, 4], []⟩

def slots1417 : ℕ := 0x3ffff0303c03c0000004000
def order1417 : ℕ := 0x3901c015c05803701b013c09c05502a014c05404d026012c09405902c01440a0049024010408002d02b00ac0a400e

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1417 :
    verify test1417 checked1417.family.directions slots1417 order1417 = true := by
  decide +kernel

def proof1417 : Proof :=
  ⟨⟨15564440312265049115, 1, 2115791, _, recipe1417, checked1417⟩,
    primes9, verify_balanced certificate1417⟩

-- (13,1418) K15583862085586321433
def test1418 : Test 10 :=
  ⟨![0, 1, 2, 3], ![3, 4, 5, 6], false, ![0, 1, 2, 4], []⟩

def slots1418 : ℕ := 0x2fa82a2ffe00001fbff0003fba7803f800060098f80f
def order1418 : ℕ := 0x2a81520a80538248122090047823811a08c0458228112039007803801a03601a812c01800b02481a80d206803381980ca06402a81500a6052028814009e07400180080e006f000800015a0ab04c805c14a0a304e826c044093009811008609501080e006e034019813409804602281cc0e407103681b00d6014

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1418 :
    verify test1418 checked1418.family.directions slots1418 order1418 = true := by
  decide +kernel

def proof1418 : Proof :=
  ⟨⟨15583862085586321433, 1, 640135, _, recipe1418, checked1418⟩,
    primes10, verify_balanced certificate1418⟩

-- (13,1419) K15637342331177406483
def test1419 : Test 10 :=
  ⟨![0, 1, 2, 4], ![0, 3, 5, 6], false, ![0, 3, 7, 7], []⟩

def slots1419 : ℕ := 0x1f806080000020
def order1419 : ℕ := 0x6803301900c404c030017809400a01f

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1419 :
    verify test1419 checked1419.family.directions slots1419 order1419 = true := by
  decide +kernel

def proof1419 : Proof :=
  ⟨⟨15637342331177406483, 1, 378627, _, recipe1419, checked1419⟩,
    primes10, verify_balanced certificate1419⟩

-- (13,1420) K16140901064820260871
def test1420 : Test 11 :=
  ⟨![0, 2, 3, 4], ![1, 2, 5, 6], false, ![0, 2, 3, 5], []⟩

def slots1420 : ℕ := 0xfffefed8dcf8fefefefffed8d0f8fffed8d0d0fefed8d8d8fafbfbe8a8f8fbfbfba8a8e800a8a8a8e800a8a8a8e800e9888888fff
def order1420 : ℕ := 0x2001603f06e801c0140d706a80180120cf06686283161880c384482261100bf01440a604f0bb80081f40f807b80042d41680b300002c41600af024412608f0a702641360970a785282961480a385082861400a683041860bf09b81a40d606709301c40e606f093848824612008f846823611809286083061800bf810408604707f01240960df07f83ec2e41700b703801c40f0077807c1d40e807383841c60f208003641b60d80cc03441a60d00c803241960ca06384e827613909c01e40f60b803b801407203a01b80101520a8053800c1420a004f85482a61510a805682b61590ac022411608a04385582ae1550aa02e41760ba05b84a825612909404c826613109801840c606202f84b825e12d09605e82f61790bc04082060f308404282161010d000ec1620b0057841820e0fd0ce006c05202a013808c1d602b00b804c01e1a2084867820a19a06d06581a819206906381981a30d0867c33a19b0cc865c32a1930c8863c31a0b305902b41580ab05502941480a305102741381730b885bc2da16b0b4859c2ca1630b0857c2ba024

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1420 :
    verify test1420 checked1420.family.directions slots1420 order1420 = true := by
  decide +kernel

def proof1420 : Proof :=
  ⟨⟨16140901064820260871, 1, 2154723, _, recipe1420, checked1420⟩,
    primes11, verify_balanced certificate1420⟩

-- (13,1421) K16158915463810667093
def test1421 : Test 10 :=
  ⟨![0, 1, 2, 3], ![0, 4, 5, 6], false, ![1, 2, 3, 6], []⟩

def slots1421 : ℕ := 0x130c310
def order1421 : ℕ := 0xc005402800f0070024010004

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1421 :
    verify test1421 checked1421.family.directions slots1421 order1421 = true := by
  decide +kernel

def proof1421 : Proof :=
  ⟨⟨16158915463810667093, 1, 885799, _, recipe1421, checked1421⟩,
    primes10, verify_balanced certificate1421⟩

def part243 : List (ℕ × Proof) :=
  [(1409, proof1409), (1410, proof1410), (1411, proof1411), (1413, proof1413), (1414, proof1414), (1415, proof1415), (1416, proof1416), (1417, proof1417), (1418, proof1418), (1419, proof1419), (1420, proof1420), (1421, proof1421)]

end QubitSettings.Seven.Census.Thirteen.Ordinary
