import QubitMeasurements.Seven.Minor13Cases212

/-!
# Ordinary signed minors with thirteen contacts, part 213
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

open Minor

-- (13,1231) K6052842387427821607
def test1231 : Test 11 :=
  ⟨![0, 1, 2, 5], ![0, 3, 4, 5], true, ![1, 4, 6, 7], []⟩

def slots1231 : ℕ := 0x3ffedf49a6db492513db7db7d27d24820410b6d06db6d06dfeddff26d045b6d06dfefdff
def order1231 : ℕ := 0x44421e10c085010408410e08184001fe03e01b03e41ee0f407983c41dc0f607583a01e00e507101780be059029016c0b405302e01580a004f027005802e011005004c02400b00a0038010007003013009200400083601980a706c83341a80d306883381ae0cb064030016809a06383141840c105a82841ac0bf05e03401720b606502cc1600be05902501880ad055023c11208a046821c10808c04301f80fa07b03d01e00ee07103901d40de06c03a01b80cc06500e81880c011d02e846c23805702a04682321180268014094048085811420c10901f80f02100fd07d03801b803201800bc05202a016809c04802c01300780c601b00d006022e01508a845801e00c08a044c22404b001800800000d

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1231 :
    verify test1231 checked1231.family.directions slots1231 order1231 = true := by
  decide +kernel

def proof1231 : Proof :=
  ⟨⟨6052842387427821607, 0, 708961, _, recipe1231, checked1231⟩,
    primes11, verify_balanced certificate1231⟩

-- (13,1232) K6090275174895845387
def test1232 : Test 9 :=
  ⟨![0, 1, 3, 4], ![1, 2, 5, 6], true, ![0, 1, 2, 3], []⟩

def slots1232 : ℕ := 0x7a28e2eeb9a29a68a68ab9b000000000001
def order1232 : ℕ := 0x32018c0b0057029014408c04504282280c207f02e816c0f208902a81cc11004f040812c09207b043810c0ea03801b81e80e206f01f81b40d6069034019c0e406e01e80d006603901880c0076000

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1232 :
    verify test1232 checked1232.family.directions slots1232 order1232 = true := by
  decide +kernel

def proof1232 : Proof :=
  ⟨⟨6090275174895845387, 1, 1933924, _, recipe1232, checked1232⟩,
    primes9, verify_balanced certificate1232⟩

-- (13,1233) K6093370295858561315
def test1233 : Test 9 :=
  ⟨![2, 3, 4, 5], ![0, 1, 2, 6], false, ![0, 0, 2, 3], []⟩

def slots1233 : ℕ := 0x10880480df40000000
def order1233 : ℕ := 0x2400f008004603f022008804203b01900bc04c027

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1233 :
    verify test1233 checked1233.family.directions slots1233 order1233 = true := by
  decide +kernel

def proof1233 : Proof :=
  ⟨⟨6093370295858561315, 1, 2954761, _, recipe1233, checked1233⟩,
    primes9, verify_balanced certificate1233⟩

-- (13,1235) K6341068276562398491
def test1235 : Test 10 :=
  ⟨![0, 1, 4, 5], ![2, 3, 5, 6], false, ![0, 1, 4, 5], []⟩

def slots1235 : ℕ := 0x7776eef800f03dfabff00000fff28ffbfdff800ff810dedede0
def order1235 : ℕ := 0xf007005401a02d0160320188006015001418009904a02ec16409804982dc16209704902cc16005502a01480a004f00b00b805602901d810018a0c1014009c11e08d04581ac0d206a034019c0cc065032018c0c40be05d02f41720b605a8258122090057822410e0880430214108083041020410001b009805c05e01a009010418c00b005001c07c05b03081800ba05102b81580a6047026812c09203d021810807e046026012809003c06503241840a0051828814204400c0040010020

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate1235 :
    verify test1235 checked1235.family.directions slots1235 order1235 = true := by
  decide +kernel

def proof1235 : Proof :=
  ⟨⟨6341068276562398491, 1, 809569, _, recipe1235, checked1235⟩,
    primes10, verify_balanced certificate1235⟩

def part213 : List (ℕ × Proof) :=
  [(1231, proof1231), (1232, proof1232), (1233, proof1233), (1235, proof1235)]

end QubitSettings.Seven.Census.Thirteen.Ordinary
