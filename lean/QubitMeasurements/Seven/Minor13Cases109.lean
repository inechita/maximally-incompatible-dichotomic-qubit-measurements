import QubitMeasurements.Seven.Minor13Cases108

/-!
# Ordinary signed minors with thirteen contacts, part 109
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

open Minor

-- (13,697) K18858823439966835
def test0697 : Test 10 :=
  ⟨![2, 3, 4, 5], ![0, 1, 2, 6], false, ![0, 0, 7, 8], []⟩

def slots0697 : ℕ := 0x1e9304ff39b27f800100
def order0697 : ℕ := 0x80047022010409804b02500e806e03601800b405802b014009c04201e00e807003601800b806803203201880d40920340198094048008

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0697 :
    verify test0697 checked0697.family.directions slots0697 order0697 = true := by
  decide +kernel

def proof0697 : Proof :=
  ⟨⟨18858823439966835, 0, 610081, _, recipe0697, checked0697⟩,
    primes10, verify_balanced certificate0697⟩

-- (13,698) K19140307279155997
def test0698 : Test 9 :=
  ⟨![0, 1, 2, 3], ![0, 4, 5, 6], false, ![1, 2, 3, 7], []⟩

def slots0698 : ℕ := 0x1ffeb81d7efe23ff80040400000db0db0dbe
def order0698 : ℕ := 0x2c816010e06e042819c106082040821810808a03e81ec0f806c03281cc0d406303f82300da07402101c80d2070045819811203a04401880c2023010007404401f00e005c02801100b004c02000b004001401400700201ac0ae05402a81900ac05302901740a20500278008002003

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0698 :
    verify test0698 checked0698.family.directions slots0698 order0698 = true := by
  decide +kernel

def proof0698 : Proof :=
  ⟨⟨19140307279155997, 1, 640297, _, recipe0698, checked0698⟩,
    primes9, verify_balanced certificate0698⟩

-- (13,699) K19140341635748615
def test0699 : Test 10 :=
  ⟨![0, 1, 4, 6], ![2, 3, 5, 6], false, ![0, 2, 3, 6], []⟩

def slots0699 : ℕ := 0x1fffffc47fffff11effffc453f4f811c4711c450397c0a076f8140edd00000020a23ba2223bbb86619807e01f807a01e0000000000600000
def order0699 : ℕ := 0xb908e02bc16a15a055828416009d05602c4202097056854012609904c02541280a9073023c14a172045824412008d04604982161b509206e43361b30db847420419708486bc3221950cc84500f007708901b80c006c03586783281ab08d86d032c1a90d6866031c18d08006a831818b0c783e40d406907b81b40be05e02e83c01ce17907705f42e61770bd85d82e016f07285e02dc16d0b883780b805b06e01480a205002785882b015b0b006e03341590ae85702a41510ab06b832014f0a9844c1f004d060811008604202086f03761ba0d4069c34c1440a1850836419d0ce062829011809d045822a1800bf85f82d816b0b504c025e12e0db06c43601a20c4862027c13909c06b03261920c203f81fa13407d83e82f41750ba05981c60e209503801be08204081f00f601600a821810a0bb

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0699 :
    verify test0699 checked0699.family.directions slots0699 order0699 = true := by
  decide +kernel

def proof0699 : Proof :=
  ⟨⟨19140341635748615, 1, 611405, _, recipe0699, checked0699⟩,
    primes10, verify_balanced certificate0699⟩

-- (13,701) K20268431707542043
def test0701 : Test 9 :=
  ⟨![0, 1, 2, 4], ![2, 3, 5, 6], true, ![0, 1, 2, 6], []⟩

def slots0701 : ℕ := 0x1fe005007800000000000001000
def order0701 : ℕ := 0x1900c606203081a00ce066032812809005602a012408e00c

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0701 :
    verify test0701 checked0701.family.directions slots0701 order0701 = true := by
  decide +kernel

def proof0701 : Proof :=
  ⟨⟨20268431707542043, 1, 366087, _, recipe0701, checked0701⟩,
    primes9, verify_balanced certificate0701⟩

-- (13,702) K20548021192954371
def test0702 : Test 11 :=
  ⟨![2, 3, 4, 5], ![0, 1, 2, 6], false, ![0, 0, 1, 2], []⟩

def slots0702 : ℕ := 0x3ffffffffffdb6db6db6db6db6db6db6c9000090240902409064
def order0702 : ℕ := 0x13c09c04b06581201940c3061031c18a0c606202f417803705f80d017c0b705b02ec1720ba05c02c41600b505982d01640a305002b015409d04d029c14a0a6052024411c0ad055828813e0af057027013209704a02581260a9054024011a023010022810e085041021010207f03e01f80f607903b01e00ea07303801c80de00f00601b00d206703201980c606102f01800ba05b02c01680ae05502901500a20cd06603241900c106000b405408b044006402c06d0350014004006

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0702 :
    verify test0702 checked0702.family.directions slots0702 order0702 = true := by
  decide +kernel

def proof0702 : Proof :=
  ⟨⟨20548021192954371, 1, 2954501, _, recipe0702, checked0702⟩,
    primes11, verify_balanced certificate0702⟩

-- (13,703) K20831377364619861
def test0703 : Test 10 :=
  ⟨![2, 3, 4, 5], ![0, 1, 2, 6], false, ![0, 0, 2, 3], []⟩

def slots0703 : ℕ := 0xdb6c2800244440
def order0703 : ℕ := 0x1201b003806603101800b805a02b015009406e0340050018046015

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0703 :
    verify test0703 checked0703.family.directions slots0703 order0703 = true := by
  decide +kernel

def proof0703 : Proof :=
  ⟨⟨20831377364619861, 1, 2954757, _, recipe0703, checked0703⟩,
    primes10, verify_balanced certificate0703⟩

-- (13,704) K21392129368543765
def test0704 : Test 9 :=
  ⟨![0, 1, 2, 3], ![0, 4, 5, 6], true, ![0, 2, 2, 7], []⟩

def slots0704 : ℕ := 0x1de001e0110001ff
def order0704 : ℕ := 0x7603c00000d407403801b000c050008003801804e026012801400801c0010004030037

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0704 :
    verify test0704 checked0704.family.directions slots0704 order0704 = true := by
  decide +kernel

def proof0704 : Proof :=
  ⟨⟨21392129368543765, 1, 886403, _, recipe0704, checked0704⟩,
    primes9, verify_balanced certificate0704⟩

-- (13,705) K22799490295598631
def test0705 : Test 10 :=
  ⟨![2, 3, 4, 5], ![0, 1, 2, 6], false, ![0, 0, 3, 4], []⟩

def slots0705 : ℕ := 0x3e2a2a3afbbf1db7b6ffdfdbdb7f69fc248490f21f8100400e01f8100000e0fff0000000000000000000000000000000400
def order0705 : ℕ := 0x92048824011e1810c285fc2fa08a04405dc2ea08e04685bc2da1580ab84d01601530a8854029c14d0a604402921480a3051428613c0b505a42d01650b204d4274132097849c24811c08c842421c10608183ec1f00f0076839428213709b04b025612109002e4270130096849424411a08b837001413f0b002ec2ac15d05c06243101870c305c42e008c04585e41121400b082f027a15e099847c23c09b09505ac228113089044429610f07983c81e20fe0b383a01ce0e60a103901c60c706303141a416309f057c17413b0aa02dc23a09a04c84a02b8093

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0705 :
    verify test0705 checked0705.family.directions slots0705 order0705 = true := by
  decide +kernel

def proof0705 : Proof :=
  ⟨⟨22799490295598631, 1, 857865, _, recipe0705, checked0705⟩,
    primes10, verify_balanced certificate0705⟩

-- (13,706) K27022095980562195
def test0706 : Test 9 :=
  ⟨![0, 1, 2, 3], ![3, 4, 5, 6], false, ![0, 1, 3, 5], []⟩

def slots0706 : ℕ := 0xffffff55fffffbffffff27c6f
def order0706 : ℕ := 0x18c01a06100d816c01605900b814c0a4051028017c0b405d02c015c0ac05502a013c09c04d02600ac054003001009c04c025012008c04402101000dc06c03501a00cc06401f00f010c08401900c00fc07c03d01e00ec07403901c001800a029014005402801100e807009006000d00bc082040022017002c04a031003008c05e005000400002d01600c406000e

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem certificate0706 :
    verify test0706 checked0706.family.directions slots0706 order0706 = true := by
  decide +kernel

def proof0706 : Proof :=
  ⟨⟨27022095980562195, 0, 607325, _, recipe0706, checked0706⟩,
    primes9, verify_balanced certificate0706⟩

def part109 : List (ℕ × Proof) :=
  [(697, proof0697), (698, proof0698), (699, proof0699), (701, proof0701), (702, proof0702), (703, proof0703), (704, proof0704), (705, proof0705), (706, proof0706)]

end QubitSettings.Seven.Census.Thirteen.Ordinary
