import QubitMeasurements.Seven.Parallel13Cases06

/-!
# Thirteen-contact parallelism certificates, part 7
-/

namespace QubitSettings.Seven.Census.Thirteen.Perpendicular

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

-- (13,831) K144117395975307739, 13 rays
def test0831 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 1, 0, 0, -1], ![0, 1, 1, 0, 0, 0, 0], 0, 1, 1, (-1)⟩

theorem valid0831 : test0831.WithProbe checked0831.family.directions := by
  decide +kernel

theorem screen0831 : Parallel.screen (literal (144117395975307739, 1, 855825)) = true := by
  decide +kernel

def proof0831 : Proof :=
  ⟨⟨144117395975307739, 1, 855825, _, recipe0831, checked0831⟩,
    test0831, valid0831, screen0831⟩

-- (13,947) K725923964936915039, 15 rays
def test0947 : Parallel.Test :=
  ⟨3, 4, ![0, 0, 0, 0, 0, 0, 1], ![1, -1, 0, 0, 0, 0, 0], 2, (-1), (-1), (-1)⟩

theorem valid0947 : test0947.WithProbe checked0947.family.directions := by
  decide +kernel

theorem screen0947 : Parallel.screen (literal (725923964936915039, 0, 155759)) = true := by
  decide +kernel

def proof0947 : Proof :=
  ⟨⟨725923964936915039, 0, 155759, _, recipe0947, checked0947⟩,
    test0947, valid0947, screen0947⟩

-- (13,952) K864694434510406741, 11 rays
def test0952 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 1, 0, 0, -1], ![0, 1, 1, 0, 0, 0, 0], 0, 1, 1, (-1)⟩

theorem valid0952 : test0952.WithProbe checked0952.family.directions := by
  decide +kernel

theorem screen0952 : Parallel.screen (literal (864694434510406741, 1, 2950929)) = true := by
  decide +kernel

def proof0952 : Proof :=
  ⟨⟨864694434510406741, 1, 2950929, _, recipe0952, checked0952⟩,
    test0952, valid0952, screen0952⟩

-- (13,986) K2305843021024883287, 11 rays
def test0986 : Parallel.Test :=
  ⟨0, 1, ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 1, 1, 0], 2, 1, (-1), 1⟩

theorem valid0986 : test0986.WithProbe checked0986.family.directions := by
  decide +kernel

theorem screen0986 : Parallel.screen (literal (2305843021024883287, 1, 905260)) = true := by
  decide +kernel

def proof0986 : Proof :=
  ⟨⟨2305843021024883287, 1, 905260, _, recipe0986, checked0986⟩,
    test0986, valid0986, screen0986⟩

-- (13,990) K2305843021679297543, 13 rays
def test0990 : Parallel.Test :=
  ⟨0, 1, ![0, 0, 0, 0, 1, 1, 0], ![0, 0, 1, 1, 0, 0, 0], 6, 1, 1, (-1)⟩

theorem valid0990 : test0990.WithProbe checked0990.family.directions := by
  decide +kernel

theorem screen0990 : Parallel.screen (literal (2305843021679297543, 1, 865301)) = true := by
  decide +kernel

def proof0990 : Proof :=
  ⟨⟨2305843021679297543, 1, 865301, _, recipe0990, checked0990⟩,
    test0990, valid0990, screen0990⟩

-- (13,1018) K2306898746534875157, 12 rays
def test1018 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 1, 0, 0, -1], ![0, 1, 1, 0, 0, 0, 0], 0, 1, 1, (-1)⟩

theorem valid1018 : test1018.WithProbe checked1018.family.directions := by
  decide +kernel

theorem screen1018 : Parallel.screen (literal (2306898746534875157, 1, 855441)) = true := by
  decide +kernel

def proof1018 : Proof :=
  ⟨⟨2306898746534875157, 1, 855441, _, recipe1018, checked1018⟩,
    test1018, valid1018, screen1018⟩

def part07 : List (ℕ × Proof) :=
  [(831, proof0831),
   (947, proof0947),
   (952, proof0952),
   (986, proof0986),
   (990, proof0990),
   (1018, proof1018)]

end QubitSettings.Seven.Census.Thirteen.Perpendicular
