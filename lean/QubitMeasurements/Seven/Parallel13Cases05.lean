import QubitMeasurements.Seven.Parallel13Cases04

/-!
# Thirteen-contact parallelism certificates, part 5
-/

namespace QubitSettings.Seven.Census.Thirteen.Perpendicular

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

-- (13,508) K563499726161383, 12 rays
def test0508 : Parallel.Test :=
  ⟨5, 6, ![0, 0, 0, 1, 0, 0, 0], ![1, -1, -1, 0, 0, 0, 0], 4, (-1), 1, 1⟩

theorem valid0508 : test0508.WithProbe checked0508.family.directions := by
  decide +kernel

theorem screen0508 : Parallel.screen (literal (563499726161383, 0, 542411)) = true := by
  decide +kernel

def proof0508 : Proof :=
  ⟨⟨563499726161383, 0, 542411, _, recipe0508, checked0508⟩,
    test0508, valid0508, screen0508⟩

-- (13,575) K1970333427239623, 10 rays
def test0575 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 0, 0, 0, 1], ![1, -1, -1, 0, 0, 0, 0], 1, (-1), (-1), (-1)⟩

theorem valid0575 : test0575.WithProbe checked0575.family.directions := by
  decide +kernel

theorem screen0575 : Parallel.screen (literal (1970333427239623, 0, 134951)) = true := by
  decide +kernel

def proof0575 : Proof :=
  ⟨⟨1970333427239623, 0, 134951, _, recipe0575, checked0575⟩,
    test0575, valid0575, screen0575⟩

-- (13,583) K2251945910473783, 12 rays
def test0583 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 0, 0, 0, 1], ![1, -1, 0, 0, 0, 0, 0], 2, (-1), (-1), (-1)⟩

theorem valid0583 : test0583.WithProbe checked0583.family.directions := by
  decide +kernel

theorem screen0583 : Parallel.screen (literal (2251945910473783, 0, 157799)) = true := by
  decide +kernel

def proof0583 : Proof :=
  ⟨⟨2251945910473783, 0, 157799, _, recipe0583, checked0583⟩,
    test0583, valid0583, screen0583⟩

-- (13,605) K2814801309996055, 10 rays
def test0605 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 1, 0, 0, -1], ![0, 1, 1, 0, 0, 0, 0], 0, 1, 1, (-1)⟩

theorem valid0605 : test0605.WithProbe checked0605.family.directions := by
  decide +kernel

theorem screen0605 : Parallel.screen (literal (2814801309996055, 1, 853841)) = true := by
  decide +kernel

def proof0605 : Proof :=
  ⟨⟨2814801309996055, 1, 853841, _, recipe0605, checked0605⟩,
    test0605, valid0605, screen0605⟩

-- (13,712) K36028815013581213, 11 rays
def test0712 : Parallel.Test :=
  ⟨5, 6, ![0, 0, 1, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0], 0, (-1), 1, 1⟩

theorem valid0712 : test0712.WithProbe checked0712.family.directions := by
  decide +kernel

theorem screen0712 : Parallel.screen (literal (36028815013581213, 0, 640547)) = true := by
  decide +kernel

def proof0712 : Proof :=
  ⟨⟨36028815013581213, 0, 640547, _, recipe0712, checked0712⟩,
    test0712, valid0712, screen0712⟩

-- (13,730) K36038177232782173, 11 rays
def test0730 : Parallel.Test :=
  ⟨3, 4, ![0, 0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 0, 0, 0], 1, (-1), (-1), (-1)⟩

theorem valid0730 : test0730.WithProbe checked0730.family.directions := by
  decide +kernel

theorem screen0730 : Parallel.screen (literal (36038177232782173, 0, 611907)) = true := by
  decide +kernel

def proof0730 : Proof :=
  ⟨⟨36038177232782173, 0, 611907, _, recipe0730, checked0730⟩,
    test0730, valid0730, screen0730⟩

def part05 : List (ℕ × Proof) :=
  [(508, proof0508),
   (575, proof0575),
   (583, proof0583),
   (605, proof0605),
   (712, proof0712),
   (730, proof0730)]

end QubitSettings.Seven.Census.Thirteen.Perpendicular
