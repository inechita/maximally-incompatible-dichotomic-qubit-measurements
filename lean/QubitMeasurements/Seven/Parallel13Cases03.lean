import QubitMeasurements.Seven.Parallel13Cases02

/-!
# Thirteen-contact parallelism certificates, part 3
-/

namespace QubitSettings.Seven.Census.Thirteen.Perpendicular

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

-- (13,265) K4054466167253, 10 rays
def test0265 : Parallel.Test :=
  ⟨2, 3, ![0, 0, 0, 0, 0, 1, 1], ![1, -1, 0, 0, 0, 0, 0], 4, (-1), 1, 1⟩

theorem valid0265 : test0265.WithProbe checked0265.family.directions := by
  decide +kernel

theorem screen0265 : Parallel.screen (literal (4054466167253, 1, 610485)) = true := by
  decide +kernel

def proof0265 : Proof :=
  ⟨⟨4054466167253, 1, 610485, _, recipe0265, checked0265⟩,
    test0265, valid0265, screen0265⟩

-- (13,275) K4473342668339, 15 rays
def test0275 : Parallel.Test :=
  ⟨3, 4, ![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, -1], 1, (-1), (-1), (-1)⟩

theorem valid0275 : test0275.WithProbe checked0275.family.directions := by
  decide +kernel

theorem screen0275 : Parallel.screen (literal (4473342668339, 0, 52835)) = true := by
  decide +kernel

def proof0275 : Proof :=
  ⟨⟨4473342668339, 0, 52835, _, recipe0275, checked0275⟩,
    test0275, valid0275, screen0275⟩

-- (13,282) K5497565611607, 13 rays
def test0282 : Parallel.Test :=
  ⟨5, 6, ![0, 0, 0, 1, 0, 0, 0], ![1, -1, -1, 0, 0, 0, 0], 1, (-1), (-1), (-1)⟩

theorem valid0282 : test0282.WithProbe checked0282.family.directions := by
  decide +kernel

theorem screen0282 : Parallel.screen (literal (5497565611607, 0, 541163)) = true := by
  decide +kernel

def proof0282 : Proof :=
  ⟨⟨5497565611607, 0, 541163, _, recipe0282, checked0282⟩,
    test0282, valid0282, screen0282⟩

-- (13,342) K41781443175991, 11 rays
def test0342 : Parallel.Test :=
  ⟨1, 2, ![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, -1], 4, (-1), 1, 1⟩

theorem valid0342 : test0342.WithProbe checked0342.family.directions := by
  decide +kernel

theorem screen0342 : Parallel.screen (literal (41781443175991, 0, 609865)) = true := by
  decide +kernel

def proof0342 : Proof :=
  ⟨⟨41781443175991, 0, 609865, _, recipe0342, checked0342⟩,
    test0342, valid0342, screen0342⟩

-- (13,366) K79224967942167, 13 rays
def test0366 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 1, 1, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0], 6, (-1), (-1), (-1)⟩

theorem valid0366 : test0366.WithProbe checked0366.family.directions := by
  decide +kernel

theorem screen0366 : Parallel.screen (literal (79224967942167, 0, 552007)) = true := by
  decide +kernel

def proof0366 : Proof :=
  ⟨⟨79224967942167, 0, 552007, _, recipe0366, checked0366⟩,
    test0366, valid0366, screen0366⟩

-- (13,425) K211106232955479, 12 rays
def test0425 : Parallel.Test :=
  ⟨5, 6, ![0, 0, 0, 1, 0, 0, 0], ![1, -1, -1, 0, 0, 0, 0], 1, (-1), (-1), (-1)⟩

theorem valid0425 : test0425.WithProbe checked0425.family.directions := by
  decide +kernel

theorem screen0425 : Parallel.screen (literal (211106232955479, 0, 541931)) = true := by
  decide +kernel

def proof0425 : Proof :=
  ⟨⟨211106232955479, 0, 541931, _, recipe0425, checked0425⟩,
    test0425, valid0425, screen0425⟩

def part03 : List (ℕ × Proof) :=
  [(265, proof0265),
   (275, proof0275),
   (282, proof0282),
   (342, proof0342),
   (366, proof0366),
   (425, proof0425)]

end QubitSettings.Seven.Census.Thirteen.Perpendicular
