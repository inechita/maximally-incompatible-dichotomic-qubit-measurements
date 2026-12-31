import QubitMeasurements.Seven.Parallel13Cases05

/-!
# Thirteen-contact parallelism certificates, part 6
-/

namespace QubitSettings.Seven.Census.Thirteen.Perpendicular

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

-- (13,745) K36310271998922181, 12 rays
def test0745 : Parallel.Test :=
  ⟨5, 6, ![0, 0, 1, 1, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0], 0, (-1), 1, 1⟩

theorem valid0745 : test0745.WithProbe checked0745.family.directions := by
  decide +kernel

theorem screen0745 : Parallel.screen (literal (36310271998922181, 0, 548387)) = true := by
  decide +kernel

def proof0745 : Proof :=
  ⟨⟨36310271998922181, 0, 548387, _, recipe0745, checked0745⟩,
    test0745, valid0745, screen0745⟩

-- (13,748) K36592323053945093, 11 rays
def test0748 : Parallel.Test :=
  ⟨1, 2, ![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, -1], 3, (-1), 1, 1⟩

theorem valid0748 : test0748.WithProbe checked0748.family.directions := by
  decide +kernel

theorem screen0748 : Parallel.screen (literal (36592323053945093, 1, 1902153)) = true := by
  decide +kernel

def proof0748 : Proof :=
  ⟨⟨36592323053945093, 1, 1902153, _, recipe0748, checked0748⟩,
    test0748, valid0748, screen0748⟩

-- (13,764) K38562123349004723, 11 rays
def test0764 : Parallel.Test :=
  ⟨3, 4, ![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, -1], 1, (-1), (-1), (-1)⟩

theorem valid0764 : test0764.WithProbe checked0764.family.directions := by
  decide +kernel

theorem screen0764 : Parallel.screen (literal (38562123349004723, 0, 53027)) = true := by
  decide +kernel

def proof0764 : Proof :=
  ⟨⟨38562123349004723, 0, 53027, _, recipe0764, checked0764⟩,
    test0764, valid0764, screen0764⟩

-- (13,777) K46724846134371623, 11 rays
def test0777 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 0, 0, 0, 1], ![1, -1, 0, 0, 0, 0, 0], 1, (-1), (-1), (-1)⟩

theorem valid0777 : test0777.WithProbe checked0777.family.directions := by
  decide +kernel

theorem screen0777 : Parallel.screen (literal (46724846134371623, 0, 158791)) = true := by
  decide +kernel

def proof0777 : Proof :=
  ⟨⟨46724846134371623, 0, 158791, _, recipe0777, checked0777⟩,
    test0777, valid0777, screen0777⟩

-- (13,820) K144115204349758535, 14 rays
def test0820 : Parallel.Test :=
  ⟨2, 3, ![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, -1], 1, (-1), (-1), (-1)⟩

theorem valid0820 : test0820.WithProbe checked0820.family.directions := by
  decide +kernel

theorem screen0820 : Parallel.screen (literal (144115204349758535, 0, 577091)) = true := by
  decide +kernel

def proof0820 : Proof :=
  ⟨⟨144115204349758535, 0, 577091, _, recipe0820, checked0820⟩,
    test0820, valid0820, screen0820⟩

-- (13,822) K144115325632382071, 12 rays
def test0822 : Parallel.Test :=
  ⟨3, 4, ![0, 0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 0, 0, 0], 1, (-1), (-1), (-1)⟩

theorem valid0822 : test0822.WithProbe checked0822.family.directions := by
  decide +kernel

theorem screen0822 : Parallel.screen (literal (144115325632382071, 0, 607939)) = true := by
  decide +kernel

def proof0822 : Proof :=
  ⟨⟨144115325632382071, 0, 607939, _, recipe0822, checked0822⟩,
    test0822, valid0822, screen0822⟩

def part06 : List (ℕ × Proof) :=
  [(745, proof0745),
   (748, proof0748),
   (764, proof0764),
   (777, proof0777),
   (820, proof0820),
   (822, proof0822)]

end QubitSettings.Seven.Census.Thirteen.Perpendicular
