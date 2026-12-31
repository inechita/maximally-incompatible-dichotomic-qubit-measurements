import QubitMeasurements.Seven.Parallel13Cases07

/-!
# Thirteen-contact parallelism certificates, part 8
-/

namespace QubitSettings.Seven.Census.Thirteen.Perpendicular

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

-- (13,1020) K2310953547850975239, 11 rays
def test1020 : Parallel.Test :=
  ⟨1, 3, ![0, 0, 0, 0, 0, 0, 1], ![1, 0, 1, 0, -1, -1, 0], 0, (-1), 1, 1⟩

theorem valid1020 : test1020.WithProbe checked1020.family.directions := by
  decide +kernel

theorem screen1020 : Parallel.screen (literal (2310953547850975239, 2, 2726180)) = true := by
  decide +kernel

def proof1020 : Proof :=
  ⟨⟨2310953547850975239, 2, 2726180, _, recipe1020, checked1020⟩,
    test1020, valid1020, screen1020⟩

-- (13,1036) K2449958197306434279, 12 rays
def test1036 : Parallel.Test :=
  ⟨5, 6, ![0, 0, 0, 1, 0, 0, 0], ![1, -1, -1, 0, 0, 0, 0], 4, (-1), 1, 1⟩

theorem valid1036 : test1036.WithProbe checked1036.family.directions := by
  decide +kernel

theorem screen1036 : Parallel.screen (literal (2449958197306434279, 0, 541177)) = true := by
  decide +kernel

def proof1036 : Proof :=
  ⟨⟨2449958197306434279, 0, 541177, _, recipe1036, checked1036⟩,
    test1036, valid1036, screen1036⟩

-- (13,1041) K2450239672268587239, 12 rays
def test1041 : Parallel.Test :=
  ⟨5, 6, ![0, 0, 0, 1, 0, 0, 0], ![1, -1, -1, 0, 0, 0, 0], 4, (-1), 1, 1⟩

theorem valid1041 : test1041.WithProbe checked1041.family.directions := by
  decide +kernel

theorem screen1041 : Parallel.screen (literal (2450239672268587239, 0, 542617)) = true := by
  decide +kernel

def proof1041 : Proof :=
  ⟨⟨2450239672268587239, 0, 542617, _, recipe1041, checked1041⟩,
    test1041, valid1041, screen1041⟩

-- (13,1077) K3458764516253339827, 10 rays
def test1077 : Parallel.Test :=
  ⟨3, 4, ![0, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, -1], 2, (-1), 1, 1⟩

theorem valid1077 : test1077.WithProbe checked1077.family.directions := by
  decide +kernel

theorem screen1077 : Parallel.screen (literal (3458764516253339827, 0, 167715)) = true := by
  decide +kernel

def proof1077 : Proof :=
  ⟨⟨3458764516253339827, 0, 167715, _, recipe1077, checked1077⟩,
    test1077, valid1077, screen1077⟩

-- (13,1111) K4611686089428586071, 12 rays
def test1111 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 1, 1, 0, 0, -1], ![0, 1, 0, 0, 0, 0, 0], 0, 1, 1, (-1)⟩

theorem valid1111 : test1111.WithProbe checked1111.family.directions := by
  decide +kernel

theorem screen1111 : Parallel.screen (literal (4611686089428586071, 1, 865361)) = true := by
  decide +kernel

def proof1111 : Proof :=
  ⟨⟨4611686089428586071, 1, 865361, _, recipe1111, checked1111⟩,
    test1111, valid1111, screen1111⟩

-- (13,1113) K4611686363283064147, 14 rays
def test1113 : Parallel.Test :=
  ⟨2, 3, ![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, -1], 0, (-1), 1, 1⟩

theorem valid1113 : test1113.WithProbe checked1113.family.directions := by
  decide +kernel

theorem screen1113 : Parallel.screen (literal (4611686363283064147, 0, 577093)) = true := by
  decide +kernel

def proof1113 : Proof :=
  ⟨⟨4611686363283064147, 0, 577093, _, recipe1113, checked1113⟩,
    test1113, valid1113, screen1113⟩

def part08 : List (ℕ × Proof) :=
  [(1020, proof1020),
   (1036, proof1036),
   (1041, proof1041),
   (1077, proof1077),
   (1111, proof1111),
   (1113, proof1113)]

end QubitSettings.Seven.Census.Thirteen.Perpendicular
