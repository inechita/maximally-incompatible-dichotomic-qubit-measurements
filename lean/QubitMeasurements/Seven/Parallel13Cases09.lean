import QubitMeasurements.Seven.Parallel13Cases08

/-!
# Thirteen-contact parallelism certificates, part 9
-/

namespace QubitSettings.Seven.Census.Thirteen.Perpendicular

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

-- (13,1204) K5209257393984454739, 13 rays
def test1204 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 1, 0, 0, -1], ![0, 1, 1, 0, 0, 0, 0], 0, 1, 1, (-1)⟩

theorem valid1204 : test1204.WithProbe checked1204.family.directions := by
  decide +kernel

theorem screen1204 : Parallel.screen (literal (5209257393984454739, 1, 855937)) = true := by
  decide +kernel

def proof1204 : Proof :=
  ⟨⟨5209257393984454739, 1, 855937, _, recipe1204, checked1204⟩,
    test1204, valid1204, screen1204⟩

-- (13,1279) K6980579929230409735, 16 rays
def test1279 : Parallel.Test :=
  ⟨4, 5, ![0, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, -1], 3, (-1), 1, 1⟩

theorem valid1279 : test1279.WithProbe checked1279.family.directions := by
  decide +kernel

theorem screen1279 : Parallel.screen (literal (6980579929230409735, 0, 396657)) = true := by
  decide +kernel

def proof1279 : Proof :=
  ⟨⟨6980579929230409735, 0, 396657, _, recipe1279, checked1279⟩,
    test1279, valid1279, screen1279⟩

-- (13,1285) K7061644217377886535, 12 rays
def test1285 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 1, 0, 0, -1], ![0, 0, 1, 0, 0, 0, 0], 6, 1, (-1), 1⟩

theorem valid1285 : test1285.WithProbe checked1285.family.directions := by
  decide +kernel

theorem screen1285 : Parallel.screen (literal (7061644217377886535, 1, 855055)) = true := by
  decide +kernel

def proof1285 : Proof :=
  ⟨⟨7061644217377886535, 1, 855055, _, recipe1285, checked1285⟩,
    test1285, valid1285, screen1285⟩

-- (13,1296) K8070450808249913671, 12 rays
def test1296 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 1, 0, 0, -1], ![0, 1, 1, 0, 0, 0, 0], 0, 1, 1, (-1)⟩

theorem valid1296 : test1296.WithProbe checked1296.family.directions := by
  decide +kernel

theorem screen1296 : Parallel.screen (literal (8070450808249913671, 1, 855841)) = true := by
  decide +kernel

def proof1296 : Proof :=
  ⟨⟨8070450808249913671, 1, 855841, _, recipe1296, checked1296⟩,
    test1296, valid1296, screen1296⟩

-- (13,1381) K11648841911170695309, 10 rays
def test1381 : Parallel.Test :=
  ⟨1, 2, ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 1, 0, 0], 3, 1, (-1), 1⟩

theorem valid1381 : test1381.WithProbe checked1381.family.directions := by
  decide +kernel

theorem screen1381 : Parallel.screen (literal (11648841911170695309, 1, 838241)) = true := by
  decide +kernel

def proof1381 : Proof :=
  ⟨⟨11648841911170695309, 1, 838241, _, recipe1381, checked1381⟩,
    test1381, valid1381, screen1381⟩

def part09 : List (ℕ × Proof) :=
  [(1204, proof1204),
   (1279, proof1279),
   (1285, proof1285),
   (1296, proof1296),
   (1381, proof1381)]

end QubitSettings.Seven.Census.Thirteen.Perpendicular
