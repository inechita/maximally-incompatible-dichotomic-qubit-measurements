import QubitMeasurements.Seven.Parallel13Cases03

/-!
# Thirteen-contact parallelism certificates, part 4
-/

namespace QubitSettings.Seven.Census.Thirteen.Perpendicular

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

-- (13,430) K246565482869331, 12 rays
def test0430 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 1, 1, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0], 6, (-1), (-1), (-1)⟩

theorem valid0430 : test0430.WithProbe checked0430.family.directions := by
  decide +kernel

theorem screen0430 : Parallel.screen (literal (246565482869331, 0, 551015)) = true := by
  decide +kernel

def proof0430 : Proof :=
  ⟨⟨246565482869331, 0, 551015, _, recipe0430, checked0430⟩,
    test0430, valid0430, screen0430⟩

-- (13,435) K253987186345251, 12 rays
def test0435 : Parallel.Test :=
  ⟨3, 4, ![0, 1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, -1], 2, (-1), 1, 1⟩

theorem valid0435 : test0435.WithProbe checked0435.family.directions := by
  decide +kernel

theorem screen0435 : Parallel.screen (literal (253987186345251, 0, 167523)) = true := by
  decide +kernel

def proof0435 : Proof :=
  ⟨⟨253987186345251, 0, 167523, _, recipe0435, checked0435⟩,
    test0435, valid0435, screen0435⟩

-- (13,449) K281621005722741, 12 rays
def test0449 : Parallel.Test :=
  ⟨5, 6, ![0, 0, 0, 0, 1, 0, 0], ![1, -1, -1, 0, 0, 0, 0], 0, 1, (-1), 1⟩

theorem valid0449 : test0449.WithProbe checked0449.family.directions := by
  decide +kernel

theorem screen0449 : Parallel.screen (literal (281621005722741, 1, 83151)) = true := by
  decide +kernel

def proof0449 : Proof :=
  ⟨⟨281621005722741, 1, 83151, _, recipe0449, checked0449⟩,
    test0449, valid0449, screen0449⟩

-- (13,453) K281625502222381, 12 rays
def test0453 : Parallel.Test :=
  ⟨5, 6, ![0, 0, 1, 1, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0], 4, (-1), 1, 1⟩

theorem valid0453 : test0453.WithProbe checked0453.family.directions := by
  decide +kernel

theorem screen0453 : Parallel.screen (literal (281625502222381, 0, 544271)) = true := by
  decide +kernel

def proof0453 : Proof :=
  ⟨⟨281625502222381, 0, 544271, _, recipe0453, checked0453⟩,
    test0453, valid0453, screen0453⟩

-- (13,473) K285879468012547, 11 rays
def test0473 : Parallel.Test :=
  ⟨5, 6, ![0, 0, 0, 0, 1, 0, 0], ![1, -1, 0, 0, 0, 0, 0], 0, 1, (-1), 1⟩

theorem valid0473 : test0473.WithProbe checked0473.family.directions := by
  decide +kernel

theorem screen0473 : Parallel.screen (literal (285879468012547, 1, 73255)) = true := by
  decide +kernel

def proof0473 : Proof :=
  ⟨⟨285879468012547, 1, 73255, _, recipe0473, checked0473⟩,
    test0473, valid0473, screen0473⟩

-- (13,484) K351861437874357, 11 rays
def test0484 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 1, 0, 0, -1], ![0, 1, 1, 0, 0, 0, 0], 0, 1, 1, (-1)⟩

theorem valid0484 : test0484.WithProbe checked0484.family.directions := by
  decide +kernel

theorem screen0484 : Parallel.screen (literal (351861437874357, 1, 2952961)) = true := by
  decide +kernel

def proof0484 : Proof :=
  ⟨⟨351861437874357, 1, 2952961, _, recipe0484, checked0484⟩,
    test0484, valid0484, screen0484⟩

def part04 : List (ℕ × Proof) :=
  [(430, proof0430),
   (435, proof0435),
   (449, proof0449),
   (453, proof0453),
   (473, proof0473),
   (484, proof0484)]

end QubitSettings.Seven.Census.Thirteen.Perpendicular
