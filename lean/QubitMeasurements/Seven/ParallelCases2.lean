import QubitMeasurements.Seven.ParallelCases1

/-!
# Shared perpendicular pairs at fourteen contacts, part 2
-/

namespace QubitSettings.Seven.Census.Fourteen.Perpendicular

-- Fourteen contacts, ID 71, K8820253310225
def test071 : Parallel.Test :=
  ⟨2, 3, ![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, -1], 1, (-1), (-1), (-1)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem valid071 : test071.Valid checked071.family.directions := by
  decide +kernel

-- Fourteen contacts, ID 142, K4820469429841415
def test142 : Parallel.Test :=
  ⟨0, 1, ![0, 0, 0, 0, 1, 1, 0], ![0, 0, 1, 1, 0, 0, 0], 6, 1, 1, (-1)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem valid142 : test142.Valid checked142.family.directions := by
  decide +kernel

-- Fourteen contacts, ID 165, K72339083242782939
def test165 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 1, 0, 0, -1], ![0, 1, 1, 0, 0, 0, 0], 0, 1, 1, (-1)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem valid165 : test165.Valid checked165.family.directions := by
  decide +kernel

def batch : List (ℕ × Proof) :=
  [(41, ⟨⟨702311075083, 1, 607817, _, recipe041, checked041⟩, test041, valid041⟩),
   (69, ⟨⟨5507229173043, 0, 607811, _, recipe069, checked069⟩, test069, valid069⟩),
   (71, ⟨⟨8820253310225, 0, 544323, _, recipe071, checked071⟩, test071, valid071⟩),
   (142, ⟨⟨4820469429841415, 1, 857109, _, recipe142, checked142⟩, test142, valid142⟩),
   (165, ⟨⟨72339083242782939, 1, 853777, _, recipe165, checked165⟩, test165, valid165⟩)]

end QubitSettings.Seven.Census.Fourteen.Perpendicular
