import QubitMeasurements.Seven.Parallel13Cases01

/-!
# Thirteen-contact parallelism certificates, part 2
-/

namespace QubitSettings.Seven.Census.Thirteen.Perpendicular

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

-- (13,34) K27380445783, 13 rays
def test0034 : Parallel.Test :=
  ⟨5, 6, ![0, 0, 0, 1, 0, 0, 0], ![1, -1, -1, 0, 0, 0, 0], 4, (-1), 1, 1⟩

theorem valid0034 : test0034.WithProbe checked0034.family.directions := by
  decide +kernel

theorem screen0034 : Parallel.screen (literal (27380445783, 0, 541419)) = true := by
  decide +kernel

def proof0034 : Proof :=
  ⟨⟨27380445783, 0, 541419, _, recipe0034, checked0034⟩,
    test0034, valid0034, screen0034⟩

-- (13,53) K73786597415, 13 rays
def test0053 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 1, 0, 0, -1], ![0, 1, 1, 0, 0, 0, 0], 0, 1, 1, (-1)⟩

theorem valid0053 : test0053.WithProbe checked0053.family.directions := by
  decide +kernel

theorem screen0053 : Parallel.screen (literal (73786597415, 1, 853905)) = true := by
  decide +kernel

def proof0053 : Proof :=
  ⟨⟨73786597415, 1, 853905, _, recipe0053, checked0053⟩,
    test0053, valid0053, screen0053⟩

-- (13,127) K302291882823, 11 rays
def test0127 : Parallel.Test :=
  ⟨2, 3, ![0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, -1], 4, (-1), 1, 1⟩

theorem valid0127 : test0127.WithProbe checked0127.family.directions := by
  decide +kernel

theorem screen0127 : Parallel.screen (literal (302291882823, 0, 2641475)) = true := by
  decide +kernel

def proof0127 : Proof :=
  ⟨⟨302291882823, 0, 2641475, _, recipe0127, checked0127⟩,
    test0127, valid0127, screen0127⟩

-- (13,165) K565878754439, 11 rays
def test0165 : Parallel.Test :=
  ⟨1, 2, ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 1, 0, 0], 3, 1, (-1), 1⟩

theorem valid0165 : test0165.WithProbe checked0165.family.directions := by
  decide +kernel

theorem screen0165 : Parallel.screen (literal (565878754439, 1, 805481)) = true := by
  decide +kernel

def proof0165 : Proof :=
  ⟨⟨565878754439, 1, 805481, _, recipe0165, checked0165⟩,
    test0165, valid0165, screen0165⟩

-- (13,169) K618626288603, 15 rays
def test0169 : Parallel.Test :=
  ⟨4, 5, ![0, 0, 0, 0, 0, 0, 1], ![1, -1, -1, 0, 0, 0, 0], 3, (-1), (-1), (-1)⟩

theorem valid0169 : test0169.WithProbe checked0169.family.directions := by
  decide +kernel

theorem screen0169 : Parallel.screen (literal (618626288603, 0, 134517)) = true := by
  decide +kernel

def proof0169 : Proof :=
  ⟨⟨618626288603, 0, 134517, _, recipe0169, checked0169⟩,
    test0169, valid0169, screen0169⟩

-- (13,261) K3371554048605, 10 rays
def test0261 : Parallel.Test :=
  ⟨3, 4, ![0, 0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 0, 0, 0], 1, (-1), (-1), (-1)⟩

theorem valid0261 : test0261.WithProbe checked0261.family.directions := by
  decide +kernel

theorem screen0261 : Parallel.screen (literal (3371554048605, 0, 608067)) = true := by
  decide +kernel

def proof0261 : Proof :=
  ⟨⟨3371554048605, 0, 608067, _, recipe0261, checked0261⟩,
    test0261, valid0261, screen0261⟩

def part02 : List (ℕ × Proof) :=
  [(34, proof0034),
   (53, proof0053),
   (127, proof0127),
   (165, proof0165),
   (169, proof0169),
   (261, proof0261)]

end QubitSettings.Seven.Census.Thirteen.Perpendicular
