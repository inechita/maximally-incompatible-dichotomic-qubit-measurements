import QubitMeasurements.Seven.A4Rejection

/-!
# Packed instructions for local box proofs

Read two bits for the head. A fork takes ten more bits for the left
subtree size in leaves. A leaf takes two bits. Each full binary tree of
n leaves thus uses 14n − 12 bits. Each block ends with a high sentinel.
Soundness does not depend on canonical offsets, size or padding. Even
malformed data can only choose a split axis or request a local proof.
Fuel exhaustion and the empty stream fail closed.
-/

namespace QubitSettings.Seven.Census.Thirteen.A4.Boxes


def axis (x : ℕ) : Axis :=
  if x == 1 then .f else if x == 2 then .d else .p

def decode : ℕ → ℕ → Plan
  | 0, _ => .missing
  | n+1, z =>
    if z == 0 then .missing
    else if z % 4 == 0 then .leaf
    else .fork (axis (z % 4)) (decode n (z >>> 12)) (decode n (z >>> (14 * (z / 4 % 1024))))

theorem block (b : Box) (depth data : ℕ) (he : run test b (decode depth data) = true) :
    Free b := run_sound test_sound b _ he


end QubitSettings.Seven.Census.Thirteen.A4.Boxes
