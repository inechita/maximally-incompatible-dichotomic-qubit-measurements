import QubitMeasurements.Seven.FourteenRay

/-!
# Finite pivot trees for chamber cones

Every branch selects a unit pivot where the current generator can be
subtracted. Later pivots may use a row only if its nonnegativity is
preserved. Generators must vanish on all previously selected rows.
-/

namespace QubitSettings.Seven.Census.Fourteen

open Cone

/-- A depth-d tree chooses a generator and branches on the possible
minima among a nonempty list of rows. -/
def Plan (n : ℕ) : ℕ → Type
  | 0 => Unit
  | d + 1 => Fin n × List (Word × Plan n d)

def keep (ok : Word → Bool) (p : ℕ) (rows : List Word) (t : Word) : Bool :=
  ok t && (digit p t == 0 || rows.contains t)

def verify {n : ℕ} (p : Fin n → ℕ) :
    (d : ℕ) → Plan n d → List Word → (Word → Bool) → Bool
  | 0, _, _, _ => true
  | d + 1, (i, children), past, ok =>
    (!children.isEmpty && past.all (fun t => digit (p i) t == 0)) &&
      children.all fun b =>
        (ok b.1 && digit (p i) b.1 == 1) &&
          verify p d b.2 (b.1 :: past) (keep ok (p i) (children.map Prod.fst))

end QubitSettings.Seven.Census.Fourteen
