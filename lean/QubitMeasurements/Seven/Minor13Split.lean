import QubitMeasurements.Seven.Minor13Proof

/-!
# Separate kernel checks for ordinary minor matching

The packed table and the full mask are proposed natural numbers. Equality
to the computed values lets each scan use its own kernel reduction. The
two scans still consume exactly the same slots as the original verifier.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary.Split

open Minor

variable {n : ℕ}

/-- All terms on the proposed dominant side, with multiplicity. -/
def supply (s : Test n) (D : Directions n) : List ℕ :=
  let p := determinant fun i j => entry (primes n) D (s.rows i) (s.cols j)
  if s.negative then p.neg else p.pos

/-- One strict witness followed by every term of opposite sign. -/
def demand (s : Test n) (D : Directions n) : List ℕ :=
  let p := determinant fun i j => entry (primes n) D (s.rows i) (s.cols j)
  s.leading (primes n) :: (if s.negative then p.pos else p.neg)

/-- A checked table and mask allow three independent checks. In particular
a valid address stream cannot make up for an out-of-range used slot. -/
theorem verify_iff {s : Test n} {D : Directions n} {table mask : ℕ}
    (used order : ℕ) (packed : Matching.pack (supply s D) = table)
    (full : (1 <<< (supply s D).length) - 1 = mask) :
    verify s D used order = true ↔
      ((used &&& mask = used) ∧
       Matching.scan (Matching.slot table) id Nat.succ (supply s D) mask 0 = true) ∧
       Matching.scan (Matching.slot table) (· % 8192) (· >>> 13) (demand s D) used order = true := by
  change partialMatch (supply s D) (demand s D) used order = true ↔ _
  simp only [partialMatch, packed, full, Bool.and_eq_true, beq_iff_eq]

end QubitSettings.Seven.Census.Thirteen.Ordinary.Split
