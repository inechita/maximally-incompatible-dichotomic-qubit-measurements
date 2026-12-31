import QubitMeasurements.Seven.Minor13Split

/-!
# Composing partial matching checks

The packed low word uses exactly the length of the first list as its shift
count in slots. A scan boundary also carries both the unspent mask and the
address state. The second check must start at precisely that boundary.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary.Split

open Minor

set_option maxHeartbeats 1800000 in
theorem pack_append (xs ys : List ℕ) :
    Matching.pack (xs ++ ys) =
      Matching.pack xs + (Matching.pack ys <<< (24 * xs.length)) := by
  induction xs with
  | nil =>
    change Matching.pack ys = 0 + (Matching.pack ys <<< 0)
    rw [Nat.zero_add, Nat.shiftLeft_zero]
  | cons x xs ih =>
    change x + (Matching.pack (xs ++ ys) <<< 24) =
      x + (Matching.pack xs <<< 24) + (Matching.pack ys <<< (24 * (xs.length + 1)))
    rw [ih]
    simp only [Nat.shiftLeft_eq, Nat.mul_add, Nat.mul_one, pow_add]
    ring

def Packed (xs : List ℕ) (len word : ℕ) : Prop :=
  xs.length = len ∧ Matching.pack xs = word

instance (xs : List ℕ) (len word : ℕ) : Decidable (Packed xs len word) := by
  unfold Packed
  infer_instance

theorem Packed.append {xs ys : List ℕ} {n m a b : ℕ}
    (hx : Packed xs n a) (hy : Packed ys m b) :
    Packed (xs ++ ys) (n + m) (a + (b <<< (24 * n))) := by
  unfold Packed at *
  rw [List.length_append, pack_append, hx.1, hx.2, hy.1, hy.2]
  exact ⟨rfl, rfl⟩

/-- Check every local spend and compare both outgoing registers. -/
def segment (table address next : ℕ → ℕ) (outMask outState : ℕ) :
    List ℕ → ℕ → ℕ → Bool
  | [], mask, state => (mask == outMask) && (state == outState)
  | x :: xs, mask, state =>
    let i := address state
    mask.testBit i && x == table i &&
      segment table address next outMask outState xs (mask ^^^ (1 <<< i)) (next state)

theorem stitch {table address next : ℕ → ℕ} {xs ys : List ℕ} {m s u v : ℕ}
    (h : segment table address next u v xs m s = true)
    (tail : Matching.scan table address next ys u v = true) :
    Matching.scan table address next (xs ++ ys) m s = true := by
  induction xs generalizing m s with
  | nil =>
    simp only [segment, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.nil_append, h.1, h.2]
    exact tail
  | cons x xs ih =>
    simp only [segment, Bool.and_eq_true] at h
    rw [List.cons_append, Matching.scan, Bool.and_eq_true]
    exact ⟨by simpa only [Bool.and_eq_true] using h.1, ih h.2⟩

end QubitSettings.Seven.Census.Thirteen.Ordinary.Split
