import QubitMeasurements.Seven.MinorModel
import Mathlib.Data.Nat.BitIndices

/-!
# A linear pass for checking monomial permutations

Match each list to the same table of slots, using a bit mask to spend
each slot exactly once. A repeated value can occupy several slots.
The address stream and the table itself are untrusted. Even if an
encoding truncates a value, the full value must agree with its slot.
-/

namespace QubitSettings.Seven.Census.Minor.Matching

def slot (table i : ℕ) : ℕ := (table >>> (24 * i)) % 16777216

def scan (table address next : ℕ → ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], mask, _ => mask == 0
  | x :: xs, mask, state =>
    let i := address state
    mask.testBit i && x == table i &&
      scan table address next xs (mask ^^^ (1 <<< i)) (next state)

private theorem consume {mask i : ℕ} (h : mask.testBit i = true) :
    (i :: (mask ^^^ (1 <<< i)).bitIndices).Perm mask.bitIndices := by
  have hz : (mask ^^^ (1 <<< i)).testBit i = false := by
    simp [Nat.shiftLeft_eq, h]
  have hd : (i :: (mask ^^^ (1 <<< i)).bitIndices).Nodup := by simp [hz]
  apply (List.perm_ext_iff_of_nodup hd Nat.bitIndices_nodup).mpr
  intro j
  by_cases he : i = j
  · subst j
    simp [h]
  · simp [Nat.shiftLeft_eq, he, Ne.symm he]

theorem scan_perm {table address next : ℕ → ℕ} {xs : List ℕ} {mask state : ℕ}
    (h : scan table address next xs mask state = true) :
    xs.Perm (mask.bitIndices.map table) := by
  induction xs generalizing mask state with
  | nil =>
    simp only [scan, beq_iff_eq] at h
    simp [h]
  | cons x xs ih =>
    simp only [scan, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hb, rfl⟩, hs⟩ := h
    exact ((ih hs).cons _).trans ((consume hb).map table)

def pack : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + (pack xs <<< 24)

/-- One side uses consecutive slots. The other supplies twelve-bit
addresses. Neither a bit-width hypothesis nor a bound on the length
is needed for soundness. -/
def verify (a b : List ℕ) (order : ℕ) : Bool :=
  let table := slot (pack a)
  let mask := (1 <<< a.length) - 1
  scan table id Nat.succ a mask 0 &&
    scan table (· % 4096) (· >>> 12) b mask order

theorem verify_perm {a b : List ℕ} {order : ℕ} (h : verify a b order = true) :
    a.Perm b := by
  unfold verify at h
  simp only [Bool.and_eq_true] at h
  exact (scan_perm h.1).trans (scan_perm h.2).symm

end QubitSettings.Seven.Census.Minor.Matching
