import QubitMeasurements.Seven.NineMatcher
import QubitMeasurements.Seven.EightWalk

/-!
# Checked fragments of the nine-deletion traversal

The exact remaining cardinality budget rules out a branch on which
every undecided position has been kept. Fragments join on the same
two children as the bitstream walker, with no trusted prefix digest.
-/

namespace QubitSettings.Seven.Census.Deletion.Nine

open ContactRank (Passes)

local notation "W" => Fin 64

def stop (b : Bank) (n lo hi w : ℕ) : Bool :=
  if (w >>> 1) % 128 = 126 then (lo == hi) && decide (0 < n)
  else terminal b leaf n lo hi w

def sweep (b : Bank) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, lo, hi, w => stop b n lo hi w
  | f+1, n, lo, hi, w =>
    if w.testBit 0 then
      let t := probe w
      hi.testBit t.val &&
        (sweep b f (n-1) lo (hi ^^^ 2^t.val) (deleted w) &&
         sweep b f n (lo ||| 2^t.val) hi (retained w))
    else stop b n lo hi w

variable {S : Finset W} {a : Fin 11} {b : Bank} {n lo hi w f : ℕ}

open Eight (Solves branch size)

theorem stopped (hb : b.Valid a) (h : stop b n lo hi w = true) : Solves a n lo hi := by
  intro S hs hp hB hu
  unfold stop at h
  split at h
  · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    rw [← h.1] at hu
    have := Finset.card_le_card hB.lower
    omega
  · exact terminal_sound (Bank.hit hb hp hs) leaf_sound hB h hp

theorem checked (hb : b.Valid a) (h : sweep b f n lo hi w = true) :
    Solves a n lo hi := by
  induction f generalizing n lo hi w with
  | zero => exact stopped hb h
  | succ f ih =>
    rw [sweep] at h
    split at h
    · dsimp only at h
      simp only [Bool.and_eq_true] at h
      exact branch (probe w) h.1 (ih h.2.1) (ih h.2.2)
    · exact stopped hb h

def Covered (a : Fin 11) : Prop :=
  ∀ S : Finset W, S ⊆ (template a).toFinset → Passes S → S.card = 13 → Listed S

theorem finish (h : Solves a 9 0 (pack (template a))) : Covered a := by
  intro S hs hp hn
  exact h S hs hp (begin_bounds hs (by omega)) (by rw [unpack_pack,size,hn])

end QubitSettings.Seven.Census.Deletion.Nine
