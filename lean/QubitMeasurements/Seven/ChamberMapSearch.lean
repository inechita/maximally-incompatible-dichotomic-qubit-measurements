import QubitMeasurements.Seven.ChamberMapPrune

/-! A binary certificate is checked from a specified prefix. Tag one supplies a contradiction, tag zero requires both extensions or a signed placement at depth twenty. Shared and malformed subtrees cannot skip a branch. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

def leftCode (w : ℕ) : ℕ := (w >>> 19) % 2^((w >>> 1) % 262144)
def rightCode (w : ℕ) : ℕ := w >>> (19 + (w >>> 1) % 262144)

def checkTree : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, q, w => if w.testBit 0 then reject n q (w >>> 1) else accept q (w >>> 1)
  | f+1, n, q, w =>
    if w.testBit 0 then reject n q (w >>> 1)
    else checkTree f (n+1) q (leftCode w) &&
         checkTree f (n+1) (2^n + q) (rightCode w)

theorem sound {x : Cols} {S : Finset (Fin 64)} {f n q w : ℕ}
    (hx : Generic x) (hn : Normal x) (hs : Holds x S)
    (hk : Known x n q) (hf : f + n = 20) (h : checkTree f n q w = true) :
    Covered S := by
  induction f generalizing n q w with
  | zero =>
    simp only [Nat.zero_add] at hf
    subst n
    rw [checkTree] at h
    split at h
    · exact (prune hn hk (of_decide_eq_true (show decide (Violation 20 q
        (digit (w >>> 1) 0) (digit (w >>> 1) 3) (digit (w >>> 1) 6)
        (digit (w >>> 1) 9)) = true from h))).elim
    · exact placed_membership (finish hx hk) hs (certify h)
  | succ f ih =>
    rw [checkTree] at h
    split at h
    · exact (prune hn hk (of_decide_eq_true (show decide (Violation n q
        (digit (w >>> 1) 0) (digit (w >>> 1) 3) (digit (w >>> 1) 6)
        (digit (w >>> 1) 9)) = true from h))).elim
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rcases advance hk with h0 | h1
    · exact ih h0 (by omega) hl
    · exact ih h1 (by omega) hr

def Region (n q : ℕ) : Prop :=
  ∀ {x : Cols} {S : Finset (Fin 64)}, Generic x → Normal x → Holds x S → Known x n q → Covered S

theorem combine {n q : ℕ} (l : Region (n+1) q) (r : Region (n+1) (2^n + q)) : Region n q := by
  intro x S hx hn hs hk
  exact (advance hk).elim (l hx hn hs) (r hx hn hs)

theorem realize {S : Finset (Fin 64)} (hr : Region 0 0) (h : ContactRank.Realized S) :
    Covered S := by
  obtain ⟨x,σ,d,hx,hn,hs⟩ := normal_form h
  exact covered_of_mask (hr hx hn hs (start hn))

end QubitSettings.Seven.Census.Arrangement
