import QubitMeasurements.Seven.PositiveSound
import Mathlib.Data.Finset.Sort

/-!
# The exact restricted system and the tuple implication

Both axes of the matrix use increasing order, as in the source data.
The realization implication allows an arbitrary positive scale.
-/

namespace QubitSettings.Seven.Census.Positive.Record

open Interpolation

def outside (e : Record) : Finset (Fin 64) := (retained e.chamber e.deleted)ᶜ

def omitted (e : Record) : Finset (Fin 22) :=
  Finset.univ.filter fun k => e.deleted.testBit k.val

def matrix (e : Record) :=
  restriction e.chamber (e.outside.orderEmbOfFin rfl) (e.omitted.orderEmbOfFin rfl)

def witness (e : Record) (j : Fin e.omitted.card) : ℤ :=
  value e.samples (e.omitted.orderEmbOfFin rfl j)

theorem positive {e : Record} (h : e.check = true) :
    Slack.Positive e.matrix e.witness := by
  obtain ⟨hs, hz, _⟩ := sound h
  refine positive_of_strict hs hz (e.outside.orderEmbOfFin rfl)
    (e.omitted.orderEmbOfFin rfl) ?_ (e.omitted.orderEmbOfFin rfl).injective ?_
  · intro i
    exact Finset.mem_compl.mp (e.outside.orderEmbOfFin_mem rfl i)
  · intro k
    change e.deleted.testBit k.val = true ↔ k ∈ Set.range (e.omitted.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    simp [omitted]

theorem feasible {e : Record} (h : e.check = true) : Slack.Feasible e.matrix :=
  (positive h).feasible

/-- No existence of a three-dimensional vector realization is assumed
or inferred by the test. The signed relabeling works for all realizations. -/
theorem tuple {e : Record} (he : e.check = true) :
    ∃ σ d, Transport.mask σ d (retained e.chamber e.deleted) = unpack e.key ∧
      ∀ (y : Fin 7 → EuclideanSpace ℝ (Fin 3)) (c : ℝ), 0 < c →
      (∀ k, Slack.deficit (Transport.switch σ d y) (tope e.chamber k) =
        c * (value e.samples k : ℝ)) →
      maxSignedSum y ≤ 1 ∧ Transport.Exact y (unpack e.key) := by
  obtain ⟨hs, _, σ, d, hb⟩ := sound he
  exact ⟨σ, d, hb, fun _ _ hc hy => cap_key_of_samples hs hb hc hy⟩

end QubitSettings.Seven.Census.Positive.Record
