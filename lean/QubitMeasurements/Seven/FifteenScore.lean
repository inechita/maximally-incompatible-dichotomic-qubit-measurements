import QubitMeasurements.Seven.FifteenCover
import QubitMeasurements.Seven.FifteenBodyEndpoint
import QubitMeasurements.Seven.MarkedClosedKeys

/-!
# Strict exclusion with exactly fifteen contacts

No chamber hypothesis is required here. At or below the six-setting
deletion value the inequality is immediate. Above it, the actual tuple
supplies the probes and all four filters in the new coordinates.
-/

namespace QubitSettings.Seven.Census.Deletion.Fifteen

open Thirteen
open SixContacts (AtMax)
open Transport (Exact)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => Fin 64
variable {x : Fin 7 → V} {S : Finset W}

theorem strict (hc : maxSignedSum x ≤ 1) (he : Exact x S) (hn : S.card = 15) :
    normSum x < benchmark := by
  rcases le_or_gt (normSum x) (R 6) with hh | hh
  · exact hh.trans_lt six_lt_benchmark
  rcases two_orbits hc hh he hn with ⟨σ,d,rfl⟩ | ⟨σ,d,rfl⟩
  · exact FifteenBody.benchmark0013 σ d hc he
  · exact MarkedPair.strict_higher σ d (by decide +kernel) hc he

theorem upper (hc : maxSignedSum x ≤ 1) (he : Exact x S) (hn : S.card = 15) :
    normSum x ≤ benchmark := (strict hc he hn).le

theorem strict_ratio (hx : x ≠ 0) (he : AtMax x S) (hn : S.card = 15) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (strict hc ht hn)

theorem strict_signed (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1) (he : Exact x (Transport.mask σ d S)) (hn : S.card = 15) :
    normSum x < benchmark :=
  strict hc he ((Transport.card_mask σ d S).trans hn)

theorem strict_signed_ratio (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d S)) (hn : S.card = 15) :
    normSum x / maxSignedSum x < benchmark :=
  strict_ratio hx he ((Transport.card_mask σ d S).trans hn)

/-- Combining the two upper partitions includes the full equality boundary. -/
theorem score (hc : maxSignedSum x ≤ 1) (he : Exact x S) (hn : 15 ≤ S.card) :
    normSum x ≤ benchmark ∧ (normSum x = benchmark ↔ Rotated x witness) := by
  by_cases h : S.card = 15
  · have hu := strict hc he h
    exact ⟨hu.le,fun e => (hu.ne e).elim,CubeWinner.orbit_length⟩
  exact large_score hc he (by omega)

theorem ratio (hx : x ≠ 0) (he : AtMax x S) (hn : 15 ≤ S.card) :
    normSum x / maxSignedSum x ≤ benchmark ∧
      (normSum x / maxSignedSum x = benchmark ↔ Rotated (Rectangle.normalize x) witness) := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  rw [← hl]
  exact score hc ht hn

theorem no_optimizer (hc : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (he : Exact x S) : S.card ≠ 15 := fun hn =>
  (strict hc he hn).not_ge (benchmark_le_R.trans_eq hl.symm)

end QubitSettings.Seven.Census.Deletion.Fifteen
