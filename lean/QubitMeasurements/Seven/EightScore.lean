import QubitMeasurements.Seven.ResidualEndpoint
import QubitMeasurements.Seven.EightCover
import QubitMeasurements.Seven.SixClosedFourteen
import QubitMeasurements.Seven.DoubledClosedFourteen
import QubitMeasurements.Seven.SharedClosedBound
import QubitMeasurements.Seven.TripleClosedFourteen
import QubitMeasurements.Seven.BodyFourteenBound
import QubitMeasurements.Seven.ElevenCases
import QubitMeasurements.Seven.CornersBound
import QubitMeasurements.Seven.AdjacentBound

/-!
# Fourteen contacts are strictly suboptimal

Use exact signed placement only above the six-setting value. Empty
fibers leave twelve possible keys. Each comparison applies to all tuples
in its own chart, including ties in the auxiliary case splits.
-/

namespace QubitSettings.Seven.Census.Deletion.Eight

open Thirteen
open SixContacts (AtMax)
open Transport (Exact)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => Fin 64
variable {x : Fin 7 → V} {S : Finset W}

theorem strict (hc : maxSignedSum x ≤ 1) (he : Exact x S) (hn : S.card = 14) :
    normSum x < benchmark := by
  rcases le_or_gt (normSum x) (R 6) with hh | hh
  · exact hh.trans_lt six_lt_benchmark
  obtain ⟨k,hk,σ,d,hs⟩ := membership hc hh he hn
  have ex : Exact x (Transport.mask σ d (unpack k)) := by rwa [hs]
  have eq := orbit_card (k := k) (S := S) ⟨σ,d,hs⟩
  have hm := Fourteen.Perpendicular.only_remaining hk σ d hc ex (eq.symm.trans hn)
  by_cases hd : k ∈ MarkedPair.higher
  · exact MarkedPair.strict_higher σ d hd hc ex
  have hr : k ∈ Ledger.pending14.map Prod.snd := by
    rw [← Ledger.remaining14]
    exact List.mem_filter.mpr ⟨hm,by simpa using hd⟩
  simp only [Ledger.pending14,List.map_cons,List.map_nil,List.mem_cons,
    List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact SixContacts.benchmark14zero σ d hc ex
  · exact Doubled.benchmark14four σ d hc ex
  · exact Fourteen.Corners.benchmark031 σ d hc ex
  · exact SharedPair.benchmark14opposite σ d hc ex
  · exact TriplePair.benchmark14octagon σ d hc ex
  · exact Fourteen.Adjacent.strict074 σ d hc ex
  · exact Fourteen.Eleven.benchmark188 σ d hc ex
  · exact Fourteen.Body.benchmark196 σ d hc ex
  · exact Fourteen.Eleven.benchmark206 σ d hc ex
  · exact Fourteen.Eleven.benchmark231 σ d hc ex

theorem upper (hc : maxSignedSum x ≤ 1) (he : Exact x S) (hn : S.card = 14) :
    normSum x ≤ benchmark := (strict hc he hn).le

theorem strict_ratio (hx : x ≠ 0) (he : AtMax x S) (hn : S.card = 14) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (strict hc ht hn)

theorem strict_signed (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1) (he : Exact x (Transport.mask σ d S)) (hn : S.card = 14) :
    normSum x < benchmark :=
  strict hc he ((Transport.card_mask σ d S).trans hn)

theorem strict_signed_ratio (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : AtMax x (Transport.mask σ d S)) (hn : S.card = 14) :
    normSum x / maxSignedSum x < benchmark :=
  strict_ratio hx he ((Transport.card_mask σ d S).trans hn)

/-- Combining the two upper partitions includes the full equality boundary. -/
theorem score (hc : maxSignedSum x ≤ 1) (he : Exact x S) (hn : 14 ≤ S.card) :
    normSum x ≤ benchmark ∧ (normSum x = benchmark ↔ Rotated x witness) := by
  by_cases h : S.card = 14
  · have hu := strict hc he h
    exact ⟨hu.le,fun e => (hu.ne e).elim,CubeWinner.orbit_length⟩
  exact Fifteen.score hc he (by omega)

theorem ratio (hx : x ≠ 0) (he : AtMax x S) (hn : 14 ≤ S.card) :
    normSum x / maxSignedSum x ≤ benchmark ∧
      (normSum x / maxSignedSum x = benchmark ↔ Rotated (Rectangle.normalize x) witness) := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  rw [← hl]
  exact score hc ht hn

theorem no_optimizer (hc : maxSignedSum x ≤ 1) (hl : normSum x = R 7)
    (he : Exact x S) : S.card ≠ 14 := fun hn =>
  (strict hc he hn).not_ge (benchmark_le_R.trans_eq hl.symm)

end QubitSettings.Seven.Census.Deletion.Eight
