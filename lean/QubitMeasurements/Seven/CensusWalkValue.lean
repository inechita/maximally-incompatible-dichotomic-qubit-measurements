import QubitMeasurements.Seven.CensusWalkAddresses

/-! The optimum on the upper partition is sharp. This statement needs only a cap or a nonzero tuple with its true maximizing signs. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

open CubeWinner (key Carries)
open Thirteen.Rectangle (normalize normalize_spec)
open Thirteen.SixContacts (AtMax)
open Transport (Exact mask)
open ContactRank (contacts exact_contacts)

local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {x : Fin 7 → V} {S : Finset W}

theorem carries_of_card (hf : maxSignedSum x ≤ 1) (hg : R 6 < normSum x)
    (he : Exact x S) (hc : 16 ≤ S.card) : Carries x := by
  have h : Above S := ⟨x,⟨hf,hg⟩,he⟩
  obtain ⟨σ,d,e⟩ := h.identify hc
  refine ⟨σ,d,?_⟩
  rw [e]
  exact fun t ht => (he t).mpr ht

theorem large_score (hf : maxSignedSum x ≤ 1) (he : Exact x S) (hc : 16 ≤ S.card) :
    normSum x ≤ benchmark ∧ (normSum x = benchmark ↔ Rotated x witness) := by
  rcases le_or_gt (normSum x) (R 6) with h | h
  · have hlt := h.trans_lt six_lt_benchmark
    exact ⟨hlt.le,fun e => (hlt.ne e).elim,CubeWinner.orbit_length⟩
  · obtain ⟨σ,d,ht⟩ := carries_of_card hf h he hc
    exact ⟨CubeWinner.signed_upper σ d hf ht,CubeWinner.signed_equality σ d hf ht⟩

theorem large_ratio (hx : x ≠ 0) (he : AtMax x S) (hc : 16 ≤ S.card) :
    normSum x / maxSignedSum x ≤ benchmark ∧
      (normSum x / maxSignedSum x = benchmark ↔ Rotated (normalize x) witness) := by
  obtain ⟨hf,ht,hl⟩ := normalize_spec hx he
  rw [← hl]
  exact large_score hf ht hc

theorem signed_optimizer (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hf : maxSignedSum x ≤ 1) (hl : normSum x = R 7) (he : Exact x S) (hc : 16 ≤ S.card) :
    Orbit key (mask σ d S) ∧ S.card = 16 ∧ R 7 = benchmark ∧ Rotated x witness := by
  have hg := deletion_gap.trans_eq hl.symm
  have h : Above S := ⟨x,⟨hf,hg⟩,he⟩
  have ho := h.identify hc
  exact ⟨(signed_iff σ d).mpr ho,ho.sixteen,
    CubeWinner.winning_optimizer hf hl (carries_of_card hf hg he hc)⟩

theorem signed_ratio_optimizer (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (hl : normSum x / maxSignedSum x = R 7) (he : AtMax x S) (hc : 16 ≤ S.card) :
    Orbit key (mask σ d S) ∧ S.card = 16 ∧ R 7 = benchmark ∧ Rotated (normalize x) witness := by
  obtain ⟨hf,ht,hv⟩ := normalize_spec hx he
  exact signed_optimizer σ d hf (hv.trans hl) ht hc

end QubitSettings.Seven.Census.Deletion
