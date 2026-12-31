import QubitMeasurements.Seven.FormTransport
import QubitMeasurements.Seven.Rejected

/-!
# The strict-slack exclusions in Appendix I

This covers all 236 listed negative records. The reduction of arbitrary
maximizers to the full census and the other 5,934 cases are separate.
-/

namespace QubitSettings.Seven.Census

open Transport (Exact mask)

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Each *literal* chamber record is excluded. The signed map onto its
stored orbit key is also certified, including every unpriced tie. -/
theorem rejected_entry {e : Entry} (he : e ∈ rejected) :
    Excluded e.literal ∧ ∃ σ d, mask σ d e.literal = unpack e.key :=
  Entry.sound (List.all_eq_true.mp rejected_pass e he)

/-- An exact quadratic sign model is impossible already before the rank test. -/
theorem rejected_key {k : ℕ} (hk : k ∈ keys) : Excluded (unpack k) := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  obtain ⟨h, σ, d, hd⟩ := rejected_entry he
  rw [← hd]
  exact h.mask σ d

theorem strict_slack_236 :
    keys.toFinset.card = 236 ∧
    ∀ k ∈ keys, ∀ σ d, ∀ c G, ¬ Strict (form c G) (mask σ d (unpack k)) :=
  ⟨keys_card, fun _ hk σ d => (rejected_key hk).mask σ d⟩

theorem no_literal {e : Entry} (he : e ∈ rejected) {x : Fin 7 → V}
    (hc : maxSignedSum x ≤ 1) : ¬ Exact x e.literal :=
  (rejected_entry he).1.no_vectors hc

/-- This statement is directly about upstream capped tuples. It needs no
optimality, full-rank or general-position assumptions. -/
theorem no_rejected_orbit {k : ℕ} (hk : k ∈ keys)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V}
    (hc : maxSignedSum x ≤ 1) : ¬ Exact x (mask σ d (unpack k)) :=
  ((rejected_key hk).mask σ d).no_vectors hc

/-- Remove this family from any subsequent covering argument, retaining
the original tuple rather than selecting a different optimizer. -/
theorem remove_rejected {inventory : Finset ℕ} {x : Fin 7 → V}
    (hc : maxSignedSum x ≤ 1) :
    (∃ k ∈ inventory, ∃ σ d, Exact x (mask σ d (unpack k))) ↔
      ∃ k ∈ inventory \ keys.toFinset, ∃ σ d, Exact x (mask σ d (unpack k)) := by
  constructor
  · rintro ⟨k, hk, σ, d, h⟩
    refine ⟨k, Finset.mem_sdiff.mpr ⟨hk, ?_⟩, σ, d, h⟩
    intro hn
    exact no_rejected_orbit (List.mem_toFinset.mp hn) σ d hc h
  · rintro ⟨k, hk, hs⟩
    exact ⟨k, (Finset.mem_sdiff.mp hk).1, hs⟩

end QubitSettings.Seven.Census
