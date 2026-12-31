import QubitMeasurements.Seven.FourteenCoverage
import QubitMeasurements.Seven.MinorHigh

/-!
# Removing certified fourteen-contact keys from the supplied inventory

The size calculation uses distinct keys and is independent of the
geometric exclusions. The reduction for any fixed tuple and orientation
requires a proof of exclusion for each dropped key.
-/

namespace QubitSettings.Seven.Census.Fourteen

open Cone
local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- All signed orientations of each complete contact mask are impossible
for every tuple in the unit cap. Extra tight words change the mask. -/
def Rejected (ks : List ℕ) : Prop :=
  ∀ {k : ℕ}, k ∈ ks → ∀ (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3},
    maxSignedSum x ≤ 1 → ¬ Transport.Exact x (Transport.mask σ d (unpack k))

def residual (ks : List ℕ) : Finset ℕ := Minor.afterMixed \ ks.toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem fresh : ∀ k ∈ Minor.excluded ++ Minor.mixedKeys, k ∉ keys14.map Prod.fst := by
  decide +kernel

/-- All projected fourteen-contact keys survived the previous stages. -/
theorem prior_mem {k : ℕ} (hk : k ∈ keys14.map Prod.fst) : k ∈ Minor.afterMixed := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [← index_eq] at hk
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, (List.mem_filter.mp he).1, rfl⟩)
  · exact fun h => fresh k (List.mem_append.mpr (.inl (List.mem_toFinset.mp h))) hk
  · exact fun h => fresh k (List.mem_append.mpr (.inr (List.mem_toFinset.mp h))) hk

/-- Repetitions in the proposed list count only once. -/
theorem residual_card {ks : List ℕ} (hs : ∀ k ∈ ks, k ∈ keys14.map Prod.fst) :
    (residual ks).card = 5911 - ks.toFinset.card := by
  have h : ks.toFinset ⊆ Minor.afterMixed :=
    fun k hk => prior_mem (hs k (List.mem_toFinset.mp hk))
  rw [residual, Finset.card_sdiff_of_subset h, Minor.afterMixed_card]

/-- Every step preserves the specific key, tuple and signed relabeling. -/
theorem filter_residual {ks : List ℕ} (hr : Rejected ks)
    (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ residual ks ∧ Transport.Exact x (Transport.mask σ d (unpack k))) := by
  rw [Minor.filter_mixed k σ d hc]
  exact ⟨fun ⟨hk, he⟩ => ⟨Finset.mem_sdiff.mpr ⟨hk, fun hn =>
    hr (List.mem_toFinset.mp hn) σ d hc he⟩, he⟩,
    fun ⟨hk, he⟩ => ⟨(Finset.mem_sdiff.mp hk).1, he⟩⟩

/-- With fourteen tight pairs, an exact supplied mask occurs in the
projected list after filtering. This does not imply realizability. -/
theorem only_residual {ks : List ℕ} (hr : Rejected ks)
    {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 14) :
    k ∈ (keys14.map Prod.fst).filter (fun k => !ks.contains k) := by
  obtain ⟨p, hp, hpk, _⟩ := inventory_coverage hk σ d hc he hn
  have h : k ∉ ks := fun hm => hr hm σ d hc he
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p.triple, listed hp, hpk⟩, by simpa using h⟩

end QubitSettings.Seven.Census.Fourteen
