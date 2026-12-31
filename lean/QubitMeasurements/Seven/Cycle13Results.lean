import QubitMeasurements.Seven.Cycle13Index

/-!
# Exact tuple preservation after the signed cycle tests

For each signed orientation we remove only empty fibers. This says
nothing about attainability at any of the remaining addresses.
-/

namespace QubitSettings.Seven.Census.Thirteen.Cycles

local notation "V3" => EuclideanSpace ℝ (Fin 3)

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def survivors := Perpendicular.survivors \ excluded.toFinset

def remaining := Perpendicular.remaining \ excluded.toFinset

theorem survivors_card : survivors.card = 4274 := by
  rw [survivors, Finset.card_sdiff_of_subset subset_survivors,
    Perpendicular.survivors_card, excluded_card]

theorem remaining_card : remaining.card = 53 := by
  rw [remaining, Finset.card_sdiff_of_subset subset_remaining,
    Perpendicular.remaining_card, excluded_card]

theorem remove_exact (S : Finset ℕ) (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ S ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ S \ excluded.toFinset ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  ⟨fun ⟨hk, he⟩ => ⟨Finset.mem_sdiff.mpr ⟨hk, fun hn =>
    rejected (List.mem_toFinset.mp hn) σ d hc he⟩, he⟩,
    fun ⟨hk, he⟩ => ⟨(Finset.mem_sdiff.mp hk).1, he⟩⟩

theorem filter_exact (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ survivors ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  (Perpendicular.filter_exact k σ d hc).trans (remove_exact _ k σ d hc)

theorem same_tuples (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) :
    {x : Fin 7 → V3 | maxSignedSum x ≤ 1 ∧ k ∈ Perpendicular.survivors ∧
        Transport.Exact x (Transport.mask σ d (unpack k))} =
    {x : Fin 7 → V3 | maxSignedSum x ≤ 1 ∧ k ∈ survivors ∧
        Transport.Exact x (Transport.mask σ d (unpack k))} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hc => remove_exact _ k σ d hc

theorem pending_keys :
    remaining = (pending.map (fun u => u.1.1)).toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hk
    rw [Perpendicular.pending_keys] at hm
    obtain ⟨q, hq, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    have hs : selection.testBit q.2 ≠ true := by
      intro h
      apply hn
      have ep : excluded = chosen.map (fun u => u.1.1) := by
        rw [← alignment, List.map_map]
        rfl
      rw [ep]
      exact List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, h⟩, he⟩)
    exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simpa using hs⟩, he⟩)
  · rw [remaining_card]
    exact (List.toFinset_card_le _).trans (le_of_eq (by rw [List.length_map, pending_count]))

/-- A surviving feasible tuple has a remaining address in the original list,
with the same key, signed permutation and exact set of contacts. -/
theorem exact_pending (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ (unpack k).card = 13 ∧
      Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ (pending.map (fun u => u.1.1)).toFinset ∧
      Transport.Exact x (Transport.mask σ d (unpack k))) := by
  rw [← pending_keys]
  have h := Perpendicular.exact_pending k σ d hc
  rw [← Perpendicular.pending_keys] at h
  exact h.trans (remove_exact _ k σ d hc)

end QubitSettings.Seven.Census.Thirteen.Cycles
