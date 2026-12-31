import QubitMeasurements.Seven.MinorBatch

/-!
# The 21 signed-minor exclusions in the supplied high-contact sublist

Exact masks include all tight words. In particular a tuple with extra
ties cannot be discarded on the basis of a proper subset of its mask.
All filtering statements keep the given tuple and its signed orientation.
-/

namespace QubitSettings.Seven.Census.Minor

open Cone

local notation "V3" => EuclideanSpace ℝ (Fin 3)

theorem batch_bound : ∀ a ∈ batch, a.triple ∈ High.high := by
  have h : batch.all (fun a => decide (a.triple ∈ High.high)) = true := by
    decide +kernel
  exact fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)

theorem batch_keys : batch.map (fun a => a.packet.key) = excluded := by decide +kernel

theorem signs :
    (batch.filter fun a => a.test.negative).length = 6 ∧
    (batch.filter fun a => !a.test.negative).length = 15 := by decide +kernel

theorem excluded_card : excluded.toFinset.card = 21 := by
  rw [List.toFinset_card_of_nodup (show excluded.Nodup by decide +kernel)]
  rfl

theorem leftover :
    ((High.high.map Prod.fst).filter (fun k => !excluded.contains k)) = remaining := by
  decide +kernel

theorem remaining_card : remaining.toFinset.card = 5 := by
  rw [List.toFinset_card_of_nodup (show remaining.Nodup by decide +kernel)]
  rfl

theorem excluded_accepted : excluded.toFinset ⊆ Positive.accepted := by
  intro k hk
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (batch_keys.symm ▸ List.mem_toFinset.mp hk :
    k ∈ batch.map (fun a => a.packet.key))
  have ht := batch_bound a ha
  rw [← High.high_eq] at ht
  obtain ⟨e, he, h⟩ := List.mem_map.mp ht
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨e, (List.mem_filter.mp he).1, congrArg Prod.fst h⟩)

/-- Even after every signed relabeling, no tuple in the unit cap realizes
the complete contact list of an excluded key. -/
theorem no_minor_orbit {k : ℕ} (hk : k ∈ excluded)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack k)) := by
  rw [← batch_keys] at hk
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
  intro he
  apply a.excludes_key (batch_bound a ha) (x := Transport.switch σ d x)
  · rw [(Transport.switch_related σ d x).cap]
    exact hc
  · exact (Transport.exact_switch_iff σ d x _).mpr he

def survivors : Finset ℕ := Positive.accepted \ excluded.toFinset

theorem survivors_card : survivors.card = 5913 := by
  rw [survivors, Finset.card_sdiff_of_subset excluded_accepted, Positive.accepted_card, excluded_card]

/-- The two finite rejection steps preserve k, x and the signed change of
coordinates. Membership of the actual maximizer in the inventory is separate. -/
theorem filter_exact (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ survivors ∧ Transport.Exact x (Transport.mask σ d (unpack k))) := by
  constructor
  · rintro ⟨hk, he⟩
    have ha := (Finset.mem_union.mp hk).resolve_right fun hn =>
      no_rejected_orbit (List.mem_toFinset.mp hn) σ d hc he
    exact ⟨Finset.mem_sdiff.mpr ⟨ha, fun hn =>
      no_minor_orbit (List.mem_toFinset.mp hn) σ d hc he⟩, he⟩
  · rintro ⟨hk, he⟩
    exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hk).1, he⟩

/-- A necessary condition only. The five remaining high-contact keys
have not been asserted to be realizable. -/
theorem high_only_five {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : 15 ≤ (unpack k).card) : k ∈ remaining := by
  obtain ⟨ha, hex⟩ := Finset.mem_sdiff.mp ((filter_exact k σ d hc).mp ⟨hk, he⟩).1
  obtain ⟨e, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  obtain ⟨τ, b, hb, _⟩ := record_coverage hm
  rw [← hb, Transport.card_mask, High.retained_card] at hn
  rw [← leftover]
  refine List.mem_filter.mpr ⟨?_, ?_⟩
  · rw [← High.high_eq]
    exact List.mem_map.mpr ⟨High.triple e,
      List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hm, decide_eq_true (by omega)⟩, rfl⟩, rfl⟩
  · simpa using hex

end QubitSettings.Seven.Census.Minor
