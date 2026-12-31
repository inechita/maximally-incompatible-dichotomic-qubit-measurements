import QubitMeasurements.Seven.Minor13Proof
import QubitMeasurements.Seven.ParallelResults

/-!
# Binding finite exclusions to exact addresses and filtering actual tuples

The bit vector nominates positions in the original thirteen-contact
list. It has no exclusion power. A batch must carry a proof at every
claimed position, with the full key, chamber and deletion bits in order.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary

open Cone
local notation "V3" => EuclideanSpace ℝ (Fin 3)

def selection : ℕ := 0x7ffeebfddffddff9ffefefffbdff9ffd2becf7f7dfff7effbfaff7feff8ff7fff77fffffffddffd2fffffffdfeeb9dff9ef9be97d3fffb3afffdebef3ff7ffffdffffbef67effd6fe77ff7faeefff77ffbdebafbeedefdbffe6bfefedeff7f5fffff7ffffff479dffff7f4bfbfffffbfff36dcdfff56bfdffffdd6fe29dfde1f7ffffdfbabb7fffbfd7dfafffdff9e2f769dffffefffbb7fbebffffe7fd5fda77fd5b6dfdcffff7bdffe1f759ef63dde55fb7

def candidates := keys13.zipIdx.filter fun u => selection.testBit u.2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem candidate_count : candidates.length = 1181 := by decide +kernel

theorem sublist (n : ℕ) :
    ((candidates.take n).map Prod.fst).Sublist keys13 := by
  have h : (candidates.take n).Sublist keys13.zipIdx :=
    (List.take_sublist ..).trans List.filter_sublist
  simpa only [List.zipIdx_map_fst] using h.map Prod.fst

theorem prior_mem {k : ℕ} (hk : k ∈ keys13.map Prod.fst) :
    k ∈ Positive.accepted ∧ (unpack k).card = 13 := by
  rw [← index_eq] at hk
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hm, he⟩ := List.mem_filter.mp he
  change e.key ∈ Positive.accepted ∧ (unpack e.key).card = 13
  obtain ⟨σ, d, hb, _⟩ := record_coverage hm
  refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, hm, rfl⟩), ?_⟩
  rw [← hb, Transport.card_mask, High.retained_card, of_decide_eq_true he]

def earlier : List ℕ :=
  Minor.excluded ++ Minor.mixedKeys ++ Fourteen.Ordinary.excluded ++
    Fourteen.Cycles.excluded ++ Fourteen.Perpendicular.excluded

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem earlier_count : ∀ k ∈ earlier, (unpack k).card ≠ 13 := by decide +kernel

theorem survived {k : ℕ} (hk : k ∈ keys13.map Prod.fst) :
    k ∈ Fourteen.Perpendicular.survivors := by
  obtain ⟨hm, hc⟩ := prior_mem hk
  have h : k ∉ earlier := fun ha => earlier_count k ha hc
  simp only [earlier, List.mem_append, not_or] at h
  simp only [Fourteen.Perpendicular.survivors, Fourteen.Cycles.survivors,
    Fourteen.Ordinary.survivors, Fourteen.residual, Minor.afterMixed, Minor.survivors,
    Finset.mem_sdiff, List.mem_toFinset]
  exact ⟨⟨⟨⟨⟨hm, h.1.1.1.1⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

structure Batch (n : ℕ) where
  entries : List (ℕ × Proof)
  projection : entries.map (fun q => (q.2.packet.triple, q.1)) = candidates.take n
  bound : n ≤ 1181

namespace Batch

variable {n : ℕ} (b : Batch n)

def indexed := b.entries.map fun q => (((13 : ℕ), q.1), q.2.packet.key)

def excluded := b.entries.map fun q => q.2.packet.key

theorem binds {q : ℕ × Proof} (h : q ∈ b.entries) : q.2.packet.triple ∈ keys13 := by
  apply (sublist n).subset
  rw [← b.projection]
  exact List.mem_map.mpr ⟨(q.2.packet.triple, q.1), List.mem_map.mpr ⟨q, h, rfl⟩, rfl⟩

theorem no_indexed {g id k : ℕ} (h : ((g, id), k) ∈ b.indexed)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    g = 13 ∧ ¬ Transport.Exact x (Transport.mask σ d (unpack k)) := by
  obtain ⟨q, hq, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  rw [← he.2]
  exact ⟨he.1.1.symm, q.2.no_orbit (b.binds hq) σ d hc⟩

theorem rejected : Fourteen.Rejected b.excluded := by
  intro k hk
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
  exact q.2.no_orbit (b.binds hq)

theorem keys : b.excluded = ((candidates.take n).map Prod.fst).map Prod.fst := by
  rw [← b.projection, List.map_map, List.map_map]
  rfl

theorem excluded_card : b.excluded.toFinset.card = n := by
  rw [b.keys, List.toFinset_card_of_nodup (distinct.sublist ((sublist n).map Prod.fst)),
    List.length_map, List.length_map, List.length_take, candidate_count, min_eq_left b.bound]

theorem subset : b.excluded.toFinset ⊆ Fourteen.Perpendicular.survivors := by
  intro k hk
  rw [List.mem_toFinset, b.keys] at hk
  exact survived (((sublist n).map Prod.fst).subset hk)

def survivors := Fourteen.Perpendicular.survivors \ b.excluded.toFinset

theorem survivors_card : b.survivors.card = 5648 - n := by
  rw [survivors, Finset.card_sdiff_of_subset b.subset, Fourteen.Perpendicular.survivors_card,
    b.excluded_card]

theorem filter_exact (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ b.survivors ∧ Transport.Exact x (Transport.mask σ d (unpack k))) := by
  rw [Fourteen.Perpendicular.filter_exact k σ d hc]
  exact ⟨fun ⟨hk, he⟩ => ⟨Finset.mem_sdiff.mpr ⟨hk, fun hn =>
    b.rejected (List.mem_toFinset.mp hn) σ d hc he⟩, he⟩,
    fun ⟨hk, he⟩ => ⟨(Finset.mem_sdiff.mp hk).1, he⟩⟩

def remaining := (keys13.map Prod.fst).toFinset \ b.excluded.toFinset

theorem remaining_card : b.remaining.card = 1427 - n := by
  have h : b.excluded.toFinset ⊆ (keys13.map Prod.fst).toFinset := by
    rw [b.keys]
    intro k hk
    exact List.mem_toFinset.mpr (((sublist n).map Prod.fst).subset (List.mem_toFinset.mp hk))
  rw [remaining, Finset.card_sdiff_of_subset h, List.toFinset_card_of_nodup distinct,
    List.length_map, index_size, b.excluded_card]

theorem only_remaining {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 13) : k ∈ b.remaining := by
  obtain ⟨p, hp, rfl, _⟩ := Milestone.inventory_coverage hk σ d hc he hn
  refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ?_,
    fun hm => b.rejected (List.mem_toFinset.mp hm) σ d hc he⟩
  exact List.mem_map.mpr ⟨p.triple, Milestone.current.listed hp, rfl⟩

end Batch

end QubitSettings.Seven.Census.Thirteen.Ordinary
