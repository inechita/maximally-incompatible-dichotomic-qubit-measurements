import QubitMeasurements.Seven.Minor13Cases244
import QubitMeasurements.Seven.Minor13Segment197

/-!
# The next 233 ordinary exclusions for the supplied thirteen-contact list

This adds blocks 198 through 244 to the existing 948 exclusions.
All masks refer to the original positive stratum, before filtering.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary.Segment198

local notation "V3" => EuclideanSpace ℝ (Fin 3)

def added : List (ℕ × Proof) :=
  part198 ++
  part199 ++
  part200 ++
  part201 ++
  part202 ++
  part203 ++
  part204 ++
  part205 ++
  part206 ++
  part207 ++
  part208 ++
  part209 ++
  part210 ++
  part211 ++
  part212 ++
  part213 ++
  part214 ++
  part215 ++
  part216 ++
  part217 ++
  part218 ++
  part219 ++
  part220 ++
  part221 ++
  part222 ++
  part223 ++
  part224 ++
  part225 ++
  part226 ++
  part227 ++
  part228 ++
  part229 ++
  part230 ++
  part231 ++
  part232 ++
  part233 ++
  part234 ++
  part235 ++
  part236 ++
  part237 ++
  part238 ++
  part239 ++
  part240 ++
  part241 ++
  part242 ++
  part243 ++
  part244

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem alignment :
    added.map (fun q => (q.2.packet.triple, q.1)) = (candidates.drop 948).take 233 := by
  decide +kernel

def current : Batch 1181 := Segment197.current.extend added alignment (by decide)

def newKeys := added.map fun q => q.2.packet.key

theorem partition : current.excluded = Segment197.current.excluded ++ newKeys :=
  Segment197.current.extend_keys added alignment (by decide)

theorem fresh : List.Disjoint Segment197.current.excluded newKeys ∧ newKeys.toFinset.card = 233 :=
  Segment197.current.extend_fresh added alignment (by decide)

theorem excluded_card : current.excluded.toFinset.card = 1181 := current.excluded_card

theorem no_indexed {g id k : ℕ} (h : ((g, id), k) ∈ current.indexed)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    g = 13 ∧ ¬ Transport.Exact x (Transport.mask σ d (unpack k)) :=
  current.no_indexed h σ d hc

theorem no_orbit {k : ℕ} (hk : k ∈ newKeys)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack k)) := by
  refine current.rejected ?_ σ d hc
  rw [partition]
  exact List.mem_append.mpr (Or.inr hk)

theorem survivors_eq : current.survivors = Segment197.current.survivors \ newKeys.toFinset := by
  ext k
  simp only [Batch.survivors, partition, Finset.mem_sdiff, List.mem_toFinset,
    List.mem_append, not_or, and_assoc]

theorem remaining_eq : current.remaining = Segment197.current.remaining \ newKeys.toFinset := by
  ext k
  simp only [Batch.remaining, partition, Finset.mem_sdiff, List.mem_toFinset,
    List.mem_append, not_or, and_assoc]

theorem survivors_card : current.survivors.card = 4467 :=
  current.survivors_card

theorem remaining_card : current.remaining.card = 246 :=
  current.remaining_card

theorem filter_exact (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ current.survivors ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  current.filter_exact k σ d hc

/-- At each signed orientation, filtering preserves the complete set of feasible tuples. -/
theorem same_tuples (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) :
    {x : Fin 7 → V3 | maxSignedSum x ≤ 1 ∧ k ∈ Segment197.current.survivors ∧
        Transport.Exact x (Transport.mask σ d (unpack k))} =
    {x : Fin 7 → V3 | maxSignedSum x ≤ 1 ∧ k ∈ current.survivors ∧
        Transport.Exact x (Transport.mask σ d (unpack k))} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hc =>
    (Segment197.filter_exact k σ d hc).symm.trans (filter_exact k σ d hc)

/-- Compare the old and new thirteen-contact sets at the same tuple and orientation. -/
theorem same_thirteen (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Segment197.current.remaining ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ current.remaining ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  (Segment197.current.remaining_exact k σ d hc).symm.trans (current.remaining_exact k σ d hc)

theorem only_remaining {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 13) : k ∈ current.remaining :=
  current.only_remaining hk σ d hc he hn

set_option maxRecDepth 65536
set_option maxHeartbeats 28000000

/-- Every row selected from the supplied list has a proof with the same local ID,
key, chamber and deletion mask. -/
theorem all_projection :
    current.entries.map (fun q => (q.2.packet.triple, q.1)) = candidates :=
  current.projection.trans (List.take_of_length_le (le_of_eq candidate_count))

theorem all_addresses :
    current.indexed = candidates.map (fun u => (((13 : ℕ), u.2), u.1.1)) := by
  rw [← all_projection, List.map_map]
  rfl

/-- The mask test is on the local ID in the original list, before any filtering. -/
theorem reject_selected {t : ℕ × Fin 11 × ℕ} {i : ℕ}
    (hi : (t, i) ∈ keys13.zipIdx) (hs : selection.testBit i = true)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack t.1)) := by
  have h : ((13, i), t.1) ∈ current.indexed := by
    rw [all_addresses]
    exact List.mem_map.mpr ⟨(t, i), List.mem_filter.mpr ⟨hi, hs⟩, rfl⟩
  exact (no_indexed h σ d hc).2

/-- Keep the original local ID attached to every unselected row. -/
def residual := keys13.zipIdx.filter fun u => !(selection.testBit u.2)

theorem residual_length : residual.length = 246 := by decide +kernel

/-- The complement of the ordinary selection accounts for exactly the remaining keys.
No geometric realizability of a remaining row is asserted. -/
theorem residual_keys :
    current.remaining = (residual.map (fun u => u.1.1)).toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨t, ht, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    have hm' : t ∈ keys13.zipIdx.map Prod.fst := by
      rw [List.zipIdx_map_fst]
      exact ht
    obtain ⟨⟨v, i⟩, hv, hv'⟩ := List.mem_map.mp hm'
    change v = t at hv'
    subst v
    have hs : selection.testBit i ≠ true := by
      intro h
      apply hn
      rw [current.keys, List.take_of_length_le (le_of_eq candidate_count)]
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨t, List.mem_map.mpr ⟨(t, i), List.mem_filter.mpr ⟨hv, h⟩, rfl⟩, he⟩)
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(t, i), ?_, he⟩)
    exact List.mem_filter.mpr ⟨hv, by simpa using hs⟩
  · rw [remaining_card]
    exact (List.toFinset_card_le _).trans (le_of_eq (by rw [List.length_map, residual_length]))

theorem exact_residual (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ (unpack k).card = 13 ∧
      Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ (residual.map (fun u => u.1.1)).toFinset ∧
      Transport.Exact x (Transport.mask σ d (unpack k))) := by
  rw [← residual_keys]
  exact current.remaining_exact k σ d hc

end QubitSettings.Seven.Census.Thirteen.Ordinary.Segment198
