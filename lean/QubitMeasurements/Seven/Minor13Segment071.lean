import QubitMeasurements.Seven.Minor13Cases074
import QubitMeasurements.Seven.Minor13Next

/-!
# The next 41 ordinary exclusions for the supplied thirteen-contact list

This adds blocks 071 through 074 to the existing 341 exclusions.
All masks refer to the original positive stratum, before filtering.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary.Batch

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- The filtered thirteen-contact list preserves both the stratum and the exact
signed realization. This equivalence is valid at every verified prefix. -/
theorem remaining_exact {n : ℕ} (b : Batch n) (k : ℕ)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ (unpack k).card = 13 ∧
      Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ b.remaining ∧ Transport.Exact x (Transport.mask σ d (unpack k))) := by
  constructor
  · rintro ⟨hk, hn, he⟩
    exact ⟨b.only_remaining hk σ d hc he hn, he⟩
  · rintro ⟨hk, he⟩
    obtain ⟨hm, hx⟩ := Finset.mem_sdiff.mp hk
    have ht := List.mem_toFinset.mp hm
    have hs : k ∈ b.survivors := Finset.mem_sdiff.mpr ⟨survived ht, hx⟩
    exact ⟨((b.filter_exact k σ d hc).mpr ⟨hs, he⟩).1, (prior_mem ht).2, he⟩

end QubitSettings.Seven.Census.Thirteen.Ordinary.Batch

namespace QubitSettings.Seven.Census.Thirteen.Ordinary.Segment071

local notation "V3" => EuclideanSpace ℝ (Fin 3)

def added : List (ℕ × Proof) :=
  part071 ++
  part072 ++
  part073 ++
  part074

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem alignment :
    added.map (fun q => (q.2.packet.triple, q.1)) = (candidates.drop 341).take 41 := by
  decide +kernel

def current : Batch 382 := Next.current.extend added alignment (by decide)

def newKeys := added.map fun q => q.2.packet.key

theorem partition : current.excluded = Next.current.excluded ++ newKeys :=
  Next.current.extend_keys added alignment (by decide)

theorem fresh : List.Disjoint Next.current.excluded newKeys ∧ newKeys.toFinset.card = 41 :=
  Next.current.extend_fresh added alignment (by decide)

theorem excluded_card : current.excluded.toFinset.card = 382 := current.excluded_card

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

theorem survivors_eq : current.survivors = Next.current.survivors \ newKeys.toFinset := by
  ext k
  simp only [Batch.survivors, partition, Finset.mem_sdiff, List.mem_toFinset,
    List.mem_append, not_or, and_assoc]

theorem remaining_eq : current.remaining = Next.current.remaining \ newKeys.toFinset := by
  ext k
  simp only [Batch.remaining, partition, Finset.mem_sdiff, List.mem_toFinset,
    List.mem_append, not_or, and_assoc]

theorem survivors_card : current.survivors.card = 5266 :=
  current.survivors_card

theorem remaining_card : current.remaining.card = 1045 :=
  current.remaining_card

theorem filter_exact (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ current.survivors ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  current.filter_exact k σ d hc

/-- At each signed orientation, filtering preserves the complete set of feasible tuples. -/
theorem same_tuples (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) :
    {x : Fin 7 → V3 | maxSignedSum x ≤ 1 ∧ k ∈ Next.current.survivors ∧
        Transport.Exact x (Transport.mask σ d (unpack k))} =
    {x : Fin 7 → V3 | maxSignedSum x ≤ 1 ∧ k ∈ current.survivors ∧
        Transport.Exact x (Transport.mask σ d (unpack k))} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hc =>
    (Next.filter_exact k σ d hc).symm.trans (filter_exact k σ d hc)

/-- Compare the old and new thirteen-contact sets at the same tuple and orientation. -/
theorem same_thirteen (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Next.current.remaining ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ current.remaining ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  (Next.current.remaining_exact k σ d hc).symm.trans (current.remaining_exact k σ d hc)

theorem only_remaining {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 13) : k ∈ current.remaining :=
  current.only_remaining hk σ d hc he hn

end QubitSettings.Seven.Census.Thirteen.Ordinary.Segment071
