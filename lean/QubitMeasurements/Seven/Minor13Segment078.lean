import QubitMeasurements.Seven.Minor13Cases100
import QubitMeasurements.Seven.Minor13Segment075

/-!
# The next 142 ordinary exclusions for the supplied thirteen-contact list

This adds blocks 078 through 100 to the existing 392 exclusions.
All masks refer to the original positive stratum, before filtering.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary.Segment078

local notation "V3" => EuclideanSpace ℝ (Fin 3)

def added : List (ℕ × Proof) :=
  part078 ++
  part079 ++
  part080 ++
  part081 ++
  part082 ++
  part083 ++
  part084 ++
  part085 ++
  part086 ++
  part087 ++
  part088 ++
  part089 ++
  part090 ++
  part091 ++
  part092 ++
  part093 ++
  part094 ++
  part095 ++
  part096 ++
  part097 ++
  part098 ++
  part099 ++
  part100

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem alignment :
    added.map (fun q => (q.2.packet.triple, q.1)) = (candidates.drop 392).take 142 := by
  decide +kernel

def current : Batch 534 := Segment075.current.extend added alignment (by decide)

def newKeys := added.map fun q => q.2.packet.key

theorem partition : current.excluded = Segment075.current.excluded ++ newKeys :=
  Segment075.current.extend_keys added alignment (by decide)

theorem fresh : List.Disjoint Segment075.current.excluded newKeys ∧ newKeys.toFinset.card = 142 :=
  Segment075.current.extend_fresh added alignment (by decide)

theorem excluded_card : current.excluded.toFinset.card = 534 := current.excluded_card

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

theorem survivors_eq : current.survivors = Segment075.current.survivors \ newKeys.toFinset := by
  ext k
  simp only [Batch.survivors, partition, Finset.mem_sdiff, List.mem_toFinset,
    List.mem_append, not_or, and_assoc]

theorem remaining_eq : current.remaining = Segment075.current.remaining \ newKeys.toFinset := by
  ext k
  simp only [Batch.remaining, partition, Finset.mem_sdiff, List.mem_toFinset,
    List.mem_append, not_or, and_assoc]

theorem survivors_card : current.survivors.card = 5114 :=
  current.survivors_card

theorem remaining_card : current.remaining.card = 893 :=
  current.remaining_card

theorem filter_exact (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ current.survivors ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  current.filter_exact k σ d hc

/-- At each signed orientation, filtering preserves the complete set of feasible tuples. -/
theorem same_tuples (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) :
    {x : Fin 7 → V3 | maxSignedSum x ≤ 1 ∧ k ∈ Segment075.current.survivors ∧
        Transport.Exact x (Transport.mask σ d (unpack k))} =
    {x : Fin 7 → V3 | maxSignedSum x ≤ 1 ∧ k ∈ current.survivors ∧
        Transport.Exact x (Transport.mask σ d (unpack k))} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hc =>
    (Segment075.filter_exact k σ d hc).symm.trans (filter_exact k σ d hc)

/-- Compare the old and new thirteen-contact sets at the same tuple and orientation. -/
theorem same_thirteen (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Segment075.current.remaining ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ current.remaining ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  (Segment075.current.remaining_exact k σ d hc).symm.trans (current.remaining_exact k σ d hc)

theorem only_remaining {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 13) : k ∈ current.remaining :=
  current.only_remaining hk σ d hc he hn

end QubitSettings.Seven.Census.Thirteen.Ordinary.Segment078
