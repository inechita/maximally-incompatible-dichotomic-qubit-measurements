import QubitMeasurements.Seven.Minor13Cases070
import QubitMeasurements.Seven.Minor13Continuation

/-!
# The next 241 ordinary exclusions for the supplied thirteen-contact list

This adds blocks 020 through 070 to the existing 100 exclusions.
All masks refer to the original positive stratum, before filtering.
-/

namespace QubitSettings.Seven.Census.Thirteen.Ordinary.Next

local notation "V3" => EuclideanSpace ℝ (Fin 3)

def added : List (ℕ × Proof) :=
  part020 ++
  part021 ++
  part022 ++
  part023 ++
  part024 ++
  part025 ++
  part026 ++
  part027 ++
  part028 ++
  part029 ++
  part030 ++
  part031 ++
  part032 ++
  part033 ++
  part034 ++
  part035 ++
  part036 ++
  part037 ++
  part038 ++
  part039 ++
  part040 ++
  part041 ++
  part042 ++
  part043 ++
  part044 ++
  part045 ++
  part046 ++
  part047 ++
  part048 ++
  part049 ++
  part050 ++
  part051 ++
  part052 ++
  part053 ++
  part054 ++
  part055 ++
  part056 ++
  part057 ++
  part058 ++
  part059 ++
  part060 ++
  part061 ++
  part062 ++
  part063 ++
  part064 ++
  part065 ++
  part066 ++
  part067 ++
  part068 ++
  part069 ++
  part070

set_option maxRecDepth 65536 in
set_option maxHeartbeats 28000000 in
theorem alignment :
    added.map (fun q => (q.2.packet.triple, q.1)) = (candidates.drop 100).take 241 := by
  decide +kernel

def current : Batch 341 := Continuation.current.extend added alignment (by decide)

def newKeys := added.map fun q => q.2.packet.key

theorem partition : current.excluded = Continuation.current.excluded ++ newKeys :=
  Continuation.current.extend_keys added alignment (by decide)

theorem fresh : List.Disjoint Continuation.current.excluded newKeys ∧ newKeys.toFinset.card = 241 :=
  Continuation.current.extend_fresh added alignment (by decide)

theorem excluded_card : current.excluded.toFinset.card = 341 := current.excluded_card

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

theorem survivors_eq : current.survivors = Continuation.current.survivors \ newKeys.toFinset := by
  ext k
  simp only [Batch.survivors, partition, Finset.mem_sdiff, List.mem_toFinset,
    List.mem_append, not_or, and_assoc]

theorem remaining_eq : current.remaining = Continuation.current.remaining \ newKeys.toFinset := by
  ext k
  simp only [Batch.remaining, partition, Finset.mem_sdiff, List.mem_toFinset,
    List.mem_append, not_or, and_assoc]

theorem survivors_card : current.survivors.card = 5307 :=
  current.survivors_card

theorem remaining_card : current.remaining.card = 1086 :=
  current.remaining_card

theorem filter_exact (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ current.survivors ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  current.filter_exact k σ d hc

/-- At each signed orientation, filtering preserves the complete set of feasible tuples. -/
theorem same_tuples (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) :
    {x : Fin 7 → V3 | maxSignedSum x ≤ 1 ∧ k ∈ Continuation.current.survivors ∧
        Transport.Exact x (Transport.mask σ d (unpack k))} =
    {x : Fin 7 → V3 | maxSignedSum x ≤ 1 ∧ k ∈ current.survivors ∧
        Transport.Exact x (Transport.mask σ d (unpack k))} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun hc =>
    (Continuation.filter_exact k σ d hc).symm.trans (filter_exact k σ d hc)

theorem only_remaining {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 13) : k ∈ current.remaining :=
  current.only_remaining hk σ d hc he hn

end QubitSettings.Seven.Census.Thirteen.Ordinary.Next
