import QubitMeasurements.Seven.Minor14Batch

/-!
# Excluding the ordinary minors at fourteen contacts

The binding compares full triples with the previously checked projection.
The filter preserves each actual tuple and its signed orientation. No
enumeration of geometric optimizers is assumed by these statements.
-/

namespace QubitSettings.Seven.Census.Fourteen.Ordinary

open Cone
local notation "V3" => EuclideanSpace ℝ (Fin 3)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem projection :
    batch.map (fun c => c.packet.triple) =
      keys14.filter (fun t => !remaining.contains t.1) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem batch_keys : batch.map (fun c => c.packet.key) = excluded := by
  decide +kernel

theorem bound {c : Proof} (hc : c ∈ batch) : c.packet.triple ∈ keys14 := by
  have h := List.mem_map_of_mem (f := fun c : Proof => c.packet.triple) hc
  rw [projection] at h
  exact (List.mem_filter.mp h).1

theorem sublist : excluded.Sublist (keys14.map Prod.fst) := by
  rw [← batch_keys]
  have h := (List.filter_sublist (p := fun t : ℕ × Fin 11 × ℕ => !remaining.contains t.1)
    (l := keys14)).map Prod.fst
  rw [← projection, List.map_map] at h
  exact h

theorem excluded_card : excluded.toFinset.card = 251 := by
  rw [List.toFinset_card_of_nodup (distinct.sublist sublist)]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem distribution :
    (batch.filter (fun c => c.test.negative)).length = 112 ∧
    (batch.filter (fun c => !c.test.negative)).length = 139 ∧
    (batch.filter (fun c => c.packet.n == 8)).length = 122 ∧
    (batch.filter (fun c => c.packet.n == 9)).length = 89 ∧
    (batch.filter (fun c => c.packet.n == 10)).length = 37 ∧
    (batch.filter (fun c => c.packet.n == 11)).length = 3 := by
  decide +kernel

/-- All 251 keys are impossible as complete masks, in every signed orientation. -/
theorem rejected : Rejected excluded := by
  intro k hk
  rw [← batch_keys] at hk
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
  exact c.no_orbit (bound hc)

theorem no_orbit {k : ℕ} (hk : k ∈ excluded)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack k)) :=
  rejected hk σ d hc

/-- Local positive-record IDs restart at each contact count. Index
the full stratum before filtering, keeping both the count and the key. -/
def indexed : List ((ℕ × ℕ) × ℕ) :=
  ((keys14.map Prod.fst).zipIdx.filter fun v => !remaining.contains v.1).map
    fun v => ((14, v.2), v.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem indexed_keys : indexed.map Prod.snd = excluded := by
  decide +kernel

theorem no_indexed {g id k : ℕ} (h : ((g, id), k) ∈ indexed)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    g = 14 ∧ ¬ Transport.Exact x (Transport.mask σ d (unpack k)) := by
  have hk : k ∈ excluded := by
    rw [← indexed_keys]
    exact List.mem_map_of_mem h
  obtain ⟨a, _, ha⟩ := List.mem_map.mp h
  exact ⟨(congrArg (fun q : (ℕ × ℕ) × ℕ => q.1.1) ha).symm, no_orbit hk σ d hc⟩

def survivors := residual excluded

theorem survivors_card : survivors.card = 5660 := by
  rw [survivors, residual_card (fun _ hk => sublist.subset hk), excluded_card]

theorem filter_exact (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ survivors ∧ Transport.Exact x (Transport.mask σ d (unpack k))) :=
  filter_residual rejected k σ d hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem leftover :
    (keys14.map Prod.fst).filter (fun k => !excluded.contains k) = remaining := by
  decide +kernel

theorem remaining_card : remaining.toFinset.card = 24 := by
  rw [List.toFinset_card_of_nodup (show remaining.Nodup by decide +kernel)]
  rfl

/-- Membership in the residual list is necessary. No realization follows. -/
theorem only_remaining {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 14) : k ∈ remaining := by
  rw [← leftover]
  exact only_residual rejected hk σ d hc he hn

end QubitSettings.Seven.Census.Fourteen.Ordinary
