import QubitMeasurements.Seven.CycleCases

/-!
# Exact cycle exclusions in the fourteen-contact stratum

All addresses refer to the original positive stratum before any filtering.
The finite reduction preserves the given tuple and signed change of coordinates.
-/

namespace QubitSettings.Seven.Census.Fourteen.Cycles

open Cone
local notation "V3" => EuclideanSpace ℝ (Fin 3)

def excluded : List ℕ :=
  [223573190453, 498333909811, 1134696001780251, 1143492094802459,
   4785224995319303, 23080948091539015, 360297887270176957]

def indexed := batch.map fun p => (((14 : ℕ), p.1), p.2.packet.key)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem projection :
    batch.map (fun p => address p.1 p.2) =
      (keys14.zipIdx.filter (fun p => excluded.contains p.1.1)).map
        (fun p => ((14, p.2), p.1)) := by
  decide +kernel

theorem bound {p : ℕ × Proof} (h : p ∈ batch) : p.2.packet.triple ∈ keys14 := by
  have ha := List.mem_map_of_mem (f := fun q : ℕ × Proof => address q.1 q.2) h
  rw [projection] at ha
  obtain ⟨⟨a, j⟩, hm, he⟩ := List.mem_map.mp ha
  have h0 : a = p.2.packet.triple := congrArg Prod.snd he
  rw [← h0]
  exact List.fst_mem_of_mem_zipIdx (List.mem_filter.mp hm).1

theorem indexed_keys : indexed.map Prod.snd = excluded := by decide +kernel

theorem edge_counts :
    (batch.map (fun p => p.2.walk.steps.length)) = [8, 3, 3, 4, 6, 4, 6] ∧
    (batch.flatMap (fun p => p.2.walk.steps.map (fun s => s.1.negative))).count true = 17 ∧
    (batch.flatMap (fun p => p.2.walk.steps.map (fun s => s.1.negative))).count false = 17 := by
  decide +kernel

theorem no_indexed {g id k : ℕ} (h : ((g, id), k) ∈ indexed)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    g = 14 ∧ ¬ Transport.Exact x (Transport.mask σ d (unpack k)) := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  rw [← he.2]
  exact ⟨he.1.1.symm, p.2.no_orbit (bound hp) σ d hc⟩

theorem rejected : Rejected excluded := by
  intro k hk σ d x hc
  rw [← indexed_keys] at hk
  obtain ⟨⟨⟨g, id⟩, l⟩, hm, rfl⟩ := List.mem_map.mp hk
  exact (no_indexed hm σ d hc).2

theorem no_orbit {k : ℕ} (hk : k ∈ excluded)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack k)) :=
  rejected hk σ d hc

theorem excluded_card : excluded.toFinset.card = 7 := by
  rw [List.toFinset_card_of_nodup (show excluded.Nodup by decide +kernel)]
  rfl

theorem subset : excluded.toFinset ⊆ Ordinary.survivors := by
  have h : ∀ k ∈ excluded, k ∈ Ordinary.remaining := by decide +kernel
  intro k hk
  have hm := h k (List.mem_toFinset.mp hk)
  rw [← Ordinary.leftover] at hm
  obtain ⟨ha, hb⟩ := List.mem_filter.mp hm
  exact Finset.mem_sdiff.mpr ⟨prior_mem ha, by simpa using hb⟩

def survivors := Ordinary.survivors \ excluded.toFinset

theorem survivors_card : survivors.card = 5653 := by
  rw [survivors, Finset.card_sdiff_of_subset subset, Ordinary.survivors_card, excluded_card]

theorem filter_exact (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ survivors ∧ Transport.Exact x (Transport.mask σ d (unpack k))) := by
  rw [Ordinary.filter_exact k σ d hc]
  exact ⟨fun ⟨hk, he⟩ => ⟨Finset.mem_sdiff.mpr ⟨hk, fun hn =>
    rejected (List.mem_toFinset.mp hn) σ d hc he⟩, he⟩,
    fun ⟨hk, he⟩ => ⟨(Finset.mem_sdiff.mp hk).1, he⟩⟩

def remaining : List ℕ := Ordinary.remaining.filter fun k => !excluded.contains k

theorem remaining_card : remaining.toFinset.card = 17 := by
  rw [List.toFinset_card_of_nodup (show remaining.Nodup by decide +kernel)]
  rfl

theorem only_remaining {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 14) : k ∈ remaining := by
  have h : k ∉ excluded := fun hm => no_orbit hm σ d hc he
  exact List.mem_filter.mpr ⟨Ordinary.only_remaining hk σ d hc he hn, by simpa using h⟩

end QubitSettings.Seven.Census.Fourteen.Cycles
