import QubitMeasurements.Seven.ParallelCases2

/-!
# Exact parallelism exclusions in the fourteen-contact stratum

All addresses refer to the original positive stratum before any filtering.
The finite reduction preserves the given tuple and signed change of coordinates.
-/

namespace QubitSettings.Seven.Census.Fourteen.Perpendicular

open Cone
local notation "V3" => EuclideanSpace ℝ (Fin 3)

private theorem unswitch (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3)
    (h : ∀ i j, i ≠ j →
      Parallel.area (Transport.switch σ d x i) (Transport.switch σ d x j) ≠ 0) :
    ∀ i j, i ≠ j → Parallel.area (x i) (x j) ≠ 0 := by
  intro i j
  obtain ⟨i, rfl⟩ := σ.surjective i
  obtain ⟨j, rfl⟩ := σ.surjective j
  intro hij
  have hn := h i j (fun he => hij (congrArg σ he))
  rcases Int.units_eq_one_or (d i) with hi | hi <;>
    rcases Int.units_eq_one_or (d j) with hj | hj <;>
    simpa [Transport.switch, Parallel.area, hi, hj, Units.smul_def] using hn

/-- All seventeen input records have the independent-pair property,
including the twelve on which this test gives no exclusion. -/
theorem all_pairs {k : ℕ} (hk : k ∈ Cycles.remaining)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack k))) :
    ∀ i j, i ≠ j → LinearIndependent ℝ ![x i, x j] := by
  rw [← records_eq] at hk
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
  have hm := (List.mem_filter.mp ht).1
  rw [← packets_eq] at hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨τ, b, hb⟩ := p.binding (listed hp)
  let y := Transport.switch σ d x
  have hy : Transport.Exact y (unpack p.key) :=
    (Transport.exact_switch_iff σ d x _).mpr he
  have hz : Transport.Exact (Transport.switch τ b y) (literal p.triple).toFinset :=
    (Transport.exact_switch_iff τ b y _).mpr (hb.symm ▸ hy)
  have hc' : maxSignedSum (Transport.switch τ b y) ≤ 1 := by
    rw [(Transport.switch_related τ b y).cap, show maxSignedSum y = maxSignedSum x from
      (Transport.switch_related σ d x).cap]
    exact hc
  have h := unswitch τ b y (fun _ _ hij => (separates _ ht).area_ne hc' hz hij)
  exact fun i j hij => Parallel.independent (unswitch σ d x h i j hij)

def excluded : List ℕ :=
  [702311075083, 5507229173043, 8820253310225, 4820469429841415, 72339083242782939]

def address (id : ℕ) (p : Proof) := (((14 : ℕ), id), p.packet.triple)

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

theorem certified {p : ℕ × Proof} (h : p ∈ batch) : p.2.packet.triple ∈ records := by
  have ha : ∀ q ∈ batch, q.2.packet.key ∈ Cycles.remaining := by decide +kernel
  exact List.mem_filter.mpr ⟨bound h, by simpa [Packet.triple] using ha p h⟩

theorem no_indexed {g id k : ℕ} (h : ((g, id), k) ∈ indexed)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    g = 14 ∧ ¬ Transport.Exact x (Transport.mask σ d (unpack k)) := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  rw [← he.2]
  exact ⟨he.1.1.symm, p.2.no_orbit (certified hp) σ d hc⟩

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

theorem excluded_card : excluded.toFinset.card = 5 := by
  rw [List.toFinset_card_of_nodup (show excluded.Nodup by decide +kernel)]
  rfl

theorem subset : excluded.toFinset ⊆ Cycles.survivors := by
  have h : ∀ k ∈ excluded, k ∈ Cycles.remaining := by decide +kernel
  intro k hk
  obtain ⟨ho, hn⟩ := List.mem_filter.mp (h k (List.mem_toFinset.mp hk))
  rw [← Ordinary.leftover] at ho
  obtain ⟨ha, hb⟩ := List.mem_filter.mp ho
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨prior_mem ha, by simpa using hb⟩,
    by simpa using hn⟩

def survivors := Cycles.survivors \ excluded.toFinset

theorem survivors_card : survivors.card = 5648 := by
  rw [survivors, Finset.card_sdiff_of_subset subset, Cycles.survivors_card, excluded_card]

theorem filter_exact (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ survivors ∧ Transport.Exact x (Transport.mask σ d (unpack k))) := by
  rw [Cycles.filter_exact k σ d hc]
  exact ⟨fun ⟨hk, he⟩ => ⟨Finset.mem_sdiff.mpr ⟨hk, fun hn =>
    rejected (List.mem_toFinset.mp hn) σ d hc he⟩, he⟩,
    fun ⟨hk, he⟩ => ⟨(Finset.mem_sdiff.mp hk).1, he⟩⟩

def remaining : List ℕ := Cycles.remaining.filter fun k => !excluded.contains k

theorem remaining_card : remaining.toFinset.card = 12 := by
  rw [List.toFinset_card_of_nodup (show remaining.Nodup by decide +kernel)]
  rfl

theorem only_remaining {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 14) : k ∈ remaining := by
  have h : k ∉ excluded := fun hm => no_orbit hm σ d hc he
  exact List.mem_filter.mpr ⟨Cycles.only_remaining hk σ d hc he hn, by simpa using h⟩

end QubitSettings.Seven.Census.Fourteen.Perpendicular
