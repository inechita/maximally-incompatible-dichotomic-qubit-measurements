import QubitMeasurements.Seven.Zero13Cases
import QubitMeasurements.Seven.Cycle13Queue

/-!
# Zero-product certificates at their original thirteen-contact addresses

The selection bits name positions before filtering. Matching them with
actual proofs also checks the key, chamber and deletion mask on each row.
-/

namespace QubitSettings.Seven.Census.Thirteen.Zeros

open Ordinary.Segment198 (current residual)
local notation "V3" => EuclideanSpace ℝ (Fin 3)

def selection : ℕ := 0x80000000000000000000000000000000000000000004000000000000000000000000000000000000000000000080000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000

def chosen := Cycles.pending.filter fun u => selection.testBit u.2

def pending := Cycles.pending.filter fun u => !(selection.testBit u.2)

def indexed := entries.map fun q => (((13 : ℕ), q.1), q.2.packet.key)

def excluded := entries.map fun q => q.2.packet.key

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem alignment :
    entries.map (fun q => (q.2.packet.triple, q.1)) = chosen := by decide +kernel

theorem chosen_count : chosen.length = 5 := by decide +kernel

theorem pending_count : pending.length = 48 := by decide +kernel

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem addresses : indexed = chosen.map (fun u => (((13 : ℕ), u.2), u.1.1)) := by
  rw [← alignment, List.map_map]
  rfl

theorem projection : excluded = (chosen.map Prod.fst).map Prod.fst := by
  rw [← alignment, List.map_map, List.map_map]
  rfl

theorem sublist : (chosen.map Prod.fst).Sublist keys13 := by
  have h₁ : chosen.Sublist Cycles.pending := List.filter_sublist
  have h₀ : Cycles.pending.Sublist Perpendicular.pending := List.filter_sublist
  have h₂ : Perpendicular.pending.Sublist residual := List.filter_sublist
  have h₃ : residual.Sublist keys13.zipIdx := List.filter_sublist
  have h := ((h₁.trans h₀).trans h₂).trans h₃
  simpa only [List.zipIdx_map_fst] using h.map Prod.fst

theorem binds {q : ℕ × Proof} (h : q ∈ entries) : q.2.packet.triple ∈ keys13 := by
  apply sublist.subset
  rw [← alignment]
  exact List.mem_map.mpr ⟨(q.2.packet.triple, q.1), List.mem_map.mpr ⟨q, h, rfl⟩, rfl⟩

theorem no_indexed {g id k : ℕ} (h : ((g, id), k) ∈ indexed)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    g = 13 ∧ ¬ Transport.Exact x (Transport.mask σ d (unpack k)) := by
  obtain ⟨q, hq, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  rw [← he.2]
  exact ⟨he.1.1.symm, q.2.no_orbit (binds hq) σ d hc⟩

theorem rejected : Fourteen.Rejected excluded := by
  intro k hk
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
  exact q.2.no_orbit (binds hq)

theorem excluded_card : excluded.toFinset.card = 5 := by
  rw [projection, List.toFinset_card_of_nodup (distinct.sublist (sublist.map Prod.fst)),
    List.length_map, List.length_map, chosen_count]

theorem subset_remaining : excluded.toFinset ⊆ Cycles.remaining := by
  have sub {α : Type} {l L : List α} (h : l.Sublist L) (f : α → ℕ) :
      (l.map f).toFinset ⊆ (L.map f).toFinset := by
    intro k hk
    exact List.mem_toFinset.mpr ((h.map f).subset (List.mem_toFinset.mp hk))
  have h : chosen.Sublist Cycles.pending := List.filter_sublist
  have eh : excluded = chosen.map (fun u => u.1.1) := by
    rw [← alignment, List.map_map]
    rfl
  rw [Cycles.pending_keys, eh]
  exact sub h (fun u => u.1.1)

/-- The zero list is disjoint from every earlier thirteen-contact exclusion. -/
theorem fresh :
    List.Disjoint (current.excluded ++ Perpendicular.excluded ++ Cycles.excluded) excluded := by
  intro k hk he
  have h := Finset.mem_sdiff.mp (subset_remaining (List.mem_toFinset.mpr he))
  have ha := Finset.mem_sdiff.mp h.1
  have hb := Finset.mem_sdiff.mp ha.1
  rcases List.mem_append.mp hk with h₁ | h₂
  · rcases List.mem_append.mp h₁ with h₃ | h₄
    · exact hb.2 (List.mem_toFinset.mpr h₃)
    · exact ha.2 (List.mem_toFinset.mpr h₄)
  · exact h.2 (List.mem_toFinset.mpr h₂)

theorem subset_survivors : excluded.toFinset ⊆ Cycles.survivors := by
  intro k hk
  obtain ⟨ht, hn⟩ := Finset.mem_sdiff.mp (subset_remaining hk)
  obtain ⟨hm, ho⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨hi, hj⟩ := Finset.mem_sdiff.mp hm
  have h : k ∈ current.survivors :=
    Finset.mem_sdiff.mpr ⟨Ordinary.survived (List.mem_toFinset.mp hi), hj⟩
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨h, ho⟩, hn⟩

theorem all_zeros : indexed = Cycles.zeros.map (fun q => (q.1, q.2.1)) := by
  rw [Cycles.zero_addresses]
  decide +kernel

theorem exclude_zero {i k : ℕ} (h : ((13,i),k,.zero) ∈ Cycles.tasks)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack k)) := by
  have hm : ((13,i),k) ∈ indexed := by
    rw [all_zeros]
    exact List.mem_map.mpr ⟨((13,i),k,.zero), List.mem_filter.mpr ⟨h, decide_eq_true rfl⟩, rfl⟩
  exact (no_indexed hm σ d hc).2

end QubitSettings.Seven.Census.Thirteen.Zeros
