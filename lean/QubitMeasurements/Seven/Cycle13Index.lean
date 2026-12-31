import QubitMeasurements.Seven.Cycle13Cases13
import QubitMeasurements.Seven.Parallel13Queue

/-!
# Signed cycle certificates at their original thirteen-contact addresses

The selection bits name positions before filtering. Matching them with
actual proofs also checks the key, chamber and deletion mask on each row.
-/

namespace QubitSettings.Seven.Census.Thirteen.Cycles

open Ordinary.Segment198 (current residual)
local notation "V3" => EuclideanSpace ℝ (Fin 3)

def entries : List (ℕ × Proof) :=
  part01 ++ part02 ++ part03 ++ part04 ++ part05 ++ part06 ++ part07 ++ part08 ++ part09 ++
  part10 ++ part11 ++ part12 ++ part13

def selection : ℕ := 0x1140220002006001000004200600284110008200001004010080000200800088000000022000500000000010442004006400828000084000214000008000020000410081002901880000010000880000144041001020001800101010000a000008000000b040000000300400000000041200000a84000000001014200206080000204504800000282000002004100090000001000440041400001800800588028410022000084000100082109022108000

def chosen := Perpendicular.pending.filter fun u => selection.testBit u.2

def pending := Perpendicular.pending.filter fun u => !(selection.testBit u.2)

def indexed := entries.map fun q => (((13 : ℕ), q.1), q.2.packet.key)

def excluded := entries.map fun q => q.2.packet.key

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem alignment :
    entries.map (fun q => (q.2.packet.triple, q.1)) = chosen := by decide +kernel

theorem chosen_count : chosen.length = 145 := by decide +kernel

theorem pending_count : pending.length = 53 := by decide +kernel

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem addresses : indexed = chosen.map (fun u => (((13 : ℕ), u.2), u.1.1)) := by
  rw [← alignment, List.map_map]
  rfl

theorem projection : excluded = (chosen.map Prod.fst).map Prod.fst := by
  rw [← alignment, List.map_map, List.map_map]
  rfl

theorem sublist : (chosen.map Prod.fst).Sublist keys13 := by
  have h₁ : chosen.Sublist Perpendicular.pending := List.filter_sublist
  have h₂ : Perpendicular.pending.Sublist residual := List.filter_sublist
  have h₃ : residual.Sublist keys13.zipIdx := List.filter_sublist
  have h := (h₁.trans h₂).trans h₃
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

theorem excluded_card : excluded.toFinset.card = 145 := by
  rw [projection, List.toFinset_card_of_nodup (distinct.sublist (sublist.map Prod.fst)),
    List.length_map, List.length_map, chosen_count]

theorem subset_remaining : excluded.toFinset ⊆ Perpendicular.remaining := by
  have sub {α : Type} {l L : List α} (h : l.Sublist L) (f : α → ℕ) :
      (l.map f).toFinset ⊆ (L.map f).toFinset := by
    intro k hk
    exact List.mem_toFinset.mpr ((h.map f).subset (List.mem_toFinset.mp hk))
  have h : chosen.Sublist Perpendicular.pending := List.filter_sublist
  have eh : excluded = chosen.map (fun u => u.1.1) := by
    rw [← alignment, List.map_map]
    rfl
  rw [Perpendicular.pending_keys, eh]
  exact sub h (fun u => u.1.1)

/-- Disjoint from both the ordinary minors and the parallelism certificates. -/
theorem fresh : List.Disjoint (current.excluded ++ Perpendicular.excluded) excluded := by
  intro k hk he
  have h := Finset.mem_sdiff.mp (subset_remaining (List.mem_toFinset.mpr he))
  have ha := Finset.mem_sdiff.mp h.1
  rcases List.mem_append.mp hk with h₁ | h₂
  · exact ha.2 (List.mem_toFinset.mpr h₁)
  · exact h.2 (List.mem_toFinset.mpr h₂)

theorem subset_survivors : excluded.toFinset ⊆ Perpendicular.survivors := by
  intro k hk
  obtain ⟨ht, hn⟩ := Finset.mem_sdiff.mp (subset_remaining hk)
  obtain ⟨hm, ho⟩ := Finset.mem_sdiff.mp ht
  have h : k ∈ current.survivors :=
    Finset.mem_sdiff.mpr ⟨Ordinary.survived (List.mem_toFinset.mp hm), ho⟩
  exact Finset.mem_sdiff.mpr ⟨h, hn⟩

end QubitSettings.Seven.Census.Thirteen.Cycles
