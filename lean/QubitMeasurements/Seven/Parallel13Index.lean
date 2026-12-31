import QubitMeasurements.Seven.Parallel13Cases09
import QubitMeasurements.Seven.Minor13Segment198

/-!
# Parallelism certificates at their original thirteen-contact addresses

The selection bits name positions before filtering. Matching them with
actual proofs also checks the key, chamber and deletion mask on each row.
-/

namespace QubitSettings.Seven.Census.Thirteen.Perpendicular

open Ordinary.Segment198
local notation "V3" => EuclideanSpace ℝ (Fin 3)

def entries : List (ℕ × Proof) :=
  part01 ++ part02 ++ part03 ++ part04 ++ part05 ++ part06 ++ part07 ++ part08 ++ part09

def selection : ℕ := 0x2000000000000000000001002080000000000000000010000000000000000000000280000000200000000210001400000044000000010800000000000000000000000000008050000000000200100012000400010000000000000000000000000020000080800000000000000010000010020000220008420000000000000040000040000000000000040802200000000000000000000002200000000080000000000000000020000400000008

def chosen := residual.filter fun u => selection.testBit u.2

def pending := residual.filter fun u => !(selection.testBit u.2)

def indexed := entries.map fun q => (((13 : ℕ), q.1), q.2.packet.key)

def excluded := entries.map fun q => q.2.packet.key

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem alignment :
    entries.map (fun q => (q.2.packet.triple, q.1)) = chosen := by decide +kernel

theorem chosen_count : chosen.length = 48 := by decide +kernel

theorem pending_count : pending.length = 198 := by decide +kernel

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem addresses : indexed = chosen.map (fun u => (((13 : ℕ), u.2), u.1.1)) := by
  rw [← alignment, List.map_map]
  rfl

theorem projection : excluded = (chosen.map Prod.fst).map Prod.fst := by
  rw [← alignment, List.map_map, List.map_map]
  rfl

theorem sublist : (chosen.map Prod.fst).Sublist keys13 := by
  have h₁ : chosen.Sublist residual := List.filter_sublist
  have h₂ : residual.Sublist keys13.zipIdx := List.filter_sublist
  have h := h₁.trans h₂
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

theorem excluded_card : excluded.toFinset.card = 48 := by
  rw [projection, List.toFinset_card_of_nodup (distinct.sublist (sublist.map Prod.fst)),
    List.length_map, List.length_map, chosen_count]

theorem subset_remaining : excluded.toFinset ⊆ current.remaining := by
  have sub {α : Type} {l L : List α} (h : l.Sublist L) (f : α → ℕ) :
      (l.map f).toFinset ⊆ (L.map f).toFinset := by
    intro k hk
    exact List.mem_toFinset.mpr ((h.map f).subset (List.mem_toFinset.mp hk))
  have h : chosen.Sublist residual := List.filter_sublist
  have eh : excluded = chosen.map (fun u => u.1.1) := by
    rw [← alignment, List.map_map]
    rfl
  rw [residual_keys, eh]
  exact sub h (fun u => u.1.1)

theorem fresh : List.Disjoint current.excluded excluded := by
  intro k hk he
  exact (Finset.mem_sdiff.mp (subset_remaining (List.mem_toFinset.mpr he))).2
    (List.mem_toFinset.mpr hk)

theorem subset_survivors : excluded.toFinset ⊆ current.survivors := by
  intro k hk
  obtain ⟨ht, hn⟩ := Finset.mem_sdiff.mp (subset_remaining hk)
  exact Finset.mem_sdiff.mpr ⟨Ordinary.survived (List.mem_toFinset.mp ht), hn⟩

end QubitSettings.Seven.Census.Thirteen.Perpendicular
