import QubitMeasurements.Seven.ThirteenCoverage

/-!
# Appending certified direction families without rechecking the old prefix

Only the new block is compared with the start of the pending list. The
actual packets carry their certificate proofs. No operation on counts,
hashes or keys alone is sufficient to discharge the block check.
-/

namespace QubitSettings.Seven.Census.Thirteen

open Cone Interpolation

structure Stage where
  done : List Packet
  todo : List (ℕ × Fin 11 × ℕ)
  partition : done.map Packet.triple ++ todo = keys13

namespace Stage

def initial : Stage where
  done := packets
  todo := pending
  partition := by rw [packets_eq, Thirteen.partition]

def extend (s : Stage) (xs : List Packet)
    (h : xs.map Packet.triple = s.todo.take xs.length) : Stage where
  done := s.done ++ xs
  todo := s.todo.drop xs.length
  partition := by
    rw [List.map_append, List.append_assoc, h, List.take_append_drop, s.partition]

variable (s : Stage)

theorem count : s.done.length + s.todo.length = 1427 := by
  simpa only [List.length_append, List.length_map, index_size] using
    congrArg List.length s.partition

theorem unique : (s.done.map Packet.key ++ s.todo.map Prod.fst).Nodup := by
  have h := Thirteen.distinct
  rw [← s.partition, List.map_append, List.map_map] at h
  exact h

theorem listed {p : Packet} (hp : p ∈ s.done) : p.triple ∈ keys13 := by
  rw [← s.partition]
  exact List.mem_append.mpr (.inl (List.mem_map_of_mem hp))

/-- Each listed family covers its whole section and gives a single
signed transport for both weak and exact contacts. -/
theorem coverage {p : Packet} (hp : p ∈ s.done) :
    p.family.family.card = p.n ∧
      Spans (sectionSpace p.chamber p.deleted) Finset.univ p.family.family ∧
      (∀ x, Extreme (sectionSpace p.chamber p.deleted) Finset.univ x ↔
        ∃ r ∈ p.family.family, ∃ b : ℝ, 0 < b ∧ x = b • r) ∧
      (∀ x, x ∈ sectionSpace p.chamber p.deleted →
        Strict x (retained p.chamber p.deleted) →
        ∃ c : Vec → ℝ, (∀ r ∈ p.family.family, 0 < c r) ∧
          x = ∑ r ∈ p.family.family, c r • r) ∧
      p.Transported :=
  ⟨p.family.card, p.family.spans, fun _ => p.family.extreme,
    fun _ hx hs => p.family.strict hx hs, p.transported (s.listed hp)⟩

theorem key_coverage {k : ℕ} (hk : k ∈ Positive.accepted) (hn : (unpack k).card = 13) :
    (∃ p ∈ s.done, p.key = k ∧ p.Transported) ∨ k ∈ s.todo.map Prod.fst := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  obtain ⟨σ, b, hb, _⟩ := record_coverage he
  rw [← hb, Transport.card_mask] at hn
  have h := member he hn
  rw [← s.partition, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨p, hp, hm⟩ := List.mem_map.mp h
    exact .inl ⟨p, hp, congrArg Prod.fst hm, p.transported (s.listed hp)⟩
  · exact .inr (List.mem_map.mpr ⟨High.triple e, h, rfl⟩)

theorem inventory_coverage {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 13) :
    (∃ p ∈ s.done, p.key = k ∧ p.Transported) ∨ k ∈ s.todo.map Prod.fst := by
  exact s.key_coverage ((Finset.mem_union.mp hk).resolve_right fun h =>
    no_rejected_orbit (List.mem_toFinset.mp h) σ d hc he) hn

end Stage

end QubitSettings.Seven.Census.Thirteen
