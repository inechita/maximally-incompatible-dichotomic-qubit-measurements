import QubitMeasurements.Seven.FourteenBatch
import QubitMeasurements.Seven.FourteenTransport

/-!
# All supplied positive fourteen-contact records

Membership in the supplied list fixes the key, chamber and deletion bits.
No geometric census completeness or tuple realizability is inferred.
-/

namespace QubitSettings.Seven.Census.Fourteen

open Cone Interpolation

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem packets_eq : packets.map Packet.triple = keys14 := by
  decide +kernel

theorem packet_count : packets.length = 275 := by
  simpa only [List.length_map, index_size] using congrArg List.length packets_eq

theorem packet_distinct : (packets.map fun p => p.key).Nodup := by
  have h := distinct
  rw [← packets_eq, List.map_map] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sizes :
    (packets.filter fun p => p.n == 8).length = 129 ∧
    (packets.filter fun p => p.n == 9).length = 103 ∧
    (packets.filter fun p => p.n == 10).length = 40 ∧
    (packets.filter fun p => p.n == 11).length = 3 ∧
    (packets.map Packet.n).sum = 2392 := by
  decide +kernel

theorem listed {p : Packet} (hp : p ∈ packets) : p.triple ∈ keys14 := by
  rw [← packets_eq]
  exact List.mem_map_of_mem hp

theorem packet_for {e : Positive.Record} (he : e ∈ Positive.list5934)
    (hn : (retained e.chamber e.deleted).card = 14) :
    ∃ p ∈ packets, p.key = e.key ∧ p.chamber = e.chamber ∧ p.deleted = e.deleted := by
  have h := member he hn
  rw [← packets_eq] at h
  obtain ⟨p, hp, h⟩ := List.mem_map.mp h
  exact ⟨p, hp, by simpa only [Packet.triple, High.triple, Prod.mk.injEq] using h⟩

/-- Every feasible point of the closed cone is spanned. On the exact
mask all coefficients can be chosen strictly positive simultaneously.
The displayed family consists of all extreme directions up to scaling. -/
theorem coverage {e : Positive.Record} (he : e ∈ Positive.list5934)
    (hn : (retained e.chamber e.deleted).card = 14) :
    ∃ p ∈ packets, p.key = e.key ∧ p.chamber = e.chamber ∧ p.deleted = e.deleted ∧
      p.family.family.card = p.n ∧
      Spans (sectionSpace e.chamber e.deleted) Finset.univ p.family.family ∧
      (∀ x, Extreme (sectionSpace e.chamber e.deleted) Finset.univ x ↔
        ∃ r ∈ p.family.family, ∃ b : ℝ, 0 < b ∧ x = b • r) ∧
      (∀ x, x ∈ sectionSpace e.chamber e.deleted → Strict x (retained e.chamber e.deleted) →
        ∃ c : Vec → ℝ, (∀ r ∈ p.family.family, 0 < c r) ∧
          x = ∑ r ∈ p.family.family, c r • r) ∧
      p.Transported := by
  obtain ⟨p, hp, hk, ha, hm⟩ := packet_for he hn
  refine ⟨p, hp, hk, ha, hm, p.family.card, ?_⟩
  rw [← ha, ← hm]
  exact ⟨p.family.spans, fun _ => p.family.extreme,
    fun _ h hs => p.family.strict h hs, p.transported (listed hp)⟩

/-- The signed change of coordinates and the direction data are independent
of the tuple. Both the boundary and exact conclusions use the same array. -/
theorem key_coverage {k : ℕ} (hk : k ∈ Positive.accepted) (hn : (unpack k).card = 14) :
    ∃ p ∈ packets, p.key = k ∧ p.Transported := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  obtain ⟨σ, b, hb, _⟩ := record_coverage he
  rw [← hb, Transport.card_mask] at hn
  obtain ⟨p, hp, h, _⟩ := packet_for he hn
  exact ⟨p, hp, h, p.transported (listed hp)⟩

/-- For the full supplied inventory, an exact realization already rules
out the 236 linear obstructions. This statement makes the realization
premise explicit and keeps the original signed contact mask. -/
theorem inventory_coverage {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 14) :
    ∃ p ∈ packets, p.key = k ∧ p.Transported := by
  exact key_coverage ((Finset.mem_union.mp hk).resolve_right fun h =>
    no_rejected_orbit (List.mem_toFinset.mp h) σ d hc he) hn

end QubitSettings.Seven.Census.Fourteen
