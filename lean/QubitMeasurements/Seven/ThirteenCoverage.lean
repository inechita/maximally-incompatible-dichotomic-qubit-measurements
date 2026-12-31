import QubitMeasurements.Seven.ThirteenCases03
import QubitMeasurements.Seven.ThirteenExact

/-!
# Direction coverage for the first 92 supplied thirteen-contact records

All positions are zero based within the positive thirteen-contact stratum.
The tail is kept explicit so that no coverage conclusion depends on an
assumption about unverified families or geometric census completeness.
-/

namespace QubitSettings.Seven.Census.Thirteen

open Cone Interpolation

def packets := packets01 ++ packets02 ++ packets03

def front := keys13.take 92

def pending := keys13.drop 92

theorem partition : front ++ pending = keys13 := List.take_append_drop _ _

theorem counts : front.length = 92 ∧ pending.length = 1335 := by
  simp [front, pending, index_size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem packets_eq : packets.map Packet.triple = front := by
  decide +kernel

theorem packet_count : packets.length = 92 := by
  simpa only [List.length_map, counts.1] using congrArg List.length packets_eq

theorem separation :
    (packets.map Packet.key ++ pending.map Prod.fst).Nodup := by
  have h := distinct
  rw [← partition, List.map_append, ← packets_eq, List.map_map] at h
  exact h

theorem packet_distinct : (packets.map Packet.key).Nodup :=
  (List.nodup_append.mp separation).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem sizes :
    (packets.filter fun p => p.n == 9).length = 11 ∧
    (packets.filter fun p => p.n == 10).length = 16 ∧
    (packets.filter fun p => p.n == 11).length = 22 ∧
    (packets.filter fun p => p.n == 12).length = 21 ∧
    (packets.filter fun p => p.n == 13).length = 14 ∧
    (packets.filter fun p => p.n == 14).length = 2 ∧
    (packets.filter fun p => p.n == 15).length = 6 ∧
    (packets.map Packet.n).sum = 1053 := by
  decide +kernel

theorem listed {p : Packet} (hp : p ∈ packets) : p.triple ∈ keys13 := by
  rw [← partition, ← packets_eq]
  exact List.mem_append.mpr (.inl (List.mem_map_of_mem hp))

/-- Only an original triple is required. The complete family, signs, transport and
real decompositions follow from the certified packet. -/
theorem coverage {k m : ℕ} {a : Fin 11} (h : (k, a, m) ∈ front) :
    ∃ p ∈ packets, p.key = k ∧ p.chamber = a ∧ p.deleted = m ∧
      p.family.family.card = p.n ∧
      Spans (sectionSpace a m) Finset.univ p.family.family ∧
      (∀ x, Extreme (sectionSpace a m) Finset.univ x ↔
        ∃ r ∈ p.family.family, ∃ b : ℝ, 0 < b ∧ x = b • r) ∧
      (∀ x, x ∈ sectionSpace a m → Strict x (retained a m) →
        ∃ c : Vec → ℝ, (∀ r ∈ p.family.family, 0 < c r) ∧
          x = ∑ r ∈ p.family.family, c r • r) ∧
      p.Transported := by
  rw [← packets_eq] at h
  obtain ⟨p, hp, h⟩ := List.mem_map.mp h
  simp only [Packet.triple, Prod.mk.injEq] at h
  refine ⟨p, hp, h.1, h.2.1, h.2.2, p.family.card, ?_⟩
  rw [← h.2.1, ← h.2.2]
  exact ⟨p.family.spans, fun _ => p.family.extreme,
    fun _ hx hs => p.family.strict hx hs, p.transported (listed hp)⟩

/-- Every accepted thirteen-contact key is explicitly accounted for.
The second alternative makes no geometric assertion about the tail. -/
theorem key_coverage {k : ℕ} (hk : k ∈ Positive.accepted) (hn : (unpack k).card = 13) :
    (∃ p ∈ packets, p.key = k ∧ p.Transported) ∨ k ∈ pending.map Prod.fst := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  obtain ⟨σ, b, hb, _⟩ := record_coverage he
  rw [← hb, Transport.card_mask] at hn
  have h := member he hn
  rw [← partition, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨p, hp, hk, _, _, _, _, _, _, ht⟩ :=
      coverage (k := e.key) (a := e.chamber) (m := e.deleted) h
    exact .inl ⟨p, hp, hk, ht⟩
  · exact .inr (List.mem_map.mpr ⟨High.triple e, h, rfl⟩)

theorem inventory_coverage {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 13) :
    (∃ p ∈ packets, p.key = k ∧ p.Transported) ∨ k ∈ pending.map Prod.fst := by
  exact key_coverage ((Finset.mem_union.mp hk).resolve_right fun h =>
    no_rejected_orbit (List.mem_toFinset.mp h) σ d hc he) hn

end QubitSettings.Seven.Census.Thirteen
