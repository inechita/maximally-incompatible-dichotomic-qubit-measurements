import QubitMeasurements.Seven.ThirteenProgress1427

/-!
# Cumulative direction coverage for the supplied thirteen-contact records

The stage contains the earlier 92 packets unchanged. Only the next
1335 families are new here. Each occurrence of a primitive ray uses
a previously checked sign-character and support certificate.
-/

namespace QubitSettings.Seven.Census.Thirteen.Milestone

open Cone Interpolation Progress

def current := step1427

/-- Only the newly verified interval, starting at local ID 92. -/
def added : List Packet :=
  block0200 ++
  block0320 ++
  block0440 ++
  block0560 ++
  block0680 ++
  block0800 ++
  block0920 ++
  block1040 ++
  block1160 ++
  block1280 ++
  block1427

theorem append : current.done = packets ++ added := by
  simp only [current, added, step0200, step0320, step0440, step0560, step0680, step0800, step0920, step1040, step1160, step1280, step1427,
    Stage.extend, Stage.initial, List.append_assoc]

theorem new_size : added.length = 1335 ∧ (added.map Packet.n).sum = 13815 := by
  simp [added,
    size0200.1, size0200.2,
    size0320.1, size0320.2,
    size0440.1, size0440.2,
    size0560.1, size0560.2,
    size0680.1, size0680.2,
    size0800.1, size0800.2,
    size0920.1, size0920.2,
    size1040.1, size1040.2,
    size1160.1, size1160.2,
    size1280.1, size1280.2,
    size1427.1, size1427.2]

theorem totals : current.done.length = 1427 ∧ current.todo.length = 0 ∧
    (current.done.map Packet.n).sum = 14868 := by
  refine ⟨counts1427.1, counts1427.2, ?_⟩
  rw [append, List.map_append, List.sum_append, Thirteen.sizes.2.2.2.2.2.2.2,
    new_size.2]

theorem new_partition : added.map Packet.triple ++ current.todo = pending := by
  have h := current.partition
  rw [append, List.map_append, List.append_assoc, packets_eq, ← Thirteen.partition] at h
  exact List.append_cancel_left h

theorem unique :
    (packets.map Packet.key ++ added.map Packet.key ++ current.todo.map Prod.fst).Nodup := by
  have h := current.unique
  rw [append, List.map_append] at h
  exact h

theorem listed {p : Packet} (hp : p ∈ added) : p.triple ∈ keys13 := by
  apply current.listed
  rw [append]
  exact List.mem_append.mpr (.inr hp)

/-- Signed transport and exactness for every verified packet, with the
coordinate change fixed independently of the actual vector tuple. -/
theorem exact_key {p : Packet} (hp : p ∈ current.done) :
    ∃ σ d, Transport.mask σ d (retained p.chamber p.deleted) = unpack p.key ∧
      ∀ x : Fin 7 → EuclideanSpace ℝ (Fin 3),
        (maxSignedSum x ≤ 1 ∧ Transport.Exact x (unpack p.key)) ↔
        ∃ c : Vec → ℝ, (∀ r ∈ p.family.family, 0 < c r) ∧
          Slack.deficit (Transport.switch σ d x) = ∑ r ∈ p.family.family, c r • r :=
  p.exact_key_iff (current.listed hp)

theorem finished : current.todo = [] := List.eq_nil_of_length_eq_zero totals.2.1

theorem all_triples : current.done.map Packet.triple = keys13 := by
  simpa only [finished, List.append_nil] using current.partition

theorem coverage {e : Positive.Record} (he : e ∈ Positive.list5934)
    (hn : (retained e.chamber e.deleted).card = 13) :
    ∃ p ∈ current.done, p.key = e.key ∧ p.chamber = e.chamber ∧ p.deleted = e.deleted ∧
      p.family.family.card = p.n ∧
      Spans (sectionSpace e.chamber e.deleted) Finset.univ p.family.family ∧
      (∀ x, Extreme (sectionSpace e.chamber e.deleted) Finset.univ x ↔
        ∃ r ∈ p.family.family, ∃ b : ℝ, 0 < b ∧ x = b • r) ∧
      (∀ x, x ∈ sectionSpace e.chamber e.deleted → Strict x (retained e.chamber e.deleted) →
        ∃ c : Vec → ℝ, (∀ r ∈ p.family.family, 0 < c r) ∧
          x = ∑ r ∈ p.family.family, c r • r) ∧ p.Transported := by
  have h := member he hn
  rw [← all_triples] at h
  obtain ⟨p, hp, h⟩ := List.mem_map.mp h
  simp only [High.triple, Packet.triple, Prod.mk.injEq] at h
  refine ⟨p, hp, h.1, h.2.1, h.2.2, ?_⟩
  rw [← h.2.1, ← h.2.2]
  exact current.coverage hp

theorem key_coverage {k : ℕ} (hk : k ∈ Positive.accepted) (hn : (unpack k).card = 13) :
    ∃ p ∈ current.done, p.key = k ∧ p.Transported := by
  simpa only [finished, List.map_nil, List.not_mem_nil, or_false] using current.key_coverage hk hn

theorem inventory_coverage {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → EuclideanSpace ℝ (Fin 3)} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : (unpack k).card = 13) :
    ∃ p ∈ current.done, p.key = k ∧ p.Transported := by
  simpa only [finished, List.map_nil, List.not_mem_nil, or_false] using
    current.inventory_coverage hk σ d hc he hn

end QubitSettings.Seven.Census.Thirteen.Milestone
