import QubitMeasurements.Seven.ThirteenTransport

/-!
# Recovering the exact contacts from a positive expansion

The checked positive sample supplies a strictly feasible quadratic
function. Its expansion rules out a hidden common zero of all rays.
This is a statement about the whole slack function, including its
constant term. An off-diagonal expansion alone would lose the scale.
-/

namespace QubitSettings.Seven.Census.Thirteen

open Cone Interpolation
local notation "V3" => EuclideanSpace ℝ (Fin 3)

namespace Packet

variable (p : Packet) (hp : p.triple ∈ keys13)

include hp in
theorem interior :
    ∃ q ∈ sectionSpace p.chamber p.deleted, Strict q (retained p.chamber p.deleted) := by
  rw [← index_eq] at hp
  obtain ⟨e, he, h⟩ := List.mem_map.mp hp
  have hq := (Positive.Record.sound (Positive.checked_record (List.mem_filter.mp he).1)).1
  obtain ⟨G, hg, _⟩ := strict_extension (a := e.chamber) (v := Positive.value e.samples) hq
  simp only [High.triple, triple, Prod.mk.injEq] at h
  rw [h.2.1, h.2.2] at hg
  exact ⟨form 0 G, section_iff.mpr ⟨⟨0, G, rfl⟩, fun t ht => (hg t).2.mpr ht⟩, hg⟩

include hp in
theorem common_zero (t : Word) :
    (∀ r ∈ p.family.family, r t = 0) ↔ t ∈ retained p.chamber p.deleted := by
  refine ⟨fun hz => ?_, fun ht r hr => (mem_section.mp (p.family.sound r hr).1.1).2 t ht⟩
  obtain ⟨q, hq, hs⟩ := p.interior hp
  obtain ⟨_, _, he⟩ := p.family.strict hq hs
  apply (hs t).2.mp
  rw [coordinate he]
  exact Finset.sum_eq_zero fun r hr => by rw [hz r hr, mul_zero]

include hp in
theorem exact_iff (x : Fin 7 → V3) :
    (maxSignedSum x ≤ 1 ∧ Transport.Exact x (retained p.chamber p.deleted)) ↔
      ∃ c : Vec → ℝ, (∀ r ∈ p.family.family, 0 < c r) ∧
        Slack.deficit x = ∑ r ∈ p.family.family, c r • r := by
  rw [Positive.cap_exact_iff]
  constructor
  · intro hs
    exact p.family.strict (mem_section.mpr ⟨interpolate_deficit _ _,
      fun t ht => (hs t).2.mpr ht⟩) hs
  · rintro ⟨c, hc, he⟩ t
    have hn : ∀ r ∈ p.family.family, 0 ≤ c r := fun r hr => (hc r hr).le
    refine ⟨?_, fun hz => ?_, fun ht => ?_⟩
    · rw [coordinate he]
      exact Finset.sum_nonneg fun r hr =>
        mul_nonneg (hn r hr) ((p.family.sound r hr).1.2 t (Finset.mem_univ _))
    · exact (p.common_zero hp t).mp fun r hr =>
        active_term p.family.sound hn he hr (hc r hr) t (Finset.mem_univ _) hz
    · rw [coordinate he]
      exact Finset.sum_eq_zero fun r hr =>
        by rw [(p.common_zero hp t).mpr ht r hr, mul_zero]

include hp in
theorem exact_key_iff :
    ∃ σ d, Transport.mask σ d (retained p.chamber p.deleted) = unpack p.key ∧
      ∀ x : Fin 7 → V3, (maxSignedSum x ≤ 1 ∧ Transport.Exact x (unpack p.key)) ↔
        ∃ c : Vec → ℝ, (∀ r ∈ p.family.family, 0 < c r) ∧
          Slack.deficit (Transport.switch σ d x) = ∑ r ∈ p.family.family, c r • r := by
  obtain ⟨σ, d, hb⟩ := p.binding hp
  refine ⟨σ, d, hb, fun x => ?_⟩
  rw [← p.exact_iff hp, Transport.exact_switch_iff, hb, (Transport.switch_related σ d x).cap]

end Packet

end QubitSettings.Seven.Census.Thirteen
