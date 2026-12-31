import QubitMeasurements.Seven.ConeChartProof
import QubitMeasurements.Seven.ConeDirections
import QubitMeasurements.Seven.ConeOmitted
import QubitMeasurements.Seven.ConePackets

/-!
# Explicit ray families for all supplied lists with at least 15 contacts

The 26 families are bound to the previously classified keys. Their rays
are pairwise distinct even up to scaling. Each family represents the
entire closed chamber cone and therefore every capped tuple on it.
-/

namespace QubitSettings.Seven.Census.Cone

open Interpolation

namespace High

theorem retained_card (e : Positive.Record) :
    (retained e.chamber e.deleted).card = 22 - e.omitted.card := by
  have h : retained e.chamber e.deleted = (e.omittedᶜ).image (tope e.chamber) := by
    ext t
    rw [mem_retained]
    simp [Positive.Record.omitted]
  rw [h, Finset.card_image_of_injective _ (tope_injective e.chamber), Finset.card_compl]
  simp

theorem packet_for {e : Positive.Record} (he : e ∈ Positive.list5934)
    (h : 15 ≤ (retained e.chamber e.deleted).card) :
    ∃ p ∈ packets, p.key = e.key ∧ p.chamber = e.chamber ∧ p.deleted = e.deleted := by
  rw [retained_card] at h
  have hm : triple e ∈ high := by
    rw [← high_eq]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨he, decide_eq_true (by omega)⟩)
  rw [← packets_eq] at hm
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp hm
  exact ⟨p, hp, by simpa only [triple, Prod.mk.injEq] using eq⟩

noncomputable def Packet.family (p : Packet) := p.chart.family p.chamber

theorem Packet.distinct (p : Packet) {i j : Fin p.n} (h : i ≠ j) (c : ℝ) :
    p.chart.points p.chamber j ≠ c • p.chart.points p.chamber i := by
  intro eq
  obtain ⟨hp, hz⟩ := p.check.distinguish i j
  rw [eq, Pi.smul_apply, hz h, smul_zero] at hp
  exact lt_irrefl _ hp

theorem Packet.extreme (p : Packet) {x : Vec} :
    Extreme (sectionSpace p.chamber p.deleted) Finset.univ x ↔
      ∃ r ∈ p.family, ∃ c : ℝ, 0 < c ∧ x = c • r := by
  have hd := (complete p.chamber p.deleted).separates
  rw [← ray_iff_extreme hd]
  refine ⟨p.check.covers x, ?_⟩
  rintro ⟨r, hr, c, hc, rfl⟩
  have h := p.check.rays r hr
  refine h.transfer hd
    ⟨(sectionSpace _ _).smul_mem c h.1.1, fun j hj => mul_nonneg hc.le (h.1.2 j hj)⟩
    (smul_ne_zero hc.ne' h.2.1) ?_
  intro j _ hj
  rw [Pi.smul_apply, hj, smul_zero]

theorem Packet.agrees (p : Packet) (x : Vec) :
    (∃ r ∈ p.family, ∃ c : ℝ, 0 < c ∧ x = c • r) ↔
    ∃ r ∈ rays p.chamber p.deleted, ∃ c : ℝ, 0 < c ∧ x = c • liftZ r := by
  rw [← p.extreme, extreme_iff]

theorem coverage {e : Positive.Record} (he : e ∈ Positive.list5934)
    (h : 15 ≤ (retained e.chamber e.deleted).card) :
    ∃ p ∈ packets, p.key = e.key ∧ p.chamber = e.chamber ∧ p.deleted = e.deleted ∧
      p.family.card = p.n ∧ Spans (sectionSpace e.chamber e.deleted) Finset.univ p.family ∧
      ∀ x, x ∈ sectionSpace e.chamber e.deleted → Strict x (retained e.chamber e.deleted) →
        ∃ c : Vec → ℝ, (∀ r ∈ p.family, 0 < c r) ∧ x = ∑ r ∈ p.family, c r • r := by
  obtain ⟨p, hp, hk, hc, hd⟩ := packet_for he h
  refine ⟨p, hp, hk, hc, hd, p.check.card, ?_⟩
  rw [← hc, ← hd]
  exact ⟨p.check.spans, fun _ hx hs => p.check.strict hx hs⟩

/-- The explicit families can replace the recursively computed family
in homogeneous polynomial comparisons in the literal coordinates. -/
theorem Packet.gram (p : Packet) {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (retained p.chamber p.deleted)) :
    ∃ c : Vec → ℝ, (∀ r ∈ p.family, 0 < c r) ∧ GramExpansion x p.family c := by
  have hm : Slack.deficit x ∈ sectionSpace p.chamber p.deleted :=
    mem_section.mpr ⟨interpolate_deficit _ _, fun t ht => (he t).mpr ht⟩
  obtain ⟨c, h, eq⟩ := p.check.strict hm (strict_of_cap hc he)
  exact ⟨c, h, gram_expansion eq⟩

end High

end QubitSettings.Seven.Census.Cone
