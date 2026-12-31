import QubitMeasurements.Seven.ConeCoverage
import QubitMeasurements.Seven.ConeNormalProof
import QubitMeasurements.Seven.ConeCodes

/-!
# Signed, primitive Gram directions for the high-contact records

All 21 off-diagonal entries use the same positive coefficients. The
factor 1/8 passes from the certified direction to the Gram coordinate.
-/

namespace QubitSettings.Seven.Census.Cone.High

open Interpolation

def Packet.Coded (p : Packet) : Prop :=
  ∃ z : Fin p.n → ℕ, ∀ i, Normal.Fits p.chamber (p.chart.weights i) (z i)

theorem codes_checked : ∀ p ∈ packets, p.Coded := by
  simp only [packets, List.forall_mem_cons]
  exact ⟨⟨codes00, fits00⟩,
    ⟨codes01, fits01⟩,
    ⟨codes02, fits02⟩,
    ⟨codes03, fits03⟩,
    ⟨codes04, fits04⟩,
    ⟨codes05, fits05⟩,
    ⟨codes06, fits06⟩,
    ⟨codes07, fits07⟩,
    ⟨codes08, fits08⟩,
    ⟨codes09, fits09⟩,
    ⟨codes10, fits10⟩,
    ⟨codes11, fits11⟩,
    ⟨codes12, fits12⟩,
    ⟨codes13, fits13⟩,
    ⟨codes14, fits14⟩,
    ⟨codes15, fits15⟩,
    ⟨codes16, fits16⟩,
    ⟨codes17, fits17⟩,
    ⟨codes18, fits18⟩,
    ⟨codes19, fits19⟩,
    ⟨codes20, fits20⟩,
    ⟨codes21, fits21⟩,
    ⟨codes22, fits22⟩,
    ⟨codes23, fits23⟩,
    ⟨codes24, fits24⟩,
    ⟨codes25, fits25⟩, by simp⟩

private theorem distinct_pair : ∀ k : Fin 22, k ≠ 0 → (pairs k).1 ≠ (pairs k).2 := by
  decide +kernel

/-- Every exact capped tuple in the literal orientation of one of the
26 records has this positive expansion in primitive integer directions. -/
theorem normalized {e : Positive.Record} (he : e ∈ Positive.list5934)
    (h : 15 ≤ (retained e.chamber e.deleted).card) :
    ∃ p ∈ packets, p.key = e.key ∧ p.chamber = e.chamber ∧ p.deleted = e.deleted ∧
    ∃ z : Fin p.n → ℕ, (∀ i, Normal.Fits p.chamber (p.chart.weights i) (z i)) ∧
      ∀ x : Fin 7 → EuclideanSpace ℝ (Fin 3), maxSignedSum x ≤ 1 →
        Transport.Exact x (retained e.chamber e.deleted) →
        ∃ d : Fin p.n → ℝ, (∀ i, 0 < d i) ∧
        ∀ k : Fin 22, k ≠ 0 →
          inner ℝ (x (pairs k).1) (x (pairs k).2) =
            ∑ i, d i * (Normal.direction (z i) k : ℝ) := by
  obtain ⟨p, hp, hk, hc, hd⟩ := packet_for he h
  obtain ⟨z, hz⟩ := codes_checked p hp
  refine ⟨p, hp, hk, hc, hd, z, hz, ?_⟩
  rw [← hc, ← hd]
  intro x hcap hex
  obtain ⟨c, hpos, hg⟩ := p.gram hcap hex
  refine ⟨fun i => c (p.chart.points p.chamber i) / 8,
    fun i => div_pos (hpos _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (by norm_num), ?_⟩
  intro k hn
  rw [hg.gram _ _ (distinct_pair k hn), Packet.family, Chart.family,
    Finset.sum_image p.check.injective.injOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show off (p.chart.points p.chamber i) (pairs k).1 (pairs k).2 =
    (Normal.direction (z i) k : ℝ) / 8 from ((hz i).gram k hn).1]
  ring

end QubitSettings.Seven.Census.Cone.High
