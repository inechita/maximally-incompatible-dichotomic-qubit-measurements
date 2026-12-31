import QubitMeasurements.Seven.ConeChamber
import QubitMeasurements.Seven.ConeGram
import QubitMeasurements.Seven.PositiveInventory

/-!
# From capped tuples to the Gram cones of Appendix I

The same coefficients reconstruct all signed deficits, every off-diagonal
Gram entry and the trace. Extra tight words are allowed in the closed cone.
Exactness lets every generator receive a strictly positive coefficient.
These implications start with a tuple and do not assert realizability of
an arbitrary solution of the linear slack inequalities.
-/

namespace QubitSettings.Seven.Census.Cone

open Interpolation

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- A common expansion, with the diagonal constrained in total by the trace. -/
structure GramExpansion (x : Fin 7 → V3) (R : Finset Vec) (c : Vec → ℝ) : Prop where
  slack : ∀ t, Slack.deficit x t = ∑ r ∈ R, c r * r t
  gram : ∀ i j, i ≠ j → inner ℝ (x i) (x j) = ∑ r ∈ R, c r * off r i j
  trace : ∑ i, ‖x i‖ ^ 2 = 1 - (∑ r ∈ R, c r * ∑ t, r t) / 64

theorem gram_expansion {x : Fin 7 → V3} {R : Finset Vec} {c : Vec → ℝ}
    (h : Slack.deficit x = ∑ r ∈ R, c r • r) : GramExpansion x R c := by
  have he := coordinate h
  refine ⟨he, ?_, ?_⟩
  · intro i j hij
    rw [← off_deficit x hij, funext he]
    have ht (t : Word) : (∑ r ∈ R, c r * r t) = ∑ r : R, c r * (r : Vec) t :=
      (Finset.sum_attach R (fun r => c r * r t)).symm
    rw [funext ht]
    exact (off_sum (fun r : R => c r) (fun r : R => (r : Vec)) i j).trans
      (Finset.sum_attach R (fun r => c r * off r i j))
  · rw [trace_deficit]
    simp only [he, Finset.mul_sum]
    rw [Finset.sum_comm]

/-- The unit-direction Gram representation also allows a zero-length
column, in which case its unit vector can be chosen freely. -/
theorem unit_directions (x : Fin 7 → V3) :
    ∃ u : Fin 7 → V3, (∀ i, ‖u i‖ = 1) ∧ (∀ i, x i = ‖x i‖ • u i) ∧
      ∀ i j, inner ℝ (x i) (x j) = ‖x i‖ * ‖x j‖ * inner ℝ (u i) (u j) := by
  have aux (i : Fin 7) : ∃ v : V3, ‖v‖ = 1 ∧ x i = ‖x i‖ • v := by
    by_cases h : x i = 0
    · exact ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp, by simp [h]⟩
    have hn := norm_ne_zero_iff.mpr h
    refine ⟨‖x i‖⁻¹ • x i, ?_, (smul_inv_smul₀ hn (x i)).symm⟩
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ hn]
  choose u hu hs using aux
  refine ⟨u, hu, hs, fun i j => ?_⟩
  calc
    inner ℝ (x i) (x j) = inner ℝ (‖x i‖ • u i) (‖x j‖ • u j) :=
      congrArg₂ (inner ℝ) (hs i) (hs j)
    _ = _ := by rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

variable {a : Fin 11} {m : ℕ} {x : Fin 7 → V3}

/-- A prescribed subset of the contact list suffices for closed-cone coverage. -/
theorem tuple_closed (hc : maxSignedSum x ≤ 1)
    (hz : ∀ t ∈ retained a m, Slack.deficit x t = 0) :
    ∃ c : Vec → ℝ, (∀ r ∈ lifted (rays a m), 0 ≤ c r) ∧
      GramExpansion x (lifted (rays a m)) c := by
  have hx : Feasible (sectionSpace a m) Finset.univ (Slack.deficit x) := by
    refine ⟨mem_section.mpr ⟨interpolate_deficit a x, hz⟩, fun t _ => ?_⟩
    have h := maxSignedSum_le_iff.mp hc (Slack.word t)
    unfold Slack.deficit
    nlinarith [norm_nonneg (∑ i, Slack.word t i • x i)]
  obtain ⟨c, hp, he⟩ := (complete a m).spans _ hx
  exact ⟨c, hp, gram_expansion he⟩

/-- On the exact list each generator can have positive weight simultaneously. -/
theorem tuple_exact (hc : maxSignedSum x ≤ 1)
    (hx : Transport.Exact x (retained a m)) :
    ∃ c : Vec → ℝ, (∀ r ∈ lifted (rays a m), 0 < c r) ∧
      GramExpansion x (lifted (rays a m)) c := by
  have hr := complete a m
  have hmem : Slack.deficit x ∈ sectionSpace a m :=
    mem_section.mpr ⟨interpolate_deficit a x, fun t ht => (hx t).mpr ht⟩
  obtain ⟨c, hp, he⟩ := strict_coefficients
    (fun r h => (hr.rays r h).1)
    (fun r h => (mem_section.mp (hr.rays r h).1.1).2)
    hr.spans hmem (strict_of_cap hc hx)
  exact ⟨c, hp, gram_expansion he⟩

/-- The signed change of coordinates is fixed by the record, before any
tuple is given. Both conclusions apply to every capped tuple in key order. -/
theorem record_coverage {e : Positive.Record} (he : e ∈ Positive.list5934) :
    ∃ σ d, Transport.mask σ d (retained e.chamber e.deleted) = unpack e.key ∧
      ∀ y : Fin 7 → V3, maxSignedSum y ≤ 1 →
      ((∀ t ∈ unpack e.key, Slack.deficit y t = 0) →
        ∃ c : Vec → ℝ, (∀ r ∈ lifted (rays e.chamber e.deleted), 0 ≤ c r) ∧
          GramExpansion (Transport.switch σ d y) (lifted (rays e.chamber e.deleted)) c) ∧
      (Transport.Exact y (unpack e.key) →
        ∃ c : Vec → ℝ, (∀ r ∈ lifted (rays e.chamber e.deleted), 0 < c r) ∧
          GramExpansion (Transport.switch σ d y) (lifted (rays e.chamber e.deleted)) c) := by
  obtain ⟨_, _, σ, d, hb⟩ := Positive.Record.sound (Positive.checked_record he)
  refine ⟨σ, d, hb, fun y hy => ?_⟩
  have hc : maxSignedSum (Transport.switch σ d y) ≤ 1 := by
    rw [(Transport.switch_related σ d y).cap]
    exact hy
  constructor
  · intro hz
    apply tuple_closed hc
    intro t ht
    rw [Transport.deficit_eq (O := LinearIsometryEquiv.refl ℝ V3) (σ := σ) (d := d)
      (x := Transport.switch σ d y) (y := y) (fun _ => rfl) t]
    apply hz
    rw [← hb, Transport.mem_mask]
    exact ht
  · intro hx
    apply tuple_exact hc
    rw [Transport.exact_switch_iff, hb]
    exact hx

end QubitSettings.Seven.Census.Cone
