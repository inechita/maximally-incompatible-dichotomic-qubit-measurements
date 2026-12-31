import QubitMeasurements.Seven.PhysicalSaturation
import QubitMeasurements.Seven.MiddleRigidity

/-!
# The operational value and equality statement

The remaining strict comparison includes every realized passing mask of
size twelve through fifteen. No assertion of its truth is made here.
-/

noncomputable section
namespace QubitSettings.Seven.Physical

open Companion (V dir)

/-- Positive effects of the three orthogonal axes and four body diagonals.
The discrete action permits all setting permutations and independent outcome
exchanges. The common isometry has positive determinant. -/
def CubeLines (E : Effects) : Prop :=
  ∃ u : Fin 7 → V, (∀ i, ‖u i‖ = 1) ∧ E = tests u ∧ Rotated u (dir ∘ witness)

theorem tests_injective : Function.Injective tests := by
  intro u v h
  have hd := congrArg difference h
  simp only [tests, difference_positive] at hd
  funext i
  exact congrArg Prod.snd (Companion.pauli_injective (congrFun hd i))

theorem classified_iff :
    (gamma = 3 / (4 + √3) ∧
      ∀ E : Effects, Valid E → (visibility E = gamma ↔ CubeLines E)) ↔
    (R 7 = 4 / 3 + 1 / √3 ∧
      ∀ x : Fin 7 → V, maxSignedSum x ≤ 1 → (normSum x = R 7 ↔ Rotated x witness)) := by
  rw [gamma_iff_value]
  constructor
  · rintro ⟨hv,hu⟩
    refine ⟨hv,fun x hf => ⟨fun hl => ?_, fun hr => ?_⟩⟩
    · have hw := (worst (tests (dir ∘ x))).mpr ⟨x,hf,hl,rfl⟩
      obtain ⟨u,_,he,hr⟩ := (hu _ hw.1).mp hw.2
      exact directions_rigid hf hl (by rw [tests_injective he]; exact hr)
    · exact (Census.CubeWinner.orbit_length hr).trans (benchmark_eq.trans hv.symm)
  · rintro ⟨hv,hu⟩
    refine ⟨hv,fun E he => ⟨fun ht => ?_, ?_⟩⟩
    · obtain ⟨x,hf,hl,hx⟩ := (worst E).mp ⟨he,ht⟩
      have hr : Companion.Related x witness := related_iff_rotated.mpr ((hu x hf).mp hl)
      exact ⟨_,fun i => Companion.dir_unit (nonzero_of_optimal hf hl i),hx,
        related_iff_rotated.mp hr.directions⟩
    · rintro ⟨u,_,heq,hr⟩
      have hd : Companion.Related u (dir ∘ witness) := related_iff_rotated.mpr hr
      obtain ⟨x,hx,he'⟩ := Companion.lift_directions hd
      have rel : Related x witness := hx
      have hc := rel.cap.trans_le witness_cap.le
      exact ((worst E).mpr ⟨x,hc,(hu x hc).mpr (related_iff_rotated.mp rel),
        by rw [he',heq]⟩).2

/-- The joint value and rigidity target, with all binary effects allowed,
is equivalent to strict comparison on the remaining contact sets. -/
theorem threshold_and_unique_iff :
    (gamma = 3 / (4 + √3) ∧
      ∀ E : Effects, Valid E → (visibility E = gamma ↔ CubeLines E)) ↔
      Census.Deletion.StrictMiddle :=
  classified_iff.trans Census.Deletion.classification_iff_strict

end QubitSettings.Seven.Physical
