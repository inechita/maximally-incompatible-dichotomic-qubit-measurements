import QubitMeasurements.Seven.Interpolation
import QubitMeasurements.Seven.PositivePilot

/-!
# Strict linear feasibility, including one supplied positive record

The lifted function is quadratic on all 64 words. Its coefficient array
need not be a rank-three Gram matrix. No vector realization is claimed.
-/

namespace QubitSettings.Seven.Census.Interpolation

local notation "W" => Fin 64

/-- Lift the integer tests on the full rows with zero-padded weights
to a quadratic function with the exact zeros and prescribed samples. -/
theorem strict_extension {a : Fin 11} {v : Fin 22 → ℤ} {A : Finset W}
    (h : Strict (fun t => ((∑ k, table a t k * v k : ℤ) : ℝ)) A) :
    ∃ G, Strict (form 0 G) A ∧ ∀ k, form 0 G (tope a k) = (v k : ℝ) := by
  obtain ⟨G, hG⟩ := extend_form a (fun k => (v k : ℝ))
  refine ⟨G, ?_, ?_⟩
  · rw [← hG]
    simp only [Int.cast_sum, Int.cast_mul] at h
    exact h
  · intro k
    rw [← hG, recover]

theorem strict_transport {c : ℝ} {G : Fin 7 → Fin 7 → ℝ} {A : Finset W}
    (h : Strict (form c G) A) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) :
    ∃ H, Strict (form c H) (Transport.mask σ d A) := by
  let d' := fun j => (d (σ.symm j))⁻¹
  refine ⟨pullForm σ.symm d' G, ?_⟩
  apply (strict_mask_iff σ.symm d' _ c G).mp
  simpa only [d', mask_back] using h

namespace Pilot

theorem literal_extension :
    ∃ G, Strict (form 0 G) literal ∧ ∀ k, form 0 G (tope 0 k) = (val k : ℝ) :=
  strict_extension (a := 0) (v := val) strict

/-- Both the supplied restricted system and the full orbit representative. -/
theorem key_946775 :
    Slack.Feasible matrix ∧ ∃ G, Strict (form 0 G) (unpack 946775) := by
  obtain ⟨G, hG, _⟩ := literal_extension
  obtain ⟨σ, d, hd⟩ := binding
  exact ⟨feasible, hd ▸ strict_transport hG σ d⟩

end Pilot

end QubitSettings.Seven.Census.Interpolation
