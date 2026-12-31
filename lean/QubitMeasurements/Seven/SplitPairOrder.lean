import QubitMeasurements.Seven.SplitPairWeights

/-! The common motion of the first two columns is an exchange after reversing column one. -/

namespace QubitSettings.Seven.Census.Thirteen.SplitPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3}

variable {w : Fin 10 → ℝ}

def signs : Fin 7 → ℤˣ := ![1,-1,1,1,1,1,1]
def changed : Finset (Fin 64) := {0,1,3,16,19,23,24,26,30,31,33,35,63}

theorem changed_mask : Transport.mask (Equiv.refl _) signs changed = local316 := by
  decide +kernel

theorem moving : ∀ q ∈ local316,
    Slack.word q 1 = Slack.word q 0 ↔ q ∈ ([1,3,31] : List (Fin 64)) := by
  decide +kernel

theorem flips01 : CrossPair.matched changed 0 1 := by
  unfold CrossPair.matched
  decide +kernel

theorem Expansion.order01 (h : Expansion x w) (ho : normSum x = R 7) :
    ‖x 0‖ ≤ ‖x 1‖ := by
  let y := Transport.switch (Equiv.refl _) signs x
  have ht := Transport.switch_related (Equiv.refl (Fin 7)) signs x
  have hc : maxSignedSum y ≤ 1 := ht.cap.trans_le h.toInput.cap
  have he : Transport.Exact y changed := by
    unfold y
    rw [Transport.exact_switch_iff,changed_mask]
    exact h.toInput.pattern
  have hu (i : Fin 7) : ‖y i‖ = ‖x i‖ := by
    simp only [y,Transport.switch,norm_units_zsmul,Equiv.refl_apply]
  obtain ⟨ha,hb⟩ := h.lengths
  rw [← hu 0] at ha
  rw [← hu 1] at hb
  have hn := CrossPair.order_of_matched hc he (ht.length.trans ho) flips01
    ⟨35,by decide +kernel,by decide +kernel⟩ ha hb
  rwa [hu,hu] at hn

end

end QubitSettings.Seven.Census.Thirteen.SplitPair
