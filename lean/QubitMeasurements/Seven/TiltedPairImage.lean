import QubitMeasurements.Seven.TiltedPairRank

/-! Every native tuple satisfies all six chosen equations in the displayed row and column orders. -/

namespace QubitSettings.Seven.Census.Thirteen.TiltedPair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 9 → ℝ}

theorem Expansion.root (h : Expansion x w) : Root w (fun i => ‖x i‖^2) := by
  have e := h.entries
  refine ⟨h.total_trace,?_,?_,?_,?_,?_,?_⟩
  · have ht := overlap x 1 2 6 3 4 5 0
    rw [real_inner_comm (x 0) (x 1),
        real_inner_comm (x 0) (x 2),
        real_inner_comm (x 3) (x 6),
        real_inner_comm (x 4) (x 6),
        real_inner_comm (x 5) (x 6),
        real_inner_comm (x 0) (x 6)] at ht
    rw [e.g13,e.g14,e.g15,e.g01,e.g23,e.g24,e.g25,e.g02,
        e.g36,e.g46,e.g56,e.g06,e.g03,e.g04,e.g05] at ht
    exact ht
  · have ht := overlap x 0 5 6 2 3 4 1
    rw [real_inner_comm (x 2) (x 5),
        real_inner_comm (x 3) (x 5),
        real_inner_comm (x 4) (x 5),
        real_inner_comm (x 1) (x 5),
        real_inner_comm (x 2) (x 6),
        real_inner_comm (x 3) (x 6),
        real_inner_comm (x 4) (x 6),
        real_inner_comm (x 1) (x 6)] at ht
    rw [e.g02,e.g03,e.g04,e.g01,e.g25,e.g35,e.g45,e.g15,
        e.g26,e.g36,e.g46,e.g16,e.g12,e.g13,e.g14] at ht
    exact ht
  · have ht := overlap x 0 5 6 1 3 4 2
    rw [real_inner_comm (x 1) (x 5),
        real_inner_comm (x 3) (x 5),
        real_inner_comm (x 4) (x 5),
        real_inner_comm (x 2) (x 5),
        real_inner_comm (x 1) (x 6),
        real_inner_comm (x 3) (x 6),
        real_inner_comm (x 4) (x 6),
        real_inner_comm (x 2) (x 6),
        real_inner_comm (x 1) (x 2)] at ht
    rw [e.g01,e.g03,e.g04,e.g02,e.g15,e.g35,e.g45,e.g25,
        e.g16,e.g36,e.g46,e.g26,e.g12,e.g23,e.g24] at ht
    exact ht
  · have ht := overlap x 0 1 2 4 5 6 3
    rw [e.g04,e.g05,e.g06,e.g03,e.g14,e.g15,e.g16,e.g13,
        e.g24,e.g25,e.g26,e.g23,e.g34,e.g35,e.g36] at ht
    exact ht
  · have ht := overlap x 0 5 6 1 2 3 4
    rw [real_inner_comm (x 1) (x 5),
        real_inner_comm (x 2) (x 5),
        real_inner_comm (x 3) (x 5),
        real_inner_comm (x 4) (x 5),
        real_inner_comm (x 1) (x 6),
        real_inner_comm (x 2) (x 6),
        real_inner_comm (x 3) (x 6),
        real_inner_comm (x 4) (x 6),
        real_inner_comm (x 1) (x 4),
        real_inner_comm (x 2) (x 4),
        real_inner_comm (x 3) (x 4)] at ht
    rw [e.g01,e.g02,e.g03,e.g04,e.g15,e.g25,e.g35,e.g45,
        e.g16,e.g26,e.g36,e.g46,e.g14,e.g24,e.g34] at ht
    exact ht
  · have ht := overlap x 0 1 4 2 3 6 5
    rw [real_inner_comm (x 2) (x 4),
        real_inner_comm (x 3) (x 4),
        real_inner_comm (x 2) (x 5),
        real_inner_comm (x 3) (x 5)] at ht
    rw [e.g02,e.g03,e.g06,e.g05,e.g12,e.g13,e.g16,e.g15,
        e.g24,e.g34,e.g46,e.g45,e.g25,e.g35,e.g56] at ht
    exact ht

end

end QubitSettings.Seven.Census.Thirteen.TiltedPair
