import QubitMeasurements.Seven.TenHexCoupled
import QubitMeasurements.Seven.TenHexWindow

namespace QubitSettings.Seven.Census.Deletion.Ten.Hexagon

open Displacement
local notation "V" => EuclideanSpace ℝ (Fin 3)
set_option maxHeartbeats 2400000

theorem coupled_window {x : Fin 7 → V} (h : Model site748 x) (hb : benchmark ≤ normSum x) :
    ∃ s : Coupled (normSum x), Window s.toFrame := by
  have w : Live x S748 := ⟨h.1,h.2.1,h.2.2.1⟩
  obtain ⟨u,s,ξ,μ,hr⟩ := h.2.2.2
  obtain ⟨L,M,hm⟩ := w.extract loose_inputs
  obtain ⟨e,he⟩ := hm.fixedCoupled w hr
  exact ⟨e,he.symm ▸ same_frame (by simp [sites]) h hb hm⟩

theorem coupled_window_compare (h : ∀ {z : ℝ} (s : Coupled z), Window s.toFrame → z < R 7) :
    Nine.Canonical (· < R 7) 3298542355795 := by
  apply (exclusion_iff site748).mpr
  intro y hy
  rcases lt_or_ge (normSum y) benchmark with h'|h'
  · exact h'.trans_le benchmark_le_R
  obtain ⟨e,he⟩ := coupled_window hy h'
  exact h e he

end QubitSettings.Seven.Census.Deletion.Ten.Hexagon
