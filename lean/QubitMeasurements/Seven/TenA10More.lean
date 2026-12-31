import QubitMeasurements.Seven.TenA10MoreCase566
import QubitMeasurements.Seven.TenA10MoreCase1080

/-! Twelve-contact signed comparisons using two exact exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10More

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def keys : List ℕ := [1103820229299, 87960930694435]

theorem strict {k : ℕ} (hk : k ∈ keys) : Nine.Canonical (· < benchmark) k := by
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl
  · exact strict566
  · exact strict1080

theorem excluded {k : ℕ} (hk : k ∈ keys) : Nine.Canonical (· < R 7) k := by
  intro x hc he
  exact (strict hk x hc he).trans_le benchmark_le_R

end

end QubitSettings.Seven.Census.Deletion.Ten.A10More
