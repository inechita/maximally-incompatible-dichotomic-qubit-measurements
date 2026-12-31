import QubitMeasurements.Seven.TenTensorBand

namespace QubitSettings.Seven.Census.Deletion.Ten.Tensor
open Hexagon.Joint.FlowCube
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def initialPay : Box := ⟨27/100,349/800,1/8,1/4,0,1/4⟩

theorem first : test initialPay 1044 1085 1108 = true := by decide +kernel
theorem reject : test initialPay 1 1085 1108 = false := by decide +kernel

theorem first_domain {k r w : ℝ} (hc : initialPay.InBox k r w) :
    Plan.Prices 1044 1085 1108 k r w := by
  have h := test_sound (by decide +kernel) first
  rw [Plan.SignsOn] at h
  exact h k r w hc

end QubitSettings.Seven.Census.Deletion.Ten.Tensor
