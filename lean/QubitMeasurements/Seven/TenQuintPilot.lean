import QubitMeasurements.Seven.TenQuintPay

namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

def sample : Cell := ⟨9/32,27/64,0,33/20,0,33/20,0,1/2,0,23/100⟩

theorem accepted : pay sample 0 0 5 = true := by decide +kernel
theorem rejected : pay sample 0 0 1500 = false := by decide +kernel

end QubitSettings.Seven.Census.Deletion.Ten.Quint
