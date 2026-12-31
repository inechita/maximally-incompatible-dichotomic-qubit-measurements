import QubitMeasurements.Seven.LossTree611APart0

/-! Coefficient subdivision for 611A, part 1. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node611A_33 : Proves bank611A ![0,2,3,4,5,6,7,8,9,11,12,13,14] := by
  refine divide (g := {8,0}) (t := 16) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,6,7,8,9,11,12,13,14] : Fin 13 → Fin 17) 8 16 = ![0,2,3,4,5,6,7,8,16,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_29
  · have he : Function.update (![0,2,3,4,5,6,7,8,9,11,12,13,14] : Fin 13 → Fin 17) 0 16 = ![16,2,3,4,5,6,7,8,9,11,12,13,14] :=
      funext (by decide +kernel)
    rw [he]
    exact node611A_32

end

end QubitSettings.Seven.Census.Thirteen.Loss
