import QubitMeasurements.Seven.LossTree59APart2

/-! Coefficient subdivision for 59A, part 3. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts Interpolation NineGroups
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem node59A_138 : Proves bank59A ![0,2,3,4,5,7,8,9,10,11,12] := by
  refine divide (g := {1,9}) (t := 24) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,7,8,9,10,11,12] : Fin 11 → Fin 38) 1 24 = ![0,24,3,4,5,7,8,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_134
  · have he : Function.update (![0,2,3,4,5,7,8,9,10,11,12] : Fin 11 → Fin 38) 9 24 = ![0,2,3,4,5,7,8,9,10,24,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_137

def factor59A_72 : List (Row 7) :=
  [(1,![0,0,0,0,0,1,0]),
    (1,![-6532,-1230,-4212,9083,-4267,-2119,1804]),
    (1,![-7191,-7934,582,-3578,2986,-2787,-8286]),
    (1,![-2363,5958,-9049,2157,8534,9365,-5297])]

theorem node59A_139 : Proves bank59A ![0,24,3,4,5,6,7,9,10,11,12] :=
  terminal (l := factor59A_72) (by decide +kernel)

def factor59A_73 : List (Row 7) :=
  [(1,![1003,3666,-2535,7967,-6178,702,7892]),
    (1,![-9491,-4040,-5760,5800,-795,-306,-5218]),
    (1,![-2979,-8379,7769,-1686,-7820,-9969,3233])]

theorem node59A_140 : Proves bank59A ![0,2,3,4,5,6,7,9,10,24,12] :=
  terminal (l := factor59A_73) (by decide +kernel)

theorem node59A_141 : Proves bank59A ![0,2,3,4,5,6,7,9,10,11,12] := by
  refine divide (g := {1,9}) (t := 24) (by decide +kernel) ?_
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · have he : Function.update (![0,2,3,4,5,6,7,9,10,11,12] : Fin 11 → Fin 38) 1 24 = ![0,24,3,4,5,6,7,9,10,11,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_139
  · have he : Function.update (![0,2,3,4,5,6,7,9,10,11,12] : Fin 11 → Fin 38) 9 24 = ![0,2,3,4,5,6,7,9,10,24,12] :=
      funext (by decide +kernel)
    rw [he]
    exact node59A_140

end

end QubitSettings.Seven.Census.Thirteen.Loss
