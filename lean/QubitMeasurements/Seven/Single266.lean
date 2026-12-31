import QubitMeasurements.Seven.Single121

/-! Both frame certificates for (13,266) and the signed optimizer exclusion. -/

namespace QubitSettings.Seven.Census.Thirteen.Single

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def packet266 : Packet := ⟨4398050319643,1,606319,_,recipe0266,checked0266⟩

def long266 : Fin 13 → Fin 7 → ℤ :=
  ![![0,1,-1,0,0,0,-1],
    ![1,1,-1,0,0,0,0],
    ![0,0,1,-1,1,0,0],
    ![1,0,0,0,-1,1,0],
    ![1,1,-1,1,-1,0,0],
    ![0,0,0,1,0,-1,1],
    ![0,1,0,0,1,-1,0],
    ![1,0,1,0,0,0,1],
    ![1,1,0,0,0,0,1],
    ![1,1,0,1,0,-1,1],
    ![1,1,0,0,0,1,0],
    ![1,1,0,0,1,0,0],
    ![1,1,0,1,0,0,0]]

def short266 : Fin 13 → Fin 6 → ℤ :=
  ![![1,1,0,0,0,1],
    ![0,0,0,0,0,0],
    ![0,1,-1,1,0,0],
    ![1,0,0,-1,1,0],
    ![0,1,-1,1,0,0],
    ![0,0,1,0,-1,1],
    ![1,0,0,-1,1,0],
    ![1,1,0,0,0,1],
    ![0,0,0,0,0,0],
    ![0,0,1,0,-1,1],
    ![0,0,0,0,0,0],
    ![0,0,0,0,0,0],
    ![0,0,0,0,0,0]]

theorem evidence266 : Checked packet266 15 long266 short266 where
  key := by decide +kernel
  mark := by decide +kernel
  full := by
    change Twin.FitsTable long266 (SixContacts.ray checked0266.family place)
    decide +kernel
  short := by
    change Twin.FitsTable short266 (fun a s => SixContacts.ray checked0266.family place a
      (SixContacts.split s))
    decide +kernel
  index := by decide +kernel

variable {x : Fin 7 → V3}

theorem strict266 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack 4398050319643))) :
    normSum x < R 7 :=
  evidence266.strict σ d hc he

theorem ratio266 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : SixContacts.AtMax x (Transport.mask σ d (unpack 4398050319643))) :
    normSum x / maxSignedSum x < R 7 :=
  evidence266.ratio σ d hx he

end

end QubitSettings.Seven.Census.Thirteen.Single
