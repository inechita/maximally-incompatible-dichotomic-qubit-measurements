import QubitMeasurements.Seven.SingleTransport

/-! Both frame certificates for (13,121) and the signed optimizer exclusion. -/

namespace QubitSettings.Seven.Census.Thirteen.Single

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def packet121 : Packet := ⟨274912391767,1,606333,_,recipe0121,checked0121⟩

def long121 : Fin 13 → Fin 7 → ℤ :=
  ![![0,1,-1,0,0,0,-1],
    ![1,1,-1,0,0,0,0],
    ![0,0,1,-1,1,0,0],
    ![1,1,0,-1,0,0,0],
    ![1,0,0,0,-1,1,0],
    ![1,1,-1,1,-1,0,0],
    ![1,1,0,0,-1,0,0],
    ![0,0,0,1,0,-1,1],
    ![0,1,0,0,1,-1,0],
    ![1,1,0,0,0,-1,0],
    ![1,0,1,0,0,0,1],
    ![1,1,0,0,0,0,1],
    ![1,1,0,1,0,-1,1]]

def short121 : Fin 13 → Fin 6 → ℤ :=
  ![![1,1,0,0,0,1],
    ![0,0,0,0,0,0],
    ![0,1,-1,1,0,0],
    ![0,0,0,0,0,0],
    ![1,0,0,-1,1,0],
    ![0,1,-1,1,0,0],
    ![0,0,0,0,0,0],
    ![0,0,1,0,-1,1],
    ![1,0,0,-1,1,0],
    ![0,0,0,0,0,0],
    ![1,1,0,0,0,1],
    ![0,0,0,0,0,0],
    ![0,0,1,0,-1,1]]

theorem evidence121 : Checked packet121 1 long121 short121 where
  key := by decide +kernel
  mark := by decide +kernel
  full := by
    change Twin.FitsTable long121 (SixContacts.ray checked0121.family place)
    decide +kernel
  short := by
    change Twin.FitsTable short121 (fun a s => SixContacts.ray checked0121.family place a
      (SixContacts.split s))
    decide +kernel
  index := by decide +kernel

variable {x : Fin 7 → V3}

theorem strict121 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack 274912391767))) :
    normSum x < R 7 :=
  evidence121.strict σ d hc he

theorem ratio121 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : SixContacts.AtMax x (Transport.mask σ d (unpack 274912391767))) :
    normSum x / maxSignedSum x < R 7 :=
  evidence121.ratio σ d hx he

end

end QubitSettings.Seven.Census.Thirteen.Single
