import QubitMeasurements.Seven.TenSideBridge
import QubitMeasurements.Seven.TenNewRays

/-! The stated third flip is absent. Both exact frame checks use the specified column choice. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.OneSide

open Thirteen.SixContacts (Place Form ray)
open Capped (attach)
set_option maxHeartbeats 20000000
set_option maxRecDepth 16384

def key381 : Place :=
  ⟨⟨![1,4,0,2,3,5,6], ![2,0,3,4,1,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,-1]⟩

def orient381 : Place :=
  ⟨⟨![3,2,1,5,0,4,6], ![4,2,1,0,5,3,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,1]⟩

def rows381 : Finset (Fin 64) := {7,15,42,46,47,48,49,51,56,58,59,63}

def choices381 : Fin 17 → Bool := ![false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,true]

def original381 : Fin 17 → Form 7 × Bool :=
  ![(⟨1,[(7,![0,0,1,0,1,0,-1])]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[(7,![0,1,0,0,1,-1,0])]⟩,true),(⟨1,[(7,![0,1,-1,0,0,-1,0])]⟩,true),(⟨1,[(7,![1,1,0,0,1,0,0])]⟩,true),(⟨1,[(7,![1,1,-1,0,0,0,0])]⟩,true),(⟨1,[(7,![1,1,0,0,0,0,1])]⟩,true),(⟨1,[(7,![1,1,-1,0,-1,0,1])]⟩,true),(⟨1,[(7,![1,0,0,0,-1,1,0])]⟩,true),(⟨1,[(7,![1,0,1,0,0,1,0])]⟩,true),(⟨1,[(7,![1,1,0,0,0,1,0])]⟩,true),(⟨1,[(7,![0,0,0,1,0,-1,1])]⟩,true),(⟨1,[(7,![0,0,1,-1,1,1,-1])]⟩,true),(⟨1053631471620,[(87802622635,![12,7,-7,0,-7,0,7]), (924238133,![0,95,-35,0,49,-84,35]), (426571446,![0,0,130,-133,84,84,-35]), (12885306,![0,0,0,629,-322,-322,665]), (7645638,![0,0,0,0,482,-147,-175]), (358888530,![0,0,0,0,0,67,-35]), (314516857200,![0,0,0,0,0,0,1])]⟩,true),(⟨6895934590242617540821200,[(11869078468575933805200,![83,49,-49,0,-49,49,0]), (2644625327222801650,![0,4488,-1666,-4067,2401,1666,0]), (1212728741212665950,![0,0,6154,-2401,4067,4802,-6468]), (825794138973804,![0,0,0,193850,-66248,-102263,183897]), (1801068154809,![0,0,0,0,2821624,-2235331,-1241611]), (39129890182075,![0,0,0,0,0,91587,-20629]), (311576560733912489615600,![0,0,0,0,0,0,1])]⟩,false),(⟨14552057096036460,[(142667226431730,![34,21,21,0,21,21,0]), (199534582422,![0,715,-441,-714,273,273,0]), (728228403,![0,0,9316,-9261,9282,9282,-15015]), (364369005,![0,0,0,1429,-714,-714,1155]), (629458830,![0,0,0,0,8089,-7630,-14]), (21556565030,![0,0,0,0,0,459,-14]), (253630624767520,![0,0,0,0,0,0,1])]⟩,false)]

def reduced381 : Fin 17 → Form 6 × Bool :=
  ![(⟨1,[(1,![0,0,1,0,-1,1])]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![1,0,0,-1,1,0])]⟩,true),(⟨1,[(1,![1,0,0,-1,0,1])]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![0,0,1,0,-1,1])]⟩,true),(⟨1,[(1,![1,0,0,-1,1,0])]⟩,true),(⟨1,[(1,![1,0,0,-1,0,1])]⟩,true),(⟨1,[]⟩,true),(⟨1,[(1,![0,1,-1,1,0,0])]⟩,true),(⟨1,[(1,![0,1,-1,1,1,-1])]⟩,true),(⟨1,[(1,![1,0,0,-1,1,0]), (1,![0,1,-1,1,1,-1])]⟩,true),(⟨1,[(1,![0,1,-1,1,0,0]), (1,![0,0,1,0,-1,1])]⟩,true),(⟨1,[(1,![0,1,-1,1,1,-1])]⟩,true)]

def column381 (i : Fin 17) := ray NewRays.rec381 orient381 i (Slack.word 39)

theorem binding381 :
    Transport.mask key381.σ key381.d (Interpolation.retained 0 544541) =
      unpack 214832254235 := by decide +kernel

theorem positions381 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient381 (Slack.word t) ∈ Interpolation.retained 0 544541 ↔
      t ∈ rows381 := by decide +kernel

theorem pattern381 : Pattern rows381 := by
  constructor <;> decide +kernel

theorem untight381 : (35 : Fin 64) ∉ rows381 := by decide +kernel

theorem price381 : ∀ j, column381 j = 0 ∨ column381 j = 1 := by decide +kernel

theorem longFits381 : ∀ j, Paired.Fits
    (attach 7 0 (fullMark (choices381 j)) (column381 j) (original381 j))
    (ray NewRays.rec381 orient381 j) := by decide +kernel

theorem shortFits381 : ∀ j, Paired.Fits
    (attach 1 0 (shortMark (choices381 j)) (column381 j) (reduced381 j))
    (fun s => ray NewRays.rec381 orient381 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound381 : Nine.Canonical (· < R 7) 214832254235 :=
  sided_compare NewRays.rec381 key381 orient381 rows381 choices381 original381 reduced381
    binding381 positions381 pattern381 price381 longFits381 shortFits381

end QubitSettings.Seven.Census.Deletion.Ten.OneSide
