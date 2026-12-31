import QubitMeasurements.Seven.TenJLastBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness33 : List (Row 7) := [(1,![1101,-2736,6609,8541,-1100,-2993,7246]), (1,![-1680,-4772,2186,1365,4466,6482,-5727]), (1,![-4039,7396,-5846,165,1245,-6770,2296]), (1,![-8923,3873,-4163,5012,8789,-1777,-3064])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,7,8,9,10,11,12,13,14,15,17,18,19,20,21,23]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

theorem check33_1 :
    Thirteen.Loss.Test (select ledger ![24,25,26,29,30,31,32,33,34,36,38,39,40,45,48,49,53,54,55,56]) witness33 := by
  decide +kernel

def rows33_1 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_1

theorem check33_2 :
    Thirteen.Loss.Test (select ledger ![57,58,59,67,68,78,81,83,93,101,102,103,108,109,111,141,153,154,155,156]) witness33 := by
  decide +kernel

def rows33_2 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_2

theorem check33_3 :
    Thirteen.Loss.Test (select ledger ![164,166,182,183,184,186,225,235,236,243,246,251,265,269,272,273,288,289,290,295]) witness33 := by
  decide +kernel

def rows33_3 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_3

theorem check33_4 :
    Thirteen.Loss.Test (select ledger ![296,297,304,305,309,316,322,325,326,327,329,330,332,333,335,350,407,451,456,457]) witness33 := by
  decide +kernel

def rows33_4 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_4

def face33 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows33_0 rows33_1) (PaidTree.union rows33_2 (PaidTree.union rows33_3 rows33_4))) 564026850053391277594259670045393288214702750012586324569851999583010823624613024562209917073153656961185235226902420321365028604479471547 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![922,6755,-5825,-3712,-3022,-6356,5201]), (1,![8648,3646,3099,-5479,-3070,6164,1990]), (1,![-2873,6189,-6645,-1787,8363,-744,-1840]), (1,![-4008,-1656,-3503,-7278,3386,4585,-8097])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,9,11,15,18,21,23,25,27,34,38]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

def face1 : Ticket ledger :=
  PaidTree.finishCover rows1_0 292236332019 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![656,5270,-3255,3977,-2604,-9346,8220]), (1,![-7356,-1868,-3970,4733,6145,-3219,-3436]), (1,![-821,8076,-7789,-7211,4218,278,-1314]), (1,![6689,1864,3597,-3122,-6134,1478,4344])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,9,11,15,16,20,22,34,38]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 292063120379 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
