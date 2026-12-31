import QubitMeasurements.Seven.TenJoint864Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint864
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness94 : List (Row 7) := [(1,![-4141,-2951,-1361,3428,649,-6204,-4801]), (1,![1816,-847,3171,8420,7841,-3537,-7378]), (1,![-8557,-2839,-5242,-3740,-5874,-5877,-1319]), (1,![-2514,-9083,-7784,1828,1892,-3798,4556])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,10,11,12,13,14,15,16,39,41,45,47,50]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 1304570546486772 (by decide +kernel)

def witness95 : List (Row 7) := [(1,![-2941,-5916,216,6222,-7593,-6093,2007]), (1,![5223,702,744,-5022,-5485,6383,9183]), (1,![4609,3308,6402,5403,393,1266,-1654]), (1,![-6543,-7317,-7642,-2617,-3476,-4528,2981])]

theorem check95_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,10,11,12,13,14,15,16,38,40,41,47]) witness95 := by
  decide +kernel

def rows95_0 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_0

def face95 : Ticket ledger :=
  PaidTree.finishCover rows95_0 144310901276148 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![7757,6087,7717,4313,2971,3920,-4610]), (1,![4395,4817,4892,-1935,-6013,4993,4209]), (1,![-3677,6164,1657,-4604,-2802,131,-5937]), (1,![2639,1315,-3708,-7513,6866,7724,5076])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,10,11,12,13,14,15,16,19,20,38,47,48]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

def face111 : Ticket ledger :=
  PaidTree.finishCover rows111_0 422487344676340 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![-4159,3486,-3574,-5990,4666,-274,-9274]), (1,![134,-1837,1183,7563,980,-3759,-3335]), (1,![5197,-2581,-3770,2563,8733,4622,-1596]), (1,![-7461,-8820,-8462,570,988,-8026,-560])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,8,10,12,13,14,15,16,17,20,23,45,47,48,49,51]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

def face115 : Ticket ledger :=
  PaidTree.finishCover rows115_0 3272146613958112 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![-887,3139,-3406,-9132,4303,4627,-2035]), (1,![-4355,-2888,-1314,-1225,-7247,-4307,5648]), (1,![8956,3487,6752,2388,-1262,7583,6830]), (1,![144,-8344,-6408,3063,5230,-1588,4158])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,8,10,11,12,13,14,15,16,17,20,23,47,48,49,51]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

def face116 : Ticket ledger :=
  PaidTree.finishCover rows116_0 3236962241871328 (by decide +kernel)

def witness117 : List (Row 7) := [(1,![-7471,-7430,-5979,3681,-1877,-9748,-1192]), (1,![3235,1531,1546,3615,6991,1889,-5256]), (1,![-315,-5611,-6868,-1257,6137,445,3348]), (1,![5796,-3308,3829,8472,-3148,1091,7728])]

theorem check117_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,8,10,11,12,13,14,15,16,17,23,38,47,48,51]) witness117 := by
  decide +kernel

def rows117_0 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_0

def face117 : Ticket ledger :=
  PaidTree.finishCover rows117_0 2674287165308384 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![2849,3384,6763,-6301,-5306,3373,2708]), (1,![8769,2200,2365,-7593,1573,8843,711]), (1,![3623,-7575,-6829,649,3062,2980,4223]), (1,![-1358,-5129,1422,-1485,-7744,-1230,8620])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,20]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

def face124 : Ticket ledger :=
  PaidTree.finishCover rows124_0 1177599 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint864
