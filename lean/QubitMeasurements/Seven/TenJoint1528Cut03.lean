import QubitMeasurements.Seven.TenJoint1528Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1528
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness155 : List (Row 7) := [(1,![7762,850,4344,-4160,-608,5982,5655]), (1,![1271,6306,-4567,608,-6007,-1728,-483]), (1,![-4971,-7598,7077,8861,657,-5247,1216]), (1,![-3659,-1321,-3184,-1942,7942,5801,-8141])]

theorem check155_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,8,9,12,14,33,72,73,74]) witness155 := by
  decide +kernel

def rows155_0 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_0

def face155 : Ticket ledger :=
  PaidTree.finishCover rows155_0 33056565380096106451833 (by decide +kernel)

def witness133 : List (Row 7) := [(1,![-1047,-371,2472,4685,-5532,-4675,3145]), (1,![7658,8982,-1272,-4565,-7668,-1386,9474]), (1,![5907,3544,2962,-976,-728,7234,504]), (1,![-2308,2566,-9135,-7498,3165,-4884,238])]

theorem check133_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,9,11,12,14,30,72,73]) witness133 := by
  decide +kernel

def rows133_0 : PaidTree.Certified ledger witness133 :=
  PaidTree.certify check133_0

def face133 : Ticket ledger :=
  PaidTree.finishCover rows133_0 14167099448610009406200 (by decide +kernel)

def witness135 : List (Row 7) := [(1,![-135,-3712,5374,5408,1541,6224,-3740]), (1,![-4199,-5602,2501,6272,-3165,-6467,1671]), (1,![-493,3332,-5860,-5516,713,-4142,1291]), (1,![-9059,-6610,-5522,972,9331,-1497,-9029])]

theorem check135_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,11,29,72,73]) witness135 := by
  decide +kernel

def rows135_0 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_0

def face135 : Ticket ledger :=
  PaidTree.finishCover rows135_0 14167099448609472515066 (by decide +kernel)

def witness137 : List (Row 7) := [(1,![4946,430,5305,308,-7337,-96,6456]), (1,![3931,-4757,8232,722,-1119,3902,5088]), (1,![7716,8776,-1686,-9797,-3200,4875,791]), (1,![-711,-358,-1100,-1831,-5885,-7808,5637])]

theorem check137_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,9,11,14,33,72,73]) witness137 := by
  decide +kernel

def rows137_0 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_0

def face137 : Ticket ledger :=
  PaidTree.finishCover rows137_0 14167099448617525595128 (by decide +kernel)

def witness138 : List (Row 7) := [(1,![2418,3411,-2818,-5730,5555,6003,-5444]), (1,![1223,4732,-3565,-2059,-7770,-4349,4384]), (1,![2961,-6054,8796,2098,1324,2764,5464]), (1,![9157,5411,1391,-7647,-2644,6113,4609])]

theorem check138_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,14,33,72,73,75]) witness138 := by
  decide +kernel

def rows138_0 : PaidTree.Certified ledger witness138 :=
  PaidTree.certify check138_0

def face138 : Ticket ledger :=
  PaidTree.finishCover rows138_0 51946031311574687302641 (by decide +kernel)

def witness139 : List (Row 7) := [(1,![5561,-4297,8488,-622,1114,3814,6718]), (1,![177,2921,-515,3481,-9123,-6561,5576]), (1,![8028,7565,-3010,-7551,-2883,4801,3699]), (1,![-2133,-3968,4311,5518,-2681,-4394,3171])]

theorem check139_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,9,12,14,33,52,72,73,75]) witness139 := by
  decide +kernel

def rows139_0 : PaidTree.Certified ledger witness139 :=
  PaidTree.certify check139_0

def face139 : Ticket ledger :=
  PaidTree.finishCover rows139_0 51946035815174314677105 (by decide +kernel)

def witness140 : List (Row 7) := [(1,![-3358,7031,-9202,-1460,-2537,-4011,-6019]), (1,![3175,2810,2031,2921,-9216,-1800,6493]), (1,![-8118,-5086,488,7003,-1757,-8970,-447]), (1,![3564,4095,-3304,-6345,-2346,-415,4624])]

theorem check140_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,7,8,9,12,14,33,52,72,73,75]) witness140 := by
  decide +kernel

def rows140_0 : PaidTree.Certified ledger witness140 :=
  PaidTree.certify check140_0

def face140 : Ticket ledger :=
  PaidTree.finishCover rows140_0 51946035815174314677201 (by decide +kernel)

def witness141 : List (Row 7) := [(1,![1921,-4283,7259,4894,-5640,-2174,8526]), (1,![-6015,2185,-4798,3363,-4086,-7555,-1710]), (1,![4364,8655,-4855,-4459,-6542,-1587,4358]), (1,![6407,1389,827,-6695,2941,5970,2313])]

theorem check141_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,7,8,9,12,18,33,72,73,75]) witness141 := by
  decide +kernel

def rows141_0 : PaidTree.Certified ledger witness141 :=
  PaidTree.certify check141_0

def face141 : Ticket ledger :=
  PaidTree.finishCover rows141_0 51946031311574687552433 (by decide +kernel)

def witness142 : List (Row 7) := [(1,![-1029,8829,-9648,-4887,452,-1589,-4203]), (1,![-5859,-69,-831,7346,-5443,-7634,-649]), (1,![3556,3694,1528,1015,-8345,-3625,7965]), (1,![-7207,-2890,-1960,4591,693,-5100,-4293])]

theorem check142_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,8,9,12,14,18,33,52,72,73,75]) witness142 := by
  decide +kernel

def rows142_0 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_0

def face142 : Ticket ledger :=
  PaidTree.finishCover rows142_0 51946035815174314939312 (by decide +kernel)

def witness144 : List (Row 7) := [(1,![4269,2647,3615,854,-7461,-1097,6800]), (1,![-5420,342,-2997,4345,-5179,-9041,696]), (1,![-7230,-3614,-1656,6107,1349,-3884,-5890]), (1,![-291,-8932,8670,6562,-3957,-1389,4307])]

theorem check144_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,9,11,14,29,33,35,38,52,72,73,75]) witness144 := by
  decide +kernel

def rows144_0 : PaidTree.Certified ledger witness144 :=
  PaidTree.certify check144_0

def face144 : Ticket ledger :=
  PaidTree.finishCover rows144_0 51946035815484089191410 (by decide +kernel)

def witness145 : List (Row 7) := [(1,![-7007,-6570,4383,8762,-4439,-8266,693]), (1,![6317,-3235,8353,109,-3287,2436,8547]), (1,![500,-3695,391,-3508,7379,4812,-2803]), (1,![-3272,-5718,3287,3298,3872,1597,-4307])]

theorem check145_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,9,12,29,33,35,72,73]) witness145 := by
  decide +kernel

def rows145_0 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_0

def face145 : Ticket ledger :=
  PaidTree.finishCover rows145_0 14167099448652422189938 (by decide +kernel)

def witness146 : List (Row 7) := [(1,![5282,-178,6743,3410,-7831,-166,9968]), (1,![4,-1356,1866,1782,164,927,-648]), (1,![-6981,1269,-3815,5536,-6190,-9527,426]), (1,![4831,9822,-6038,-7383,-532,2883,26])]

theorem check146_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,7,8,9,12,29,33,35,72,73]) witness146 := by
  decide +kernel

def rows146_0 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_0

def face146 : Ticket ledger :=
  PaidTree.finishCover rows146_0 14167099448652422190050 (by decide +kernel)

def witness147 : List (Row 7) := [(1,![-9757,-5085,-2013,6215,1240,-7400,-7325]), (1,![-861,2471,-3110,-1092,1032,71,-2799]), (1,![-1789,8152,-7773,-1442,-3001,-3803,-2182]), (1,![-907,-1237,5081,7619,-9399,-5544,5805])]

theorem check147_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,7,8,9,12,29,33,35,72,73]) witness147 := by
  decide +kernel

def rows147_0 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_0

def face147 : Ticket ledger :=
  PaidTree.finishCover rows147_0 14167099448652422190034 (by decide +kernel)

def witness148 : List (Row 7) := [(1,![-3551,-4715,-983,-246,7108,3347,-6923]), (1,![1680,-5073,3301,-1056,4094,5034,-827]), (1,![-4461,-6501,5933,9714,-5627,-5448,1481]), (1,![8039,-3119,7273,-2103,-1004,5809,7011])]

theorem check148_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,8,9,12,33,38,52,72,73]) witness148 := by
  decide +kernel

def rows148_0 : PaidTree.Certified ledger witness148 :=
  PaidTree.certify check148_0

def face148 : Ticket ledger :=
  PaidTree.finishCover rows148_0 14167103952492030858162 (by decide +kernel)

def witness149 : List (Row 7) := [(1,![-6212,1480,-4098,3819,-3185,-8162,-1868]), (1,![2841,1435,4713,4023,-8862,-3795,8111]), (1,![7117,6511,885,-3360,-3349,3631,5041]), (1,![1628,7302,-7757,-7609,270,-2400,2295])]

theorem check149_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,8,9,12,29,35,38,72,73]) witness149 := by
  decide +kernel

def rows149_0 : PaidTree.Certified ledger witness149 :=
  PaidTree.certify check149_0

def face149 : Ticket ledger :=
  PaidTree.finishCover rows149_0 14167099448918710162354 (by decide +kernel)

def witness152 : List (Row 7) := [(1,![-9174,-2259,-6644,-2147,4627,-7731,-3606]), (1,![-1686,-4490,1953,783,2121,-469,1315]), (1,![-1384,-7162,7065,9385,-3913,-3660,6876]), (1,![3324,4837,-1445,-2579,-7665,-5156,6160])]

theorem check152_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,8,9,11,12,14,33,72,73]) witness152 := by
  decide +kernel

def rows152_0 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_0

def face152 : Ticket ledger :=
  PaidTree.finishCover rows152_0 14167099448617525599210 (by decide +kernel)

def witness154 : List (Row 7) := [(1,![-493,-524,550,913,-3419,-6167,3639]), (1,![3593,7150,247,3158,-8403,512,311]), (1,![8321,4913,-1397,-8592,-278,6852,5449]), (1,![4190,-4943,9882,3916,-4193,3837,7545])]

theorem check154_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,8,9,11,12,14,33,72,73]) witness154 := by
  decide +kernel

def rows154_0 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_0

def face154 : Ticket ledger :=
  PaidTree.finishCover rows154_0 14167099448617525599194 (by decide +kernel)

def witness156 : List (Row 7) := [(1,![-4726,1764,-5263,1419,2100,-1859,-6792]), (1,![-216,4394,-7767,-5157,4624,4154,-5695]), (1,![-2977,-5639,351,-1974,8588,5056,-3539]), (1,![8290,6763,-3437,-8213,-639,7327,2976])]

theorem check156_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,8,9,11,12,14,33,72,73]) witness156 := by
  decide +kernel

def rows156_0 : PaidTree.Certified ledger witness156 :=
  PaidTree.certify check156_0

def face156 : Ticket ledger :=
  PaidTree.finishCover rows156_0 14167099448617525599098 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1528
