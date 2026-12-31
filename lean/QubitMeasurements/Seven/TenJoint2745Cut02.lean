import QubitMeasurements.Seven.TenJoint2745Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2745
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness137 : List (Row 7) := [(1,![-9439,1605,-8328,-9697,8525,1435,-2728]), (1,![2249,7674,-4300,-1005,-5003,-7341,-8004]), (1,![2355,3836,1881,693,-907,2733,3792]), (1,![501,-4875,-2927,2107,1196,-6045,-3750])]

theorem check137_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,7,9,10,11,12,13,15,17,34,35,38,46,65]) witness137 := by
  decide +kernel

def rows137_0 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_0

def face137 : Ticket ledger :=
  PaidTree.finishCover rows137_0 36893558842580975277 (by decide +kernel)

def witness72 : List (Row 7) := [(1,![-4220,-4072,-6576,-2502,8807,2076,5187]), (1,![-3759,-3241,-3872,-2284,724,-6771,-7205]), (1,![-8145,-581,-6026,-7809,4568,1485,-3367]), (1,![-1300,8517,-2326,-5245,1001,6900,3132])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,9,10,11,12,13,14,16,17,34,48]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

def face72 : Ticket ledger :=
  PaidTree.finishCover rows72_0 281492156808878 (by decide +kernel)

def witness68 : List (Row 7) := [(1,![-2849,-9623,-1728,1190,2432,-7817,-4793]), (1,![6227,1694,7048,5652,-6783,-1156,-453]), (1,![4601,-943,5954,5131,-6930,-5924,-5024]), (1,![-5648,1898,-3441,-6346,31,-1554,-7179])]

theorem check68_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,9,10,11,12,13,14,16,17,19,48]) witness68 := by
  decide +kernel

def rows68_0 : PaidTree.Certified ledger witness68 :=
  PaidTree.certify check68_0

def face68 : Ticket ledger :=
  PaidTree.finishCover rows68_0 281474977463982 (by decide +kernel)

def witness141 : List (Row 7) := [(1,![2134,-9217,1266,5887,-93,-7776,-2267]), (1,![-9731,-3727,-9525,-8065,7674,-1691,-3875]), (1,![162,327,-1701,-93,2499,1415,3295]), (1,![-833,-1006,-2177,-493,5901,5885,8304])]

theorem check141_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,10,11,12,13,14,15,16,17,34,48]) witness141 := by
  decide +kernel

def rows141_0 : PaidTree.Certified ledger witness141 :=
  PaidTree.certify check141_0

def face141 : Ticket ledger :=
  PaidTree.finishCover rows141_0 281492156841134 (by decide +kernel)

def witness142 : List (Row 7) := [(1,![-9787,-3599,-8029,-7909,6607,-1336,-4694]), (1,![1635,2428,-2939,190,-921,-4644,-2235]), (1,![-781,8128,738,-5112,-2714,5459,-671]), (1,![941,-3879,5130,3353,-6935,-6841,-8514])]

theorem check142_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,10,11,12,13,14,15,16,17,19,39,48]) witness142 := by
  decide +kernel

def rows142_0 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_0

def face142 : Ticket ledger :=
  PaidTree.finishCover rows142_0 282024733310126 (by decide +kernel)

def witness143 : List (Row 7) := [(1,![8122,7521,4248,3271,-4713,5780,5966]), (1,![152,-62,4835,301,-3691,2910,-1643]), (1,![-2757,5323,-2777,-5874,-2014,-1181,-5747]), (1,![5136,-3880,7130,7394,-7751,-7529,-5352])]

theorem check143_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,10,11,12,13,14,15,16,17,19,39,48]) witness143 := by
  decide +kernel

def rows143_0 : PaidTree.Certified ledger witness143 :=
  PaidTree.certify check143_0

def face143 : Ticket ledger :=
  PaidTree.finishCover rows143_0 282024733310123 (by decide +kernel)

def witness146 : List (Row 7) := [(1,![-8798,-2942,-619,-8061,858,2799,-5549]), (1,![3342,-2567,8505,5595,-9219,-4636,-6295]), (1,![2368,8391,657,-1577,153,7035,5244]), (1,![-2400,-3768,-5170,-1066,3766,-4602,-1386])]

theorem check146_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,11,12,13,14,15,19,26,35,48]) witness146 := by
  decide +kernel

def rows146_0 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_0

def face146 : Ticket ledger :=
  PaidTree.finishCover rows146_0 281509404145902 (by decide +kernel)

def witness147 : List (Row 7) := [(1,![-6296,-4076,1986,-3770,-230,3590,-4087]), (1,![-6039,-5721,-4863,-3021,4310,-6747,-5522]), (1,![-3063,6965,-8138,-8129,8323,6315,7262]), (1,![-3805,-1451,-2480,-3248,3474,1296,181])]

theorem check147_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,10,11,12,13,14,15,19,35,39,48]) witness147 := by
  decide +kernel

def rows147_0 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_0

def face147 : Ticket ledger :=
  PaidTree.finishCover rows147_0 282059092851819 (by decide +kernel)

def witness148 : List (Row 7) := [(1,![-3655,-3033,587,-1769,-1041,-2114,-3883]), (1,![4750,-149,9280,5244,-8918,3493,-2167]), (1,![-7585,-5388,332,-4247,-1653,-4746,-7927]), (1,![2529,-7841,3659,7156,-4070,-7790,-4159])]

theorem check148_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,10,11,13,14,15,33,39,48,54,56]) witness148 := by
  decide +kernel

def rows148_0 : PaidTree.Certified ledger witness148 :=
  PaidTree.certify check148_0

def face148 : Ticket ledger :=
  PaidTree.finishCover rows148_0 90354025869929707 (by decide +kernel)

def witness149 : List (Row 7) := [(1,![5525,-4770,6988,7942,-8789,-5410,-6898]), (1,![5939,7143,6052,1456,-4763,7928,4956]), (1,![4115,-3549,3410,5704,63,2203,4991]), (1,![-4150,-3686,1695,-1491,-144,1728,-1702])]

theorem check149_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,10,11,12,13,14,15,33,34,35,39]) witness149 := by
  decide +kernel

def rows149_0 : PaidTree.Certified ledger witness149 :=
  PaidTree.certify check149_0

def face149 : Ticket ledger :=
  PaidTree.finishCover rows149_0 609885420651 (by decide +kernel)

def witness150 : List (Row 7) := [(1,![2364,7596,958,-1774,3247,8030,8984]), (1,![1390,5218,-372,-1445,-57,1023,1009]), (1,![-6130,-1751,-7881,-4781,5822,-5500,-2032]), (1,![7407,-3459,6066,8477,-7451,-2043,-3755])]

theorem check150_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,10,11,12,13,14,15,33,34,35,38]) witness150 := by
  decide +kernel

def rows150_0 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_0

def face150 : Ticket ledger :=
  PaidTree.finishCover rows150_0 335007513707 (by decide +kernel)

def witness152 : List (Row 7) := [(1,![4783,6665,281,124,4659,5317,7901]), (1,![3421,-5975,-2730,5553,-947,-7304,-4062]), (1,![7088,-3089,9565,8231,-8142,3993,1598]), (1,![-3890,-3208,970,-1164,-3326,-1550,-4299])]

theorem check152_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,7,8,10,11,12,13,14,15,35,38]) witness152 := by
  decide +kernel

def rows152_0 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_0

def face152 : Ticket ledger :=
  PaidTree.finishCover rows152_0 309237710267 (by decide +kernel)

def witness153 : List (Row 7) := [(1,![-3683,-280,-9041,-4381,6440,-6806,-2251]), (1,![-2591,-2830,2288,390,-2816,238,-2495]), (1,![7837,6755,1628,1904,705,3921,6005]), (1,![-4259,6795,-3205,-8769,7072,6173,7251])]

theorem check153_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,8,10,11,12,13,14,15,33,35]) witness153 := by
  decide +kernel

def rows153_0 : PaidTree.Certified ledger witness153 :=
  PaidTree.certify check153_0

def face153 : Ticket ledger :=
  PaidTree.finishCover rows153_0 42949737851 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2745
