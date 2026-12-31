import QubitMeasurements.Seven.TenJoint176Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint176
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness71 : List (Row 7) := [(1,![9618,4423,8820,4163,-905,5041,2590]), (1,![1430,-2738,-3289,7440,-3531,203,-7414]), (1,![1836,6958,177,-5060,-2614,8605,-5288]), (1,![-1434,4950,3366,1299,8937,-691,-3214])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,10,12,13,14,15,16,17,18,19,40,48,53,55]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

def face71 : Ticket ledger :=
  PaidTree.finishCover rows71_0 45318570763089835 (by decide +kernel)

def witness73 : List (Row 7) := [(1,![3766,-3122,-2365,3948,-9091,2104,-2910]), (1,![-3885,595,-6095,-3947,-3316,2842,-6093]), (1,![8317,9387,7565,-79,-506,9113,-2857]), (1,![-1232,1325,65,-8295,-2466,2107,6798])]

theorem check73_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,10,12,13,14,15,16,17,18,19,27,45,52,54]) witness73 := by
  decide +kernel

def rows73_0 : PaidTree.Certified ledger witness73 :=
  PaidTree.certify check73_0

def face73 : Ticket ledger :=
  PaidTree.finishCover rows73_0 22553182644205483 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![7892,-1183,1062,6389,-7397,3757,-2673]), (1,![1151,6831,-673,-1360,-606,7491,-7469]), (1,![6020,7117,9919,-1125,4396,4186,3618]), (1,![364,1124,83,-7486,-5057,3497,4895])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,12,13,14,15,16,17,18,19,27,40,45,52,54]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 22554282155832235 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![1708,7487,1616,1936,3131,6344,-7884]), (1,![2051,-3203,1329,8534,1896,-4112,-483]), (1,![-7138,-5617,-9742,2839,-1376,-4534,-5872]), (1,![6473,-1453,-836,3917,-9202,4720,-1764])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,8,9,11,12,13,14,15,17,18,19,20,22,33,38,48,56]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

def face81 : Ticket ledger :=
  PaidTree.finishCover rows81_0 72339352488704811 (by decide +kernel)

def witness112 : List (Row 7) := [(1,![5645,3312,6899,2393,7690,23,2775]), (1,![-7714,-9261,-4624,-5316,-452,-9864,3879]), (1,![1224,1370,5421,-7993,-3391,1539,8753]), (1,![2665,-1171,1271,1452,-5397,549,786])]

theorem check112_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,24]) witness112 := by
  decide +kernel

def rows112_0 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_0

theorem check112_1 :
    Thirteen.Loss.Test (select ledger ![27,30,32,36]) witness112 := by
  decide +kernel

def rows112_1 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_1

def face112 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows112_0 rows112_1) 74241277911 (by decide +kernel)

def witness86 : List (Row 7) := [(1,![7867,5907,8140,-2040,-2602,7088,4689]), (1,![4138,6602,365,7270,2828,6381,-8613]), (1,![900,-4632,-3220,3092,-7156,-723,-1834]), (1,![4490,-175,4818,5780,5830,-2916,666])]

theorem check86_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,9,10,11,12,13,14,15,16,17,18,19,20,27,30,58,59]) witness86 := by
  decide +kernel

def rows86_0 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_0

def face86 : Ticket ledger :=
  PaidTree.finishCover rows86_0 864691129665191811 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![3300,4036,6153,-1862,5576,2212,3863]), (1,![-1858,8630,-1128,-3695,1657,9107,-2433]), (1,![-6862,-2872,-1705,-8977,-3846,-2539,6497]), (1,![-6209,-983,-7612,1509,7166,-2388,-6077])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,7,8,9,10,11,12,13,14,15,16,17,18,19,20,26,30,34]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

def face92 : Ticket ledger :=
  PaidTree.finishCover rows92_0 18322816922 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![2362,4902,3904,2609,7805,334,-1393]), (1,![7695,-713,2410,6705,-4504,4053,-4053]), (1,![-5757,-7345,-7626,1189,-972,-6753,-4080]), (1,![1431,4636,4558,-6841,-4223,6151,8060])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,9,11,13,14,15,16,17,18,19,20,30,35]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

def face93 : Ticket ledger :=
  PaidTree.finishCover rows93_0 35435572221 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![5520,2020,-1105,8737,-2226,5622,-7258]), (1,![5095,4459,4753,1067,-743,5070,1516]), (1,![4881,8486,6392,2348,7331,3315,586]), (1,![-4441,-1998,-5942,4123,6383,-5628,-6683])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,9,11,13,14,15,16,17,18,19,20,25,30,35]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 35469126645 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![9535,5889,5320,5069,-1319,6585,-6914]), (1,![1456,6041,7723,-6469,3394,3436,6420]), (1,![2255,4836,129,-4369,-5761,6669,-959]), (1,![-1363,-2327,-3468,-3653,-7317,581,3169])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,13,14,15,16,17,18,19,20,27,41,43,45]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

def face97 : Ticket ledger :=
  PaidTree.finishCover rows97_0 46179624674283 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![6339,6305,4606,78,-528,7463,-2612]), (1,![7294,710,2154,2070,-6797,4186,-251]), (1,![1921,7569,7251,-5703,6137,5098,1481]), (1,![1704,-1560,4643,-7948,-3981,-877,9534])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,13,14,15,16,17,18,19,20,27,29,41,45]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

def face98 : Ticket ledger :=
  PaidTree.finishCover rows98_0 37384068522987 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![-377,2772,-2010,-8122,-6742,6624,1569]), (1,![6415,5422,3249,4718,-604,6587,-6419]), (1,![-4981,-6689,-8708,1330,-5159,-3323,-4508]), (1,![5820,-4260,3090,3160,-5249,-1293,5999])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,7,8,9,10,11,13,14,15,16,17,18,19,29,31,43,45]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

theorem check107_1 :
    Thirteen.Loss.Test (select ledger ![60]) witness107 := by
  decide +kernel

def rows107_1 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_1

def face107 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows107_0 rows107_1) 1152965487757357003 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![-1975,7676,3248,-2281,7578,1967,-4850]), (1,![-8019,-5168,-5324,-3871,2036,-6863,4508]), (1,![605,2937,-2264,-8841,-6108,6881,1695]), (1,![-5605,-2393,-7480,-1278,-1050,-1287,-7298])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,10,13,14,15,16,17,18,19,31,43,45,54]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

theorem check108_1 :
    Thirteen.Loss.Test (select ledger ![60]) witness108 := by
  decide +kernel

def rows108_1 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_1

def face108 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows108_0 rows108_1) 1170979885729966059 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![-1429,1496,-3763,1772,-637,2469,-8652]), (1,![-8340,-2208,-7392,-7037,-170,-2354,-1255]), (1,![2542,-5118,-3633,-3198,-9818,1869,4803]), (1,![4683,8165,4241,-6090,-1778,9211,-697])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,11,13,14,15,16,17,18,19,31,43,45,54]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

def face109 : Ticket ledger :=
  PaidTree.finishCover rows109_0 18058381123120107 (by decide +kernel)

def witness110 : List (Row 7) := [(1,![-1861,7381,125,-5071,3289,4966,-7740]), (1,![-6053,-1830,-1068,2803,7734,-7394,-1148]), (1,![-6956,-5487,-8298,-428,-1017,-4543,-4362]), (1,![3388,3472,5474,8137,5321,-57,-4441])]

theorem check110_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,10,11,13,14,15,16,17,18,19,43,45,54]) witness110 := by
  decide +kernel

def rows110_0 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_0

def face110 : Ticket ledger :=
  PaidTree.finishCover rows110_0 18058378975637483 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint176
