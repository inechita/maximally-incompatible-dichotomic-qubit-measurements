import QubitMeasurements.Seven.TenJLastBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness3 : List (Row 7) := [(1,![-8532,-6888,396,4122,6061,1012,-7425]), (1,![3688,-3818,7609,5999,-1899,2692,1612]), (1,![822,2871,-2156,-5558,6259,6063,-5048]), (1,![-3589,5450,-6104,4011,4521,-7411,4092])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,8,9,11,16,18,20,22,34,38,39,48]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 282316795874163 (by decide +kernel)

def witness7 : List (Row 7) := [(1,![6074,1872,4503,1675,-4008,1160,5592]), (1,![-1959,-4355,3655,8440,-2946,-4711,3684]), (1,![-7170,-3514,-1808,5016,8169,2088,-6809]), (1,![-2797,8071,-7941,-869,2912,-8489,2959])]

theorem check7_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,8,9,10,11,13,15,16,18,20,22,34,38,39,48]) witness7 := by
  decide +kernel

def rows7_0 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_0

def face7 : Ticket ledger :=
  PaidTree.finishCover rows7_0 282316795916123 (by decide +kernel)

def witness433 : List (Row 7) := [(1,![-4227,3668,-4841,1132,5825,-1103,-2186]), (1,![-7708,-6064,-233,253,4399,8626,-9427]), (1,![2105,-7006,8192,2807,-4517,2309,1441]), (1,![4272,802,-3059,-9526,-5126,4359,-2057])]

theorem check433_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,9,10,11,12,13,16,17,18,19,20,21,23,24]) witness433 := by
  decide +kernel

def rows433_0 : PaidTree.Certified ledger witness433 :=
  PaidTree.certify check433_0

theorem check433_1 :
    Thirteen.Loss.Test (select ledger ![25,26,27,30,32,34,35,36,38,39,48,49,53,54,78,93,101,102,110,111]) witness433 := by
  decide +kernel

def rows433_1 : PaidTree.Certified ledger witness433 :=
  PaidTree.certify check433_1

theorem check433_2 :
    Thirteen.Loss.Test (select ledger ![112,123,132,154,155,156,189,192,195,236,254,265,269,270,271,273,297,304,322]) witness433 := by
  decide +kernel

def rows433_2 : PaidTree.Certified ledger witness433 :=
  PaidTree.certify check433_2

def face433 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows433_0 (PaidTree.union rows433_1 rows433_2)) 8543980990888780599565011463776373641614912664287342932714635391360546373577274662721936250846971 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![-4295,721,-5301,-1621,-5130,-7728,2492]), (1,![-7917,-1252,-5378,-3695,7239,1380,-8265]), (1,![638,8526,-5666,186,4138,-4664,4818]), (1,![4294,5019,-3292,-9146,-2028,4072,-1492])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,9,16,17,18,23,24,25,27,34,38]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

def face108 : Ticket ledger :=
  PaidTree.finishCover rows108_0 292251173745 (by decide +kernel)

def witness281 : List (Row 7) := [(1,![8048,6064,901,-4601,-8076,-1138,7307]), (1,![-4235,2041,-5888,-4183,5741,211,-5661]), (1,![-3834,-41,-1320,5654,214,-7985,3696]), (1,![-1596,7683,-7921,-5416,1316,-5905,928])]

theorem check281_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,8,9,10,13,16,17,18,20,21,23,24,25,26,27,29]) witness281 := by
  decide +kernel

def rows281_0 : PaidTree.Certified ledger witness281 :=
  PaidTree.certify check281_0


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check281_1 :
    Thirteen.Loss.Test (select ledger ![30,34,35,36,38,39,40,42,48,53,68,78,79,93,178,179,249,321,324,481]) witness281 := by
  decide +kernel

def rows281_1 : PaidTree.Certified ledger witness281 :=
  PaidTree.certify check281_1

theorem check281_2 :
    Thirteen.Loss.Test (select ledger ![532]) witness281 := by
  decide +kernel

def rows281_2 : PaidTree.Certified ledger witness281 :=
  PaidTree.certify check281_2

def face281 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows281_0 (PaidTree.union rows281_1 rows281_2)) 14059105607947494939780033468503156072162263081026100975636146532802060804488700328601775120355003764831138172825480999657384455552101125541382650312964257032153 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![4243,-630,2627,-3795,-1235,7675,-3082]), (1,![930,6045,-3631,-4008,9564,5608,-4048]), (1,![8028,1659,8098,7406,396,2307,7475]), (1,![4081,7763,-3783,-3826,-2608,-2071,4265])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,13,17,18,23,25]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

def face16 : Ticket ledger :=
  PaidTree.finishCover rows16_0 42345457 (by decide +kernel)

def witness18 : List (Row 7) := [(1,![-6201,922,-9201,-7923,-580,-3504,-5704]), (1,![-2491,-7704,3138,3504,-9899,-7618,3686]), (1,![2808,660,65,-4552,-976,5444,-2766]), (1,![6885,6270,2335,2045,-827,70,6796])]

theorem check18_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,10,11,14,18,23,25,26,34,38,39,45,46,48]) witness18 := by
  decide +kernel

def rows18_0 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_0

theorem check18_1 :
    Thirteen.Loss.Test (select ledger ![52]) witness18 := by
  decide +kernel

def rows18_1 : PaidTree.Certified ledger witness18 :=
  PaidTree.certify check18_1

def face18 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows18_0 rows18_1) 4891469643272177 (by decide +kernel)

def witness316 : List (Row 7) := [(1,![6838,6029,-6,341,-2651,-1454,6865]), (1,![1634,-7314,8788,3894,3752,7018,-4894]), (1,![-7099,-495,-2763,5649,8031,-5238,294]), (1,![-375,3142,-3886,-7264,3790,4600,-5366])]

theorem check316_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,8,13,17,21,23,28,29,34,48,178,249,321,481]) witness316 := by
  decide +kernel

def rows316_0 : PaidTree.Certified ledger witness316 :=
  PaidTree.certify check316_0

def face316 : Ticket ledger :=
  PaidTree.finishCover rows316_0 6243497100631984462763194459586332611497196285334214275790155739415534425677567511002594362203141513450300263719799642346941086625963830126190969 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![1035,-3003,4704,6660,-2069,-2748,4155]), (1,![-5860,-4910,-1547,-668,7072,4758,-8641]), (1,![-6693,4987,-8280,3242,5317,-8353,1234]), (1,![-4444,-6478,2624,6682,4171,26,-2550])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,9,10,11,13,21,23,25,28,29,31,34,38,153]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

theorem check32_1 :
    Thirteen.Loss.Test (select ledger ![154,270,321,322,326,327,407,456,462]) witness32 := by
  decide +kernel

def rows32_1 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_1

def face32 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows32_0 rows32_1) 12094596372278898989268732558380694927602669183655604777484549748394333156395850203864523661997670077817747271038237527761699862389301719033 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![4534,4200,1732,3109,1993,-782,4998]), (1,![-6257,-3019,70,7888,4597,-6703,2459]), (1,![3059,6858,-4187,-1635,-8124,-6770,7896]), (1,![5559,-5116,8912,5040,-2975,2930,2568])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,10,17,19,23,31,33,35,37,78,323,326,327,328,329]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

def face24 : Ticket ledger :=
  PaidTree.finishCover rows24_0 2067635450771440959758381011572126446935417977641239881308736276371908694555962283877131139993437553 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![-4342,-5286,2306,3269,7693,3531,-5402]), (1,![7472,-1946,9561,6679,-2202,3154,5704]), (1,![2866,7679,-1688,1365,5466,-736,3739]), (1,![4131,3043,-611,-6542,2459,8775,-4925])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,10,17,23,25,33,35,36,37,78,322,326,327,328]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check30_1 :
    Thirteen.Loss.Test (select ledger ![329]) witness30 := by
  decide +kernel

def rows30_1 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_1

def face30 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows30_0 rows30_1) 2059091502627757319428800924747448238477007159551813270228948109940619815652839721677039358250715121 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![3009,669,656,-6992,-2073,7345,-4370]), (1,![5510,-1590,6748,4108,-3922,-1399,6431]), (1,![6073,-1865,6168,-2002,-3674,5507,464]), (1,![4865,9670,-3994,-5495,-8172,-3705,6267])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,9,10,19,23,25,322,326,327]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 418653459040498376149424254409232214462130086381903942909620155133155066253005547804500569082038265 (by decide +kernel)

def witness64 : List (Row 7) := [(1,![2368,-8453,8798,1733,-4867,4157,-2185]), (1,![6416,4373,713,3519,-3825,-5415,9548]), (1,![7235,2991,2498,-1983,3547,7219,-1717]), (1,![923,661,3975,8980,7004,1115,1033])]

theorem check64_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,16,17,18,23,40,43,44,47,51]) witness64 := by
  decide +kernel

def rows64_0 : PaidTree.Certified ledger witness64 :=
  PaidTree.certify check64_0

def face64 : Ticket ledger :=
  PaidTree.finishCover rows64_0 2420025101586800 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![6852,2161,1027,-3817,-6731,-2248,5907]), (1,![-4786,-8297,30,-4316,-6541,-2972,-3191]), (1,![4544,-4805,7854,2590,-360,8570,-1820]), (1,![-3074,1835,-6101,-7749,3427,3553,-7181])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![4,6,8,10,12,13,16,17,18,23,24,25,36,39,40,41,42,43,44,46]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

theorem check74_1 :
    Thirteen.Loss.Test (select ledger ![48,49,50,51,52,65,76,84,88,91,94,99,111,238,243,246,262,265,268,282]) witness74 := by
  decide +kernel

def rows74_1 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_1

theorem check74_2 :
    Thirteen.Loss.Test (select ledger ![297,304,306]) witness74 := by
  decide +kernel

def rows74_2 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_2

def face74 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows74_0 (PaidTree.union rows74_1 rows74_2)) 163217515375017247333746936156906243902678365946276838427675019581091647808692547527228470608 (by decide +kernel)

def witness212 : List (Row 7) := [(1,![9420,1883,8023,6742,-659,1883,7424]), (1,![2290,1782,1274,-1071,7521,9597,-5639]), (1,![-1116,-7428,2256,-3845,-6532,1886,-3574]), (1,![-2176,-6169,5374,6210,-540,-874,522])]

theorem check212_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,12,13,16,17,18,23,25,29,35,36,39,41,43,44]) witness212 := by
  decide +kernel

def rows212_0 : PaidTree.Certified ledger witness212 :=
  PaidTree.certify check212_0

theorem check212_1 :
    Thirteen.Loss.Test (select ledger ![46,47,49,50,51,53,65,75,76,79,88,91,93,94,97,98,99,101,105,109]) witness212 := by
  decide +kernel

def rows212_1 : PaidTree.Certified ledger witness212 :=
  PaidTree.certify check212_1

theorem check212_2 :
    Thirteen.Loss.Test (select ledger ![153,154,265,304,306,322,324,325,330,332,333,334,339,342,344,345,346,348,349,457]) witness212 := by
  decide +kernel

def rows212_2 : PaidTree.Certified ledger witness212 :=
  PaidTree.certify check212_2

theorem check212_3 :
    Thirteen.Loss.Test (select ledger ![458,459,460,461,464]) witness212 := by
  decide +kernel

def rows212_3 : PaidTree.Certified ledger witness212 :=
  PaidTree.certify check212_3

def face212 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows212_0 rows212_1) (PaidTree.union rows212_2 rows212_3)) 59170486867456765745839352552546675113779001689608551000691156575852744162600948821545582301883158460301944584519251910893084843826215335408 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness72 : List (Row 7) := [(1,![-5144,5197,-6635,3045,4643,-7285,3216]), (1,![-4204,-2297,-3646,-3870,-7188,-5188,465]), (1,![3926,7807,-5746,-7317,-616,155,1718]), (1,![6357,2594,3103,4710,-5133,-4467,9298])]

theorem check72_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,13,17,18,23,24,25,39,40,49]) witness72 := by
  decide +kernel

def rows72_0 : PaidTree.Certified ledger witness72 :=
  PaidTree.certify check72_0

def face72 : Ticket ledger :=
  PaidTree.finishCover rows72_0 564599279985008 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![-4593,5453,-8463,-5171,6713,-628,-3752]), (1,![7090,4468,3248,2088,4016,4289,2596]), (1,![4907,2292,-1077,-8232,-4978,3745,-873]), (1,![-2124,-6709,4077,-1049,3738,8194,-8853])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,13,17,18,23,24,25,34,38,39,48]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

def face77 : Ticket ledger :=
  PaidTree.finishCover rows77_0 282316849422704 (by decide +kernel)

def witness285 : List (Row 7) := [(1,![-4620,3386,-6777,-2079,2210,-4790,-828]), (1,![-1981,-5506,2255,1359,-6888,-6493,3060]), (1,![-7739,-3649,-6955,-9619,53,1215,-9472]), (1,![-3846,-6697,758,-1123,-6901,-5778,445])]

theorem check285_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,10,11,12,13,18,23,25,26,34,39,41,45,46,75]) witness285 := by
  decide +kernel

def rows285_0 : PaidTree.Certified ledger witness285 :=
  PaidTree.certify check285_0

theorem check285_1 :
    Thirteen.Loss.Test (select ledger ![93,100,102,105,322,462]) witness285 := by
  decide +kernel

def rows285_1 : PaidTree.Certified ledger witness285 :=
  PaidTree.certify check285_1

def face285 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows285_0 rows285_1) 11908525658859223294760121268437066290850068597449162783292265003462418774658369986594403601505382046313964489788943948362933873785128107506 (by decide +kernel)

def witness326 : List (Row 7) := [(1,![4381,-4969,5701,-5158,-3812,8049,-4282]), (1,![-6327,-7461,3021,4227,3704,2767,-6476]), (1,![4695,-2913,7187,6678,-6049,-2132,6298]), (1,![-4324,-3334,-2585,-3300,-5926,-4793,-175])]

theorem check326_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,13,18,23,24,25,26,34,39,40,48]) witness326 := by
  decide +kernel

def rows326_0 : PaidTree.Certified ledger witness326 :=
  PaidTree.certify check326_0

def face326 : Ticket ledger :=
  PaidTree.finishCover rows326_0 283141550121330 (by decide +kernel)

def witness288 : List (Row 7) := [(1,![-3014,-636,-3140,-5269,2978,5589,-7126]), (1,![3842,-5277,7865,6367,-3329,99,4324]), (1,![-5219,-2047,-4713,-5275,-1194,-455,-5316]), (1,![6992,8217,2454,1957,8865,8277,1492])]

theorem check288_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,12,17,18,23,25,34,36,100,105]) witness288 := by
  decide +kernel

def rows288_0 : PaidTree.Certified ledger witness288 :=
  PaidTree.certify check288_0

def face288 : Ticket ledger :=
  PaidTree.finishCover rows288_0 41832469807531570249477147465200 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![-1332,2094,-3625,-4755,5555,6355,-6683]), (1,![-8180,-515,-8755,-6888,-831,-5129,-4952]), (1,![5193,7941,610,4327,5847,1408,4678]), (1,![-2075,-5679,3130,3344,-5850,-5592,2979])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,13,14,18,25,34,39,41,43,45,46,48,52,111,141]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

theorem check89_1 :
    Thirteen.Loss.Test (select ledger ![238,243,265,304,315,317]) witness89 := by
  decide +kernel

def rows89_1 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_1

def face89 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows89_0 rows89_1) 333780566938263611437166702714183546496312791765115603023816307432005836272087417879552959214960 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![5409,2838,2672,-1002,4717,7602,-1678]), (1,![8138,2020,3338,-1928,-8304,-124,6206]), (1,![1219,-7959,9032,6903,-2682,2666,-21]), (1,![-1730,-4948,327,-6899,-1248,5919,-7657])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,13,18,24,25,26,34,38,48]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

def face97 : Ticket ledger :=
  PaidTree.finishCover rows97_0 281767152198000 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness201 : List (Row 7) := [(1,![-146,3421,-5868,-9772,-2352,1562,-3046]), (1,![-2957,6815,-6839,100,6946,-3799,1444]), (1,![-5082,-5949,1978,-220,6759,6192,-9412]), (1,![-8085,-2534,-3852,2099,-697,-6689,-106])]

theorem check201_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,13,17,23,24,25,30,32,34,35,36,39,40,53,54,55,56]) witness201 := by
  decide +kernel

def rows201_0 : PaidTree.Certified ledger witness201 :=
  PaidTree.certify check201_0

theorem check201_1 :
    Thirteen.Loss.Test (select ledger ![57,58,59,61,62,68,78,79,81,83,93,189,192,195]) witness201 := by
  decide +kernel

def rows201_1 : PaidTree.Certified ledger witness201 :=
  PaidTree.certify check201_1

def face201 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows201_0 rows201_1) 57278553335403461970001578486779872563504046680484436124016 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![-2310,3231,-5304,638,-5226,-9669,7411]), (1,![5998,6769,-4127,-5664,-2456,-63,2938]), (1,![-6235,-3331,-4738,-8015,-3696,861,-6033]), (1,![4446,-5710,5688,-1795,-7277,2394,-30])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,17,36,40,58,62,64,189,192,195,197,199,200,201,343]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

theorem check115_1 :
    Thirteen.Loss.Test (select ledger ![516,536,560]) witness115 := by
  decide +kernel

def rows115_1 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_1

def face115 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows115_0 rows115_1) 3773962649767445604328252803068787459615985457439336013325167433595364327904549867569460956125869456949755072841958577138989448184476253662327087599967810526459405152624 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![8281,611,6082,1087,3035,7266,-874]), (1,![878,-7713,4408,-2239,-7133,2215,-2122]), (1,![-5306,-4213,-845,-4335,3366,6407,-9717]), (1,![1570,4728,-6543,-8659,-5342,-1100,522])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,17,36,57,58,62,64]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

def face116 : Ticket ledger :=
  PaidTree.finishCover rows116_0 23490775725084127600 (by decide +kernel)

def witness185 : List (Row 7) := [(1,![4622,6294,1339,6405,7424,830,3460]), (1,![-4376,-3366,644,-1878,6006,7221,-9243]), (1,![-827,6803,-8530,-6504,71,-2395,733]), (1,![7666,-1655,5000,-3621,-2961,6434,-1422])]

theorem check185_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,36,40,56,57,59,61,62,63,69,70,84,87]) witness185 := by
  decide +kernel

def rows185_0 : PaidTree.Certified ledger witness185 :=
  PaidTree.certify check185_0

def face185 : Ticket ledger :=
  PaidTree.finishCover rows185_0 174087105845473444418826608 (by decide +kernel)

def witness444 : List (Row 7) := [(1,![-5065,5326,-1882,6941,8057,-2879,1310]), (1,![2975,-3217,6816,4688,3933,7796,-2105]), (1,![8089,4759,3047,2561,-4277,-4014,9622]), (1,![-152,6212,-6378,-4822,-1134,-3845,1102])]

theorem check444_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,8,10,12,13,17,19,21,23,24,29,32,35,36,40,41,43]) witness444 := by
  decide +kernel

def rows444_0 : PaidTree.Certified ledger witness444 :=
  PaidTree.certify check444_0

theorem check444_1 :
    Thirteen.Loss.Test (select ledger ![53,54,55,56,57,58,59,65,66,67,68,73,74,75,79,80,81,82,83,84]) witness444 := by
  decide +kernel

def rows444_1 : PaidTree.Certified ledger witness444 :=
  PaidTree.certify check444_1


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check444_2 :
    Thirteen.Loss.Test (select ledger ![88,89,91,93,98,101,104,106,107,108,109,110,111,112,113,117,118,119,120,121]) witness444 := by
  decide +kernel

def rows444_2 : PaidTree.Certified ledger witness444 :=
  PaidTree.certify check444_2

theorem check444_3 :
    Thirteen.Loss.Test (select ledger ![123,124,125,126,131,132,133,135,136,137,140,146,154,180,182,183,184,185,186,187]) witness444 := by
  decide +kernel

def rows444_3 : PaidTree.Certified ledger witness444 :=
  PaidTree.certify check444_3

theorem check444_4 :
    Thirteen.Loss.Test (select ledger ![188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207]) witness444 := by
  decide +kernel

def rows444_4 : PaidTree.Certified ledger witness444 :=
  PaidTree.certify check444_4

theorem check444_5 :
    Thirteen.Loss.Test (select ledger ![208,209,210,211,212,213,214,215,216,217,218,220,221,222,223,224,230,231,240,241]) witness444 := by
  decide +kernel

def rows444_5 : PaidTree.Certified ledger witness444 :=
  PaidTree.certify check444_5

theorem check444_6 :
    Thirteen.Loss.Test (select ledger ![242,257,258,318,324,325,327,328,332,333,334,335,336,337,340,343,350,351,352,353]) witness444 := by
  decide +kernel

def rows444_6 : PaidTree.Certified ledger witness444 :=
  PaidTree.certify check444_6

theorem check444_7 :
    Thirteen.Loss.Test (select ledger ![354,355,356,357,363,364,365,366,367,368,369,371,373,374,375,376,377,378,380,381]) witness444 := by
  decide +kernel

def rows444_7 : PaidTree.Certified ledger witness444 :=
  PaidTree.certify check444_7

theorem check444_8 :
    Thirteen.Loss.Test (select ledger ![382,389,390,392,394,396,397,398,399,401,402,403,412,413,438,439,440,441,452,453]) witness444 := by
  decide +kernel

def rows444_8 : PaidTree.Certified ledger witness444 :=
  PaidTree.certify check444_8


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
