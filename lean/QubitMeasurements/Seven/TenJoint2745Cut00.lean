import QubitMeasurements.Seven.TenJoint2745Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2745
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![2358,-3254,-2757,4733,2092,-9174,-3466]), (1,![-5260,4289,-9541,-8580,8300,736,5156]), (1,![-1570,-2801,-446,557,301,-3755,-6212]), (1,![-8017,-7946,-1064,-1908,5157,-1077,-4771])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,8,9,10,11,12,13,14,15,17,18,22,23,24,32]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

theorem check0_1 :
    Thirteen.Loss.Test (select ledger ![34,35,36,46,49,68,69,70,74]) witness0 := by
  decide +kernel

def rows0_1 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_1

def face0 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows0_0 rows0_1) 20955501901177332105055 (by decide +kernel)

def witness138 : List (Row 7) := [(1,![2170,9810,-2617,-4055,550,6936,6781]), (1,![-2242,-1038,-1960,-1718,5456,5523,7118]), (1,![819,-926,5491,1608,-3008,4226,943]), (1,![-9463,-1342,-7689,-8830,7800,1867,-1553])]

theorem check138_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,9,10,11,12,13,14,15,16,17,18,19,20,22,23]) witness138 := by
  decide +kernel

def rows138_0 : PaidTree.Certified ledger witness138 :=
  PaidTree.certify check138_0

theorem check138_1 :
    Thirteen.Loss.Test (select ledger ![24,29,34,35,47,48,49,50,54,68,73,79]) witness138 := by
  decide +kernel

def rows138_1 : PaidTree.Certified ledger witness138 :=
  PaidTree.certify check138_1

def face138 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows138_0 rows138_1) 614202810803746173353583 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![5233,-237,4191,6704,-2958,2002,6055]), (1,![1500,-2059,8373,3650,-8213,4846,-3803]), (1,![3041,-2824,1931,6296,-3402,-7227,-6590]), (1,![7816,9364,-2924,1435,-3490,-4499,2324])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,8,9,10,11,12,13,14,15,16,23,32,49]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 562954256908125 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![-3904,-3917,6722,-24,-4765,5556,-7860]), (1,![-6175,-318,-5215,-6827,6132,3044,-451]), (1,![-2654,-8974,1755,4856,2353,-7686,-4987]), (1,![-6288,-1997,-4949,-5456,5841,-859,-3619])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,8,9,10,11,12,13,14,17,20,32,46,49,51]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

def face55 : Ticket ledger :=
  PaidTree.finishCover rows55_0 2885122807463903 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![-5586,-1506,1005,-4957,1555,9343,-477]), (1,![1085,3520,3031,-1278,-6446,2712,-5117]), (1,![-6534,-8607,2378,-562,1774,-1324,-8574]), (1,![4987,-3347,9170,8569,-7268,1892,156])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,8,9,10,11,12,13,14,16,17,32,40,49]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

def face5 : Ticket ledger :=
  PaidTree.finishCover rows5_0 564053760245725 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![2729,6977,6326,-1707,-8815,3949,-2430]), (1,![3567,951,6078,3259,-1643,5624,6217]), (1,![7333,-2183,3235,9224,-3950,-7169,-531]), (1,![5102,6754,-3540,1162,1985,1158,7425])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,8,9,10,11,12,13,14,15,16,19]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

def face6 : Ticket ledger :=
  PaidTree.finishCover rows6_0 655262 (by decide +kernel)

def witness7 : List (Row 7) := [(1,![39,-67,5332,518,-5150,1295,-5003]), (1,![-6131,-6477,2720,-2445,-1882,-1707,-8546]), (1,![7827,3111,6572,7646,-7032,-684,-1020]), (1,![1053,-6951,-4575,5937,4522,-9742,926])]

theorem check7_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,11,12,14,15,19,26,27]) witness7 := by
  decide +kernel

def rows7_0 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_0

def face7 : Ticket ledger :=
  PaidTree.finishCover rows7_0 201907166 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![3782,9889,5224,-2365,-4505,8996,5916]), (1,![3668,-940,1268,4669,-1526,-2741,177]), (1,![6866,958,-2264,6307,2244,-3366,7001]), (1,![-5008,-603,-8122,-5729,8505,451,3991])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,10,11,12,13,14,15,18,20,26,27,32,35]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

theorem check8_1 :
    Thirteen.Loss.Test (select ledger ![49,54,69,73,75]) witness8 := by
  decide +kernel

def rows8_1 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_1

def face8 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows8_0 rows8_1) 47813979216442478100446 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![-3488,4757,-310,-7763,1623,9350,2957]), (1,![6142,7713,-4017,-83,3912,994,7851]), (1,![-440,3268,-8233,-3392,8171,-3071,1975]), (1,![7062,2676,3992,5309,-3906,1453,5068])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,8,10,11,12,13,14,15,17,18,20,25,32,33]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

theorem check60_1 :
    Thirteen.Loss.Test (select ledger ![35,36,49,68,69,70,71,74,75]) witness60 := by
  decide +kernel

def rows60_1 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_1

def face60 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows60_0 rows60_1) 61095616935191987551711 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![-4088,-1182,2232,-3501,2589,9344,4327]), (1,![-3434,-9526,6893,4773,-3004,1120,-3873]), (1,![-1390,1670,4713,-2219,-7957,3306,-5678]), (1,![8329,2114,5005,7746,-4552,655,5830])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,8,10,11,12,13,14,15,16,17,25,32,36,49]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

def face61 : Ticket ledger :=
  PaidTree.finishCover rows61_0 563023001681373 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![-7181,-7797,-1637,228,3440,-8572,-6082]), (1,![-2448,385,-7371,-2683,8656,1364,6430]), (1,![-2507,-4667,-1412,1838,3261,-4817,-834]), (1,![6005,-4129,6398,9452,-1600,1141,4576])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,7,8,9,10,11,12,13,14,15,17,18,21,24,27,28,32]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

theorem check11_1 :
    Thirteen.Loss.Test (select ledger ![34,36,48,49,55,63,68,69,70,74]) witness11 := by
  decide +kernel

def rows11_1 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_1

def face11 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows11_0 rows11_1) 20964761513083470806939 (by decide +kernel)

def witness113 : List (Row 7) := [(1,![-6581,-6864,5214,-1569,-663,7571,-2498]), (1,![5582,4600,5974,3245,-9585,1028,-3623]), (1,![-921,-1669,-1042,265,-1077,-6426,-7837]), (1,![4964,-5375,6001,9322,-2546,-537,4379])]

theorem check113_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,7,9,10,11,12,13,14,15,16,17,18,19,20,21,24,28]) witness113 := by
  decide +kernel

def rows113_0 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_0

theorem check113_1 :
    Thirteen.Loss.Test (select ledger ![35,36,40,69,70,72,74,77]) witness113 := by
  decide +kernel

def rows113_1 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_1

def face113 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows113_0 rows113_1) 176498447298455870111389 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![-7325,-2834,1253,-4611,-967,1095,-9774]), (1,![4537,-2034,1303,6267,-1988,-8037,-1748]), (1,![5003,7411,3576,-1809,-8933,5134,-928]), (1,![827,-5733,9160,6013,-3907,2792,-708])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,7,8,9,10,11,12,14,16,19,21,25]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 36265883 (by decide +kernel)

def witness119 : List (Row 7) := [(1,![5624,-1063,2768,6798,-2891,-6931,689]), (1,![3232,-4517,7174,7275,-3785,868,118]), (1,![7521,8844,926,723,-5383,6630,4776]), (1,![-1140,-464,6322,-547,-6949,2688,-8756])]

theorem check119_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,8,9,10,11,12,14,18,19,21,25,71,75]) witness119 := by
  decide +kernel

def rows119_0 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_0

def face119 : Ticket ledger :=
  PaidTree.finishCover rows119_0 40140115104392020778971 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![-5902,-7083,-5030,1182,8549,-7607,555]), (1,![-4928,4244,-7607,-9669,4105,-216,-1532]), (1,![6337,5507,-3184,722,2729,6422,9864]), (1,![-844,1152,-2581,-2126,1593,-800,199])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,8,9,10,11,12,13,14,15,18,20,21,25,27,29]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

theorem check52_1 :
    Thirteen.Loss.Test (select ledger ![32,33,34,36,49,50,51,52,60,61,71,75]) witness52 := by
  decide +kernel

def rows52_1 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_1

def face52 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows52_0 rows52_1) 40143582313254598541275 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![-7576,2064,-6701,-9597,4795,1373,-3287]), (1,![-4393,-8154,4811,2045,-1451,-5239,-8571]), (1,![-4611,-4102,-1747,-1630,5249,2734,2100]), (1,![1411,3519,5372,-1001,-6878,7947,-3361])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,6,7,8,9,10,11,12,14,17,18,19,20,21,27,67,68,69]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

theorem check16_1 :
    Thirteen.Loss.Test (select ledger ![70,73,74,75,79]) witness16 := by
  decide +kernel

def rows16_1 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_1

def face16 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows16_0 rows16_1) 672789649856334904844235 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![3490,3543,-1700,1687,469,-219,4900]), (1,![-3780,3645,-6665,-6457,4553,2552,21]), (1,![5446,-1364,7193,7016,-8173,-7985,-3991]), (1,![6621,8501,954,2490,-3496,5446,7747])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,8,9,10,11,12,13,14,16,17,19,40,41,47]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

theorem check19_1 :
    Thirteen.Loss.Test (select ledger ![49,50,54]) witness19 := by
  decide +kernel

def rows19_1 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_1

def face19 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows19_0 rows19_1) 19847284393738223 (by decide +kernel)

def witness121 : List (Row 7) := [(1,![834,-994,7660,1971,-6439,4585,-1458]), (1,![9287,840,5099,9263,-6055,-3832,2084]), (1,![283,6096,-3245,-3123,2989,3844,3877]), (1,![-3596,-7817,2182,728,-3591,-7034,-8858])]

theorem check121_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,8,10,11,12,13,14,15,17,18,19,20,21,22]) witness121 := by
  decide +kernel

def rows121_0 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_0

theorem check121_1 :
    Thirteen.Loss.Test (select ledger ![24,29,30,31,33,35,36,39,47,49,50,54,56,57,60,67,68,69,70,73]) witness121 := by
  decide +kernel

def rows121_1 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_1

theorem check121_2 :
    Thirteen.Loss.Test (select ledger ![74,75,79]) witness121 := by
  decide +kernel

def rows121_2 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_2

def face121 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows121_0 (PaidTree.union rows121_1 rows121_2)) 672791038795272553430511 (by decide +kernel)

def witness145 : List (Row 7) := [(1,![2563,-2394,8200,4580,-9025,-1646,-5683]), (1,![-1162,7484,-4587,-5638,2375,2965,1619]), (1,![-433,-699,2879,-43,1001,9383,5201]), (1,![-9584,-6141,-1837,-6871,3446,668,-6166])]

theorem check145_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,7,8,10,11,12,13,14,15,16,17,22,24,29,30,36]) witness145 := by
  decide +kernel

def rows145_0 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_0

theorem check145_1 :
    Thirteen.Loss.Test (select ledger ![47,48,49,54]) witness145 := by
  decide +kernel

def rows145_1 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_1

def face145 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows145_0 rows145_1) 18999631279291885 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![-4878,-3349,2016,-2074,1738,6216,1891]), (1,![6853,-23,7992,7624,-8264,-1457,-1434]), (1,![-5091,-8104,-1770,988,2357,-6626,-8113]), (1,![-1815,4804,-5375,-6047,4805,3912,5339])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,8,9,10,11,12,13,14,15,17,18,22,24,29,34]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

theorem check22_1 :
    Thirteen.Loss.Test (select ledger ![35,36,47,48,49,50,54]) witness22 := by
  decide +kernel

def rows22_1 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_1

def face22 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows22_0 rows22_1) 20125581652197231 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![-4285,-9735,1374,779,301,-4310,-5967]), (1,![4730,1965,-1976,4244,-2414,-8755,-2352]), (1,![3107,1123,7512,3187,-9170,-1824,-5529]), (1,![7040,-253,6143,8437,-3157,1186,5315])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,19,48]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

def face24 : Ticket ledger :=
  PaidTree.finishCover rows24_0 281474977497068 (by decide +kernel)

def witness83 : List (Row 7) := [(1,![-6270,-7704,-3034,-2752,196,-7420,-9205]), (1,![4537,-5315,2587,7646,-1566,-5574,756]), (1,![-5825,-1485,-5472,-5672,6372,3717,1364]), (1,![-2475,-3188,-7357,-1326,7541,-112,3576])]

theorem check83_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,18,26,30,31,34]) witness83 := by
  decide +kernel

def rows83_0 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_0

theorem check83_1 :
    Thirteen.Loss.Test (select ledger ![35,39,41,47,48,49,50,54,59]) witness83 := by
  decide +kernel

def rows83_1 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_1

def face83 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows83_0 rows83_1) 596589016745705454 (by decide +kernel)

def witness25 : List (Row 7) := [(1,![-3453,-903,-7442,-3296,9329,3258,5414]), (1,![-5509,801,-5561,-7078,3304,-1326,-3504]), (1,![-3370,2271,-3637,-6002,894,-545,-3267]), (1,![6806,9661,-658,-1723,-1104,9343,6906])]

theorem check25_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,10,11,12,13,14,15,17,18,24,34,36,47]) witness25 := by
  decide +kernel

def rows25_0 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_0

theorem check25_1 :
    Thirteen.Loss.Test (select ledger ![48,49,50,54,58,61]) witness25 := by
  decide +kernel

def rows25_1 : PaidTree.Certified ledger witness25 :=
  PaidTree.certify check25_1

def face25 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows25_0 rows25_1) 2614198932116799467 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![4914,4527,4175,2389,-3702,6447,4087]), (1,![-3408,4516,-8657,-7153,8206,6010,5788]), (1,![7783,3890,1547,6037,-1944,529,5934]), (1,![-1904,-6629,2280,2576,3890,4690,3813])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,24,30,34]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

theorem check97_1 :
    Thirteen.Loss.Test (select ledger ![39,47,48,49,54,61]) witness97 := by
  decide +kernel

def rows97_1 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_1

def face97 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows97_0 rows97_1) 2324843138168913897 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![2077,374,6817,1853,-779,7315,7345]), (1,![-7576,2913,-7270,-9718,9468,5935,3263]), (1,![5120,8869,206,-1025,-2929,3063,4779]), (1,![-3470,-3561,-771,-1016,1066,-1358,-3539])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,8,9,10,11,12,13,14,15,17,34,35,36,38,39,41]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

theorem check28_1 :
    Thirteen.Loss.Test (select ledger ![46,66]) witness28 := by
  decide +kernel

def rows28_1 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_1

def face28 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows28_0 rows28_1) 73787049807498641199 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-4390,-9102,1339,1832,2988,-2443,-3272]), (1,![-6688,-503,-9024,-6392,3356,-3575,-7967]), (1,![218,-3894,-38,2825,-1691,-5252,-3798]), (1,![5994,-1281,4077,6914,-8770,-7325,-3369])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,7,8,9,10,11,12,13,14,17,38,39,41,46]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 73392401317807 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![-684,8166,-4523,-6500,-731,2049,-637]), (1,![-756,3859,-380,-3514,5595,9401,8285]), (1,![-855,-916,1653,-188,-2053,-212,-2118]), (1,![9909,4187,8754,6732,-7994,2708,5140])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,10,11,12,13,14,15,17,33,34,36,38,39,40]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

theorem check30_1 :
    Thirteen.Loss.Test (select ledger ![41,46,49,50,66]) witness30 := by
  decide +kernel

def rows30_1 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_1

def face30 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows30_0 rows30_1) 73788739731100729259 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![4503,-270,3135,4332,-3446,-1265,1294]), (1,![-8361,1713,-7551,-8806,8145,2074,-1936]), (1,![2988,8185,-3851,-1390,4332,986,4562]), (1,![-898,-5466,-4245,1272,-1649,-9641,-8584])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,7,8,10,11,12,13,14,15,17,35,38,39,42]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 5257040166319 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![-5746,-2852,3089,-4211,2931,7605,1828]), (1,![6257,-4196,9386,9050,-7731,-185,1856]), (1,![665,612,787,308,-5614,-3135,-4796]), (1,![-5231,-8584,-1315,-194,79,-5660,-8365])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,7,8,10,11,12,13,14,15,38,39,41,42]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 7421703552429 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![4142,613,5598,4944,-8098,-838,-2956]), (1,![-5257,999,4178,-6290,-3512,5301,-1611]), (1,![-7349,-6052,-4662,-4505,4114,-2145,-5588]), (1,![-1081,-7871,-5425,3957,2266,-8159,-7576])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,8,9,10,11,12,13,14,15,24,35,38,39,45]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

def face33 : Ticket ledger :=
  PaidTree.finishCover rows33_0 36043382390550 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![9647,-362,4119,8614,-4270,-2702,4112]), (1,![280,-7689,5602,4936,-7629,-1748,-4249]), (1,![-2041,-6055,-4096,1153,839,-7912,-7982]), (1,![-1618,-1997,5898,273,-4766,5189,1151])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,7,8,10,11,12,13,14,15,24,35,36,38,39,45]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

def face151 : Ticket ledger :=
  PaidTree.finishCover rows151_0 36112101866911 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![-6896,2056,-4821,-8740,7137,4828,4285]), (1,![-6848,-6720,-1096,-95,4694,-859,-4530]), (1,![313,2602,6034,-2327,-4362,8550,7326]), (1,![2309,6598,-6232,-4252,2785,-1611,2695])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,8,9,10,11,12,13,14,15,24,35,36,38,44,45]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

def face98 : Ticket ledger :=
  PaidTree.finishCover rows98_0 53154532097823 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![2249,-6484,8122,6208,-3162,2443,3192]), (1,![-9353,-3611,-4678,-5788,7082,664,-2954]), (1,![-2367,-2335,-2459,-530,6082,709,4966]), (1,![1345,-6279,-2462,5257,1679,-9646,-7509])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,9,10,11,12,13,14,15,16,24,35,36,38,39,45,46]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

theorem check38_1 :
    Thirteen.Loss.Test (select ledger ![68]) witness38 := by
  decide +kernel

def rows38_1 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_1

def face38 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows38_0 rows38_1) 295148011660198936095 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![4150,-1477,4041,6800,-6979,-3040,-4472]), (1,![-2988,3174,-7253,-6840,6321,-2728,-1533]), (1,![-7121,-7874,-119,-2074,3361,-486,-7878]), (1,![4805,5070,-5569,1621,93,-9112,-3943])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,8,9,10,11,12,13,14,15,24,35,36,38,39,45]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

def face41 : Ticket ledger :=
  PaidTree.finishCover rows41_0 36112101867285 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![-7579,-7238,-3050,-2164,8446,-2104,-6580]), (1,![21,2883,-7800,-1846,5125,-5577,-1779]), (1,![6279,-4211,5459,8407,-1256,-2814,6507]), (1,![1759,-4640,-107,4604,882,-7518,-3340])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,9,10,11,12,13,14,16,24,38,39,45]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

def face42 : Ticket ledger :=
  PaidTree.finishCover rows42_0 36009022685079 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![5634,8358,8859,1061,-8099,6921,4854]), (1,![4198,-2208,2700,5683,2397,1308,7536]), (1,![4058,-4284,-3538,6735,5158,-5571,4150]), (1,![-5841,-2618,1286,-4601,1416,4393,-1544])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,7,8,9,10,11,12,13,14,15,16,38,39]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

def face43 : Ticket ledger :=
  PaidTree.finishCover rows43_0 824633851798 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![-2658,7420,-4077,-7330,4295,7188,4544]), (1,![-3614,2772,-3521,-5129,-1787,-2582,-6536]), (1,![-5630,-5042,-2483,-1814,5293,-1106,-2054]), (1,![6938,3435,8048,4078,-7093,6356,5690])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,7,8,9,10,11,12,13,14,15,16,24,33,36,38,39,45]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

theorem check44_1 :
    Thirteen.Loss.Test (select ledger ![46,68]) witness44 := by
  decide +kernel

def rows44_1 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_1

def face44 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows44_0 rows44_1) 295148011634429132699 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![3574,581,7699,2915,-9592,3070,438]), (1,![-1596,-6702,-1674,2589,-1172,-8582,-8771]), (1,![-8507,2270,-4173,-9144,2563,3132,-4709]), (1,![3501,7040,-4525,-1070,-33,-2660,815])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,10,11,12,13,14,16,37,38,39,43]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

def face45 : Ticket ledger :=
  PaidTree.finishCover rows45_0 9758165794199 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![-8613,-1878,-5314,-7368,4371,-2252,-5694]), (1,![-2740,-5570,1525,-396,-1916,-1673,-4887]), (1,![2959,-7821,6450,5713,-8305,-3560,-6294]), (1,![-3084,2059,5272,-3588,-2865,8911,2011])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,8,10,11,12,13,14,15,33,36,37,39,43]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 9560597265879 (by decide +kernel)

def witness36 : List (Row 7) := [(1,![-723,-777,6711,-123,-5206,4184,-1335]), (1,![-8199,-7031,-4618,-2771,7352,-1554,-1016]), (1,![5353,-4732,5461,9323,-3496,-1692,479]), (1,![-1886,-5248,-1943,2315,-2569,-8785,-9845])]

theorem check36_0 :
    Thirteen.Loss.Test (select ledger ![1,4,8,9,10,11,12,13,14,15,33,35,36,38,39,45]) witness36 := by
  decide +kernel

def rows36_0 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_0

def face36 : Ticket ledger :=
  PaidTree.finishCover rows36_0 36120675024658 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![-5945,-8509,-5594,-585,1947,-9020,-8942]), (1,![2554,281,4803,2458,-5847,-214,-2580]), (1,![-7357,571,-5233,-7973,7810,4284,3363]), (1,![-1993,5211,-4268,-5478,991,-443,-1425])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![1,5,8,9,10,11,12,13,14,15,33,35,36,38,39]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

def face47 : Ticket ledger :=
  PaidTree.finishCover rows47_0 936302935842 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![24,-4335,1017,3540,-6216,-6960,-9460]), (1,![5762,5059,1143,2131,-2487,0,587]), (1,![-8154,-1710,-9463,-7396,7234,-4413,-1637]), (1,![522,7256,2842,-5309,-1676,5661,2729])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,8,9,10,11,12,13,14,15,18,33,34,35,36,38]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 403727253306 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![7492,4634,7783,5021,-6480,3945,3809]), (1,![3350,3237,-3544,1334,-552,-5539,-1051]), (1,![-5508,4780,4802,-8180,-6944,5538,-9117]), (1,![1506,6720,1942,-2460,-3075,4801,1114])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,9,10,11,12,13,14,15,16,32,34,40,49]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

def face49 : Ticket ledger :=
  PaidTree.finishCover rows49_0 564070940016342 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![-1829,476,3257,-1756,-5590,-3454,-9512]), (1,![7666,6982,4617,1135,-6266,8084,2978]), (1,![3858,2132,4336,1729,-4598,3257,-273]), (1,![-4793,6815,-7017,-9623,2880,3474,-739])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,9,10,11,13,14,15,17,34,36,46,48,49,50,51,52]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

theorem check50_1 :
    Thirteen.Loss.Test (select ledger ![55,61]) witness50 := by
  decide +kernel

def rows50_1 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_1

def face50 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows50_0 rows50_1) 2350667985154404051 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2745
