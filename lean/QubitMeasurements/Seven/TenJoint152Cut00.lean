import QubitMeasurements.Seven.TenJoint152Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint152
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness106 : List (Row 7) := [(1,![5594,193,964,7178,5403,9664,-11]), (1,![277,-2877,-656,4996,1353,-2547,4751]), (1,![-1898,1543,-9128,3938,6649,87,-6611]), (1,![8061,9448,-3908,2823,-4972,-264,5804])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,6,7,9,10,11,14,15,21,23,24,26,27,28,29,31,32]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

theorem check106_1 :
    Thirteen.Loss.Test (select ledger ![36,37,40,69,78,88,113,118,122]) witness106 := by
  decide +kernel

def rows106_1 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_1

def face106 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows106_0 rows106_1) 5659603576112749946670301396720471773 (by decide +kernel)

def witness265 : List (Row 7) := [(1,![-6131,-6312,-3055,266,9317,3096,-9728]), (1,![-5015,-1453,440,-8432,-3163,-4554,-2279]), (1,![4371,7590,-4142,3932,-30,1641,306]), (1,![-4255,-638,-8560,3650,1773,-8182,171])]

theorem check265_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,11,13,14,15,17,23,24,25,26,28,29]) witness265 := by
  decide +kernel

def rows265_0 : PaidTree.Certified ledger witness265 :=
  PaidTree.certify check265_0

theorem check265_1 :
    Thirteen.Loss.Test (select ledger ![30,33,34,35,36,37,43,48,49,67,68,81,109,118,121]) witness265 := by
  decide +kernel

def rows265_1 : PaidTree.Certified ledger witness265 :=
  PaidTree.certify check265_1

def face265 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows265_0 rows265_1) 2991412027625795861849072714366775292 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![1593,1385,1603,-806,2232,6794,-4145]), (1,![-458,-2752,-9144,9698,4438,-6160,4429]), (1,![-4828,-3956,1993,-2125,595,-3395,-961]), (1,![-8597,-8650,3133,-859,8656,2081,-7889])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,9,10,11,15,28,29,31,36,118,122]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 5649218982085892459841180077863767775 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![3330,6058,3975,-6874,-4274,5800,-3337]), (1,![-8696,-6321,-1056,-2574,5328,-2003,-7082]), (1,![2299,4612,-6406,1042,-5704,-7607,6213]), (1,![-2823,-1426,6481,-6708,-4557,-2107,269])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,9,10,11,15,24,26,27,28,29,31,33,40,118]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

def face6 : Ticket ledger :=
  PaidTree.finishCover rows6_0 332306998946228968225952876342578910 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![271,-2802,-7206,8841,7474,-131,299]), (1,![1339,-2996,5884,2201,-707,-916,4523]), (1,![8274,5247,-1468,3680,-6412,-4546,8385]), (1,![5443,7456,-3354,-1844,-1576,8857,-3019])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,9,10,11,14,23,24,26,27,28,64,74,113,114]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

theorem check4_1 :
    Thirteen.Loss.Test (select ledger ![118]) witness4 := by
  decide +kernel

def rows4_1 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_1

def face4 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows4_0 rows4_1) 363460780097456841909810295830761183 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![-6804,-914,-3482,-4246,3164,-2064,-9560]), (1,![-4886,-8768,4530,2708,7082,3133,-743]), (1,![2681,1561,-8139,8517,6158,378,423]), (1,![4754,4451,1034,-1435,-1367,9260,-2797])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,9,10,11,14,15,23,24,26,28,64,74,118,124]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

def face5 : Ticket ledger :=
  PaidTree.finishCover rows5_0 21599954931504901842599540282206768855 (by decide +kernel)

def witness145 : List (Row 7) := [(1,![9200,5683,6067,-322,-7558,4835,8744]), (1,![999,5424,2496,-7897,-4902,4085,-3479]), (1,![-3037,-2777,4527,-5571,-3603,-2148,-215]), (1,![2257,5525,-6036,2540,-2413,-7435,3369])]

theorem check145_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,10,11,12,14,15,17,18,19,20,22,23,24]) witness145 := by
  decide +kernel

def rows145_0 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_0

theorem check145_1 :
    Thirteen.Loss.Test (select ledger ![26,27,28,30,32,33,34,35,36,37,38,40,41,42,43,45,47,48,49,50]) witness145 := by
  decide +kernel

def rows145_1 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_1

theorem check145_2 :
    Thirteen.Loss.Test (select ledger ![51,52,54,56,57,61,64,74,75,80,81,83,86,96,99,107,109,110,113,118]) witness145 := by
  decide +kernel

def rows145_2 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_2

theorem check145_3 :
    Thirteen.Loss.Test (select ledger ![119,125,128,129,131,133,134,137,138,143,147,153]) witness145 := by
  decide +kernel

def rows145_3 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_3

def face145 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows145_0 rows145_1) (PaidTree.union rows145_2 rows145_3)) 11608097003308751986480844706217938205143916534 (by decide +kernel)

def witness17 : List (Row 7) := [(1,![-1618,-729,8738,-6354,-5151,-1177,834]), (1,![-4328,1807,-2203,-6477,-6160,-8432,712]), (1,![4214,8709,-2683,-3016,-1830,5240,-3305]), (1,![-7801,-4507,-3399,-2923,5668,141,-9372])]

theorem check17_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,9,10,11,14,17,18,19,21,22,23,24,25,26,28]) witness17 := by
  decide +kernel

def rows17_0 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_0

theorem check17_1 :
    Thirteen.Loss.Test (select ledger ![32,33,34,36,37,38,39,41,42,43,44,45,48,49,50,51,52,53,59,78]) witness17 := by
  decide +kernel

def rows17_1 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_1

theorem check17_2 :
    Thirteen.Loss.Test (select ledger ![80,86,95,96,98,99,109,110,115,118,134,145]) witness17 := by
  decide +kernel

def rows17_2 : PaidTree.Certified ledger witness17 :=
  PaidTree.certify check17_2

def face17 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows17_0 (PaidTree.union rows17_1 rows17_2)) 44623268844337741140267595027742001313238750 (by decide +kernel)

def witness132 : List (Row 7) := [(1,![-5095,2949,-3522,-5492,-720,-1508,-6041]), (1,![-189,2930,1113,-3833,709,8296,-5337]), (1,![2019,2658,9132,-7052,-9731,-3827,4851]), (1,![8360,8696,-1707,2320,-2059,3771,3384])]

theorem check132_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,9,10,11,12,13,14,16,17,19,20,21,22,23]) witness132 := by
  decide +kernel

def rows132_0 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_0

theorem check132_1 :
    Thirteen.Loss.Test (select ledger ![24,25,26,27,30,32,33,34,35,36,37,38,39,40,42,43,44,45,47,48]) witness132 := by
  decide +kernel

def rows132_1 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_1

theorem check132_2 :
    Thirteen.Loss.Test (select ledger ![49,50,51,52,53,54,55,56,60,61,62,64,65,67,68,69,73,74,75,78]) witness132 := by
  decide +kernel

def rows132_2 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_2

theorem check132_3 :
    Thirteen.Loss.Test (select ledger ![80,81,82,83,92,94,95,96,98,99,109,110,113,115,118,119,125,126,127,128]) witness132 := by
  decide +kernel

def rows132_3 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_3

theorem check132_4 :
    Thirteen.Loss.Test (select ledger ![129,131,132,134]) witness132 := by
  decide +kernel

def rows132_4 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_4

def face132 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows132_0 rows132_1) (PaidTree.union rows132_2 (PaidTree.union rows132_3 rows132_4))) 31264493253032324814495594356767570231038 (by decide +kernel)

def witness146 : List (Row 7) := [(1,![4429,8711,-1992,-2925,-3112,1147,-73]), (1,![1217,-2145,4356,-1040,2407,7640,-4356]), (1,![-8736,-4189,-4966,-155,3608,-5100,-6958]), (1,![1595,1391,-7236,9503,8454,3777,-5707])]

theorem check146_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,20,22,23,24,26]) witness146 := by
  decide +kernel

def rows146_0 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_0

theorem check146_1 :
    Thirteen.Loss.Test (select ledger ![27,30,32,33,34,35,36,37,38,40,41,42,43,45,47,48,49,51,52,54]) witness146 := by
  decide +kernel

def rows146_1 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_1

theorem check146_2 :
    Thirteen.Loss.Test (select ledger ![56,57,70,74,75,78,80,81,83,86,91,96,98,109,110,112,113,118,123,125]) witness146 := by
  decide +kernel

def rows146_2 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_2

theorem check146_3 :
    Thirteen.Loss.Test (select ledger ![128,129,133,134,137,138,140,141,143,147,148,150,154]) witness146 := by
  decide +kernel

def rows146_3 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_3

def face146 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows146_0 rows146_1) (PaidTree.union rows146_2 rows146_3)) 24814316838278909702133428237654943767971426030 (by decide +kernel)

def witness187 : List (Row 7) := [(1,![3346,-1948,9907,-5151,-3340,6726,1264]), (1,![3325,1292,976,2071,-2310,-1227,5265]), (1,![7612,9511,-798,549,-6851,-2935,8392]), (1,![4446,-2009,475,8297,6044,6678,470])]

theorem check187_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,10,11,14,15,19,20,30,33,34,35,36,37,43]) witness187 := by
  decide +kernel

def rows187_0 : PaidTree.Certified ledger witness187 :=
  PaidTree.certify check187_0

theorem check187_1 :
    Thirteen.Loss.Test (select ledger ![45,51,81,109,125,126,127,129]) witness187 := by
  decide +kernel

def rows187_1 : PaidTree.Certified ledger witness187 :=
  PaidTree.certify check187_1

def face187 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows187_0 rows187_1) 978312453934807817162297087984366308606 (by decide +kernel)

def witness173 : List (Row 7) := [(1,![-2200,-3318,-8898,8307,3360,-6921,3759]), (1,![7582,4398,2413,4104,-1049,5433,3595]), (1,![-5897,-7649,3438,-1698,6730,3474,-7328]), (1,![-1688,-3332,-1771,3350,6502,3237,-4383])]

theorem check173_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,10,15,17,23,24,25,26,27,30,33,35,36]) witness173 := by
  decide +kernel

def rows173_0 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_0

theorem check173_1 :
    Thirteen.Loss.Test (select ledger ![37,38,39,41,42,43,48,67,81,109,118,119]) witness173 := by
  decide +kernel

def rows173_1 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_1

def face173 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows173_0 rows173_1) 997570033948421757344901398492514270 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![7128,4543,6409,-378,-2655,7779,1714]), (1,![4121,4223,-743,2409,-6888,-5480,8728]), (1,![5589,7823,-667,-133,-5801,-291,3937]), (1,![-969,-542,7608,-9695,-3437,3056,-2309])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,8,9,10,11,13,15,16,18,19,20,21,22,23,24,25]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

theorem check19_1 :
    Thirteen.Loss.Test (select ledger ![26,27,32,33,34,36,37,38,39,40,41,42,43,44,45,48,49,50,51,53]) witness19 := by
  decide +kernel

def rows19_1 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_1

theorem check19_2 :
    Thirteen.Loss.Test (select ledger ![61,62,65,67,69,70,71,96,109,110,118,119,121]) witness19 := by
  decide +kernel

def rows19_2 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_2

def face19 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows19_0 (PaidTree.union rows19_1 rows19_2)) 3657324178958636048579447875377672156 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![-2155,-5084,3905,1563,1703,-848,1996]), (1,![-5806,-6038,-6430,5770,6089,-6636,329]), (1,![3153,66,-2625,6124,5285,5006,-818]), (1,![7188,6137,-6040,5169,-5661,-5490,9757])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,10,11,15,18,24,31,40]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

def face11 : Ticket ledger :=
  PaidTree.finishCover rows11_0 1101676186847 (by decide +kernel)

def witness174 : List (Row 7) := [(1,![3702,-511,-1845,7870,2524,737,4158]), (1,![-4211,-3311,-7625,5136,6154,-3270,-2337]), (1,![7993,8548,611,-198,-5195,2972,3406]), (1,![2150,3960,-6167,3407,-5359,-8938,8100])]

theorem check174_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,10,11,15,17,18,19,20,23,24,26,27,28,31,32]) witness174 := by
  decide +kernel

def rows174_0 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_0

theorem check174_1 :
    Thirteen.Loss.Test (select ledger ![33,34,35,36,37,40,41,42,43,44,45,46,47,48,51,54,56,57,65,66]) witness174 := by
  decide +kernel

def rows174_1 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_1

theorem check174_2 :
    Thirteen.Loss.Test (select ledger ![71,75,80,81,83,96,109,110,116,118,125,128,129,130,131,132,133,134,138,141]) witness174 := by
  decide +kernel

def rows174_2 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_2

theorem check174_3 :
    Thirteen.Loss.Test (select ledger ![143,144]) witness174 := by
  decide +kernel

def rows174_3 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_3

def face174 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows174_0 rows174_1) (PaidTree.union rows174_2 rows174_3)) 36630418904565067139987539243840576904137950 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![4483,5815,-1072,-358,-5001,-1066,3637]), (1,![6474,3793,264,4569,-1268,3266,3832]), (1,![2881,3274,9796,-8867,-3789,8169,-3545]), (1,![5445,6406,-1665,583,-7680,-4629,7712])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,10,11,15,18,19,23,24,26,38,39,40]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 1924238445790 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![7481,7521,1597,-1594,-6424,3257,3240]), (1,![5673,6384,-3688,528,-2125,3468,430]), (1,![-199,1621,5104,-4991,-7330,-4328,3365]), (1,![3431,-48,-7600,8499,-665,-7655,8829])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,9,10,11,18,24,26,38]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 274962058975 (by decide +kernel)

def witness68 : List (Row 7) := [(1,![-2074,-666,-9630,6825,392,-9497,5341]), (1,![6881,8250,2071,-2169,-7725,580,4796]), (1,![4684,5371,-330,463,-6099,-2484,5942]), (1,![5135,1614,-1682,6962,1711,1807,3622])]

theorem check68_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,10,15,18,19,20,23,32,36,39,42,48,49,118]) witness68 := by
  decide +kernel

def rows68_0 : PaidTree.Certified ledger witness68 :=
  PaidTree.certify check68_0

def face68 : Ticket ledger :=
  PaidTree.finishCover rows68_0 332306998946228968226801210827245022 (by decide +kernel)

def witness167 : List (Row 7) := [(1,![1130,5885,380,-7495,-6840,-1657,156]), (1,![-6509,-6357,-437,-1296,2129,-4386,-1124]), (1,![3417,1314,9980,-4749,-895,8219,-2421]), (1,![6681,4816,-169,4422,-6917,-3230,9634])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,8,9,10,15,18,19,20,22,23,32,34,36,42,43,45]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

theorem check167_1 :
    Thirteen.Loss.Test (select ledger ![46,48,65,66,73,118]) witness167 := by
  decide +kernel

def rows167_1 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_1

def face167 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows167_0 rows167_1) 332306998946238523639782259059099610 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![-5580,-1832,-5984,490,7653,930,-8151]), (1,![-5358,-5534,-4774,4972,5829,-8582,125]), (1,![839,-6580,5491,4612,2696,4257,4662]), (1,![-6278,-4762,3348,-7330,-391,-2708,-3431])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,23,34]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

theorem check24_1 :
    Thirteen.Loss.Test (select ledger ![48,49,118]) witness24 := by
  decide +kernel

def rows24_1 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_1

def face24 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows24_0 rows24_1) 332306998946228968226796207190310902 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![556,6242,-3154,-7068,-5464,-4153,-59]), (1,![9714,6705,4664,-638,-3964,7302,2849]), (1,![1037,4001,-7477,6755,2340,-1550,-1571]), (1,![-2055,-193,-3516,1990,6994,5195,-9454])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,23]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

theorem check57_1 :
    Thirteen.Loss.Test (select ledger ![34,42,43,48,49,50,51,74,86,118,125,131,133,134,153]) witness57 := by
  decide +kernel

def rows57_1 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_1

def face57 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows57_0 rows57_1) 11418016973881441690207414989628414770739675118 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-7201,-1739,-8222,-715,1872,-7467,-4312]), (1,![-1612,-1510,-2848,2170,3543,546,-3089]), (1,![2846,-1728,-3072,9423,7499,5333,-1326]), (1,![-6116,-9574,3847,-2437,5260,3933,-8371])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,10,15,34,48,54,56,57]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 234468672779879678 (by decide +kernel)

def witness200 : List (Row 7) := [(1,![-2647,-2588,4644,-6490,311,3574,-5473]), (1,![1436,2742,4766,-6324,-9619,-4880,6763]), (1,![-9243,-7566,-2020,-3802,2349,-5758,-4412]), (1,![2334,-5339,7184,1840,1345,5498,2191])]

theorem check200_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,10,11,14,15,17,18,22,23,27,32,33,34,35,36]) witness200 := by
  decide +kernel

def rows200_0 : PaidTree.Certified ledger witness200 :=
  PaidTree.certify check200_0

theorem check200_1 :
    Thirteen.Loss.Test (select ledger ![37,42,43,45,47,48,51,52,54,56,58,61,67,80,81,86,109,110,125,128]) witness200 := by
  decide +kernel

def rows200_1 : PaidTree.Certified ledger witness200 :=
  PaidTree.certify check200_1

theorem check200_2 :
    Thirteen.Loss.Test (select ledger ![129,133,134,137,138,141,143]) witness200 := by
  decide +kernel

def rows200_2 : PaidTree.Certified ledger witness200 :=
  PaidTree.certify check200_2

def face200 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows200_0 (PaidTree.union rows200_1 rows200_2)) 14494369956240350371479114865585415503924476 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint152
