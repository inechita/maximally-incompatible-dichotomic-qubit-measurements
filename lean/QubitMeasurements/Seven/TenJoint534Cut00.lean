import QubitMeasurements.Seven.TenJoint534Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint534
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness11 : List (Row 7) := [(1,![5663,7853,-7905,4159,2440,-643,-117]), (1,![4474,1439,4373,-3487,-6594,6336,5550]), (1,![3387,-4617,4094,8278,5188,5330,6581]), (1,![6035,3862,1269,-1414,-4861,5480,5084])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,24]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

theorem check11_1 :
    Thirteen.Loss.Test (select ledger ![28,29]) witness11 := by
  decide +kernel

def rows11_1 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_1

def face11 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows11_0 rows11_1) 823132151 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![6685,4801,-670,5730,-2385,-1022,8338]), (1,![6015,8508,8755,-3467,-5796,2946,5046]), (1,![-2604,-1033,3547,-4690,-4347,-4354,1092]), (1,![3511,-1864,3208,5756,6465,8444,-1950])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,17]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

def face1 : Ticket ledger :=
  PaidTree.finishCover rows1_0 163838 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![1012,5608,-8098,3391,2342,-1088,-2672]), (1,![-1825,2738,-1464,-9222,-8997,-8435,5754]), (1,![-7511,-4211,-5665,1845,3343,-4586,-6731]), (1,![-6261,-6580,409,-174,1541,-2573,-3798])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 524158 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![-5550,-4249,-1437,-4510,-1311,-4065,-2664]), (1,![3357,4450,-3221,7579,8385,6295,-3545]), (1,![-3402,3962,-9208,3192,1307,-6544,-759]), (1,![-6807,-6814,-1661,-3464,5123,1000,-8930])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 524284 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![-2785,-2481,-1232,-458,4741,2797,-6676]), (1,![5001,3033,6314,873,-4190,744,6972]), (1,![-897,-8013,7572,6557,6448,3412,-1912]), (1,![-8149,-4519,-1122,-7484,-4286,-8942,-1771])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

def face4 : Ticket ledger :=
  PaidTree.finishCover rows4_0 524282 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![-6060,-8431,-4966,4211,7352,-2626,-4013]), (1,![-4072,-4073,357,-1379,2026,-598,-3656]), (1,![-5490,-3275,6861,-8592,-1386,1736,-7081]), (1,![4066,-1259,5302,2555,6317,9472,-4514])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,24]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

def face5 : Ticket ledger :=
  PaidTree.finishCover rows5_0 16973566 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![-8751,-9910,7469,-1484,3822,-917,-9269]), (1,![2460,-1129,-5624,8405,8378,6496,-3171]), (1,![4116,-651,3097,5196,3895,7483,1770]), (1,![638,-281,1726,372,-8,973,929])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,9,11,12,13,14,15,16,18,24]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

def face6 : Ticket ledger :=
  PaidTree.finishCover rows6_0 17169151 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![-856,-5111,5011,1828,933,-4042,2922]), (1,![46,-5588,2570,7756,6643,-8,2883]), (1,![-7317,-6411,5608,-5767,-2863,-6975,-2633]), (1,![6761,1240,6067,-1796,-6840,-5915,8729])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,9,11,12,13,14,16,17,18,19,22,24]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

def face15 : Ticket ledger :=
  PaidTree.finishCover rows15_0 21986303 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![3586,-1326,4637,328,-536,3813,2355]), (1,![-6474,-9392,3603,-2609,3672,4030,-8341]), (1,![-5600,3119,-1388,-8621,-7390,-8016,-26]), (1,![3722,-540,7973,-4329,-5621,2224,4986])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,18,22,24,28,29]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

def face38 : Ticket ledger :=
  PaidTree.finishCover rows38_0 826669054 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![-6687,-4202,-2879,317,8278,887,-8547]), (1,![-2179,-1605,-178,-798,-151,-1960,-404]), (1,![2602,8818,-7008,-4357,660,4257,-4906]), (1,![6614,-1407,6523,8959,5568,8788,1643])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,22,24]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

def face9 : Ticket ledger :=
  PaidTree.finishCover rows9_0 22019578 (by decide +kernel)

def witness10 : List (Row 7) := [(1,![-5693,-1746,-2879,-5093,-2198,-5727,-3770]), (1,![-1511,4787,-8575,-5413,3599,2927,-8322]), (1,![-6043,-7935,4259,5577,8344,3350,-3901]), (1,![5364,3325,118,3693,3546,6884,1137])]

theorem check10_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,9,11,12,13,14,15,19,24]) witness10 := by
  decide +kernel

def rows10_0 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_0

def face10 : Ticket ledger :=
  PaidTree.finishCover rows10_0 17366011 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![176,4696,-3044,-5133,-3908,-3483,884]), (1,![781,5941,-8079,4689,6604,3194,-8366]), (1,![-1136,-5025,1604,7174,6246,4038,-3204]), (1,![9902,4169,4783,425,-1443,7832,4352])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,10,11,12,13,14,15,16,17,18,19,22,24]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 22019454 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![5764,6221,-2242,-7862,-6668,-3252,4173]), (1,![1809,-5151,9619,-1757,-3677,1507,7856]), (1,![-6922,-5422,937,-3700,-4563,-9258,-891]), (1,![-3947,-2313,-1247,4625,4603,1196,-4479])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,8,9,11,12,13,14,15,19,24]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

def face13 : Ticket ledger :=
  PaidTree.finishCover rows13_0 17365887 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![5104,4205,-760,4449,-3418,-1052,3702]), (1,![-498,-5485,7151,167,1288,4965,3078]), (1,![5832,-5,5835,-221,-5935,461,8641]), (1,![6299,7226,-3771,8855,7170,8603,-1457])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,11,12,13,14,15,19,24]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

def face16 : Ticket ledger :=
  PaidTree.finishCover rows16_0 17365501 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![-903,6047,-6583,-1500,964,-1622,-5226]), (1,![-398,-4076,7114,-2665,-3991,-524,4313]), (1,![-4518,3235,1258,-9482,-7615,-9723,-761]), (1,![8865,6027,-2110,842,-5013,-1595,7314])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,12,13,14,16,19,24,25]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

def face19 : Ticket ledger :=
  PaidTree.finishCover rows19_0 50950399 (by decide +kernel)

def witness20 : List (Row 7) := [(1,![-4783,896,-4987,845,6085,717,-8942]), (1,![1715,9567,-7472,-4885,-5785,-7699,378]), (1,![-7273,-2749,4161,-8414,-5291,-6026,-688]), (1,![4611,298,1399,2145,-1219,1967,4405])]

theorem check20_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,12,13,14,15,16,19,24,25,28,29]) witness20 := by
  decide +kernel

def rows20_0 : PaidTree.Certified ledger witness20 :=
  PaidTree.certify check20_0

def face20 : Ticket ledger :=
  PaidTree.finishCover rows20_0 856289531 (by decide +kernel)

def witness21 : List (Row 7) := [(1,![974,-7141,6310,2541,997,4730,3340]), (1,![-9852,-3657,2460,-7326,-1237,-4047,-5411]), (1,![1329,-116,4922,-6234,-9606,-4512,7702]), (1,![-428,-5965,5466,988,2275,6392,-460])]

theorem check21_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,12,13,14,15,16,19,24,25,28,29]) witness21 := by
  decide +kernel

def rows21_0 : PaidTree.Certified ledger witness21 :=
  PaidTree.certify check21_0

def face21 : Ticket ledger :=
  PaidTree.finishCover rows21_0 856289533 (by decide +kernel)

def witness55 : List (Row 7) := [(1,![7190,1607,1788,2198,-1716,4512,5707]), (1,![1950,7137,-6707,2338,2171,-2255,-2132]), (1,![6055,-6523,5158,6523,2983,8630,6264]), (1,![2796,1975,5019,-6865,-9134,240,4861])]

theorem check55_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,10,12,13,14,15,16,19,22,24,28,29]) witness55 := by
  decide +kernel

def rows55_0 : PaidTree.Certified ledger witness55 :=
  PaidTree.certify check55_0

def face55 : Ticket ledger :=
  PaidTree.finishCover rows55_0 826930678 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![-6010,-2730,-260,-4047,1686,-916,-5331]), (1,![-6945,-2930,1160,-8065,-3767,-4749,-1907]), (1,![-3512,7237,-9038,3483,7106,-1667,-7202]), (1,![-1814,5619,-4109,-2536,-5697,-8591,4006])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,10,12,13,14,15,16,19,22,24,28,29]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

def face37 : Ticket ledger :=
  PaidTree.finishCover rows37_0 826930684 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![-5327,-1562,-3678,-1838,3866,-1286,-6047]), (1,![5109,7785,-2804,5695,-226,637,3511]), (1,![2890,5069,-3640,7712,9053,7774,-5351]), (1,![-6095,3353,-8083,-2165,1740,-6123,-4738])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,19,24]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

def face35 : Ticket ledger :=
  PaidTree.finishCover rows35_0 17825276 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![-3679,3796,-4192,-4465,-155,1343,-9582]), (1,![-3050,3311,3721,-7504,-9026,-7434,2669]), (1,![-6376,-8313,7000,-677,191,-3156,-525]), (1,![-6041,-2347,4423,-4825,-4296,-5741,-874])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,7,11,12,13,14,16,18,19,20,24]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

def face26 : Ticket ledger :=
  PaidTree.finishCover rows26_0 18708719 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![5217,5903,-3028,286,-4368,-2211,7391]), (1,![6241,-217,-1709,8593,7255,7224,1673]), (1,![-5231,-7056,7930,-3650,-5080,-5296,4670]), (1,![2540,-3913,5001,3568,1568,3856,4555])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,7,11,12,13,14,15,16,18,19,20,24]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

def face27 : Ticket ledger :=
  PaidTree.finishCover rows27_0 18741485 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![4,-6143,4321,4738,2722,899,5051]), (1,![-8032,-7466,5222,-2054,331,-2660,-4415]), (1,![2107,-2528,6332,774,-326,3437,4027]), (1,![5570,-330,-3734,8527,9610,8960,-6224])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,11,12,13,14,15,16,18,19,20,24]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

def face28 : Ticket ledger :=
  PaidTree.finishCover rows28_0 18741359 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![3480,4440,-7384,3256,1376,-1669,2776]), (1,![4898,-4544,452,9362,9314,7222,1720]), (1,![-7915,-6880,2262,-1187,-458,-6585,-809]), (1,![1109,-3504,6335,571,-3336,-1293,9416])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,11,12,13,14,15,16,18,19,20,24]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

def face29 : Ticket ledger :=
  PaidTree.finishCover rows29_0 18741479 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![4921,558,-4535,7459,9051,7989,-4005]), (1,![3949,4780,-2601,64,847,4463,-1929]), (1,![-3926,-8648,7398,1949,3942,1320,-2272]), (1,![-6690,1427,-4233,-6367,-1346,-3808,-8664])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,11,12,13,14,15,16,18,19,20,24]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

def face30 : Ticket ledger :=
  PaidTree.finishCover rows30_0 18741483 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![3035,5758,-4651,107,-1608,-2829,2645]), (1,![5744,6341,-5979,2712,930,-316,2191]), (1,![-6040,1764,2675,-8904,-9804,-8783,3599]), (1,![4614,-4849,5954,3652,633,3839,8674])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,12,13,14,15,16,17,18,19,24]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

def face31 : Ticket ledger :=
  PaidTree.finishCover rows31_0 17821934 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![2327,-8800,637,8982,3071,-2646,5465]), (1,![5806,4670,98,3110,4749,9279,-2531]), (1,![-2108,325,342,-3030,-2690,-2602,107]), (1,![-7511,-788,-9972,669,7795,-335,-7981])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,10,11,12,13,14,17,19,22,24]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

def face34 : Ticket ledger :=
  PaidTree.finishCover rows34_0 21659134 (by decide +kernel)

def witness40 : List (Row 7) := [(1,![-5184,3697,-4554,-5318,-5239,-8344,-661]), (1,![-7973,-3556,-2496,-2800,1379,-4603,-7880]), (1,![-2933,-7490,7310,-1022,-3412,-2906,6108]), (1,![-963,4190,4423,-7925,-7680,-849,-383])]

theorem check40_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,7,8,10,12,13,14,15,19,20,21,24]) witness40 := by
  decide +kernel

def rows40_0 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_0

def face40 : Ticket ledger :=
  PaidTree.finishCover rows40_0 20510182 (by decide +kernel)

def witness41 : List (Row 7) := [(1,![1606,7324,-3701,-4195,-2024,2861,-6150]), (1,![-7268,-218,-3560,-6387,-3379,-6309,-7359]), (1,![683,499,-8510,6419,9079,79,-2805]), (1,![-6641,-6786,-1087,613,1425,-7210,-374])]

theorem check41_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,7,8,10,11,12,13,14,15,19,21,24]) witness41 := by
  decide +kernel

def rows41_0 : PaidTree.Certified ledger witness41 :=
  PaidTree.certify check41_0

def face41 : Ticket ledger :=
  PaidTree.finishCover rows41_0 19463654 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![4341,-490,8633,-2330,-2387,5526,3262]), (1,![909,-3892,4688,1397,-1323,-368,5799]), (1,![-7740,-9037,812,546,3474,-1910,-6193]), (1,![4516,-1708,-1678,9607,8970,8103,-4167])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,8,10,11,12,13,14,15,20,22,24]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

def face42 : Ticket ledger :=
  PaidTree.finishCover rows42_0 22084974 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![-463,-5705,5855,-1077,-7700,-6352,8759]), (1,![-1001,-4031,-3677,3796,3463,-1075,102]), (1,![-9778,-1036,-6799,-5062,-1881,-7647,-3875]), (1,![-1777,7079,2438,-7667,-5016,-53,-2868])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,10,11,12,13,14,19,24,26]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

def face43 : Ticket ledger :=
  PaidTree.finishCover rows43_0 84442606 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![-4411,-2138,-7048,1198,7398,2277,-9096]), (1,![3801,-1384,6584,1169,2910,7606,-1688]), (1,![-983,-8935,-207,6008,3575,-1924,2689]), (1,![-8069,-3695,2629,-7816,-4899,-5765,-2674])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,11,12,13,14,20,24,26,27]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

def face44 : Ticket ledger :=
  PaidTree.finishCover rows44_0 219183598 (by decide +kernel)

def witness45 : List (Row 7) := [(1,![4299,1390,8252,-1497,-6029,-1271,8603]), (1,![1993,7866,-4592,-1696,668,4085,-4354]), (1,![-8713,-266,2741,-9429,-7249,-8889,-2315]), (1,![-1266,-6008,1814,2439,3262,1632,-1283])]

theorem check45_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,11,12,13,14,19,20,24,27]) witness45 := by
  decide +kernel

def rows45_0 : PaidTree.Certified ledger witness45 :=
  PaidTree.certify check45_0

def face45 : Ticket ledger :=
  PaidTree.finishCover rows45_0 152599022 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![7522,4627,-2544,5108,3132,4656,1637]), (1,![2931,3458,1744,-2111,-6284,-3258,8381]), (1,![3904,-1918,-682,6697,6639,5621,-1776]), (1,![-4423,7933,-9487,-4957,-2568,-6007,-4889])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,8,10,12,13,14,15,20,22,23,24]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 30471658 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![-7143,-7458,3994,-4707,-336,-2716,-4775]), (1,![1412,51,5438,-1735,-6706,-3942,8461]), (1,![-6849,-363,-7372,-4401,-2871,-8377,-2090]), (1,![216,-6650,329,7446,6830,2625,-1108])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,8,10,11,12,13,14,15,20,23,24]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

def face47 : Ticket ledger :=
  PaidTree.finishCover rows47_0 26279402 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![-5721,-5729,2585,-6934,-2279,-2593,-3558]), (1,![2841,7424,-4197,3449,5086,4623,-4034]), (1,![-7525,2810,-7732,-4802,-1081,-7642,-4471]), (1,![1599,2037,3987,-4116,-8231,-3672,7146])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,10,11,12,13,14,15,17,19,22,24]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 21691628 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![5501,-1300,-3571,9810,8272,3885,1841]), (1,![-1051,-8509,6626,88,-2029,-867,3959]), (1,![-8233,-4844,-5084,-1630,1400,-5567,-4171]), (1,![908,-1556,4180,-1042,5048,7290,-7970])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,10,11,12,13,14,15,17,20,22,24]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

def face49 : Ticket ledger :=
  PaidTree.finishCover rows49_0 22215916 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![7514,8426,-4381,-988,-5364,-4780,8598]), (1,![604,-2038,7794,-4037,-3454,5060,1861]), (1,![-2765,-4950,3638,1437,3527,4835,-3661]), (1,![-5960,-572,2609,-8980,-6844,-5306,-3031])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,9,12,13,15,16,28,29]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

def face50 : Ticket ledger :=
  PaidTree.finishCover rows50_0 805417727 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![-7177,3848,-8969,-5088,2581,-3975,-8763]), (1,![-4143,-8029,3597,2961,5951,2924,-3909]), (1,![-4332,-4384,2235,-3188,-2313,-3838,857]), (1,![-3542,1216,-1263,-7427,-7249,-7804,2678])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,10,12,13,15,16,19,22,28,29]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

def face22 : Ticket ledger :=
  PaidTree.finishCover rows22_0 810137082 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![9375,3348,3518,5388,-3476,2821,8280]), (1,![-272,1688,-2627,3579,7998,6618,-5188]), (1,![3228,8284,-7875,-7121,-4701,-6418,-1422]), (1,![1266,4160,-4323,-2725,-1353,-2652,-1576])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,9,12,13,15,19,28,29]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 805876731 (by decide +kernel)

def witness52 : List (Row 7) := [(1,![-1492,226,-1651,-741,-763,-2596,-1344]), (1,![1874,-2679,5186,5262,5304,9500,1644]), (1,![-707,5542,-8240,6734,6615,1587,-7676]), (1,![-9682,-7877,1567,5137,5245,686,-6046])]

theorem check52_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,8,9,12,13,15,19,28,29]) witness52 := by
  decide +kernel

def rows52_0 : PaidTree.Certified ledger witness52 :=
  PaidTree.certify check52_0

def face52 : Ticket ledger :=
  PaidTree.finishCover rows52_0 805876607 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![5454,2958,-1194,4808,3858,5401,-1911]), (1,![-6568,-3071,-573,-2438,-1187,-4824,-962]), (1,![-1216,8889,-8283,-3597,-2626,-6778,-2073]), (1,![5062,1668,5443,-7615,-8763,-1260,9545])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,10,12,13,15,16,19,22,28,29]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

def face53 : Ticket ledger :=
  PaidTree.finishCover rows53_0 810136958 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![2218,-4474,7709,-4324,-5264,471,3747]), (1,![-7535,2174,-1322,-7791,-2929,-4562,-4562]), (1,![5612,-892,5852,-179,-5094,-897,7530]), (1,![2603,-8628,2136,4533,6143,8840,-2902])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,10,12,13,19,22,28,29]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 810038782 (by decide +kernel)

def witness56 : List (Row 7) := [(1,![575,4318,1772,-7906,-9679,-8614,4261]), (1,![-9208,-2397,1820,-4723,1160,-1200,-7036]), (1,![192,-8552,9226,801,-1020,4630,5586]), (1,![-3849,-1565,2900,-3811,-1978,-1702,-1059])]

theorem check56_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,12,13,16,19,25,28,29]) witness56 := by
  decide +kernel

def rows56_0 : PaidTree.Certified ledger witness56 :=
  PaidTree.certify check56_0

def face56 : Ticket ledger :=
  PaidTree.finishCover rows56_0 839463167 (by decide +kernel)

def witness58 : List (Row 7) := [(1,![3659,2937,-3982,5448,3966,1890,1122]), (1,![8229,3766,-209,4361,-289,-5789,6772]), (1,![4016,6588,-629,-7157,-8827,-7523,1369]), (1,![-1654,5811,-9148,-225,2501,-1275,-7141])]

theorem check58_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,9,12,13,16,19,22,28,29]) witness58 := by
  decide +kernel

def rows58_0 : PaidTree.Certified ledger witness58 :=
  PaidTree.certify check58_0

def face58 : Ticket ledger :=
  PaidTree.finishCover rows58_0 810103807 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint534
