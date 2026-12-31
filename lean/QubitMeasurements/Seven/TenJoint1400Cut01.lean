import QubitMeasurements.Seven.TenJoint1400Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1400
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness91 : List (Row 7) := [(1,![3548,8566,-5841,265,-4081,-1493,-4638]), (1,![3199,4857,4411,2773,-7097,-4193,5364]), (1,![4532,938,-3539,-7492,5701,7443,-3669]), (1,![7525,1458,5821,-6007,671,4977,6019])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,9,10,12,15,17,18,19,20,22,23,24,26,29,31,32]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

theorem check91_1 :
    Thirteen.Loss.Test (select ledger ![33,34,35,40,41,42,43,45]) witness91 := by
  decide +kernel

def rows91_1 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_1

def face91 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows91_0 rows91_1) 51744253843180 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![3279,5701,-7180,-3486,-791,-1473,-2980]), (1,![2797,-4198,1441,-7256,7082,9360,-469]), (1,![-8975,-7059,-3609,2200,5279,-1124,-8196]), (1,![920,-168,-5774,-5508,4618,2989,-4868])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,7,9,10,12,14,15,17,18,19,20,22,24,26,27,29,31]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

theorem check106_1 :
    Thirteen.Loss.Test (select ledger ![32,34,36,38,40,42,43,45]) witness106 := by
  decide +kernel

def rows106_1 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_1

def face106 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows106_0 rows106_1) 49846004143822 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![-3563,-1932,3827,5091,-3009,-3971,2929]), (1,![-6154,2658,-7167,6843,-3848,-6339,-7203]), (1,![-1093,-3434,-3776,-4417,7430,6273,-6228]), (1,![6944,8797,-4440,-2778,-4573,-2165,852])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,9,10,12,14,15,20,24,29,33,45]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

def face93 : Ticket ledger :=
  PaidTree.finishCover rows93_0 35193516775165 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![-4839,-2069,6341,8489,-5783,-7799,5571]), (1,![-7946,-8643,-2166,279,7237,1417,-4441]), (1,![3496,-2229,3777,-4930,3264,5381,3829]), (1,![1099,-4003,6389,-1878,1871,2862,5879])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![2,6,7,9,10,12,14,15,18,24,33,34,41,45]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 37409182242500 (by decide +kernel)

def witness95 : List (Row 7) := [(1,![-5229,-8997,86,-1911,8054,4451,-2615]), (1,![1369,-2374,9658,1494,-2614,-743,9451]), (1,![7612,571,266,-9326,5317,8785,1388]), (1,![3581,3615,-2573,-2667,-149,1564,-1377])]

theorem check95_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,9,10,12,14,15,18,19,20,24,29,32,33,40,41,42]) witness95 := by
  decide +kernel

def rows95_0 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_0

theorem check95_1 :
    Thirteen.Loss.Test (select ledger ![43,45]) witness95 := by
  decide +kernel

def rows95_1 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_1

def face95 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows95_0 rows95_1) 51690486945516 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![7355,1957,6517,1969,-6755,-750,9544]), (1,![-1917,8455,-6659,5067,-7324,-9462,-1027]), (1,![-5824,-4967,3101,8219,-647,-2889,1236]), (1,![-2877,-29,-1883,1695,541,-1242,-2512])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,8,9,10,11,12,14,15,16,19,20,21,24,29,33,45]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

def face98 : Ticket ledger :=
  PaidTree.finishCover rows98_0 35193519464333 (by decide +kernel)

def witness99 : List (Row 7) := [(1,![-1006,-7633,6199,3773,-404,492,5097]), (1,![-2418,-4370,-4156,-7701,9471,5705,-6289]), (1,![5634,-505,6399,646,-3171,3447,5863]), (1,![7834,4728,1829,-5101,-247,7437,257])]

theorem check99_0 :
    Thirteen.Loss.Test (select ledger ![1,3,7,8,9,10,11,12,13,14,15,16,18,20,24,33]) witness99 := by
  decide +kernel

def rows99_0 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_0

def face99 : Ticket ledger :=
  PaidTree.finishCover rows99_0 8608153482 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![-1294,4998,364,8869,-7911,-7691,1423]), (1,![-7729,-3313,-4902,3816,2164,-5245,-3248]), (1,![-5554,-6999,-653,1272,2876,-2896,696]), (1,![2779,-3877,8683,2267,-4943,-2219,9323])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,7,8,9,10,11,12,13,15,17,19,22,24,31,32,33,34,38]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

def face102 : Ticket ledger :=
  PaidTree.finishCover rows102_0 307111837582 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![-5643,-8551,3349,3964,2061,-2002,2297]), (1,![7619,-1993,6889,-4685,1050,8052,4697]), (1,![2939,4210,4676,7648,-9600,-5574,7442]), (1,![1205,-2273,4409,1956,-1571,245,4155])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,7,8,9,10,11,12,14,15,19,24,33]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

def face97 : Ticket ledger :=
  PaidTree.finishCover rows97_0 8607293326 (by decide +kernel)

def witness103 : List (Row 7) := [(1,![-2544,3022,-8270,-3077,5763,2048,-8811]), (1,![-5920,-5607,785,6706,-1494,-6525,2189]), (1,![2121,7338,469,5128,-7787,-4544,1154]), (1,![-7346,-2360,-5544,4387,1975,-5705,-4028])]

theorem check103_0 :
    Thirteen.Loss.Test (select ledger ![1,3,6,7,8,9,10,11,12,13,15,16,18,22,24,31,32,33,34,38]) witness103 := by
  decide +kernel

def rows103_0 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_0

def face103 : Ticket ledger :=
  PaidTree.finishCover rows103_0 307111509962 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![-4162,-2054,70,3765,-1168,-3869,96]), (1,![6386,3952,7967,-490,-5239,358,8010]), (1,![6471,4963,-5428,-7066,3399,7133,-5326]), (1,![58,-7450,2652,-5969,7721,5831,2727])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,9,12,15,17,18,19,22,23,24,26,31,33,38,44]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

def face109 : Ticket ledger :=
  PaidTree.finishCover rows109_0 17877898793710 (by decide +kernel)

def witness105 : List (Row 7) := [(1,![5121,7842,-3447,-2301,-2238,2211,-3248]), (1,![5472,904,5948,-4251,-335,4022,6098]), (1,![6603,4602,5137,-2706,-3088,2989,5034]), (1,![-468,4059,5132,8324,-9237,-8365,5186])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,7,9,12,13,15,17,19,22,24,27,31,38]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

def face105 : Ticket ledger :=
  PaidTree.finishCover rows105_0 277181280974 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![164,6144,-3379,1055,-3884,-3953,-689]), (1,![-1033,5869,-6015,-516,-1492,-3883,-3590]), (1,![4877,2197,-4438,-9830,7806,7408,-5824]), (1,![-8666,-4791,-5717,1406,4663,-3795,-7260])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,7,8,9,10,12,13,14,15,18,24,33]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

def face107 : Ticket ledger :=
  PaidTree.finishCover rows107_0 8607037410 (by decide +kernel)

def witness110 : List (Row 7) := [(1,![-4161,6344,-7105,4456,-1979,-6447,-7916]), (1,![6437,5366,-428,-4996,-227,5763,429]), (1,![3921,4374,7013,5744,-9799,-3961,5858]), (1,![-5085,-3437,360,4709,-3,-3084,-1679])]

theorem check110_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,8,9,10,11,12,13,15,17,19,20,21,22,23,32,33,34]) witness110 := by
  decide +kernel

def rows110_0 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_0

theorem check110_1 :
    Thirteen.Loss.Test (select ledger ![38]) witness110 := by
  decide +kernel

def rows110_1 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_1

def face110 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows110_0 rows110_1) 304959110942 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![2755,493,1660,-1139,-360,3439,1487]), (1,![-5363,-5359,4870,7899,-1747,-2516,106]), (1,![3656,-7181,5443,-5203,4598,9016,6244]), (1,![-7090,-4410,-6624,-3036,8698,729,-7666])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,8,9,10,11,12,14,15,19,20,23,33]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

def face111 : Ticket ledger :=
  PaidTree.finishCover rows111_0 8599953182 (by decide +kernel)

def witness112 : List (Row 7) := [(1,![4568,584,330,-5460,618,1911,4323]), (1,![7897,7543,1376,-1719,-6601,-141,4826]), (1,![-527,1596,-7164,-7840,7091,2847,-5162]), (1,![-4058,6340,-6831,2399,-2396,-9392,-5599])]

theorem check112_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,8,9,10,11,12,13,14,15,21,23,33,34]) witness112 := by
  decide +kernel

def rows112_0 : PaidTree.Certified ledger witness112 :=
  PaidTree.certify check112_0

def face112 : Ticket ledger :=
  PaidTree.finishCover rows112_0 25780354842 (by decide +kernel)

def witness113 : List (Row 7) := [(1,![-4039,-7419,5555,5327,118,-515,2548]), (1,![1457,2235,-4867,-5882,3611,322,-1673]), (1,![8837,530,6665,-3930,-2103,7740,9228]), (1,![1853,6297,1009,4643,-9083,-6301,2352])]

theorem check113_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,9,10,12,13,14,15,20,22,23,32,33,34,35,46]) witness113 := by
  decide +kernel

def rows113_0 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_0

def face113 : Ticket ledger :=
  PaidTree.finishCover rows113_0 70433182381914 (by decide +kernel)

def witness114 : List (Row 7) := [(1,![1609,4454,3101,5027,-7648,-4302,1963]), (1,![-548,6984,-8261,-2018,2564,317,-7960]), (1,![9643,5472,4543,-5939,-3401,6944,5724]), (1,![-2025,1191,1221,5946,-4832,-5758,-4])]

theorem check114_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,9,10,11,12,13,15,18,32,33,38,46]) witness114 := by
  decide +kernel

def rows114_0 : PaidTree.Certified ledger witness114 :=
  PaidTree.certify check114_0

def face114 : Ticket ledger :=
  PaidTree.finishCover rows114_0 70656507297626 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![6782,-1110,8835,-3137,-2321,5035,9173]), (1,![-120,-102,-4207,-4413,5107,3032,-3864]), (1,![6019,3474,-1649,-8309,3461,7172,-734]), (1,![4213,9310,-1227,1278,-7519,-3741,603])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,8,9,10,11,12,13,15,23,32,33,38]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

def face115 : Ticket ledger :=
  PaidTree.finishCover rows115_0 287771246424 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![5471,-136,-135,-9606,5826,8967,289]), (1,![-2406,-7325,2883,-1786,5374,4010,1266]), (1,![7874,6602,6569,-2107,-5959,864,7964]), (1,![-1505,1646,-6964,-267,1283,-1655,-5904])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,8,9,10,11,12,13,15,20,22,23,32,36,38]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

def face116 : Ticket ledger :=
  PaidTree.finishCover rows116_0 347906031452 (by decide +kernel)

def witness117 : List (Row 7) := [(1,![8263,1305,1056,-8770,3976,8296,3199]), (1,![-1638,842,1205,3804,-3898,-4590,1457]), (1,![5014,6873,4990,2915,-8279,-1988,5277]), (1,![1970,-7094,8515,310,-657,2479,7731])]

theorem check117_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,8,9,10,11,12,15,17,19,23,32,33,35,38]) witness117 := by
  decide +kernel

def rows117_0 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_0

def face117 : Ticket ledger :=
  PaidTree.finishCover rows117_0 322131631926 (by decide +kernel)

def witness118 : List (Row 7) := [(1,![-2395,-6688,5764,3752,-242,649,3237]), (1,![7629,6399,1514,-3371,-3786,1912,5729]), (1,![-1115,1376,5076,7626,-8832,-4924,4461]), (1,![5900,-3522,6220,-4048,2755,8465,6065])]

theorem check118_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,9,10,12,13,14,15,18,20,22,23,32,33,34,38,46]) witness118 := by
  decide +kernel

def rows118_0 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_0

def face118 : Ticket ledger :=
  PaidTree.finishCover rows118_0 70673700812658 (by decide +kernel)

def witness119 : List (Row 7) := [(1,![-3213,3892,-9489,-1474,3982,-1613,-9207]), (1,![1056,-342,2692,897,-1593,814,2025]), (1,![5445,8962,1629,1201,-7890,-1762,2332]), (1,![-7674,-2095,-175,9775,-4397,-9675,-2380])]

theorem check119_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,8,9,10,11,12,13,15,18,23,33,38]) witness119 := by
  decide +kernel

def rows119_0 : PaidTree.Certified ledger witness119 :=
  PaidTree.certify check119_0

def face119 : Ticket ledger :=
  PaidTree.finishCover rows119_0 283476541266 (by decide +kernel)

def witness126 : List (Row 7) := [(1,![2356,2992,5582,3782,-7401,-3732,5826]), (1,![-7568,2102,-4294,8928,-4833,-9173,-4325]), (1,![4614,9229,-3726,-2411,-1757,1362,-2953]), (1,![3983,1196,6042,393,-4332,-228,6213])]

theorem check126_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,8,9,10,11,12,13,15,19,20,22,23,32,33,36,38]) witness126 := by
  decide +kernel

def rows126_0 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_0

def face126 : Ticket ledger :=
  PaidTree.finishCover rows126_0 356496490292 (by decide +kernel)

def witness121 : List (Row 7) := [(1,![1661,-2279,687,-4343,3360,3087,1579]), (1,![6361,4277,4631,2560,-8316,-2370,7621]), (1,![-7531,-595,-1159,8589,-2037,-5000,-4992]), (1,![-150,8725,-8758,-882,-3920,-7735,-3804])]

theorem check121_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,8,9,10,11,12,14,15,20,23,33]) witness121 := by
  decide +kernel

def rows121_0 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_0

def face121 : Ticket ledger :=
  PaidTree.finishCover rows121_0 8599428893 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![1129,2152,-6083,-7210,5408,2216,-4751]), (1,![-5224,-2,-6171,-2,3449,-2944,-7419]), (1,![7392,8523,-1799,-4123,-5139,-611,3396]), (1,![-4096,4766,-4654,5567,-5695,-9275,-3293])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,8,9,10,12,13,14,15,18,21,23,33,34]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

def face122 : Ticket ledger :=
  PaidTree.finishCover rows122_0 25780615000 (by decide +kernel)

def witness123 : List (Row 7) := [(1,![1548,7145,-2980,2380,-7986,-6939,1540]), (1,![2546,-210,6291,4068,-5638,-142,6663]), (1,![-1027,5835,-7112,-622,-2095,-5090,-4592]), (1,![9489,3852,968,-8797,167,5090,5668])]

theorem check123_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,8,9,10,12,13,14,15,21,23,33]) witness123 := by
  decide +kernel

def rows123_0 : PaidTree.Certified ledger witness123 :=
  PaidTree.certify check123_0

def face123 : Ticket ledger :=
  PaidTree.finishCover rows123_0 8600483673 (by decide +kernel)

def witness131 : List (Row 7) := [(1,![8467,5827,1864,-6059,-1643,2965,4318]), (1,![-3173,1751,724,7138,-7152,-7649,1666]), (1,![-2082,-7628,3944,-2240,6792,5022,1214]), (1,![-3726,2185,-8968,2702,-63,-2731,-8780])]

theorem check131_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,8,9,10,12,15,18,20,21,23,33]) witness131 := by
  decide +kernel

def rows131_0 : PaidTree.Certified ledger witness131 :=
  PaidTree.certify check131_0

def face131 : Ticket ledger :=
  PaidTree.finishCover rows131_0 8601769853 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![3684,7465,-2044,-230,-7137,-4846,3713]), (1,![-680,1984,1563,4618,-6515,-4710,3182]), (1,![-7965,2746,-7938,5089,-1597,-7244,-8596]), (1,![-4745,-5726,5509,7259,-2012,-1352,1476])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,9,10,12,13,14,15,18,21,23,33]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

def face128 : Ticket ledger :=
  PaidTree.finishCover rows128_0 8600745841 (by decide +kernel)

def witness129 : List (Row 7) := [(1,![2396,-455,2046,-2930,1596,2922,2080]), (1,![-208,6525,57,6844,-9703,-7325,434]), (1,![9705,6212,3590,-6567,-1251,6134,3816]), (1,![118,4314,-9105,-1195,1313,406,-8994])]

theorem check129_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,9,10,12,15,18,20,22,23,33]) witness129 := by
  decide +kernel

def rows129_0 : PaidTree.Certified ledger witness129 :=
  PaidTree.certify check129_0

def face129 : Ticket ledger :=
  PaidTree.finishCover rows129_0 8603866996 (by decide +kernel)

def witness132 : List (Row 7) := [(1,![3363,-4164,7095,721,-2312,765,7076]), (1,![1791,-607,-4747,-9247,7151,6513,-1785]), (1,![-1208,-7825,4352,-525,4486,7542,834]), (1,![9165,4587,2856,-3697,-4834,309,6784])]

theorem check132_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,7,9,10,11,12,13,14,15,33,34,38]) witness132 := by
  decide +kernel

def rows132_0 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_0

def face132 : Ticket ledger :=
  PaidTree.finishCover rows132_0 300647775898 (by decide +kernel)

def witness137 : List (Row 7) := [(1,![-3923,-2970,-4277,278,3335,1794,-6189]), (1,![1673,7163,-6474,180,-2585,-2776,-3796]), (1,![-8379,-1001,-744,9176,-4593,-8548,-2862]), (1,![-3403,-6233,-6263,-3960,7816,3999,-6251])]

theorem check137_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,9,11,12,15,22,23,26,30,38]) witness137 := by
  decide +kernel

def rows137_0 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_0

def face137 : Ticket ledger :=
  PaidTree.finishCover rows137_0 276031380154 (by decide +kernel)

def witness139 : List (Row 7) := [(1,![-3999,-5464,-5612,-5115,9320,6539,-5010]), (1,![6676,-3665,7585,-5169,-648,4138,8530]), (1,![3179,620,-1824,-5838,3401,5671,-472]), (1,![-5415,-7504,2760,3608,1062,-2817,1374])]

theorem check139_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,7,9,10,11,12,13,15,17,19,22,28,33,38]) witness139 := by
  decide +kernel

def rows139_0 : PaidTree.Certified ledger witness139 :=
  PaidTree.certify check139_0

def face139 : Ticket ledger :=
  PaidTree.finishCover rows139_0 283741175454 (by decide +kernel)

def witness141 : List (Row 7) := [(1,![-5784,-9364,-1125,-255,6873,3858,-4599]), (1,![6193,-2403,8465,-6419,2910,6078,6918]), (1,![-2958,845,4349,7153,-6611,-6766,4437]), (1,![4407,2410,2853,-2746,-756,1540,3359])]

theorem check141_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,9,10,11,12,15,22,23,29,30,32,38]) witness141 := by
  decide +kernel

def rows141_0 : PaidTree.Certified ledger witness141 :=
  PaidTree.certify check141_0

def face141 : Ticket ledger :=
  PaidTree.finishCover rows141_0 280796110524 (by decide +kernel)

def witness142 : List (Row 7) := [(1,![2313,189,9497,2778,-4971,-1634,9061]), (1,![5938,1567,974,-5524,1883,4479,2917]), (1,![5378,-1056,-416,-7854,5556,7067,1126]), (1,![5518,9817,-2942,-251,-6392,-5226,2846])]

theorem check142_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,7,9,10,12,14,15,19,22,32,38]) witness142 := by
  decide +kernel

def rows142_0 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_0

def face142 : Ticket ledger :=
  PaidTree.finishCover rows142_0 279177647804 (by decide +kernel)

def witness143 : List (Row 7) := [(1,![9107,1899,2882,-9063,3261,8439,2892]), (1,![729,-4593,7135,1309,-2524,-1494,6852]), (1,![3937,3620,6112,2361,-7275,-3410,6583]), (1,![-1007,-7885,1846,-3248,5481,3860,1151])]

theorem check143_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,9,10,12,13,15,19,20,22,28,33]) witness143 := by
  decide +kernel

def rows143_0 : PaidTree.Certified ledger witness143 :=
  PaidTree.certify check143_0

def face143 : Ticket ledger :=
  PaidTree.finishCover rows143_0 8864183988 (by decide +kernel)

def witness145 : List (Row 7) := [(1,![7488,1668,118,-7851,621,2315,4410]), (1,![-6230,-3858,-4404,-2156,8009,4829,-7912]), (1,![523,7018,-8114,-2167,-1499,-3750,-3858]), (1,![-2196,5750,-3838,5385,-5762,-7566,-1746])]

theorem check145_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,7,9,10,11,12,14,15,18,20,33]) witness145 := by
  decide +kernel

def rows145_0 : PaidTree.Certified ledger witness145 :=
  PaidTree.certify check145_0

def face145 : Ticket ledger :=
  PaidTree.finishCover rows145_0 8591302301 (by decide +kernel)

def witness147 : List (Row 7) := [(1,![-6939,-4571,-5077,2305,3759,292,-8696]), (1,![-3369,-7069,8508,3591,1239,2096,3466]), (1,![-2481,3746,1002,7428,-9162,-9543,2301]), (1,![5859,3885,-903,-5157,608,2107,2657])]

theorem check147_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,9,10,12,13,14,15,29,38,40]) witness147 := by
  decide +kernel

def rows147_0 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_0

def face147 : Ticket ledger :=
  PaidTree.finishCover rows147_0 1374926468856 (by decide +kernel)

def witness150 : List (Row 7) := [(1,![3045,7623,-8543,-1279,-2479,-1295,-6033]), (1,![7393,2765,3687,-6838,1056,4313,5464]), (1,![744,-3240,-3546,-6029,9425,8880,-4924]), (1,![-5957,-4872,-911,3904,1973,-923,-3080])]

theorem check150_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,9,10,12,13,15,19,20,29,33,47]) witness150 := by
  decide +kernel

def rows150_0 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_0

def face150 : Ticket ledger :=
  PaidTree.finishCover rows150_0 140746616780536 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![-1435,3682,-6684,1904,-1691,-2409,-5949]), (1,![3362,-3394,4776,-5238,4326,5619,4453]), (1,![-4062,-6351,-3326,-2802,8720,6730,-6662]), (1,![-8373,-5879,4629,7814,-1538,-4160,605])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,10,12,14,15,19,20,29,33,47]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

def face151 : Ticket ledger :=
  PaidTree.finishCover rows151_0 140746616788216 (by decide +kernel)

def witness154 : List (Row 7) := [(1,![-2654,-1105,5875,7448,-5140,-5154,4444]), (1,![3455,-7281,7910,-5797,5357,7448,5548]), (1,![2938,-64,718,-3109,1010,1915,1612]), (1,![8507,6763,1546,-1112,-6621,-3777,6845])]

theorem check154_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,7,9,10,11,12,14,15,21,22,29,30,33,34,38]) witness154 := by
  decide +kernel

def rows154_0 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_0

def face154 : Ticket ledger :=
  PaidTree.finishCover rows154_0 302264671897 (by decide +kernel)

def witness158 : List (Row 7) := [(1,![6480,-3346,9064,387,-798,7104,6531]), (1,![-7415,-7190,4019,9474,997,-13,-3955]), (1,![1711,5840,-603,3115,-9697,-6676,6420]), (1,![277,-1726,1146,-610,2076,2225,-686])]

theorem check158_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,8,9,10,12,13,14,15,48,49]) witness158 := by
  decide +kernel

def rows158_0 : PaidTree.Certified ledger witness158 :=
  PaidTree.certify check158_0

def face158 : Ticket ledger :=
  PaidTree.finishCover rows158_0 844424930195417 (by decide +kernel)

def witness159 : List (Row 7) := [(1,![9135,1448,4141,-5611,-541,4692,7629]), (1,![2260,5343,-6615,-7200,5116,1940,-5979]), (1,![-3271,-3682,2210,4063,-32,-429,-555]), (1,![847,-7468,5848,-401,8574,8603,-2391])]

theorem check159_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,9,10,12,13,14,15,33,48,49]) witness159 := by
  decide +kernel

def rows159_0 : PaidTree.Certified ledger witness159 :=
  PaidTree.certify check159_0

def face159 : Ticket ledger :=
  PaidTree.finishCover rows159_0 844433520130033 (by decide +kernel)

def witness160 : List (Row 7) := [(1,![2031,-2830,1723,-2441,4405,5893,-1918]), (1,![-3633,-6175,-1336,-1527,8345,4432,-7585]), (1,![8402,1357,6139,-1851,-2283,6277,6068]), (1,![-3473,-7211,7585,9395,-2393,2494,-1398])]

theorem check160_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,8,9,10,12,13,14,15,48,49]) witness160 := by
  decide +kernel

def rows160_0 : PaidTree.Certified ledger witness160 :=
  PaidTree.certify check160_0

def face160 : Ticket ledger :=
  PaidTree.finishCover rows160_0 844424930195418 (by decide +kernel)

def witness161 : List (Row 7) := [(1,![7910,-2073,7016,-2888,671,7517,5832]), (1,![-5011,-9366,6001,7381,-66,1876,-2543]), (1,![1964,-1542,-2273,-5932,8332,6136,-4807]), (1,![2907,2362,3095,1402,-5487,-1517,6032])]

theorem check161_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,9,10,12,13,14,15,48,49]) witness161 := by
  decide +kernel

def rows161_0 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_0

def face161 : Ticket ledger :=
  PaidTree.finishCover rows161_0 844424930195442 (by decide +kernel)

def witness162 : List (Row 7) := [(1,![-4674,-9209,6046,6527,4469,2888,391]), (1,![6367,1361,5637,-766,-6941,-164,9567]), (1,![744,3393,-3624,-2942,442,-237,-2880]), (1,![6086,-1343,4304,-6938,5625,9568,14])]

theorem check162_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,8,9,10,12,13,15,33,48,49]) witness162 := by
  decide +kernel

def rows162_0 : PaidTree.Certified ledger witness162 :=
  PaidTree.certify check162_0

def face162 : Ticket ledger :=
  PaidTree.finishCover rows162_0 844433520113625 (by decide +kernel)

def witness163 : List (Row 7) := [(1,![4472,-3982,7021,1571,-2922,3140,6123]), (1,![-4945,-8679,5846,8118,-1184,881,-1781]), (1,![544,-2781,-1047,-3783,9334,7249,-6200]), (1,![7432,-1030,3926,-4159,1706,6066,4568])]

theorem check163_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,9,10,12,13,14,33,48,49]) witness163 := by
  decide +kernel

def rows163_0 : PaidTree.Certified ledger witness163 :=
  PaidTree.certify check163_0

def face163 : Ticket ledger :=
  PaidTree.finishCover rows163_0 844433520097266 (by decide +kernel)

def witness164 : List (Row 7) := [(1,![1712,-4559,801,-5249,9261,7986,-4413]), (1,![4052,-3927,8228,2086,-2441,3789,7315]), (1,![8074,4588,1784,-4631,-1356,4290,3775]), (1,![-3929,-6536,5334,6829,-2534,-1855,3570])]

theorem check164_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,7,8,9,10,12,13,14,15,33,48,49]) witness164 := by
  decide +kernel

def rows164_0 : PaidTree.Certified ledger witness164 :=
  PaidTree.certify check164_0

def face164 : Ticket ledger :=
  PaidTree.finishCover rows164_0 844433520130018 (by decide +kernel)

def witness165 : List (Row 7) := [(1,![-6984,-8344,842,2828,6005,-139,-2575]), (1,![-5688,-51,-6648,-1631,4007,-3683,-6315]), (1,![2160,-4868,6621,1289,1780,5964,2517]), (1,![-3767,-2579,3353,9363,-6685,-7129,6866])]

theorem check165_0 :
    Thirteen.Loss.Test (select ledger ![1,3,6,7,8,9,10,12,13,14,15,33,48,49]) witness165 := by
  decide +kernel

def rows165_0 : PaidTree.Certified ledger witness165 :=
  PaidTree.certify check165_0

def face165 : Ticket ledger :=
  PaidTree.finishCover rows165_0 844433520129994 (by decide +kernel)

def witness166 : List (Row 7) := [(1,![9658,2303,4004,-6422,-812,6595,4524]), (1,![2028,6003,-1734,2599,-9265,-6879,5422]), (1,![871,7636,-8810,-6902,8,-2543,-5761]), (1,![1356,578,1822,2085,-3671,-1641,4114])]

theorem check166_0 :
    Thirteen.Loss.Test (select ledger ![0,3,6,7,8,9,10,12,13,14,15,33,48,49]) witness166 := by
  decide +kernel

def rows166_0 : PaidTree.Certified ledger witness166 :=
  PaidTree.certify check166_0

def face166 : Ticket ledger :=
  PaidTree.finishCover rows166_0 844433520129993 (by decide +kernel)

def witness167 : List (Row 7) := [(1,![-6248,-5655,2734,6844,390,-1903,-2534]), (1,![7260,3220,5526,808,-7743,3032,7962]), (1,![1462,-7430,6863,84,3224,8539,5358]), (1,![-2468,-1555,3855,7244,-5430,-3775,1206])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,9,10,12,13,14,15,33,48,49]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

def face167 : Ticket ledger :=
  PaidTree.finishCover rows167_0 844433520129882 (by decide +kernel)

def witness168 : List (Row 7) := [(1,![956,6277,-9069,-7357,5618,-269,-6300]), (1,![-1907,6456,-3063,3535,-7987,-8492,265]), (1,![4320,1933,494,-3383,395,2696,2715]), (1,![8762,3893,2848,-4680,-2112,4530,7270])]

theorem check168_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,9,10,12,13,14,15,33,48,49]) witness168 := by
  decide +kernel

def rows168_0 : PaidTree.Certified ledger witness168 :=
  PaidTree.certify check168_0

def face168 : Ticket ledger :=
  PaidTree.finishCover rows168_0 844433520129906 (by decide +kernel)

def witness169 : List (Row 7) := [(1,![-838,7010,-9232,-4778,-274,-5426,-5615]), (1,![-8696,-6249,200,5895,4796,-1108,-6171]), (1,![-2797,-1605,-2806,-2389,5921,1453,-5371]), (1,![-3978,3035,-2615,6057,-6469,-8198,-1234])]

theorem check169_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,8,9,10,12,13,14,15,33,48,49]) witness169 := by
  decide +kernel

def rows169_0 : PaidTree.Certified ledger witness169 :=
  PaidTree.certify check169_0

def face169 : Ticket ledger :=
  PaidTree.finishCover rows169_0 844433520129881 (by decide +kernel)

def witness170 : List (Row 7) := [(1,![-3399,-4858,-3001,-4386,9821,9654,-4627]), (1,![-850,-7227,8611,4065,-1479,691,5553]), (1,![1881,-2741,3989,-219,-413,2046,3766]), (1,![9174,4078,-950,-8011,-1083,1457,5792])]

theorem check170_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,9,10,12,13,14,15,33,48,49]) witness170 := by
  decide +kernel

def rows170_0 : PaidTree.Certified ledger witness170 :=
  PaidTree.certify check170_0

def face170 : Ticket ledger :=
  PaidTree.finishCover rows170_0 844433520129754 (by decide +kernel)

def witness149 : List (Row 7) := [(1,![-681,-6536,5876,1717,877,2443,2790]), (1,![6763,1663,5946,-487,-6531,-2571,9561]), (1,![179,-6705,4018,-1254,4530,5870,850]), (1,![7331,3088,-3735,-9758,6003,7277,-247])]

theorem check149_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,9,10,12,13,14,15,33,48,49]) witness149 := by
  decide +kernel

def rows149_0 : PaidTree.Certified ledger witness149 :=
  PaidTree.certify check149_0

def face149 : Ticket ledger :=
  PaidTree.finishCover rows149_0 844433520129778 (by decide +kernel)

def witness171 : List (Row 7) := [(1,![-3238,2975,-7741,-2926,4715,1405,-8214]), (1,![4746,9461,-6047,-2865,-7309,-7670,2021]), (1,![-8075,-872,-639,8914,-2409,-5203,-3973]), (1,![-1328,-925,-1753,-1938,4303,3480,-3555])]

theorem check171_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,6,7,9,10,12,13,14,15,33,48,49]) witness171 := by
  decide +kernel

def rows171_0 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_0

def face171 : Ticket ledger :=
  PaidTree.finishCover rows171_0 844433520129753 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1400
