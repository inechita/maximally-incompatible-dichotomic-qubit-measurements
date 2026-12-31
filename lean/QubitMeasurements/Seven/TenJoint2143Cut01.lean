import QubitMeasurements.Seven.TenJoint2143Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2143
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness76 : List (Row 7) := [(1,![-451,7467,-6655,796,2189,-6605,6296]), (1,![-3154,-749,-4755,7848,-4509,-6884,2295]), (1,![-1531,5638,-5334,1987,5959,2835,-2248]), (1,![9350,3439,2133,5808,-6271,947,7068])]

theorem check76_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,7,9,11,12,13,14,15,34,35,36,37,40,41]) witness76 := by
  decide +kernel

def rows76_0 : PaidTree.Certified ledger witness76 :=
  PaidTree.certify check76_0

def face76 : Ticket ledger :=
  PaidTree.finishCover rows76_0 3556232985304 (by decide +kernel)

def witness74 : List (Row 7) := [(1,![295,-108,-1879,3208,-8996,-6258,6353]), (1,![8193,-2120,7267,679,-1585,6818,-1360]), (1,![5669,9565,-5685,441,4010,-2735,7135]), (1,![-776,-1988,3360,-9434,673,-2613,2614])]

theorem check74_0 :
    Thirteen.Loss.Test (select ledger ![6,7,9,11,12,13,14,15,17,34,35,36,37,40,41]) witness74 := by
  decide +kernel

def rows74_0 : PaidTree.Certified ledger witness74 :=
  PaidTree.certify check74_0

def face74 : Ticket ledger :=
  PaidTree.finishCover rows74_0 3556233116352 (by decide +kernel)

def witness67 : List (Row 7) := [(1,![4648,8730,-5448,3273,-1040,-3350,8166]), (1,![-5026,-1765,-283,-4219,4539,-3385,-1211]), (1,![7216,-4320,8284,-298,-7342,5642,-120]), (1,![1002,-1403,-1257,8447,-4935,6741,-5637])]

theorem check67_0 :
    Thirteen.Loss.Test (select ledger ![3,5,7,9,11,12,13,14,15,34,35,36,37,40,41]) witness67 := by
  decide +kernel

def rows67_0 : PaidTree.Certified ledger witness67 :=
  PaidTree.certify check67_0

def face67 : Ticket ledger :=
  PaidTree.finishCover rows67_0 3556232985256 (by decide +kernel)

def witness75 : List (Row 7) := [(1,![-4582,-2968,-2161,712,-7874,-6646,2336]), (1,![-5203,5851,-8989,1471,5112,-5048,1344]), (1,![898,79,-2144,9687,-3237,4921,-5354]), (1,![7148,7544,-3146,1856,-1160,-2469,8002])]

theorem check75_0 :
    Thirteen.Loss.Test (select ledger ![5,7,9,11,12,13,14,15,17,34,35,36,37,40,41]) witness75 := by
  decide +kernel

def rows75_0 : PaidTree.Certified ledger witness75 :=
  PaidTree.certify check75_0

def face75 : Ticket ledger :=
  PaidTree.finishCover rows75_0 3556233116320 (by decide +kernel)

def witness77 : List (Row 7) := [(1,![7588,6148,-3991,6402,-431,2137,1679]), (1,![-3999,-5235,-442,7239,-5945,1258,-4093]), (1,![1958,-5077,7800,-788,1969,8524,-6549]), (1,![-4749,2991,-4793,2436,7780,4598,-6123])]

theorem check77_0 :
    Thirteen.Loss.Test (select ledger ![5,6,9,11,12,13,14,15,17,34,35,36,40,41]) witness77 := by
  decide +kernel

def rows77_0 : PaidTree.Certified ledger witness77 :=
  PaidTree.certify check77_0

def face77 : Ticket ledger :=
  PaidTree.finishCover rows77_0 3418794162784 (by decide +kernel)

def witness79 : List (Row 7) := [(1,![-3775,1361,-3921,3810,6288,1794,-4589]), (1,![-2974,6849,-8223,-2231,1453,-9524,6868]), (1,![8696,6313,-823,7372,-5789,1492,4927]), (1,![-1113,3368,-4037,5112,4980,1950,-2732])]

theorem check79_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,7,9,11,12,13,14,34,35,36,41,46]) witness79 := by
  decide +kernel

def rows79_0 : PaidTree.Certified ledger witness79 :=
  PaidTree.certify check79_0

def face79 : Ticket ledger :=
  PaidTree.finishCover rows79_0 72688026548968 (by decide +kernel)

def witness80 : List (Row 7) := [(1,![-6329,4849,-7859,-2121,3406,-6160,1790]), (1,![-7099,-943,-2955,372,7192,2816,-6039]), (1,![-1389,892,768,-9165,6036,265,-441]), (1,![2752,8646,-5374,-3366,-468,-7348,7753])]

theorem check80_0 :
    Thirteen.Loss.Test (select ledger ![3,5,6,7,9,11,12,13,14,17,35,36,41,48]) witness80 := by
  decide +kernel

def rows80_0 : PaidTree.Certified ledger witness80 :=
  PaidTree.certify check80_0

def face80 : Ticket ledger :=
  PaidTree.finishCover rows80_0 283777079343848 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![-2372,-5242,-685,3295,-5517,-5213,2294]), (1,![956,7193,-6704,5124,1405,802,1030]), (1,![-4411,-3418,3795,-7923,8170,5727,-9654]), (1,![8600,3009,6336,-269,-889,6272,662])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![1,3,6,7,8,9,11,12,13,15,16,18,34,35,38,42,50]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

def face93 : Ticket ledger :=
  PaidTree.finishCover rows93_0 1130624371243978 (by decide +kernel)

def witness83 : List (Row 7) := [(1,![-3149,-7034,6506,-8930,6149,-501,-1471]), (1,![-8556,-2384,-5268,-2354,-320,-8843,6045]), (1,![-4073,6104,-5366,2877,5719,3822,-7175]), (1,![-497,2748,1043,-2528,5416,2629,-3127])]

theorem check83_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,8,11,12,13,15,16,18,34,35,42]) witness83 := by
  decide +kernel

def rows83_0 : PaidTree.Certified ledger witness83 :=
  PaidTree.certify check83_0

def face83 : Ticket ledger :=
  PaidTree.finishCover rows83_0 4449586493930 (by decide +kernel)

def witness84 : List (Row 7) := [(1,![5310,-938,453,4684,-9405,-1930,4319]), (1,![1324,-4701,9824,-7872,1249,-2370,2553]), (1,![5890,7088,-1783,3889,1586,8726,-2451]), (1,![-5940,-5171,-250,958,2719,3801,-8293])]

theorem check84_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,8,9,11,12,13,15,16,18,34,35,42,49]) witness84 := by
  decide +kernel

def rows84_0 : PaidTree.Certified ledger witness84 :=
  PaidTree.certify check84_0

def face84 : Ticket ledger :=
  PaidTree.finishCover rows84_0 567399539915626 (by decide +kernel)

def witness85 : List (Row 7) := [(1,![140,-956,4951,-5373,7524,3398,-2709]), (1,![-386,6988,-8059,5615,1842,1705,-1426]), (1,![-4112,2073,-2257,-6288,6148,-8571,6993]), (1,![-9104,-6777,-2327,-135,1467,-3470,-6456])]

theorem check85_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,8,9,11,12,13,15,16,18,34,35,36,38,42,48,50,51]) witness85 := by
  decide +kernel

def rows85_0 : PaidTree.Certified ledger witness85 :=
  PaidTree.certify check85_0

def face85 : Ticket ledger :=
  PaidTree.finishCover rows85_0 3663967881116586 (by decide +kernel)

def witness81 : List (Row 7) := [(1,![-5939,-368,-7558,-87,-1850,-8157,4412]), (1,![-3586,-6477,3717,-5549,7916,1281,-4026]), (1,![-250,3133,-4826,8227,-7,5609,-6249]), (1,![-7194,-6933,-2392,-1209,5819,-563,-5023])]

theorem check81_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,8,9,11,12,13,18,34,35,42]) witness81 := by
  decide +kernel

def rows81_0 : PaidTree.Certified ledger witness81 :=
  PaidTree.certify check81_0

def face81 : Ticket ledger :=
  PaidTree.finishCover rows81_0 4449586396138 (by decide +kernel)

def witness86 : List (Row 7) := [(1,![-955,-443,823,-3575,1598,-1239,1068]), (1,![-9331,-3619,-4234,-6272,2145,-6391,2086]), (1,![-2514,-9044,6363,-1214,9351,7582,-9626]), (1,![-2377,2208,-6393,6809,-2317,-325,-1344])]

theorem check86_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,9,11,12,13,18,34,35,36,38,42,43,44,48,51]) witness86 := by
  decide +kernel

def rows86_0 : PaidTree.Certified ledger witness86 :=
  PaidTree.certify check86_0

def face86 : Ticket ledger :=
  PaidTree.finishCover rows86_0 2564456253242090 (by decide +kernel)

def witness87 : List (Row 7) := [(1,![-6701,-9104,3327,-1411,-712,592,-4988]), (1,![6829,-1308,1999,5462,-6367,2075,903]), (1,![-2679,3892,-7645,2298,-5871,-9724,8600]), (1,![1115,-480,5143,-7928,4944,857,546])]

theorem check87_0 :
    Thirteen.Loss.Test (select ledger ![1,3,6,7,9,11,12,13,15,18,24,34,35,36,38,42,43,48,51]) witness87 := by
  decide +kernel

def rows87_0 : PaidTree.Certified ledger witness87 :=
  PaidTree.certify check87_0

def face87 : Ticket ledger :=
  PaidTree.finishCover rows87_0 2546864084007626 (by decide +kernel)

def witness88 : List (Row 7) := [(1,![-6435,-6065,2757,-5515,-1155,-6012,2164]), (1,![1605,-2334,-2983,5726,-9891,-4913,3905]), (1,![1938,7558,-6191,-250,-430,-5755,6306]), (1,![-7226,-775,-6718,6058,777,2559,-6346])]

theorem check88_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,9,11,12,13,15,18,34,35,42,43,49]) witness88 := by
  decide +kernel

def rows88_0 : PaidTree.Certified ledger witness88 :=
  PaidTree.certify check88_0

def face88 : Ticket ledger :=
  PaidTree.finishCover rows88_0 576195632872034 (by decide +kernel)

def witness89 : List (Row 7) := [(1,![8963,1310,3565,4722,-2060,8054,-3026]), (1,![-238,-7066,6129,-1799,-3214,1548,-2268]), (1,![-3137,-6150,6489,-4214,7051,5206,-7336]), (1,![3118,3240,2754,-7529,5974,-2365,5643])]

theorem check89_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,9,11,12,13,15,18,24,34,35,36,38,42,43,48,51]) witness89 := by
  decide +kernel

def rows89_0 : PaidTree.Certified ledger witness89 :=
  PaidTree.certify check89_0

def face89 : Ticket ledger :=
  PaidTree.finishCover rows89_0 2546864084007594 (by decide +kernel)

def witness91 : List (Row 7) := [(1,![3237,1402,3973,-3640,-2666,-1890,5098]), (1,![2898,-3309,7551,-5615,-2424,-1182,3615]), (1,![-2452,-5276,3776,-3141,8460,5272,-7724]), (1,![-8664,-7694,-3592,-6731,3926,-8197,1120])]

theorem check91_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,9,11,12,13,16,34,35,36,38,51]) witness91 := by
  decide +kernel

def rows91_0 : PaidTree.Certified ledger witness91 :=
  PaidTree.certify check91_0

def face91 : Ticket ledger :=
  PaidTree.finishCover rows91_0 2252194950757368 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![-2277,2150,-300,-6485,8997,-4106,2963]), (1,![5643,2606,3935,-4479,-1597,-2238,9349]), (1,![7905,4383,4111,-592,276,8529,1797]), (1,![667,-8327,8215,-6124,-4047,-2311,748])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,9,11,12,13,14,15,16,21,34,35,38,57]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

def face92 : Ticket ledger :=
  PaidTree.finishCover rows92_0 144115514495597492 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![-1289,-8727,4317,-768,-5892,-4857,647]), (1,![-8132,291,-7537,2449,4128,-4238,-3871]), (1,![161,2577,-4787,6185,-4358,-7640,7031]), (1,![-5669,-4131,1268,-7424,5404,203,-5927])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,7,9,11,12,13,15,16,34,35,36,50]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 1126020166040280 (by decide +kernel)

def witness95 : List (Row 7) := [(1,![-9102,-1366,-6312,-228,2750,-5100,-1622]), (1,![1673,3342,-5776,5138,-7227,-8029,9538]), (1,![1571,7200,-1483,-4586,6212,585,2516]), (1,![3442,5923,-4956,7245,-1255,3025,-128])]

theorem check95_0 :
    Thirteen.Loss.Test (select ledger ![3,6,7,9,11,12,13,15,16,34,35,36,38,50,51]) witness95 := by
  decide +kernel

def rows95_0 : PaidTree.Certified ledger witness95 :=
  PaidTree.certify check95_0

def face95 : Ticket ledger :=
  PaidTree.finishCover rows95_0 3378094857632456 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![-919,6792,-4784,34,7470,1572,-1108]), (1,![8876,3498,7444,-7458,5495,3663,2821]), (1,![2257,-1389,1123,6218,-301,8097,-6856]), (1,![-3903,-6298,4517,-2380,3725,4303,-6616])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,9,11,12,13,15,21,35,36,38,51,52]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

def face97 : Ticket ledger :=
  PaidTree.finishCover rows97_0 6755777400322784 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![605,9627,-6431,2674,-2038,-5679,6006]), (1,![7384,1328,3934,388,3,6171,-1031]), (1,![-6653,-1649,-6532,9535,-4496,2879,-6914]), (1,![-901,1675,679,-1324,8695,4620,-3876])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![5,6,7,9,11,12,13,15,16,34,35,36,38,48,51]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

def face98 : Ticket ledger :=
  PaidTree.finishCover rows98_0 2533669927500512 (by decide +kernel)

def witness99 : List (Row 7) := [(1,![-3582,1741,-3551,1041,7675,2793,-4901]), (1,![811,6965,-4644,-4836,-1379,-6630,7773]), (1,![-6531,-6945,3745,-8575,5642,-825,-2792]), (1,![6619,431,7195,1403,2705,6894,-2780])]

theorem check99_0 :
    Thirteen.Loss.Test (select ledger ![3,6,7,9,11,12,13,24,35,36,38,44,48,51]) witness99 := by
  decide +kernel

def rows99_0 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_0

def face99 : Ticket ledger :=
  PaidTree.finishCover rows99_0 2551244950354632 (by decide +kernel)

def witness100 : List (Row 7) := [(1,![6806,-3233,8800,-9820,-3789,-2282,9799]), (1,![3104,9402,-1619,-1769,9161,6121,-636]), (1,![5001,956,3373,-549,-72,6276,-1860]), (1,![4358,438,2917,-311,-1295,4230,-286])]

theorem check100_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,11,12,13,14,15,23,34,35]) witness100 := by
  decide +kernel

def rows100_0 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_0

def face100 : Ticket ledger :=
  PaidTree.finishCover rows100_0 51548060148 (by decide +kernel)

def witness101 : List (Row 7) := [(1,![-4867,-3460,-3257,4532,-97,-239,-5248]), (1,![5129,7923,-307,279,1744,1673,4859]), (1,![6287,756,6533,-2711,1925,8186,-574]), (1,![-3230,4964,-6825,8485,9654,5486,-6962])]

theorem check101_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,9,11,12,13,14,23,34,35,53,57]) witness101 := by
  decide +kernel

def rows101_0 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_0

def face101 : Ticket ledger :=
  PaidTree.finishCover rows101_0 153122438878624756 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![6836,-3038,9441,-9601,-4498,-4487,8034]), (1,![-4826,-2660,-1637,1583,1437,648,-5553]), (1,![668,5858,-2853,-979,6633,2839,1255]), (1,![-5431,-7024,-31,2076,-5803,-8447,-1733])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,9,11,12,13,14,15,23,34,35]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

def face102 : Ticket ledger :=
  PaidTree.finishCover rows102_0 51548060532 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![-2264,-8309,4879,-4895,1016,1002,-5572]), (1,![8056,75,8245,-7322,402,4960,3475]), (1,![5436,4923,2193,-2465,1954,3490,3526]), (1,![-628,-2583,-1836,4039,-9744,-7885,6663])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![1,2,6,7,8,9,11,12,13,15,16,34,35,54,56,57]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

def face122 : Ticket ledger :=
  PaidTree.finishCover rows122_0 234187232162986950 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![750,7291,-6254,6855,2355,3121,-1652]), (1,![3577,-2306,5570,-3724,-510,1814,1009]), (1,![-9224,-6420,-5007,5892,-7540,-2943,-6218]), (1,![1235,-516,2179,2097,6108,8847,-7586])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,7,8,9,11,12,13,15,34,35,54]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

def face107 : Ticket ledger :=
  PaidTree.finishCover rows107_0 18014450049137638 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![-5166,603,-3186,689,5747,3009,-5559]), (1,![-4660,2874,-7189,6361,2487,6580,-7779]), (1,![-4286,-7554,4136,-4965,2099,-4030,-1784]), (1,![-5761,-5855,-4585,5863,-7506,-5601,-2316])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,8,9,11,12,13,15,16,34,35,54]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

def face108 : Ticket ledger :=
  PaidTree.finishCover rows108_0 18014450049203046 (by decide +kernel)

def witness109 : List (Row 7) := [(1,![-3045,-6175,-3231,4576,-8796,-5037,1422]), (1,![3242,2639,-192,1249,-4479,-1653,4675]), (1,![-5186,-5305,-1042,-2947,-748,-8362,4844]), (1,![7298,-5168,9401,-8294,-1413,-1391,7254])]

theorem check109_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,7,8,11,12,13,15,16,34,35,54]) witness109 := by
  decide +kernel

def rows109_0 : PaidTree.Certified ledger witness109 :=
  PaidTree.certify check109_0

def face109 : Ticket ledger :=
  PaidTree.finishCover rows109_0 18014450049202662 (by decide +kernel)

def witness110 : List (Row 7) := [(1,![-1674,-2316,2627,-6524,4152,-1867,875]), (1,![-3741,-9050,-231,244,-7075,-9456,7032]), (1,![-6299,1684,-7714,7553,1496,731,-6889]), (1,![-6587,3139,-5786,452,5510,-2551,-1504])]

theorem check110_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,11,12,13,14,15,16,34,35,53,54,57]) witness110 := by
  decide +kernel

def rows110_0 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_0

def face110 : Ticket ledger :=
  PaidTree.finishCover rows110_0 171136837379815924 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![9220,4955,5105,-3847,-1294,976,8529]), (1,![-3532,2396,-677,-5488,9044,1825,-3157]), (1,![1154,6859,-5042,3554,3720,7528,-1990]), (1,![-1071,4756,-6930,6512,1627,6245,-3646])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,9,11,12,13,14,15,16,34,35,53,54,57]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

def face115 : Ticket ledger :=
  PaidTree.finishCover rows115_0 171136837379816308 (by decide +kernel)

def witness116 : List (Row 7) := [(1,![9471,5644,4386,-2985,-819,6585,6624]), (1,![-2686,6455,-8218,6382,4043,436,-458]), (1,![612,3882,-3571,3762,-268,-1934,3944]), (1,![-1636,3373,-660,-6013,9103,7257,-6350])]

theorem check116_0 :
    Thirteen.Loss.Test (select ledger ![2,4,6,7,8,9,11,12,13,15,16,34,35,57]) witness116 := by
  decide +kernel

def rows116_0 : PaidTree.Certified ledger witness116 :=
  PaidTree.certify check116_0

def face116 : Ticket ledger :=
  PaidTree.finishCover rows116_0 144115239615577044 (by decide +kernel)

def witness117 : List (Row 7) := [(1,![91,-966,-1417,2054,-7586,-6523,5186]), (1,![6422,7629,2185,4441,-3032,7202,154]), (1,![3542,-4980,6126,-2055,-4998,1354,767]), (1,![-6796,-4001,-7461,8473,2872,1926,-8514])]

theorem check117_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,9,11,12,13,16,35,55,57]) witness117 := by
  decide +kernel

def rows117_0 : PaidTree.Certified ledger witness117 :=
  PaidTree.certify check117_0

def face117 : Ticket ledger :=
  PaidTree.finishCover rows117_0 180144019454639092 (by decide +kernel)

def witness118 : List (Row 7) := [(1,![767,-4449,3465,-154,-2546,2241,-2188]), (1,![-6403,-2001,-4404,3231,3523,1803,-8159]), (1,![6007,-2449,8117,-6808,-3660,-187,5330]), (1,![-4722,-8376,-1636,6569,-8226,-9573,-439])]

theorem check118_0 :
    Thirteen.Loss.Test (select ledger ![2,4,6,7,8,9,11,12,13,15,16,35,55,57]) witness118 := by
  decide +kernel

def rows118_0 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_0

def face118 : Ticket ledger :=
  PaidTree.finishCover rows118_0 180144019454671828 (by decide +kernel)

def witness121 : List (Row 7) := [(1,![9635,4588,4953,-4227,-2377,3425,8641]), (1,![-1301,7177,-6905,5394,5950,4166,-2570]), (1,![1601,-3944,5027,-3178,-1324,4234,-3232]), (1,![-1692,-3443,-1572,6549,-7560,-7276,2872])]

theorem check121_0 :
    Thirteen.Loss.Test (select ledger ![2,4,6,7,8,9,11,12,13,15,34,35,53,57]) witness121 := by
  decide +kernel

def rows121_0 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_0

def face121 : Ticket ledger :=
  PaidTree.finishCover rows121_0 153122438870252500 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![4275,-736,7122,-5184,5392,5732,-1352]), (1,![4470,4153,3080,-6522,3167,-4126,9816]), (1,![-7447,-6549,603,-5049,3751,-7061,-695]), (1,![-2499,6267,-6276,2251,6840,466,-1140])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,7,8,9,11,12,13,15,16,34,35]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 51539721126 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2143
