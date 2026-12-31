import QubitMeasurements.Seven.TenJoint903Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness309 : List (Row 7) := [(1,![6572,4834,3037,5713,8095,-4513,647]), (1,![-4674,-7475,3808,-4642,4244,-3822,-9010]), (1,![-5428,-2493,-3697,3228,-1735,-7951,4176]), (1,![2343,-3811,7911,5948,-3665,-1340,970])]

theorem check309_0 :
    Thirteen.Loss.Test (select ledger ![0,1,8,10,11,12,14,17,27,32,43,54,61,76,77,81]) witness309 := by
  decide +kernel

def rows309_0 : PaidTree.Certified ledger witness309 :=
  PaidTree.certify check309_0

def face309 : Ticket ledger :=
  PaidTree.finishCover rows309_0 2644527554273209565207811 (by decide +kernel)

def witness313 : List (Row 7) := [(1,![574,3783,-4843,-6115,8438,21,-7578]), (1,![-4043,160,-6178,1332,3911,-7456,1185]), (1,![8242,9254,-1870,3513,1633,4459,6385]), (1,![3921,-107,5905,6962,3287,-4950,621])]

theorem check313_0 :
    Thirteen.Loss.Test (select ledger ![1,3,7,8,10,11,12,13,14,15,17,22,51,61,62,75,77,83]) witness313 := by
  decide +kernel

def rows313_0 : PaidTree.Certified ledger witness313 :=
  PaidTree.certify check313_0

def face313 : Ticket ledger :=
  PaidTree.finishCover rows313_0 9860308136012646665354634 (by decide +kernel)

def witness127 : List (Row 7) := [(1,![-5260,-8537,3980,-1344,-9054,6717,-890]), (1,![-7755,1340,-8837,-5085,3511,-6424,-853]), (1,![1616,2983,-1843,5218,-1627,-2593,6301]), (1,![3093,4050,-1629,6715,-1743,-2621,7666])]

theorem check127_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,10,11,12,13,14,15,17,51,61,75,77,80]) witness127 := by
  decide +kernel

def rows127_0 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_0

def face127 : Ticket ledger :=
  PaidTree.finishCover rows127_0 1397822787024224010828939 (by decide +kernel)

def witness317 : List (Row 7) := [(1,![3170,-2894,7186,-3137,-480,7450,-6783]), (1,![-4559,-8600,4823,1928,-7091,-3390,-1306]), (1,![6958,3894,3590,8064,-5092,4978,7207]), (1,![-4552,-1576,-3492,-4626,-4852,2865,564])]

theorem check317_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,7,8,10,11,12,13,14,15,51,62,75,77,83]) witness317 := by
  decide +kernel

def rows317_0 : PaidTree.Certified ledger witness317 :=
  PaidTree.certify check317_0

def face317 : Ticket ledger :=
  PaidTree.finishCover rows317_0 9860305830169637447335307 (by decide +kernel)

def witness318 : List (Row 7) := [(1,![6794,5109,2546,-534,-1870,6478,2235]), (1,![-721,-968,394,6594,1907,-6108,4480]), (1,![5715,871,7447,6191,-4677,2451,8455]), (1,![4543,8496,-6156,4230,8424,-3834,1851])]

theorem check318_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,8,9,11,12,13,14,15,17,51,55,61,72]) witness318 := by
  decide +kernel

def rows318_0 : PaidTree.Certified ledger witness318 :=
  PaidTree.certify check318_0

def face318 : Ticket ledger :=
  PaidTree.finishCover rows318_0 4724710606475691752370 (by decide +kernel)

def witness319 : List (Row 7) := [(1,![147,-1607,1922,-6068,-5641,8535,-1812]), (1,![1320,2079,-416,-3592,7707,-1904,-6861]), (1,![-9891,-8209,-3880,-6513,-250,-2348,-5656]), (1,![-613,5069,-9003,2799,2948,-4242,4198])]

theorem check319_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,9,11,12,13,14,15,17,24,34,55,57,61,62,72]) witness319 := by
  decide +kernel

def rows319_0 : PaidTree.Certified ledger witness319 :=
  PaidTree.certify check319_0

def face319 : Ticket ledger :=
  PaidTree.finishCover rows319_0 4729464155899577957042 (by decide +kernel)

def witness321 : List (Row 7) := [(1,![8205,2824,8633,3630,-3642,4805,2813]), (1,![2624,3314,-650,-6037,2226,5027,-5002]), (1,![-807,-1267,572,-3915,-8966,7126,1810]), (1,![-5013,-8912,4969,-5919,-1170,916,-7986])]

theorem check321_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,8,9,11,12,13,14,15,17,24,55,57,61,72]) witness321 := by
  decide +kernel

def rows321_0 : PaidTree.Certified ledger witness321 :=
  PaidTree.certify check321_0

def face321 : Ticket ledger :=
  PaidTree.finishCover rows321_0 4724852469863970700208 (by decide +kernel)

def witness323 : List (Row 7) := [(1,![4471,836,4540,-2171,-7564,9121,-283]), (1,![8637,9240,-2047,7054,2314,146,9190]), (1,![-2247,3092,-8380,-6389,409,4058,-1410]), (1,![593,2085,-2225,-2165,6103,-556,-3669])]

theorem check323_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,8,11,12,13,14,15,17,22,24,51,55,61,62]) witness323 := by
  decide +kernel

def rows323_0 : PaidTree.Certified ledger witness323 :=
  PaidTree.certify check323_0

def face323 : Ticket ledger :=
  PaidTree.finishCover rows323_0 6955809624494897584 (by decide +kernel)

def witness324 : List (Row 7) := [(1,![8976,6081,2924,3850,-3091,5217,6483]), (1,![3226,7266,-8126,2151,9363,-6092,560]), (1,![-350,1697,-5007,-4394,-1559,4574,-512]), (1,![2980,2707,570,7824,-576,-3837,7574])]

theorem check324_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,11,12,13,14,15,17,24,34,51,55,61,62]) witness324 := by
  decide +kernel

def rows324_0 : PaidTree.Certified ledger witness324 :=
  PaidTree.certify check324_0

def face324 : Ticket ledger :=
  PaidTree.finishCover rows324_0 6955809641670572210 (by decide +kernel)

def witness325 : List (Row 7) := [(1,![-629,5590,-9099,-8978,5836,3052,-6050]), (1,![4080,2807,2169,-2131,5291,1163,-5309]), (1,![8833,7088,3268,-680,-2285,9411,2248]), (1,![-2219,-3259,1343,3791,-5719,-861,5489])]

theorem check325_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,8,9,11,12,13,14,15,17,19,51,55,61,84]) witness325 := by
  decide +kernel

def rows325_0 : PaidTree.Certified ledger witness325 :=
  PaidTree.certify check325_0

def face325 : Ticket ledger :=
  PaidTree.finishCover rows325_0 19342815457957672842361770 (by decide +kernel)

def witness326 : List (Row 7) := [(1,![-7421,-5114,-2961,-322,4306,-8509,-3682]), (1,![-6630,-6627,484,-3374,-7383,2295,269]), (1,![-774,1234,-2993,-8412,4774,2207,-7082]), (1,![-594,5328,-9057,4210,2034,-4176,6016])]

theorem check326_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,8,9,11,12,13,14,15,17,19,24,51,55,84]) witness326 := by
  decide +kernel

def rows326_0 : PaidTree.Certified ledger witness326 :=
  PaidTree.certify check326_0

def face326 : Ticket ledger :=
  PaidTree.finishCover rows326_0 19342813152114663645445034 (by decide +kernel)

def witness340 : List (Row 7) := [(1,![-1903,-4121,3433,-3908,3392,-684,-7073]), (1,![-7827,-6743,-1355,-7480,-1375,1593,-5949]), (1,![2718,6126,-5268,-4693,4519,2446,-3569]), (1,![5264,92,7656,-2594,-8134,9539,1349])]

theorem check340_0 :
    Thirteen.Loss.Test (select ledger ![3,5,7,8,9,11,12,13,14,15,17,19,24,51,55,61,84]) witness340 := by
  decide +kernel

def rows340_0 : PaidTree.Certified ledger witness340 :=
  PaidTree.certify check340_0

def face340 : Ticket ledger :=
  PaidTree.finishCover rows340_0 19342815457957672859138984 (by decide +kernel)

def witness339 : List (Row 7) := [(1,![6281,8737,-3295,8045,1224,-2844,7719]), (1,![2065,-2041,6062,5389,-3693,-328,4211]), (1,![2284,-1454,5546,-1832,-8391,9159,2752]), (1,![-7145,-4167,-4650,1693,-3799,-2811,3885])]

theorem check339_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,9,11,12,13,14,15,17,19,24,34,51,55,61,84]) witness339 := by
  decide +kernel

def rows339_0 : PaidTree.Certified ledger witness339 :=
  PaidTree.certify check339_0

def face339 : Ticket ledger :=
  PaidTree.finishCover rows339_0 19342815457957690039007914 (by decide +kernel)

def witness330 : List (Row 7) := [(1,![-1047,-216,-742,1299,8927,-8217,-4028]), (1,![-1802,-27,-3156,-7911,1163,3644,-4675]), (1,![-9183,-9684,-2587,-3734,-3223,-2277,-2182]), (1,![-3363,2480,-9098,4666,-2924,-3740,7559])]

theorem check330_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,8,9,11,12,13,14,17,22,24,29,55,61]) witness330 := by
  decide +kernel

def rows330_0 : PaidTree.Certified ledger witness330 :=
  PaidTree.certify check330_0

def face330 : Ticket ledger :=
  PaidTree.finishCover rows330_0 2341871806790663082 (by decide +kernel)

def witness333 : List (Row 7) := [(1,![4949,4101,2273,6393,6222,-6620,1482]), (1,![-6824,-7389,-623,-6431,2954,-4107,-6860]), (1,![-3210,4747,-9238,-451,1902,-4919,3983]), (1,![4315,2455,3016,-4189,6994,3885,-5904])]

theorem check333_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,9,11,12,13,14,17,22,24,34,55,61]) witness333 := by
  decide +kernel

def rows333_0 : PaidTree.Certified ledger witness333 :=
  PaidTree.certify check333_0

def face333 : Ticket ledger :=
  PaidTree.finishCover rows333_0 2341871823433661099 (by decide +kernel)

def witness335 : List (Row 7) := [(1,![-5748,-5780,2359,2322,3459,-8949,-2777]), (1,![-1501,-6198,7672,3717,-8596,733,1473]), (1,![151,2965,-4608,7987,-2453,-4048,9430]), (1,![-8041,-4401,-3783,-4121,-2848,-1724,-1082])]

theorem check335_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,11,12,13,14,15,16,17,19,20,22,24,32,34,41]) witness335 := by
  decide +kernel

def rows335_0 : PaidTree.Certified ledger witness335 :=
  PaidTree.certify check335_0

theorem check335_1 :
    Thirteen.Loss.Test (select ledger ![51,55]) witness335 := by
  decide +kernel

def rows335_1 : PaidTree.Certified ledger witness335 :=
  PaidTree.certify check335_1

def face335 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows335_0 rows335_1) 38282817353546155 (by decide +kernel)

def witness334 : List (Row 7) := [(1,![-763,-2645,2987,3360,-9501,2856,7040]), (1,![-398,-4856,7545,-1155,-2202,1627,-3701]), (1,![-9579,-6522,-1590,-6568,-1290,364,-5947]), (1,![-2737,-5182,5622,6649,1786,-9436,1163])]

theorem check334_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,8,11,12,13,14,17,22,24,34,51,55,61]) witness334 := by
  decide +kernel

def rows334_0 : PaidTree.Certified ledger witness334 :=
  PaidTree.certify check334_0

def face334 : Ticket ledger :=
  PaidTree.finishCover rows334_0 2344123623247346090 (by decide +kernel)

def witness336 : List (Row 7) := [(1,![-7740,-5791,-4450,-5159,3029,-2306,-5958]), (1,![-211,1803,-3976,7669,-2175,-4266,7927]), (1,![-6039,-7717,2731,-3073,-7200,4932,1000]), (1,![-1887,1910,-7544,2259,5850,-7221,-798])]

theorem check336_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,7,9,11,12,13,14,15,17,24,51,61,84]) witness336 := by
  decide +kernel

def rows336_0 : PaidTree.Certified ledger witness336 :=
  PaidTree.certify check336_0

def face336 : Ticket ledger :=
  PaidTree.finishCover rows336_0 19342815421928875839650490 (by decide +kernel)

def witness343 : List (Row 7) := [(1,![2479,-1929,3483,-6854,-5606,8083,-3090]), (1,![8417,8310,-3701,1651,-5364,5296,7043]), (1,![-2394,-1416,-251,-5481,734,2440,-4860]), (1,![4153,-5020,8607,4498,-6264,800,4150])]

theorem check343_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,11,12,13,14,15,16,17,51,61]) witness343 := by
  decide +kernel

def rows343_0 : PaidTree.Certified ledger witness343 :=
  PaidTree.certify check343_0

def face343 : Ticket ledger :=
  PaidTree.finishCover rows343_0 2308094809027639805 (by decide +kernel)

def witness344 : List (Row 7) := [(1,![-7973,-9800,5759,-2879,-3634,-3034,-6464]), (1,![2685,1060,1933,4969,5735,-5771,-1785]), (1,![-4059,-570,-3700,-2673,7303,-6384,-7301]), (1,![3567,-1579,7028,7737,740,-4088,1307])]

theorem check344_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,10,11,12,13,14,15,16,17,24,29,36,42,51,72]) witness344 := by
  decide +kernel

def rows344_0 : PaidTree.Certified ledger witness344 :=
  PaidTree.certify check344_0

theorem check344_1 :
    Thirteen.Loss.Test (select ledger ![85]) witness344 := by
  decide +kernel

def rows344_1 : PaidTree.Certified ledger witness344 :=
  PaidTree.certify check344_1

def face344 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows344_0 rows344_1) 38690348596407270369394071 (by decide +kernel)

def witness347 : List (Row 7) := [(1,![-3161,975,-6618,-7228,-5770,7220,194]), (1,![-7696,-4884,-3371,-716,194,-6628,-331]), (1,![-4894,-8669,5896,-4422,-4578,1337,-7440]), (1,![-2610,-164,-3171,-5259,6760,-1461,-6669])]

theorem check347_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,8,10,11,12,13,14,16,17,24,32,72,92]) witness347 := by
  decide +kernel

def rows347_0 : PaidTree.Certified ledger witness347 :=
  PaidTree.certify check347_0

def face347 : Ticket ledger :=
  PaidTree.finishCover rows347_0 4951764879508003973553683859 (by decide +kernel)

def witness349 : List (Row 7) := [(1,![5361,2841,2780,2120,-7806,6581,4877]), (1,![723,-3477,6141,-2463,-4969,5036,-4178]), (1,![-1677,-5872,7164,4300,-1790,-5110,-66]), (1,![-8240,-6734,-1795,-8422,-3338,2278,-7664])]

theorem check349_0 :
    Thirteen.Loss.Test (select ledger ![4,5,7,10,11,12,13,14,15,16,17,22,24,25,51,85]) witness349 := by
  decide +kernel

def rows349_0 : PaidTree.Certified ledger witness349 :=
  PaidTree.certify check349_0

def face349 : Ticket ledger :=
  PaidTree.finishCover rows349_0 38685626229919933459070128 (by decide +kernel)

def witness350 : List (Row 7) := [(1,![3606,4547,-664,8248,3976,-7561,5677]), (1,![4418,-2308,9776,2639,-6433,5824,2058]), (1,![-7559,-7493,-604,-3163,-4688,298,-1490]), (1,![-3213,-4222,1899,-3871,4563,-2966,-7829])]

theorem check350_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,10,11,12,13,14,15,16,17,24,25,34,51]) witness350 := by
  decide +kernel

def rows350_0 : PaidTree.Certified ledger witness350 :=
  PaidTree.certify check350_0

def face350 : Ticket ledger :=
  PaidTree.finishCover rows350_0 2251817044147378 (by decide +kernel)

def witness351 : List (Row 7) := [(1,![7371,3287,5813,3562,-5904,7328,4403]), (1,![-2510,-3491,1569,-6300,-561,3807,-7310]), (1,![-6112,-8287,3423,-5455,-7930,3894,-5094]), (1,![-1411,2884,-7211,-4225,-1387,4078,1099])]

theorem check351_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,7,10,11,12,13,14,16,17,22,24,25,34,51]) witness351 := by
  decide +kernel

def rows351_0 : PaidTree.Certified ledger witness351 :=
  PaidTree.certify check351_0

def face351 : Ticket ledger :=
  PaidTree.finishCover rows351_0 2251817048308914 (by decide +kernel)

def witness352 : List (Row 7) := [(1,![-2998,-1011,-4184,-8595,-2353,7089,-4646]), (1,![5457,1784,4933,-2400,-4999,6573,1749]), (1,![-7456,-9051,-364,336,-5200,1620,3785]), (1,![-2371,3722,-7616,-4497,6513,-1975,-7811])]

theorem check352_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,10,11,12,13,14,15,16,17,29,51,85]) witness352 := by
  decide +kernel

def rows352_0 : PaidTree.Certified ledger witness352 :=
  PaidTree.certify check352_0

def face352 : Ticket ledger :=
  PaidTree.finishCover rows352_0 38685626229919933941415094 (by decide +kernel)

def witness353 : List (Row 7) := [(1,![-2563,-8168,8993,439,-6030,2339,1201]), (1,![-9557,-5701,-3095,-6982,4345,-1265,-9546]), (1,![-1426,-693,-2282,-5214,-2335,5183,-2691]), (1,![-206,-530,-2078,-4884,-6268,8127,405])]

theorem check353_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,10,11,12,13,14,16,17,24,25,29,51,85]) witness353 := by
  decide +kernel

def rows353_0 : PaidTree.Certified ledger witness353 :=
  PaidTree.certify check353_0

def face353 : Ticket ledger :=
  PaidTree.finishCover rows353_0 38685626229919933991713972 (by decide +kernel)

def witness354 : List (Row 7) := [(1,![8607,3723,7068,6208,-3426,1625,6609]), (1,![11,-972,2270,-2652,5775,-2644,-6911]), (1,![-4752,-8065,4712,-6557,-7337,8976,-2486]), (1,![-1821,-4487,4761,3379,-1031,-3127,1532])]

theorem check354_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,10,11,12,13,14,16,17,24,25,29,51]) witness354 := by
  decide +kernel

def rows354_0 : PaidTree.Certified ledger witness354 :=
  PaidTree.certify check354_0

def face354 : Ticket ledger :=
  PaidTree.finishCover rows354_0 2251800401116342 (by decide +kernel)

def witness358 : List (Row 7) := [(1,![8231,9363,-1863,5091,1695,3552,6623]), (1,![16,-3233,3791,3523,-9834,2786,2797]), (1,![-1203,1134,-2820,5940,-407,-8861,6880]), (1,![-5549,761,-8613,-5134,491,-1041,979])]

theorem check358_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,10,11,12,13,14,16,18,22,33,40,42,51]) witness358 := by
  decide +kernel

def rows358_0 : PaidTree.Certified ledger witness358 :=
  PaidTree.certify check358_0

def face358 : Ticket ledger :=
  PaidTree.finishCover rows358_0 2257305966312835 (by decide +kernel)

def witness369 : List (Row 7) := [(1,![6275,1472,7396,5103,6325,-3409,-2220]), (1,![-4093,-557,-4266,-2867,7197,-6506,-3896]), (1,![5346,7361,-3392,-3055,2849,6212,24]), (1,![-3908,-6582,3947,-7509,-230,2729,-8937])]

theorem check369_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,11,12,13,14,17,18,22,32,40,54,61,66,70,76,82,87]) witness369 := by
  decide +kernel

def rows369_0 : PaidTree.Certified ledger witness369 :=
  PaidTree.certify check369_0

theorem check369_1 :
    Thirteen.Loss.Test (select ledger ![88,89,90,91,93,95]) witness369 := by
  decide +kernel

def rows369_1 : PaidTree.Certified ledger witness369 :=
  PaidTree.certify check369_1

def face369 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows369_0 rows369_1) 54319531741490699516005218691 (by decide +kernel)

def witness385 : List (Row 7) := [(1,![-1590,-4957,4887,-5546,-7383,9014,-2885]), (1,![4626,-1045,7690,3717,-140,-783,178]), (1,![-1137,-3336,3635,5349,-5472,-1876,4961]), (1,![8646,7949,-1934,5176,-3937,3821,8186])]

theorem check385_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,7,11,12,13,14,15,16,17,20,24,25,34,50,51,61]) witness385 := by
  decide +kernel

def rows385_0 : PaidTree.Certified ledger witness385 :=
  PaidTree.certify check385_0

def face385 : Ticket ledger :=
  PaidTree.finishCover rows385_0 2309220726165731497 (by decide +kernel)

def witness386 : List (Row 7) := [(1,![-6559,-8071,5351,-1344,-786,-2726,-4353]), (1,![3763,-2582,7901,3569,-8303,3302,3128]), (1,![3110,3168,-2909,-3263,-5499,8114,1163]), (1,![5755,4258,681,8648,-437,-3974,8360])]

theorem check386_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,7,8,11,12,13,14,15,16,17,24,25,50,51,61]) witness386 := by
  decide +kernel

def rows386_0 : PaidTree.Certified ledger witness386 :=
  PaidTree.certify check386_0

def face386 : Ticket ledger :=
  PaidTree.finishCover rows386_0 2309220708984813993 (by decide +kernel)

def witness388 : List (Row 7) := [(1,![3746,4707,-2437,-4589,7714,-1314,-7278]), (1,![642,-1545,2595,-1754,-1987,2340,-290]), (1,![720,-6390,9342,-8291,-2032,5763,-6034]), (1,![9220,5883,158,-2665,-5692,7718,3243])]

theorem check388_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,20,51]) witness388 := by
  decide +kernel

def rows388_0 : PaidTree.Certified ledger witness388 :=
  PaidTree.certify check388_0

def face388 : Ticket ledger :=
  PaidTree.finishCover rows388_0 2251799814994941 (by decide +kernel)

def witness389 : List (Row 7) := [(1,![-1981,-1643,-744,3668,-5522,1599,6034]), (1,![9418,5967,2796,2125,-2710,8087,6541]), (1,![-2208,-4399,3976,-2713,-5337,2778,121]), (1,![1573,6505,-8706,8640,5802,-4930,4557])]

theorem check389_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,9,11,12,13,14,15,16,17,20,51]) witness389 := by
  decide +kernel

def rows389_0 : PaidTree.Certified ledger witness389 :=
  PaidTree.certify check389_0

def face389 : Ticket ledger :=
  PaidTree.finishCover rows389_0 2251799814994839 (by decide +kernel)

def witness398 : List (Row 7) := [(1,![-8626,1903,-8307,-4244,6647,-6445,-3391]), (1,![-4568,-9115,4865,-6204,-543,953,-9331]), (1,![-1825,612,-2085,-964,1268,-1232,-415]), (1,![1169,3591,1719,6523,7341,-7484,-1115])]

theorem check398_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,9,10,11,12,13,14,16,17,18,31,51,96,97]) witness398 := by
  decide +kernel

def rows398_0 : PaidTree.Certified ledger witness398 :=
  PaidTree.certify check398_0

def face398 : Ticket ledger :=
  PaidTree.finishCover rows398_0 237684487542795264582593511125 (by decide +kernel)

def witness395 : List (Row 7) := [(1,![4259,-4562,7027,201,-114,988,-1712]), (1,![3419,5128,1238,8419,4090,-7825,3676]), (1,![-8338,-1676,-4331,-3590,9099,-5571,-7552]), (1,![-793,7076,-5506,4021,-667,-2595,5148])]

theorem check395_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,9,10,11,12,13,14,17,18,96,97,98]) witness395 := by
  decide +kernel

def rows395_0 : PaidTree.Certified ledger witness395 :=
  PaidTree.certify check395_0

def face395 : Ticket ledger :=
  PaidTree.finishCover rows395_0 554597137599850363154808078077 (by decide +kernel)

def witness392 : List (Row 7) := [(1,![-3769,-5389,4115,-2316,-638,1194,-1952]), (1,![-7090,-1550,-1495,-4178,7496,-3515,-8729]), (1,![5569,-1599,7749,-3357,-5278,6161,624]), (1,![-2120,-8122,4553,-8117,-3941,6946,-4425])]

theorem check392_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,9,11,12,13,14,16,17,18,96,97]) witness392 := by
  decide +kernel

def rows392_0 : PaidTree.Certified ledger witness392 :=
  PaidTree.certify check392_0

def face392 : Ticket ledger :=
  PaidTree.finishCover rows392_0 237684487542793012780632341237 (by decide +kernel)

def witness393 : List (Row 7) := [(1,![-1261,-5296,363,-5746,-5817,6836,-1855]), (1,![-2963,1183,-4959,-2941,1439,-1024,-383]), (1,![9029,5795,406,7624,-6437,5387,9605]), (1,![-2843,6078,-8666,-443,4758,-4815,2033])]

theorem check393_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,6,7,9,10,11,12,13,14,16,17,31,51,96,97,98]) witness393 := by
  decide +kernel

def rows393_0 : PaidTree.Certified ledger witness393 :=
  PaidTree.certify check393_0

def face393 : Ticket ledger :=
  PaidTree.finishCover rows393_0 554597137599852614956769050317 (by decide +kernel)

def witness394 : List (Row 7) := [(1,![-3697,4134,-6263,1895,5017,-7070,3198]), (1,![846,-6214,5655,-3606,-4449,6435,-4785]), (1,![7931,1454,5183,8840,-7145,2849,7760]), (1,![4764,6493,-1379,2291,1991,-682,2577])]

theorem check394_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,7,9,10,11,12,13,14,16,17,51,96,97,98]) witness394 := by
  decide +kernel

def rows394_0 : PaidTree.Certified ledger witness394 :=
  PaidTree.certify check394_0

def face394 : Ticket ledger :=
  PaidTree.finishCover rows394_0 554597137599852614954621566697 (by decide +kernel)

def witness397 : List (Row 7) := [(1,![-281,-6509,3772,-939,-9556,8654,4476]), (1,![-9247,-4929,-6996,-6111,-867,446,-3027]), (1,![-3548,1984,-5599,4269,-2804,-2535,6261]), (1,![-1346,-5420,2336,-6598,-226,4296,-5620])]

theorem check397_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,9,10,11,12,13,14,16,17,24,96,97]) witness397 := by
  decide +kernel

def rows397_0 : PaidTree.Certified ledger witness397 :=
  PaidTree.certify check397_0

def face397 : Ticket ledger :=
  PaidTree.finishCover rows397_0 237684487542793012780648857278 (by decide +kernel)

def witness399 : List (Row 7) := [(1,![-844,-5319,3156,-4297,-2952,5305,-2482]), (1,![-8828,-3527,-5046,-5471,-2134,2126,-1850]), (1,![4470,-1042,4620,-6534,6591,1879,-9499]), (1,![1161,-7626,6573,-2983,-6578,7987,-411])]

theorem check399_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,7,9,11,12,13,14,17,51,61,96,97]) witness399 := by
  decide +kernel

def rows399_0 : PaidTree.Certified ledger witness399 :=
  PaidTree.certify check399_0

def face399 : Ticket ledger :=
  PaidTree.finishCover rows399_0 237684487545101107589659392699 (by decide +kernel)

def witness401 : List (Row 7) := [(1,![2648,6216,-4926,3633,-5568,2119,8058]), (1,![-1188,7052,-5076,4774,6890,-8570,767]), (1,![-5955,-2556,-2664,-6881,-630,4408,-4126]), (1,![-7490,2255,-6546,-4080,4594,-1615,-4175])]

theorem check401_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,10,11,12,13,14,17,31,51,96,97,98]) witness401 := by
  decide +kernel

def rows401_0 : PaidTree.Certified ledger witness401 :=
  PaidTree.certify check401_0

def face401 : Ticket ledger :=
  PaidTree.finishCover rows401_0 554597137599852614956768984317 (by decide +kernel)

def witness402 : List (Row 7) := [(1,![1498,-3556,8274,217,1603,-1270,-5478]), (1,![-6070,-5020,962,-6598,1135,-471,-6772]), (1,![-7477,-3712,-3264,-7370,298,285,-4543]), (1,![2231,6954,-4466,-1439,9800,-9903,-1866])]

theorem check402_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,10,11,12,13,14,16,17,31,51,96,97]) witness402 := by
  decide +kernel

def rows402_0 : PaidTree.Certified ledger witness402 :=
  PaidTree.certify check402_0

def face402 : Ticket ledger :=
  PaidTree.finishCover rows402_0 237684487542795264582593248399 (by decide +kernel)

def witness405 : List (Row 7) := [(1,![-2841,-6514,4037,-8530,-2600,7287,-5978]), (1,![-8016,-788,-8800,-4903,5507,-3127,-6641]), (1,![-4757,-7504,-672,-819,-7905,5993,4082]), (1,![-2242,-786,-2406,1586,-631,-1084,1862])]

theorem check405_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,7,10,11,12,13,14,16,17,31,51,96,97]) witness405 := by
  decide +kernel

def rows405_0 : PaidTree.Certified ledger witness405 :=
  PaidTree.certify check405_0

def face405 : Ticket ledger :=
  PaidTree.finishCover rows405_0 237684487542795264582593248446 (by decide +kernel)

def witness404 : List (Row 7) := [(1,![-5926,-6859,2487,-8900,851,4902,-8428]), (1,![-1234,-6523,5541,-131,-6149,5400,1114]), (1,![6107,1382,3745,1320,7664,-6781,-5100]), (1,![5103,-2911,7004,4361,-1648,-898,1302])]

theorem check404_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,7,10,11,12,13,14,17,31,51,96,97]) witness404 := by
  decide +kernel

def rows404_0 : PaidTree.Certified ledger witness404 :=
  PaidTree.certify check404_0

def face404 : Ticket ledger :=
  PaidTree.finishCover rows404_0 237684487542795264582593182911 (by decide +kernel)

def witness406 : List (Row 7) := [(1,![-774,5113,-5410,3945,3056,-4823,865]), (1,![2922,-6371,7001,-5278,-5838,7772,91]), (1,![-8825,-5371,436,4541,469,-3780,2682]), (1,![3599,2097,-4639,5995,-7506,1423,9593])]

theorem check406_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,9,11,12,13,14,16,51,96,97]) witness406 := by
  decide +kernel

def rows406_0 : PaidTree.Certified ledger witness406 :=
  PaidTree.certify check406_0

def face406 : Ticket ledger :=
  PaidTree.finishCover rows406_0 237684487542795264580445633277 (by decide +kernel)

def witness407 : List (Row 7) := [(1,![5882,-246,4559,-5020,-715,4582,-2594]), (1,![5043,5884,227,-1558,9838,-6197,-7263]), (1,![5094,5977,-2862,1992,-520,735,3342]), (1,![3741,-5438,8423,-8269,-1550,6328,-5416])]

theorem check407_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,7,9,11,12,13,14,16,51,96,97]) witness407 := by
  decide +kernel

def rows407_0 : PaidTree.Certified ledger witness407 :=
  PaidTree.certify check407_0

def face407 : Ticket ledger :=
  PaidTree.finishCover rows407_0 237684487542795264580445633215 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
