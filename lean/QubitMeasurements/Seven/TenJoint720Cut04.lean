import QubitMeasurements.Seven.TenJoint720Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness344 : List (Row 7) := [(1,![5118,3915,-3044,2946,-8356,-3361,-2710]), (1,![-7941,-4423,-3888,-5675,2670,6040,-9136]), (1,![1924,-3294,923,3802,-4794,-7128,-88]), (1,![2650,-7365,-8645,6681,198,1179,-3026])]

theorem check344_0 :
    Thirteen.Loss.Test (select ledger ![1,2,7,8,9,10,11,12,13,14,42,43,47,112,128]) witness344 := by
  decide +kernel

def rows344_0 : PaidTree.Certified ledger witness344 :=
  PaidTree.certify check344_0

def face344 : Ticket ledger :=
  PaidTree.finishCover rows344_0 340287559217796998291003291859725352838 (by decide +kernel)

def witness351 : List (Row 7) := [(1,![3226,-3926,-6162,6606,-7089,-5489,-4329]), (1,![-8209,-2172,-6959,-5915,1460,7867,-8901]), (1,![2192,7485,3652,-4606,-2578,1008,828]), (1,![-4169,-4882,-486,380,6400,2636,1147])]

theorem check351_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,8,9,10,11,12,13,14,15,42,43,129]) witness351 := by
  decide +kernel

def rows351_0 : PaidTree.Certified ledger witness351 :=
  PaidTree.certify check351_0

def face351 : Ticket ledger :=
  PaidTree.finishCover rows351_0 680564733841876926926749228057676021651 (by decide +kernel)

def witness352 : List (Row 7) := [(1,![2733,-160,8116,2968,1832,-5164,8321]), (1,![-1104,-973,-3624,-535,-439,1863,-3317]), (1,![9231,6109,724,5748,-8373,-5665,3326]), (1,![2466,-7854,-4523,7606,-5130,-6144,-2945])]

theorem check352_0 :
    Thirteen.Loss.Test (select ledger ![0,4,7,8,9,10,11,12,13,14,15,42,43,52,56,112,129]) witness352 := by
  decide +kernel

def rows352_0 : PaidTree.Certified ledger witness352 :=
  PaidTree.certify check352_0

def face352 : Ticket ledger :=
  PaidTree.finishCover rows352_0 680569926138735461754454319747670540177 (by decide +kernel)

def witness353 : List (Row 7) := [(1,![-5515,-5696,-4691,-2633,-3116,1472,-9080]), (1,![2783,7072,5679,-1775,-2854,-6300,3824]), (1,![856,4151,3669,-2011,-2551,-4655,1292]), (1,![-7815,-546,5680,-9266,8696,6038,1114])]

theorem check353_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,7,8,9,10,11,12,13,14,15,42,43,130]) witness353 := by
  decide +kernel

def rows353_0 : PaidTree.Certified ledger witness353 :=
  PaidTree.certify check353_0

def face353 : Ticket ledger :=
  PaidTree.finishCover rows353_0 1361129467683753853853498442921212444566 (by decide +kernel)

def witness357 : List (Row 7) := [(1,![2590,-5539,-9658,5923,647,1783,-2049]), (1,![-8061,-1952,163,-7653,6914,8746,-2692]), (1,![532,3830,-1061,-1891,-7188,-3848,-6410]), (1,![-5293,-7129,-2354,-1656,-294,-2347,-6888])]

theorem check357_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,7,8,9,10,11,12,13,14,16,36,48,49]) witness357 := by
  decide +kernel

def rows357_0 : PaidTree.Certified ledger witness357 :=
  PaidTree.certify check357_0

def face357 : Ticket ledger :=
  PaidTree.finishCover rows357_0 844493649706918 (by decide +kernel)

def witness382 : List (Row 7) := [(1,![-945,-5720,-3030,2792,692,-1684,-2332]), (1,![-9519,-4449,4945,-7959,7825,3668,-308]), (1,![2269,-2857,5784,5070,-4629,-8237,2085]), (1,![-1823,-6270,-5736,1773,-4104,-3980,-9492])]

theorem check382_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,8,9,10,16,17,27,32,33,34,36,39,40,48,49,63,132]) witness382 := by
  decide +kernel

def rows382_0 : PaidTree.Certified ledger witness382 :=
  PaidTree.certify check382_0

theorem check382_1 :
    Thirteen.Loss.Test (select ledger ![133,134,135]) witness382 := by
  decide +kernel

def rows382_1 : PaidTree.Certified ledger witness382 :=
  PaidTree.certify check382_1

def face382 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows382_0 rows382_1) 81667768061025231231219130001834341762869 (by decide +kernel)

def witness362 : List (Row 7) := [(1,![215,-8587,-5257,5617,605,-3790,-1335]), (1,![-348,-3049,-6870,1307,-2696,-2064,-5783]), (1,![1231,-1171,-4393,1800,-6537,-5516,-6604]), (1,![-9914,-3945,-2419,-7967,7044,7136,-4598])]

theorem check362_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,8,9,10,13,14,17,31,48,49,51,52]) witness362 := by
  decide +kernel

def rows362_0 : PaidTree.Certified ledger witness362 :=
  PaidTree.certify check362_0

def face362 : Ticket ledger :=
  PaidTree.finishCover rows362_0 7599826518828979 (by decide +kernel)

def witness388 : List (Row 7) := [(1,![-602,-7992,-6039,5448,-509,-3697,-4104]), (1,![-4559,80,-4733,-5596,-1324,1792,-8640]), (1,![-6213,-1438,-2240,-5814,9809,8475,1936]), (1,![6343,5834,-6008,2275,-1323,3359,2178])]

theorem check388_0 :
    Thirteen.Loss.Test (select ledger ![0,5,7,8,9,10,14,15,16,17,27,30,33,34,36,37,38,48,49,69]) witness388 := by
  decide +kernel

def rows388_0 : PaidTree.Certified ledger witness388 :=
  PaidTree.certify check388_0

def face388 : Ticket ledger :=
  PaidTree.finishCover rows388_0 590296655291650131873 (by decide +kernel)

def witness365 : List (Row 7) := [(1,![2527,-4384,-1019,5811,-5435,-8236,-2401]), (1,![-4651,-1128,3609,-4139,7707,5419,3512]), (1,![1931,-5223,-8301,5552,431,-1331,-1391]), (1,![8260,7225,4124,4272,-3295,-1008,8941])]

theorem check365_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,7,8,9,10,11,12,14,17,49,74,94]) witness365 := by
  decide +kernel

def rows365_0 : PaidTree.Certified ledger witness365 :=
  PaidTree.certify check365_0

def face365 : Ticket ledger :=
  PaidTree.finishCover rows365_0 19807059518032578826920419239 (by decide +kernel)

def witness366 : List (Row 7) := [(1,![-4537,1827,7259,-6307,5994,5019,3050]), (1,![2187,-4936,-922,5900,-5986,-8494,-2821]), (1,![3474,4853,6799,1324,77,397,7437]), (1,![7909,6980,456,4862,-5313,-1575,5235])]

theorem check366_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,7,8,9,10,12,13,14,17,31,33,49,52]) witness366 := by
  decide +kernel

def rows366_0 : PaidTree.Certified ledger witness366 :=
  PaidTree.certify check366_0

def face366 : Ticket ledger :=
  PaidTree.finishCover rows366_0 5066560318371765 (by decide +kernel)

def witness367 : List (Row 7) := [(1,![-1104,-6107,-2069,2830,-5548,-7359,-6880]), (1,![7590,1546,-7502,7775,-7373,-4056,-1142]), (1,![-5127,-1650,-6164,-5564,3090,4934,-6449]), (1,![3854,7587,1189,-745,-2299,2242,3121])]

theorem check367_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,6,7,8,9,10,16,17,20,22,27,32,33,34,49,58,139]) witness367 := by
  decide +kernel

def rows367_0 : PaidTree.Certified ledger witness367 :=
  PaidTree.certify check367_0

theorem check367_1 :
    Thirteen.Loss.Test (select ledger ![145,156,158]) witness367 := by
  decide +kernel

def rows367_1 : PaidTree.Certified ledger witness367 :=
  PaidTree.certify check367_1

def face367 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows367_0 rows367_1) 456764560054591677266907754651868553983097505781 (by decide +kernel)

def witness377 : List (Row 7) := [(1,![6373,1091,1685,6645,-5143,-5745,3186]), (1,![953,-3692,3257,3730,-5072,-7624,-1437]), (1,![-6741,-8560,-388,-1767,3729,-159,-3668]), (1,![3606,-3447,-9294,6228,-5822,-2971,-8620])]

theorem check377_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,5,8,9,10,15,17,48,63,132,133,134,135]) witness377 := by
  decide +kernel

def rows377_0 : PaidTree.Certified ledger witness377 :=
  PaidTree.certify check377_0

def face377 : Ticket ledger :=
  PaidTree.finishCover rows377_0 81667768061025231231219129437136202401589 (by decide +kernel)

def witness380 : List (Row 7) := [(1,![-2440,-5806,6258,1710,-1158,-6316,406]), (1,![-3145,-4187,-3976,-825,4995,3092,-1865]), (1,![9041,3740,-842,8043,-6098,-4212,4565]), (1,![-1546,5895,6656,-5628,6042,5726,8689])]

theorem check380_0 :
    Thirteen.Loss.Test (select ledger ![0,2,8,9,10,14,16,17,20,27,31,36,48,132,135]) witness380 := by
  decide +kernel

def rows380_0 : PaidTree.Certified ledger witness380 :=
  PaidTree.certify check380_0

def face380 : Ticket ledger :=
  PaidTree.finishCover rows380_0 49000660836615138738725943751720601601797 (by decide +kernel)

def witness381 : List (Row 7) := [(1,![5724,1643,432,5686,-6635,-5752,-2]), (1,![6918,7839,4702,2413,-3169,-316,6912]), (1,![545,5467,1043,-3555,4873,7186,6059]), (1,![4367,-2436,-8752,7014,-4707,-3893,-3936])]

theorem check381_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,8,9,10,14,17,20,27,31,36,48,132,135]) witness381 := by
  decide +kernel

def rows381_0 : PaidTree.Certified ledger witness381 :=
  PaidTree.certify check381_0

def face381 : Ticket ledger :=
  PaidTree.finishCover rows381_0 49000660836615138738725943751720601536293 (by decide +kernel)

def witness385 : List (Row 7) := [(1,![3147,-6931,-1829,8456,-2932,-7352,-320]), (1,![1508,-73,-7221,1436,-305,1539,-1741]), (1,![-735,243,3211,-712,7744,5575,7665]), (1,![-9341,-7202,-5846,-5089,5596,3533,-6172])]

theorem check385_0 :
    Thirteen.Loss.Test (select ledger ![0,5,7,9,10,11,12,13,14,15,17,27,30,31,33,36,37,38,39,48]) witness385 := by
  decide +kernel

def rows385_0 : PaidTree.Certified ledger witness385 :=
  PaidTree.certify check385_0

theorem check385_1 :
    Thirteen.Loss.Test (select ledger ![69,70]) witness385 := by
  decide +kernel

def rows385_1 : PaidTree.Certified ledger witness385 :=
  PaidTree.certify check385_1

def face385 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows385_0 rows385_1) 1770887713593831390881 (by decide +kernel)

def witness386 : List (Row 7) := [(1,![-2833,3478,8311,-5853,3503,3048,4979]), (1,![-3897,-188,-656,-4817,-2116,-217,-7226]), (1,![8735,7050,1788,4699,-7578,-3117,3794]), (1,![-686,-6176,5224,4520,-5080,-8996,-2928])]

theorem check386_0 :
    Thirteen.Loss.Test (select ledger ![0,5,9,10,12,14,16,19,27,30,31,37,39,48,69]) witness386 := by
  decide +kernel

def rows386_0 : PaidTree.Certified ledger witness386 :=
  PaidTree.certify check386_0

def face386 : Ticket ledger :=
  PaidTree.finishCover rows386_0 590296092524233184801 (by decide +kernel)

def witness387 : List (Row 7) := [(1,![-6885,-2712,-7403,-5406,6034,6393,-4847]), (1,![1630,-7332,-3877,7811,1659,-3140,1675]), (1,![6431,6233,-4281,1632,592,4639,5065]), (1,![2927,168,-3438,2660,-7776,-5266,-6930])]

theorem check387_0 :
    Thirteen.Loss.Test (select ledger ![0,5,9,10,14,15,16,17,27,30,31,37,39,48,69]) witness387 := by
  decide +kernel

def rows387_0 : PaidTree.Certified ledger witness387 :=
  PaidTree.certify check387_0

def face387 : Ticket ledger :=
  PaidTree.finishCover rows387_0 590296092524232820257 (by decide +kernel)

def witness389 : List (Row 7) := [(1,![1401,3622,8663,-1054,4379,555,8930]), (1,![9199,-527,415,8804,-7277,-9745,2192]), (1,![-1641,-8275,-2269,4621,4961,-45,2206]), (1,![3272,4255,4428,-17,-1802,-2171,3251])]

theorem check389_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,9,10,11,12,13,14,45,48,51,52,56,78]) witness389 := by
  decide +kernel

def rows389_0 : PaidTree.Certified ledger witness389 :=
  PaidTree.certify check389_0

def face389 : Ticket ledger :=
  PaidTree.finishCover rows389_0 302231534033310121492115 (by decide +kernel)

def witness390 : List (Row 7) := [(1,![179,-4575,2157,3194,4737,31,5769]), (1,![-6796,3108,4867,-8491,6025,7459,1166]), (1,![5243,1710,1521,4183,-6325,-6651,175]), (1,![5127,8153,8326,429,-1111,-322,8082])]

theorem check390_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,9,10,13,14,45,48,49,51,52,56,78]) witness390 := by
  decide +kernel

def rows390_0 : PaidTree.Certified ledger witness390 :=
  PaidTree.certify check390_0

def face390 : Ticket ledger :=
  PaidTree.finishCover rows390_0 302231534596260074907283 (by decide +kernel)

def witness457 : List (Row 7) := [(1,![-8223,-6303,-420,-5682,5649,2839,-5139]), (1,![-3050,-1949,-6353,-2883,711,3430,-6411]), (1,![2351,5810,-2116,-1229,198,4671,1481]), (1,![4187,-4764,-7414,7607,-8217,-7638,-5502])]

theorem check457_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,8,9,10,12,13,14,16,17,18,31,45,49,50,52,55]) witness457 := by
  decide +kernel

def rows457_0 : PaidTree.Certified ledger witness457 :=
  PaidTree.certify check457_0

theorem check457_1 :
    Thirteen.Loss.Test (select ledger ![56,139,145,155,156,158]) witness457 := by
  decide +kernel

def rows457_1 : PaidTree.Certified ledger witness457 :=
  PaidTree.certify check457_1

def face457 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows457_0 rows457_1) 502436486221182393460772905674077919018100422613 (by decide +kernel)

def witness393 : List (Row 7) := [(1,![4633,3322,-4058,2943,-6204,-1888,-2394]), (1,![-4563,-8759,1667,511,-856,-5185,-4367]), (1,![-3300,3158,6280,-5625,6313,4657,5087]), (1,![6841,1498,6427,7708,-4571,-6917,7021])]

theorem check393_0 :
    Thirteen.Loss.Test (select ledger ![0,4,7,8,9,10,12,13,14,15,43,48,49,52,56,112]) witness393 := by
  decide +kernel

def rows393_0 : PaidTree.Certified ledger witness393 :=
  PaidTree.certify check393_0

def face393 : Ticket ledger :=
  PaidTree.finishCover rows393_0 5192296858534827705944911017736081 (by decide +kernel)

def witness398 : List (Row 7) := [(1,![2112,-5209,-960,5439,-3825,-6065,-855]), (1,![9075,8265,729,7697,-2027,-1104,7674]), (1,![3624,1843,-7763,3195,-8011,-1772,-6265]), (1,![-183,1066,-6185,-967,4130,7670,-1049])]

theorem check398_0 :
    Thirteen.Loss.Test (select ledger ![2,4,7,8,9,10,12,13,14,15,43,49,52,56,112]) witness398 := by
  decide +kernel

def rows398_0 : PaidTree.Certified ledger witness398 :=
  PaidTree.certify check398_0

def face398 : Ticket ledger :=
  PaidTree.finishCover rows398_0 5192296858534827705663436041025428 (by decide +kernel)

def witness399 : List (Row 7) := [(1,![1917,7417,6528,-2165,3104,1000,8785]), (1,![-5879,-6366,7496,-2153,4606,-3953,2414]), (1,![-6752,1455,-1019,-8798,7916,8896,-3349]), (1,![-4018,-1522,378,-3640,2545,2053,-2397])]

theorem check399_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,7,8,9,10,12,13,43,52,55,56,66,68,112,125]) witness399 := by
  decide +kernel

def rows399_0 : PaidTree.Certified ledger witness399 :=
  PaidTree.certify check399_0

def face399 : Ticket ledger :=
  PaidTree.finishCover rows399_0 42540488161975843129597836686268577685 (by decide +kernel)

def witness400 : List (Row 7) := [(1,![890,383,2201,965,2913,338,4651]), (1,![8505,4489,2522,7135,-6461,-6057,6592]), (1,![-5058,-3897,9124,-2985,4410,-2822,4258]), (1,![1125,-8031,-2350,6264,-5505,-7431,-4094])]

theorem check400_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,7,8,9,10,12,13,43,49,52,55,56,112]) witness400 := by
  decide +kernel

def rows400_0 : PaidTree.Certified ledger witness400 :=
  PaidTree.certify check400_0

def face400 : Ticket ledger :=
  PaidTree.finishCover rows400_0 5192296858534827741692233059940245 (by decide +kernel)

def witness411 : List (Row 7) := [(1,![6879,8227,1809,1962,-3019,-29,4929]), (1,![-2385,-3963,-8210,-315,1235,3321,-6519]), (1,![-6805,2679,5016,-9325,9112,8823,5032]), (1,![812,-3068,-2037,3011,-2514,-3332,-2804])]

theorem check411_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,9,10,13,14,15,43,48,49,51,52,56,68]) witness411 := by
  decide +kernel

def rows411_0 : PaidTree.Certified ledger witness411 :=
  PaidTree.certify check411_0

def face411 : Ticket ledger :=
  PaidTree.finishCover rows411_0 295227571393855022679 (by decide +kernel)

def witness406 : List (Row 7) := [(1,![194,3879,6660,-1821,3105,63,6266]), (1,![8697,3334,2313,7189,-5824,-8375,6496]), (1,![-93,-8558,-4193,5169,-423,-4668,-2452]), (1,![4929,763,-5718,4274,-7500,-2836,-3537])]

theorem check406_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,9,10,11,12,13,14,44,50,55,56,68,112,131]) witness406 := by
  decide +kernel

def rows406_0 : PaidTree.Certified ledger witness406 :=
  PaidTree.certify check406_0

def face406 : Ticket ledger :=
  PaidTree.finishCover rows406_0 2722264127664366242829882525012977548951 (by decide +kernel)

def witness407 : List (Row 7) := [(1,![-3237,34,-7652,-4066,1005,8239,-8946]), (1,![-880,8345,4058,-4952,2366,3843,3653]), (1,![-2038,3422,3494,-3576,2832,1910,2415]), (1,![9197,4317,-3571,6792,-9239,-3700,877])]

theorem check407_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,7,9,10,11,12,13,43,52,56,66,68,125]) witness407 := by
  decide +kernel

def rows407_0 : PaidTree.Certified ledger witness407 :=
  PaidTree.certify check407_0

def face407 : Ticket ledger :=
  PaidTree.finishCover rows407_0 42535295865117308301933277392920395413 (by decide +kernel)

def witness423 : List (Row 7) := [(1,![204,-2261,-8381,1018,-3268,3611,-8303]), (1,![-5552,6130,1266,-8585,1946,7526,-3733]), (1,![7231,7388,2226,2385,-7843,-5075,3030]), (1,![4103,-1644,-4815,4422,-4899,-2133,-2815])]

theorem check423_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,7,9,10,11,12,13,16,17,43,50,52,55,56,68,108]) witness423 := by
  decide +kernel

def rows423_0 : PaidTree.Certified ledger witness423 :=
  PaidTree.certify check423_0

theorem check423_1 :
    Thirteen.Loss.Test (select ledger ![112,125,152,153,154]) witness423 := by
  decide +kernel

def rows423_1 : PaidTree.Certified ledger witness423 :=
  PaidTree.certify check423_1

def face423 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows423_0 rows423_1) 39962935438307689350161508627124633266074894039 (by decide +kernel)

def witness409 : List (Row 7) := [(1,![957,-5158,2282,4079,2115,-3474,4451]), (1,![-2843,-2914,6850,-1069,350,-4400,2320]), (1,![6469,7644,4914,3059,-3074,-2698,8115]), (1,![7010,-2539,-4868,8535,-9270,-7827,-2990])]

theorem check409_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,9,10,12,13,16,43,49,50,52,53,55,56,68,95,125]) witness409 := by
  decide +kernel

def rows409_0 : PaidTree.Certified ledger witness409 :=
  PaidTree.certify check409_0

theorem check409_1 :
    Thirteen.Loss.Test (select ledger ![185,188]) witness409 := by
  decide +kernel

def rows409_1 : PaidTree.Certified ledger witness409 :=
  PaidTree.certify check409_1

def face409 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows409_0 rows409_1) 441358715769375991249739239724020434367522061929865623253 (by decide +kernel)

def witness410 : List (Row 7) := [(1,![-9626,-2461,-1299,-9080,7276,7562,-4217]), (1,![-2127,-7241,-4395,1734,2085,-129,-2610]), (1,![-1667,498,8885,-1394,5650,1377,8283]), (1,![90,6422,-190,-3549,3282,6394,2602])]

theorem check410_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,7,9,10,12,13,14,15,16,17,43,48,49,50,52,56,68,139]) witness410 := by
  decide +kernel

def rows410_0 : PaidTree.Certified ledger witness410 :=
  PaidTree.certify check410_0

def face410 : Ticket ledger :=
  PaidTree.finishCover rows410_0 696898287454081973173286422465755245442769 (by decide +kernel)

def witness414 : List (Row 7) := [(1,![-2413,-349,7369,-1701,3184,-2535,5554]), (1,![-9496,-1341,224,-9348,9260,8343,-4108]), (1,![-1274,-8649,-5463,2809,-1720,-1929,-6827]), (1,![1534,4823,-3973,-1348,-1068,4497,-2377])]

theorem check414_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,11,12,13,14,43,55,56,68,112,131]) witness414 := by
  decide +kernel

def rows414_0 : PaidTree.Certified ledger witness414 :=
  PaidTree.certify check414_0

def face414 : Ticket ledger :=
  PaidTree.finishCover rows414_0 2722264127664366242829881390316977684101 (by decide +kernel)

def witness437 : List (Row 7) := [(1,![9204,-274,-761,9880,-9360,-8386,2928]), (1,![940,6065,7518,-1243,2260,-1179,8830]), (1,![2672,4168,-4154,660,-1045,3164,-1590]), (1,![2692,6764,-5062,-626,-2485,4273,-3304])]

theorem check437_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,7,9,10,12,13,15,17,43,51,52,55,56,68,74,94,108,114]) witness437 := by
  decide +kernel

def rows437_0 : PaidTree.Certified ledger witness437 :=
  PaidTree.certify check437_0

theorem check437_1 :
    Thirteen.Loss.Test (select ledger ![126,127,152,154]) witness437 := by
  decide +kernel

def rows437_1 : PaidTree.Certified ledger witness437 :=
  PaidTree.certify check437_1

def face437 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows437_0 rows437_1) 28544954109352066537664424537056535085729363605 (by decide +kernel)

def witness417 : List (Row 7) := [(1,![2149,9307,-836,-2959,-4359,2461,-2299]), (1,![-5759,2713,8945,-6514,4802,1170,5396]), (1,![2490,2172,387,1385,2792,1897,5173]), (1,![-7483,-1133,-4372,-6846,7080,9432,-6231])]

theorem check417_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,12,15,17,43,50,52,55,56,68,108]) witness417 := by
  decide +kernel

def rows417_0 : PaidTree.Certified ledger witness417 :=
  PaidTree.certify check417_0

def face417 : Ticket ledger :=
  PaidTree.finishCover rows417_0 324518553658721988413022057698949 (by decide +kernel)

def witness419 : List (Row 7) := [(1,![4304,-4047,4802,7258,-4235,-9002,5642]), (1,![-6144,-1483,5521,-5355,8865,3823,4949]), (1,![585,-5102,-6692,3171,1333,1159,-3814]), (1,![-6586,-7441,1285,-2929,1295,-1729,-5395])]

theorem check419_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,12,15,43,49,52,55,56,68,74,94,108,114,126,154]) witness419 := by
  decide +kernel

def rows419_0 : PaidTree.Certified ledger witness419 :=
  PaidTree.certify check419_0

def face419 : Ticket ledger :=
  PaidTree.finishCover rows419_0 22835963168387043552962048927569561974453868165 (by decide +kernel)

def witness420 : List (Row 7) := [(1,![1295,-3381,-5579,2855,-5872,-3207,-8059]), (1,![4173,2757,-8006,2263,-192,4631,-2293]), (1,![-7297,2997,-973,-9301,4475,7982,-5253]), (1,![5257,8484,1951,452,-6740,-2130,1476])]

theorem check420_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,15,43,49,50,52,55,56,68,108,126]) witness420 := by
  decide +kernel

def rows420_0 : PaidTree.Certified ledger witness420 :=
  PaidTree.certify check420_0

def face420 : Ticket ledger :=
  PaidTree.finishCover rows420_0 85070916248788274587832627829953037957 (by decide +kernel)

def witness421 : List (Row 7) := [(1,![7995,6985,-509,1853,-3188,600,4467]), (1,![1103,-6912,-9934,6327,1564,677,-8184]), (1,![5806,-1792,885,7369,-9118,-9689,-3538]), (1,![1061,-456,508,1485,-2058,-2300,-725])]

theorem check421_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,6,8,9,10,11,12,14,15,18,43]) witness421 := by
  decide +kernel

def rows421_0 : PaidTree.Certified ledger witness421 :=
  PaidTree.certify check421_0

def face421 : Ticket ledger :=
  PaidTree.finishCover rows421_0 8796093341551 (by decide +kernel)

def witness670 : List (Row 7) := [(1,![-267,-1377,2682,834,5066,1105,5561]), (1,![-7390,-8770,-2524,-2813,2051,-144,-7540]), (1,![6727,-4504,-5173,9491,-7365,-6959,-2311]), (1,![215,-935,7724,1140,-3982,-7093,2620])]

theorem check670_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,7,10,12,13,14,15,16,17,18,19,27,36,43,48,49,50,52]) witness670 := by
  decide +kernel

def rows670_0 : PaidTree.Certified ledger witness670 :=
  PaidTree.certify check670_0

theorem check670_1 :
    Thirteen.Loss.Test (select ledger ![53,55,68,73,94,108,139,145,152,155,156,161]) witness670 := by
  decide +kernel

def rows670_1 : PaidTree.Certified ledger witness670 :=
  PaidTree.certify check670_1

def face670 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows670_0 rows670_1) 3065773342321086664379815215600482127193184400581 (by decide +kernel)

def witness438 : List (Row 7) := [(1,![-4558,-9210,-1999,-472,-673,-2382,-6850]), (1,![1653,-1119,1227,2589,-2164,-3230,1292]), (1,![-7601,-2392,8192,-6714,8618,1734,4288]), (1,![4323,-2860,5231,6926,-4536,-8993,5745])]

theorem check438_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,7,9,10,13,15,43,49,51,55,108,114,126,127,154]) witness438 := by
  decide +kernel

def rows438_0 : PaidTree.Certified ledger witness438 :=
  PaidTree.certify check438_0

def face438 : Ticket ledger :=
  PaidTree.finishCover rows438_0 22835963338528226993624220846002635240166696597 (by decide +kernel)

def witness440 : List (Row 7) := [(1,![-1160,-3512,-6028,234,2022,4362,-4583]), (1,![5006,-8049,-2250,8245,-1729,-5991,2062]), (1,![8510,4779,-2523,5484,-9394,-5198,-763]), (1,![1072,122,7226,1367,2158,-4247,8611])]

theorem check440_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,7,9,10,15,43,50,52,108,114,126,127,154]) witness440 := by
  decide +kernel

def rows440_0 : PaidTree.Certified ledger witness440 :=
  PaidTree.certify check440_0

def face440 : Ticket ledger :=
  PaidTree.finishCover rows440_0 22835963338528226993624220845969421192914830997 (by decide +kernel)

def witness441 : List (Row 7) := [(1,![7766,868,-6275,7145,-4544,-1541,-371]), (1,![-5647,-5996,-5845,-2858,4735,5472,-6536]), (1,![1468,-7918,2735,5894,-445,-7316,3622]), (1,![-2370,757,4354,-2452,7531,3759,6634])]

theorem check441_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,7,9,10,15,43,49,50,108,114,126,127,154]) witness441 := by
  decide +kernel

def rows441_0 : PaidTree.Certified ledger witness441 :=
  PaidTree.certify check441_0

def face441 : Ticket ledger :=
  PaidTree.finishCover rows441_0 22835963338528226993624220845965480543240881813 (by decide +kernel)

def witness447 : List (Row 7) := [(1,![-4968,6168,3750,-8867,2538,6604,-990]), (1,![7609,6966,6538,3607,-5265,-4347,5495]), (1,![3905,1381,-4112,2865,-7481,-5360,-5002]), (1,![-1464,-3392,-5124,386,-3137,-2956,-6618])]

theorem check447_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,9,10,13,14,17,18,19,23,25,48,49,51,52,58]) witness447 := by
  decide +kernel

def rows447_0 : PaidTree.Certified ledger witness447 :=
  PaidTree.certify check447_0

theorem check447_1 :
    Thirteen.Loss.Test (select ledger ![139,155]) witness447 := by
  decide +kernel

def rows447_1 : PaidTree.Certified ledger witness447 :=
  PaidTree.certify check447_1

def face447 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows447_0 rows447_1) 45672623064878170275838324013875694826110740211 (by decide +kernel)

def witness501 : List (Row 7) := [(1,![-7172,1746,1087,-8823,9796,9307,1038]), (1,![2222,-3684,-9122,4409,524,1139,-2323]), (1,![-2234,-3528,-2464,-308,-26,-543,-3463]), (1,![-6214,-8421,-3086,-1613,-1934,-3432,-9029])]

theorem check501_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,7,10,11,12,13,14,19,20,27,48,49,79,94,139,155]) witness501 := by
  decide +kernel

def rows501_0 : PaidTree.Certified ledger witness501 :=
  PaidTree.certify check501_0

def face501 : Ticket ledger :=
  PaidTree.finishCover rows501_0 45672623064878170295645969105056600763584249063 (by decide +kernel)

def witness446 : List (Row 7) := [(1,![1167,-1362,-5081,2346,2884,2675,1674]), (1,![2752,8674,6104,-3473,2969,6169,9452]), (1,![-5872,1319,5303,-7586,5036,4827,1064]), (1,![7521,4598,2964,4987,-7582,-5610,2588])]

theorem check446_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,9,10,11,12,14,17,18,19,20,21,49,139,145,155,156]) witness446 := by
  decide +kernel

def rows446_0 : PaidTree.Certified ledger witness446 :=
  PaidTree.certify check446_0

def face446 : Ticket ledger :=
  PaidTree.finishCover rows446_0 137061076888456663909851697494893413027010207335 (by decide +kernel)

def witness448 : List (Row 7) := [(1,![783,-6725,-1139,5748,-6274,-9110,-5312]), (1,![-9032,-7140,-2640,-5274,7100,3828,-4222]), (1,![-497,-242,8993,169,3195,-640,6778]), (1,![4188,-1928,-3290,6253,-26,-1391,2827])]

theorem check448_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,7,9,10,13,14,19,20,23,25,49,58,139]) witness448 := by
  decide +kernel

def rows448_0 : PaidTree.Certified ledger witness448 :=
  PaidTree.certify check448_0

def face448 : Ticket ledger :=
  PaidTree.finishCover rows448_0 696898287454081973172991484813587445737185 (by decide +kernel)

def witness450 : List (Row 7) := [(1,![490,-3184,4702,3218,-1869,-5521,1349]), (1,![8177,1758,-3060,8715,-9086,-6904,738]), (1,![5706,7152,921,2048,-928,2412,6358]), (1,![567,5967,8226,-3079,3615,4002,7562])]

theorem check450_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,9,10,14,20,21,23,25,49,58,139]) witness450 := by
  decide +kernel

def rows450_0 : PaidTree.Certified ledger witness450 :=
  PaidTree.certify check450_0

def face450 : Ticket ledger :=
  PaidTree.finishCover rows450_0 696898287454081973172991484813587447301861 (by decide +kernel)

def witness452 : List (Row 7) := [(1,![5883,3752,-4132,3646,-9490,-6290,-5289]), (1,![7978,9,1977,8155,-2144,-7093,7105]), (1,![1202,5618,4995,-1631,-2305,-3116,2259]), (1,![516,-7371,-7352,4186,-64,625,-4052])]

theorem check452_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,9,10,11,12,13,14,15,16,48,139]) witness452 := by
  decide +kernel

def rows452_0 : PaidTree.Certified ledger witness452 :=
  PaidTree.certify check452_0

def face452 : Ticket ledger :=
  PaidTree.finishCover rows452_0 696898287454081973172991196301736273903318 (by decide +kernel)

def witness453 : List (Row 7) := [(1,![-9374,-3026,-855,-8633,7907,7214,-4363]), (1,![-2887,-7095,2576,866,-3173,-6402,-3068]), (1,![1938,-6006,-8890,4723,-4508,-2013,-7267]), (1,![34,-2094,3684,1545,2660,-1701,4325])]

theorem check453_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,10,12,13,14,15,16,17,31,48,52,139]) witness453 := by
  decide +kernel

def rows453_0 : PaidTree.Certified ledger witness453 :=
  PaidTree.certify check453_0

def face453 : Ticket ledger :=
  PaidTree.finishCover rows453_0 696898287454081973172991200805338048885973 (by decide +kernel)

def witness454 : List (Row 7) := [(1,![-6624,-7531,-2133,-2779,8497,7829,-164]), (1,![5301,-4714,-8210,7783,-5075,-5088,-3990]), (1,![-887,-4566,-3145,1470,846,189,-1866]), (1,![5217,444,4259,5433,1147,-3573,8975])]

theorem check454_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,7,9,10,11,12,13,14,16,48,49,139]) witness454 := by
  decide +kernel

def rows454_0 : PaidTree.Certified ledger witness454 :=
  PaidTree.certify check454_0

def face454 : Ticket ledger :=
  PaidTree.finishCover rows454_0 696898287454081973172991196864686227291862 (by decide +kernel)

def witness455 : List (Row 7) := [(1,![8913,1138,1701,8038,-7690,-8684,3852]), (1,![3755,7570,-139,-764,815,4404,3909]), (1,![-1524,3318,8254,-2966,5368,1931,8251]), (1,![-2029,5511,5379,-5098,-3371,-1198,-1332])]

theorem check455_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,10,12,16,32,36,48,49,52,94,139]) witness455 := by
  decide +kernel

def rows455_0 : PaidTree.Certified ledger witness455 :=
  PaidTree.certify check455_0

def face455 : Ticket ledger :=
  PaidTree.finishCover rows455_0 696898287454101780213619767452757255066823 (by decide +kernel)

def witness470 : List (Row 7) := [(1,![7,3490,9391,-1702,1826,-968,9086]), (1,![2930,8685,-1455,-2525,2019,6472,4015]), (1,![2072,-2331,-3005,3809,297,-546,389]), (1,![-9332,-2635,799,-8729,9616,7539,-1074])]

theorem check470_0 :
    Thirteen.Loss.Test (select ledger ![0,2,6,9,10,12,13,14,15,16,17,18,19,21,25,31,32,43,48,49]) witness470 := by
  decide +kernel

def rows470_0 : PaidTree.Certified ledger witness470 :=
  PaidTree.certify check470_0

theorem check470_1 :
    Thirteen.Loss.Test (select ledger ![52,53,55,95,139,144,145,155,156,157,158,159,161]) witness470 := by
  decide +kernel

def rows470_1 : PaidTree.Certified ledger witness470 :=
  PaidTree.certify check470_1

def face470 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows470_0 rows470_1) 4338900584960001084408201208529661741569540093509 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
