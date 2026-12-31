import QubitMeasurements.Seven.TenJoint720Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness461 : List (Row 7) := [(1,![-1462,4007,-4837,-3676,7542,9489,902]), (1,![-5271,-3247,929,-2765,6412,2951,766]), (1,![-944,-8471,-8301,3431,374,-381,-6629]), (1,![8316,-1276,-2612,8188,1361,-1044,7392])]

theorem check461_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,10,11,12,14,15,16,19,27,48,56,71,79,155]) witness461 := by
  decide +kernel

def rows461_0 : PaidTree.Certified ledger witness461 :=
  PaidTree.certify check461_0

def face461 : Ticket ledger :=
  PaidTree.finishCover rows461_0 45671926166590716193865757846549232182807354567 (by decide +kernel)

def witness294 : List (Row 7) := [(1,![750,8581,7111,-4959,-912,2163,3524]), (1,![9850,3272,1656,8093,-5801,-5405,5497]), (1,![1137,2987,-6457,-1291,-4242,938,-6425]), (1,![1051,-2593,2229,2868,-6892,-8075,-4008])]

theorem check294_0 :
    Thirteen.Loss.Test (select ledger ![0,6,7,9,10,11,12,13,14,15,16,17,18,19,43,48,49,50,51,52]) witness294 := by
  decide +kernel

def rows294_0 : PaidTree.Certified ledger witness294 :=
  PaidTree.certify check294_0

theorem check294_1 :
    Thirteen.Loss.Test (select ledger ![53,56,73,75,79,144,148,155,161]) witness294 := by
  decide +kernel

def rows294_1 : PaidTree.Certified ledger witness294 :=
  PaidTree.certify check294_1

def face294 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows294_0 rows294_1) 2969054313496771573194641575352249341146418904769 (by decide +kernel)

def witness183 : List (Row 7) := [(1,![8820,2296,1269,7069,-7005,-6107,4287]), (1,![866,4002,1467,-2345,5225,6248,8862]), (1,![2982,8697,1668,-4504,-3495,3362,598]), (1,![3541,-1747,-9666,4923,3376,3515,1646])]

theorem check183_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,7,9,10,16,20,49,50,51,52,55,56,59,79,96,105,154]) witness183 := by
  decide +kernel

def rows183_0 : PaidTree.Certified ledger witness183 :=
  PaidTree.certify check183_0

theorem check183_1 :
    Thirteen.Loss.Test (select ledger ![165]) witness183 := by
  decide +kernel

def rows183_1 : PaidTree.Certified ledger witness183 :=
  PaidTree.certify check183_1

def face183 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows183_0 rows183_1) 46790888357672188781258895196713456535367261947559 (by decide +kernel)

def witness185 : List (Row 7) := [(1,![9834,3041,1095,7052,-7630,-6643,2932]), (1,![-618,-7658,-23,5292,-1026,-6553,-1266]), (1,![-1682,-103,-2732,-1778,-5496,-3038,-9355]), (1,![-255,5664,9556,-4368,-3241,-1916,1503])]

theorem check185_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,9,10,14,16,19,20,49,56,59,79,81,97]) witness185 := by
  decide +kernel

def rows185_0 : PaidTree.Certified ledger witness185 :=
  PaidTree.certify check185_0

def face185 : Ticket ledger :=
  PaidTree.finishCover rows185_0 158459347343726793056321095299 (by decide +kernel)

def witness186 : List (Row 7) := [(1,![-3069,3417,-680,-6502,7785,9390,4621]), (1,![5758,-1200,-8396,7491,-2865,-1801,-1550]), (1,![2215,1953,395,809,-4741,-2863,-2512]), (1,![-7246,-9113,-5373,-967,2947,-606,-8362])]

theorem check186_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,6,9,10,14,17,19,20,21,25,26,49,51,52,56,59,79]) witness186 := by
  decide +kernel

def rows186_0 : PaidTree.Certified ledger witness186 :=
  PaidTree.certify check186_0

theorem check186_1 :
    Thirteen.Loss.Test (select ledger ![81,97]) witness186 := by
  decide +kernel

def rows186_1 : PaidTree.Certified ledger witness186 :=
  PaidTree.certify check186_1

def face186 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows186_0 rows186_1) 158459347343733548455864976999 (by decide +kernel)

def witness188 : List (Row 7) := [(1,![-2386,-6287,-6029,2551,6822,2268,-436]), (1,![-3465,-1752,-4482,-2809,1336,2215,-7838]), (1,![3856,7573,-4615,-2178,3457,8167,6191]), (1,![8211,149,-4716,8991,-6302,-4819,130])]

theorem check188_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,14,16,20,50,55,56,58,59,79,81,97]) witness188 := by
  decide +kernel

def rows188_0 : PaidTree.Certified ledger witness188 :=
  PaidTree.certify check188_0

def face188 : Ticket ledger :=
  PaidTree.finishCover rows188_0 158459347344051615179444668037 (by decide +kernel)

def witness189 : List (Row 7) := [(1,![-6620,-612,-2962,-6767,9307,8715,-675]), (1,![3610,-41,-8643,3547,-1430,1133,-4250]), (1,![5387,9683,421,-1994,-1031,4741,6755]), (1,![-3756,2416,4041,-6134,-3202,-516,-5986])]

theorem check189_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,16,20,49,50,55,56,59,79,81,97]) witness189 := by
  decide +kernel

def rows189_0 : PaidTree.Certified ledger witness189 :=
  PaidTree.certify check189_0

def face189 : Ticket ledger :=
  PaidTree.finishCover rows189_0 158459347343763947753246361221 (by decide +kernel)

def witness194 : List (Row 7) := [(1,![9391,5769,488,6116,-1468,-192,8153]), (1,![-491,6211,5274,-4284,2611,3440,4481]), (1,![-638,2712,8439,-2151,-4840,-4343,311]), (1,![3337,-4558,-841,6292,-8221,-8322,-3651])]

theorem check194_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,7,8,10,11,12,14,18,19,20,48,49,94]) witness194 := by
  decide +kernel

def rows194_0 : PaidTree.Certified ledger witness194 :=
  PaidTree.certify check194_0

def face194 : Ticket ledger :=
  PaidTree.finishCover rows194_0 19807040628566928823317978543 (by decide +kernel)

def witness193 : List (Row 7) := [(1,![5149,8917,3559,-1929,-103,4337,7233]), (1,![-6387,-2563,-3468,-4353,9972,8520,2426]), (1,![-1616,924,-5624,-2585,-674,2322,-5684]), (1,![5483,-3612,-6608,8404,273,-1788,3078])]

theorem check193_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,7,8,9,10,14,19,48,49,51,52,94]) witness193 := by
  decide +kernel

def rows193_0 : PaidTree.Certified ledger witness193 :=
  PaidTree.certify check193_0

def face193 : Ticket ledger :=
  PaidTree.finishCover rows193_0 19807040628573684222757717931 (by decide +kernel)

def witness197 : List (Row 7) := [(1,![-9038,-4834,5209,-6129,2576,-837,-5298]), (1,![-3399,-1477,-926,-2489,8505,5762,5185]), (1,![-1486,6411,-1383,-7207,3742,8061,1447]), (1,![2130,5773,8371,-2066,-2648,-1045,6551])]

theorem check197_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,8,9,10,19,20,49,50,51,52,55,98]) witness197 := by
  decide +kernel

def rows197_0 : PaidTree.Certified ledger witness197 :=
  PaidTree.certify check197_0

def face197 : Ticket ledger :=
  PaidTree.finishCover rows197_0 316912650057101823420497659693 (by decide +kernel)

def witness201 : List (Row 7) := [(1,![-3866,-4749,5746,-127,3633,-1626,2431]), (1,![-1758,-7850,-7462,4159,888,-2320,-5418]), (1,![8992,2787,144,8357,-4403,-3586,6186]), (1,![1045,-2836,3356,3581,-8161,-8894,-5143])]

theorem check201_0 :
    Thirteen.Loss.Test (select ledger ![0,5,7,8,9,10,12,14,19,20,49,50,52,85,98]) witness201 := by
  decide +kernel

def rows201_0 : PaidTree.Certified ledger witness201 :=
  PaidTree.certify check201_0

def face201 : Ticket ledger :=
  PaidTree.finishCover rows201_0 316951335683291210957255628705 (by decide +kernel)

def witness204 : List (Row 7) := [(1,![-47,4669,537,-4127,-2307,2028,-2513]), (1,![-8597,-6874,-4134,-3741,6867,3133,-6003]), (1,![4806,-282,-8621,5318,1937,2537,3249]), (1,![1727,-5554,-2877,6377,-6614,-8923,-6861])]

theorem check204_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,7,8,9,10,14,20,49,51,52,85,98]) witness204 := by
  decide +kernel

def rows204_0 : PaidTree.Certified ledger witness204 :=
  PaidTree.certify check204_0

def face204 : Ticket ledger :=
  PaidTree.finishCover rows204_0 316951335683292336857161942951 (by decide +kernel)

def witness206 : List (Row 7) := [(1,![-8565,-4984,-2096,-5094,7929,4858,-3224]), (1,![-2720,-6098,-3540,2211,1124,-1684,-5809]), (1,![-3456,-1557,7890,-2294,-4284,-5781,-3802]), (1,![-2698,5960,4561,-7993,4182,6335,6434])]

theorem check206_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,5,8,9,10,12,14,19,48,51,52,55,85,94,100,109]) witness206 := by
  decide +kernel

def rows206_0 : PaidTree.Certified ledger witness206 :=
  PaidTree.certify check206_0

def face206 : Ticket ledger :=
  PaidTree.finishCover rows206_0 650324603643336519786012158220079 (by decide +kernel)

def witness208 : List (Row 7) := [(1,![-1058,997,7377,-1998,-4887,-4546,-3241]), (1,![1072,-4382,-143,5111,-5716,-7607,-6154]), (1,![674,-6151,-6748,6087,-1572,-4012,-5370]), (1,![-9862,-6477,83,-5728,6399,2312,-4770])]

theorem check208_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,5,8,9,19,48,49,51,52,55,85,100,109]) witness208 := by
  decide +kernel

def rows208_0 : PaidTree.Certified ledger witness208 :=
  PaidTree.certify check208_0

def face208 : Ticket ledger :=
  PaidTree.finishCover rows208_0 650304796602707954264563725632295 (by decide +kernel)

def witness122 : List (Row 7) := [(1,![-4567,526,5000,-7030,-6262,-6903,-5872]), (1,![-3563,-8031,-7434,2703,2638,3987,-7905]), (1,![4264,-126,-4338,5838,2053,3414,1642]), (1,![6946,5932,948,3029,-7043,-4977,-555])]

theorem check122_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,9,10,11,12,13,14,15,18,43,48,75]) witness122 := by
  decide +kernel

def rows122_0 : PaidTree.Certified ledger witness122 :=
  PaidTree.certify check122_0

def face122 : Ticket ledger :=
  PaidTree.finishCover rows122_0 37778932153228231770094 (by decide +kernel)

def witness215 : List (Row 7) := [(1,![3309,4894,-4418,78,-5546,1402,-6079]), (1,![4362,25,-7661,3874,1527,3735,-2118]), (1,![909,8711,3917,-3834,-630,1862,4815]), (1,![-8317,384,-2535,-8382,8154,8978,-5946])]

theorem check215_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,9,10,11,12,13,15,17,18,30,43,45,51,52,55,56,66]) witness215 := by
  decide +kernel

def rows215_0 : PaidTree.Certified ledger witness215 :=
  PaidTree.certify check215_0

theorem check215_1 :
    Thirteen.Loss.Test (select ledger ![75,80,90,98,111,113,118,121,126]) witness215 := by
  decide +kernel

def rows215_1 : PaidTree.Certified ledger witness215 :=
  PaidTree.certify check215_1

def face215 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows215_0 rows215_1) 88074335781048850523944614286682668685 (by decide +kernel)

def witness267 : List (Row 7) := [(1,![117,-1904,-3068,1249,5615,3141,1505]), (1,![-1245,736,9127,-1227,230,-4116,9100]), (1,![-7305,3245,19,-9755,7587,8199,-2809]), (1,![6712,9235,-2697,1326,-3292,2439,2647])]

theorem check267_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,9,10,12,13,15,17,30,43,51,52,55,56,57,66,75,78]) witness267 := by
  decide +kernel

def rows267_0 : PaidTree.Certified ledger witness267 :=
  PaidTree.certify check267_0

theorem check267_1 :
    Thirteen.Loss.Test (select ledger ![90,94,98,99,110,111,113,114,117,118,119,126]) witness267 := by
  decide +kernel

def rows267_1 : PaidTree.Certified ledger witness267 :=
  PaidTree.certify check267_1

def face267 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows267_0 rows267_1) 86268715202124798264583288366756443789 (by decide +kernel)

def witness222 : List (Row 7) := [(1,![-5799,-7801,-5459,-435,7356,3808,-5527]), (1,![-1362,3570,-3766,-4194,434,4869,-6494]), (1,![7502,946,-7455,6528,-1549,845,-532]), (1,![2868,-5049,-646,6292,-6579,-7814,-5194])]

theorem check222_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,6,9,10,11,12,14,15,16,17,18,22,25,26,27,45,46,51]) witness222 := by
  decide +kernel

def rows222_0 : PaidTree.Certified ledger witness222 :=
  PaidTree.certify check222_0

theorem check222_1 :
    Thirteen.Loss.Test (select ledger ![52,53,55,56,60,66,67,73,75,79,80,89,90,94,95,98,99,107,110,113]) witness222 := by
  decide +kernel

def rows222_1 : PaidTree.Certified ledger witness222 :=
  PaidTree.certify check222_1

theorem check222_2 :
    Thirteen.Loss.Test (select ledger ![114,115,117,121,126,145,160,161,162,167,168,176]) witness222 := by
  decide +kernel

def rows222_2 : PaidTree.Certified ledger witness222 :=
  PaidTree.certify check222_2

def face222 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows222_0 (PaidTree.union rows222_1 rows222_2)) 96352418488916015054830299055913380846776701990461005 (by decide +kernel)

def witness224 : List (Row 7) := [(1,![1227,2715,3705,-204,1508,216,7401]), (1,![8056,-505,93,9506,-9748,-8483,486]), (1,![5406,9480,-2395,-683,-1099,4234,3590]), (1,![-2086,1578,8973,-3017,-1216,-3170,5664])]

theorem check224_0 :
    Thirteen.Loss.Test (select ledger ![0,2,8,9,10,12,13,14,15,16,31,56,75,79,92]) witness224 := by
  decide +kernel

def rows224_0 : PaidTree.Certified ledger witness224 :=
  PaidTree.certify check224_0

def face224 : Ticket ledger :=
  PaidTree.finishCover rows224_0 4952402399055248967531099909 (by decide +kernel)

def witness226 : List (Row 7) := [(1,![2531,2388,-8920,771,189,4841,-3483]), (1,![-9005,-6175,-1718,-6105,3589,2322,-7725]), (1,![-2162,2329,584,-3491,9041,7142,5050]), (1,![-2794,7122,4137,-7066,2307,4488,1634])]

theorem check226_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,8,10,12,15,16,18,49,56,66,75,79,93]) witness226 := by
  decide +kernel

def rows226_0 : PaidTree.Certified ledger witness226 :=
  PaidTree.certify check226_0

def face226 : Ticket ledger :=
  PaidTree.finishCover rows226_0 9904162629984309309771978117 (by decide +kernel)

def witness227 : List (Row 7) := [(1,![4702,2492,-7975,2777,3657,5859,4463]), (1,![1530,-7644,-4879,7777,-2338,-6184,-4711]), (1,![8523,5686,2154,4375,-8850,-4906,2766]), (1,![-1700,1735,-2817,-3556,-1676,1830,-7086])]

theorem check227_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,8,9,10,16,49,51,56,66,75,79,93,98]) witness227 := by
  decide +kernel

def rows227_0 : PaidTree.Certified ledger witness227 :=
  PaidTree.certify check227_0

def face227 : Ticket ledger :=
  PaidTree.finishCover rows227_0 326816812687043911483761166213 (by decide +kernel)

def witness295 : List (Row 7) := [(1,![-8605,-1148,-2062,-7804,7777,7546,-2362]), (1,![-3559,1891,6571,-4505,-3087,-3027,-1605]), (1,![-814,6059,6850,-4219,2224,1919,4987]), (1,![-3551,-7640,-2374,988,-5002,-5494,-8183])]

theorem check295_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,7,10,11,12,14,15,18,43,48,49,56,75,79]) witness295 := by
  decide +kernel

def rows295_0 : PaidTree.Certified ledger witness295 :=
  PaidTree.certify check295_0

def face295 : Ticket ledger :=
  PaidTree.finishCover rows295_0 642241914581086810463367 (by decide +kernel)

def witness235 : List (Row 7) := [(1,![4708,607,3633,3877,-9111,-8775,-1368]), (1,![-6106,-5524,-3566,-1908,3279,2092,-8522]), (1,![3780,-7747,-5274,8734,319,-3625,-257]), (1,![-5122,-3013,6801,-2241,2474,-2338,5041])]

theorem check235_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,9,10,11,12,15,16,17,29,45,50,52,55,56,66,75,79,80]) witness235 := by
  decide +kernel

def rows235_0 : PaidTree.Certified ledger witness235 :=
  PaidTree.certify check235_0

theorem check235_1 :
    Thirteen.Loss.Test (select ledger ![98,121]) witness235 := by
  decide +kernel

def rows235_1 : PaidTree.Certified ledger witness235 :=
  PaidTree.certify check235_1

def face235 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows235_0 rows235_1) 2658456308484333044426976765998767623 (by decide +kernel)

def witness247 : List (Row 7) := [(1,![-5031,6823,7668,-7712,-62,941,1862]), (1,![-6937,-5398,-3057,-2794,7996,6073,-3099]), (1,![2692,3484,-4602,23,-5217,1053,-7153]), (1,![-4394,3485,-3264,-5718,2969,7817,-5978])]

theorem check247_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,7,9,10,12,15,50,51,52,56,75,80,98,113]) witness247 := by
  decide +kernel

def rows247_0 : PaidTree.Certified ledger witness247 :=
  PaidTree.certify check247_0

def face247 : Ticket ledger :=
  PaidTree.finishCover rows247_0 10384910630966417145827846556522119 (by decide +kernel)

def witness335 : List (Row 7) := [(1,![-4856,-2782,2180,-3046,8580,3625,5556]), (1,![-4294,-8740,-1298,1355,1878,-2270,-5486]), (1,![-1530,3982,-7677,-4987,4700,9029,-5477]), (1,![7458,86,-5883,8000,-865,-404,3002])]

theorem check335_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,15,43,49,51,56,75,79,98,113,114,115,116,126,127]) witness335 := by
  decide +kernel

def rows335_0 : PaidTree.Certified ledger witness335 :=
  PaidTree.certify check335_0

def face335 : Ticket ledger :=
  PaidTree.finishCover rows335_0 255367544413373184725360772249525716613 (by decide +kernel)

def witness333 : List (Row 7) := [(1,![-37,1131,5007,-390,3934,768,9440]), (1,![-2594,-9436,3241,4164,799,-6324,1086]), (1,![3586,3100,6203,1707,-8536,-7306,1236]), (1,![8966,239,-5092,8920,-3315,-2452,2855])]

theorem check333_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,15,43,49,50,51,56,75,79,98,113,114,115,116,126,127]) witness333 := by
  decide +kernel

def rows333_0 : PaidTree.Certified ledger witness333 :=
  PaidTree.certify check333_0

def face333 : Ticket ledger :=
  PaidTree.finishCover rows333_0 255367544413373184725361898149432558213 (by decide +kernel)

def witness255 : List (Row 7) := [(1,![-5968,-6567,-4402,-1470,5509,3049,-6378]), (1,![7163,-840,-7808,7429,90,862,1232]), (1,![-3609,-316,172,-3150,8326,5891,5693]), (1,![138,-7487,4428,5718,-529,-7432,5037])]

theorem check255_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,15,45,50,51,56,75,77,79,80,98,107,113,115,126,127]) witness255 := by
  decide +kernel

def rows255_0 : PaidTree.Certified ledger witness255 :=
  PaidTree.certify check255_0

def face255 : Ticket ledger :=
  PaidTree.finishCover rows255_0 255263860735480677427701209697005635205 (by decide +kernel)

def witness256 : List (Row 7) := [(1,![-2994,-4612,-4487,-1281,5373,5202,-676]), (1,![-2742,-2587,-6670,-2408,4202,6227,-2802]), (1,![4522,8168,-3410,698,-4597,577,-2002]), (1,![7941,2300,-4872,9594,5685,5814,9363])]

theorem check256_0 :
    Thirteen.Loss.Test (select ledger ![2,3,7,8,9,10,11,12,13,14,15,43,48,49,75]) witness256 := by
  decide +kernel

def rows256_0 : PaidTree.Certified ledger witness256 :=
  PaidTree.certify check256_0

def face256 : Ticket ledger :=
  PaidTree.finishCover rows256_0 37778932716178184929164 (by decide +kernel)

def witness259 : List (Row 7) := [(1,![-3954,1711,1905,-4809,3698,3428,722]), (1,![6871,-2970,-5937,8342,-1771,-1806,886]), (1,![-5816,-6839,-7810,-1693,4031,3710,-6233]), (1,![1821,6439,-310,-2097,8180,8438,7735])]

theorem check259_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,8,10,11,12,14,15,43,48,49,75,94]) witness259 := by
  decide +kernel

def rows259_0 : PaidTree.Certified ledger witness259 :=
  PaidTree.certify check259_0

def face259 : Ticket ledger :=
  PaidTree.finishCover rows259_0 19807078407498800576570908045 (by decide +kernel)

def witness261 : List (Row 7) := [(1,![6565,6473,-6644,2696,-1519,3968,-370]), (1,![3942,5935,6142,950,-5941,-4380,7262]), (1,![-6175,4145,2376,-8863,7889,7045,1368]), (1,![1791,-2381,3529,3640,384,-3925,6725])]

theorem check261_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,9,10,11,12,13,14,16,17,30,43,47,56,72,75,78]) witness261 := by
  decide +kernel

def rows261_0 : PaidTree.Certified ledger witness261 :=
  PaidTree.certify check261_0

def face261 : Ticket ledger :=
  PaidTree.finishCover rows261_0 344732825456612793876109 (by decide +kernel)

def witness262 : List (Row 7) := [(1,![-4807,-450,-4221,-4914,8639,8078,-2834]), (1,![8129,5881,-6245,4457,-4038,1659,-623]), (1,![-1782,-4274,-6200,676,576,1759,-9417]), (1,![2759,-6851,-2171,7450,-2953,-5374,-1697])]

theorem check262_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,9,10,11,12,13,14,15,16,30,43,75,78]) witness262 := by
  decide +kernel

def rows262_0 : PaidTree.Certified ledger witness262 :=
  PaidTree.certify check262_0

def face262 : Ticket ledger :=
  PaidTree.finishCover rows262_0 340010386775411622280717 (by decide +kernel)

def witness268 : List (Row 7) := [(1,![-1643,-1983,1218,-151,7179,2660,6727]), (1,![-2329,5043,6599,-5672,256,1019,4091]), (1,![3993,-3360,5726,7085,-6054,-9398,5152]), (1,![-8713,-7702,4708,-4194,3426,-1881,-3384])]

theorem check268_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,9,10,15,43,49,51,55,75,78,94,114]) witness268 := by
  decide +kernel

def rows268_0 : PaidTree.Certified ledger witness268 :=
  PaidTree.certify check268_0

def face268 : Ticket ledger :=
  PaidTree.finishCover rows268_0 20769207241519949505825341037381261 (by decide +kernel)

def witness270 : List (Row 7) := [(1,![-4209,-5938,-3987,-439,6756,3223,-1864]), (1,![-1503,2269,-6309,-3948,1328,5330,-7053]), (1,![-6988,-6934,5399,-2673,-284,-4367,-4626]), (1,![-5583,3390,3890,-8778,7245,6489,5036])]

theorem check270_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,9,10,15,43,45,48,49,51,55,75,78,79,98,100,114,126]) witness270 := by
  decide +kernel

def rows270_0 : PaidTree.Certified ledger witness270 :=
  PaidTree.certify check270_0

def face270 : Ticket ledger :=
  PaidTree.finishCover rows270_0 85091362502232949934980268645408605709 (by decide +kernel)

def witness212 : List (Row 7) := [(1,![2903,2069,4875,1149,-6823,-5836,2749]), (1,![1623,-5677,-1537,6248,-4459,-7946,-3313]), (1,![-34,6723,8242,-5474,-3596,84,4688]), (1,![-9430,-4275,2435,-5446,4539,1665,-7712])]

theorem check212_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,8,9,10,11,12,13,14,17,47,75]) witness212 := by
  decide +kernel

def rows212_0 : PaidTree.Certified ledger witness212 :=
  PaidTree.certify check212_0

def face212 : Ticket ledger :=
  PaidTree.finishCover rows212_0 37778932003694650228623 (by decide +kernel)

def witness272 : List (Row 7) := [(1,![-6043,779,-5552,-5651,4985,9061,-9181]), (1,![-234,-8817,-5666,4662,5503,1339,-742]), (1,![5220,3859,-3612,2157,-3762,504,-1718]), (1,![-6013,2597,4899,-6455,5540,3979,3490])]

theorem check272_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,9,10,11,12,13,16,17,18,43,47,53,55,75,98,120]) witness272 := by
  decide +kernel

def rows272_0 : PaidTree.Certified ledger witness272 :=
  PaidTree.certify check272_0

theorem check272_1 :
    Thirteen.Loss.Test (select ledger ![121,149,169,175]) witness272 := by
  decide +kernel

def rows272_1 : PaidTree.Certified ledger witness272 :=
  PaidTree.certify check272_1

def face272 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows272_0 rows272_1) 48638775203996299458482876029376338364717045255716495 (by decide +kernel)

def witness288 : List (Row 7) := [(1,![4190,-1714,-8605,5680,3086,2484,1012]), (1,![532,-7126,475,6129,-5029,-8324,-5386]), (1,![-6542,-6277,2912,-1959,6251,190,1108]), (1,![6272,2618,4150,5130,-5108,-4948,8290])]

theorem check288_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,7,9,10,12,14,16,17,26,75,82,84,121]) witness288 := by
  decide +kernel

def rows288_0 : PaidTree.Certified ledger witness288 :=
  PaidTree.certify check288_0

def face288 : Ticket ledger :=
  PaidTree.finishCover rows288_0 2658455991594048041131769661283849869 (by decide +kernel)

def witness292 : List (Row 7) := [(1,![-6060,-8170,-4068,-560,4418,1393,-8044]), (1,![3941,-3518,3253,6553,-8017,-9833,-326]), (1,![6222,-2225,-7701,7530,-895,-216,-1965]), (1,![-3001,-3988,3680,139,3923,-1141,5595])]

theorem check292_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,9,10,11,12,14,15,18,43,45,46,51,52,53,55,73,75,79]) witness292 := by
  decide +kernel

def rows292_0 : PaidTree.Certified ledger witness292 :=
  PaidTree.certify check292_0

theorem check292_1 :
    Thirteen.Loss.Test (select ledger ![90,94,95,98,114,115,117,121,126,161,168]) witness292 := by
  decide +kernel

def rows292_1 : PaidTree.Certified ledger witness292 :=
  PaidTree.certify check292_1

def face292 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows292_0 rows292_1) 377067422431460910405711839184496993204647781260813 (by decide +kernel)

def witness524 : List (Row 7) := [(1,![19,6663,-820,-5160,-969,4729,-2700]), (1,![-7488,1759,7477,-8239,2961,2296,1317]), (1,![-6203,-7245,-4931,-775,4080,1464,-8790]), (1,![2331,44,4369,2207,-8581,-8379,-3700])]

theorem check524_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,9,10,11,12,14,16,17,22,23,25,26,27,28,50,52]) witness524 := by
  decide +kernel

def rows524_0 : PaidTree.Certified ledger witness524 :=
  PaidTree.certify check524_0

theorem check524_1 :
    Thirteen.Loss.Test (select ledger ![53,55,65,67,73,75,76,79,83,85,88,89,98,121,122,141,145,149,154,160]) witness524 := by
  decide +kernel

def rows524_1 : PaidTree.Certified ledger witness524 :=
  PaidTree.certify check524_1

theorem check524_2 :
    Thirteen.Loss.Test (select ledger ![162,166,168,177,178,183]) witness524 := by
  decide +kernel

def rows524_2 : PaidTree.Certified ledger witness524 :=
  PaidTree.certify check524_2

def face524 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows524_0 (PaidTree.union rows524_1 rows524_2)) 12835125166380927753370156454191638887719657112682585679 (by decide +kernel)

def witness315 : List (Row 7) := [(1,![9946,2202,-2265,7386,-7732,-5378,310]), (1,![407,-6362,1359,4678,-3665,-7377,-2242]), (1,![949,1043,6866,508,-427,-3533,9660]), (1,![5,-7319,-6772,4826,5157,2040,-1239])]

theorem check315_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,9,10,11,12,15,43,45,50,52,55,75,79,98]) witness315 := by
  decide +kernel

def rows315_0 : PaidTree.Certified ledger witness315 :=
  PaidTree.certify check315_0

def face315 : Ticket ledger :=
  PaidTree.finishCover rows315_0 316913292298940722922943192583 (by decide +kernel)

def witness483 : List (Row 7) := [(1,![-4980,3121,8656,-6492,698,-1469,1587]), (1,![-6008,2319,-1178,-7447,3313,7532,-3787]), (1,![5932,8182,4848,1358,-2483,-1959,6231]), (1,![1974,4232,-397,-725,-9074,-6103,-6655])]

theorem check483_0 :
    Thirteen.Loss.Test (select ledger ![1,2,6,7,9,10,11,12,13,14,15,16,18,19,20,26,43,45,48,49]) witness483 := by
  decide +kernel

def rows483_0 : PaidTree.Certified ledger witness483 :=
  PaidTree.certify check483_0

theorem check483_1 :
    Thirteen.Loss.Test (select ledger ![51,53,55,73,75,76,79,81,94,98,114,117,126,139,155,156,161,167,169,175]) witness483 := by
  decide +kernel

def rows483_1 : PaidTree.Certified ledger witness483 :=
  PaidTree.certify check483_1

theorem check483_2 :
    Thirteen.Loss.Test (select ledger ![178,188]) witness483 := by
  decide +kernel

def rows483_2 : PaidTree.Certified ledger witness483 :=
  PaidTree.certify check483_2

def face483 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows483_0 (PaidTree.union rows483_1 rows483_2)) 392750811253603720904140728234961110818556110003469418182 (by decide +kernel)

def witness688 : List (Row 7) := [(1,![3509,-7029,-8102,7280,-3020,-3088,-4379]), (1,![4058,-1398,5771,5215,-4147,-7686,4858]), (1,![5470,3601,-736,3223,-8328,-4610,-1803]), (1,![6425,5971,-708,3066,2075,3181,7345])]

theorem check688_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,10,12,14,15,43,45,49,51,53,55,73,75,79,94,98,114,126]) witness688 := by
  decide +kernel

def rows688_0 : PaidTree.Certified ledger witness688 :=
  PaidTree.certify check688_0

theorem check688_1 :
    Thirteen.Loss.Test (select ledger ![161]) witness688 := by
  decide +kernel

def rows688_1 : PaidTree.Certified ledger witness688 :=
  PaidTree.certify check688_1

def face688 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows688_0 rows688_1) 2923003274746897197661758762981169778665231275141 (by decide +kernel)

def witness329 : List (Row 7) := [(1,![4007,746,4238,4304,-605,-3206,9785]), (1,![8849,6569,-4826,4581,-6817,-575,-775]), (1,![-793,-651,7428,-140,-6901,-7280,-973]), (1,![-2234,7473,1886,-7775,2348,6031,1641])]

theorem check329_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,15,45,49,51,55,75,79,80,98,114,115,126,127]) witness329 := by
  decide +kernel

def rows329_0 : PaidTree.Certified ledger witness329 :=
  PaidTree.certify check329_0

def face329 : Ticket ledger :=
  PaidTree.finishCover rows329_0 255274083069920766753830835536034563717 (by decide +kernel)

def witness486 : List (Row 7) := [(1,![-3324,-7564,-5673,1490,-2551,-4618,-9545]), (1,![8942,310,-1457,9273,-8083,-8367,2270]), (1,![-1737,-6514,-3144,2788,5301,805,1408]), (1,![-2441,-481,7470,-2001,-182,-2829,1314])]

theorem check486_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,9,10,12,14,16,17,18,20,45,49,50,52,55,75,80]) witness486 := by
  decide +kernel

def rows486_0 : PaidTree.Certified ledger witness486 :=
  PaidTree.certify check486_0

theorem check486_1 :
    Thirteen.Loss.Test (select ledger ![98,155,156]) witness486 := by
  decide +kernel

def rows486_1 : PaidTree.Certified ledger witness486 :=
  PaidTree.certify check486_1

def face486 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows486_0 rows486_1) 137015778499772148898509349829002617484136109767 (by decide +kernel)

def witness338 : List (Row 7) := [(1,![7157,2785,-6068,4700,-5608,-817,-3084]), (1,![-5562,1013,-1103,-5677,7493,7974,-871]), (1,![-3349,7118,120,-6741,-1464,4349,-5409]), (1,![-2571,-6366,-7869,465,3200,4101,-7775])]

theorem check338_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,9,10,12,15,17,45,50,52,55,75,80,98]) witness338 := by
  decide +kernel

def rows338_0 : PaidTree.Certified ledger witness338 :=
  PaidTree.certify check338_0

def face338 : Ticket ledger :=
  PaidTree.finishCover rows338_0 316913896761850521441437652613 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
