import QubitMeasurements.Seven.TenJoint58AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness239 : List (Row 7) := [(1,![2055,4523,724,5382,-1312,5633,-2665]), (1,![2738,6521,-1826,1920,-9894,-4991,7743]), (1,![-3623,3886,-9614,-6509,-589,-260,-2123]), (1,![-8668,-4679,-1924,4996,-112,-6578,-5330])]

theorem check239_0 :
    Thirteen.Loss.Test (select ledger ![37,75,79,81,82,83,86,88,103,105,106,107,108,110]) witness239 := by
  decide +kernel

def rows239_0 : PaidTree.Certified ledger witness239 :=
  PaidTree.certify check239_0

def face239 : Ticket ledger :=
  PaidTree.finishCover rows239_0 1916688111968548448019568786407424 (by decide +kernel)

def witness237 : List (Row 7) := [(1,![-392,-6472,3446,-3742,2541,-3947,2923]), (1,![5934,244,9047,3486,-296,3267,3286]), (1,![-7634,-7094,1684,6141,3742,-2366,-7935]), (1,![2515,-2775,1851,-6010,8913,8254,-4204])]

theorem check237_0 :
    Thirteen.Loss.Test (select ledger ![75,78,79,81,82,83,88,107,108,110,112]) witness237 := by
  decide +kernel

def rows237_0 : PaidTree.Certified ledger witness237 :=
  PaidTree.certify check237_0

def face237 : Ticket ledger :=
  PaidTree.finishCover rows237_0 6977149231010619218361660655796224 (by decide +kernel)

def witness238 : List (Row 7) := [(1,![1283,-3565,1586,-4907,4956,2398,-417]), (1,![-2768,-3315,-2674,-4007,7820,5079,-8094]), (1,![9022,2601,5835,-3720,2140,8088,4433]), (1,![3046,8337,-7501,-6782,-3112,1738,3826])]

theorem check238_0 :
    Thirteen.Loss.Test (select ledger ![75,78,79,81,82,83,86,88,107,108,112]) witness238 := by
  decide +kernel

def rows238_0 : PaidTree.Certified ledger witness238 :=
  PaidTree.certify check238_0

def face238 : Ticket ledger :=
  PaidTree.finishCover rows238_0 5679075093748164766565303754686464 (by decide +kernel)

def witness240 : List (Row 7) := [(1,![-6905,4505,-4621,6203,-3044,-595,-6769]), (1,![1328,1605,-2877,-4841,7774,8029,-5021]), (1,![5855,856,7694,5929,-418,5610,-1303]), (1,![-4031,-8739,3340,1707,5487,-1921,-5220])]

theorem check240_0 :
    Thirteen.Loss.Test (select ledger ![37,79,82,83,85,86,88,90,92,103,104,110]) witness240 := by
  decide +kernel

def rows240_0 : PaidTree.Certified ledger witness240 :=
  PaidTree.certify check240_0

def face240 : Ticket ledger :=
  PaidTree.finishCover rows240_0 1328504459392842089202391074209792 (by decide +kernel)

def witness241 : List (Row 7) := [(1,![-537,-717,-2647,-4382,-3807,-6620,7779]), (1,![5029,5460,2575,3267,-6461,1136,4923]), (1,![7088,1704,-354,-8371,5969,7394,2218]), (1,![4915,-8170,9285,-183,2847,-445,3211])]

theorem check241_0 :
    Thirteen.Loss.Test (select ledger ![78,79,82,83,85,86,88,90,92,104,110]) witness241 := by
  decide +kernel

def rows241_0 : PaidTree.Certified ledger witness241 :=
  PaidTree.certify check241_0

def face241 : Ticket ledger :=
  PaidTree.finishCover rows241_0 1318363254893247708893937303289856 (by decide +kernel)

def witness242 : List (Row 7) := [(1,![-6854,-2942,-1029,4777,-4139,-8978,-739]), (1,![787,-5320,821,-6747,2613,-4001,4485]), (1,![-3198,-7854,5308,2864,7326,1723,-6716]), (1,![6493,1152,8371,4841,-4728,-621,5849])]

theorem check242_0 :
    Thirteen.Loss.Test (select ledger ![37,79,81,83,86,88,90,92,95,103,104,110]) witness242 := by
  decide +kernel

def rows242_0 : PaidTree.Certified ledger witness242 :=
  PaidTree.certify check242_0

def face242 : Ticket ledger :=
  PaidTree.finishCover rows242_0 1328544032370621354473795906174976 (by decide +kernel)

def witness243 : List (Row 7) := [(1,![6727,5274,1259,-1209,2450,9616,-1103]), (1,![-5580,-6274,1536,2207,7229,2104,-9408]), (1,![4157,-4446,9600,2079,618,23,2302]), (1,![-2512,3610,1969,9451,-6429,-1756,-2227])]

theorem check243_0 :
    Thirteen.Loss.Test (select ledger ![78,79,81,86,88,90,92,95,104,107,108,110]) witness243 := by
  decide +kernel

def rows243_0 : PaidTree.Certified ledger witness243 :=
  PaidTree.certify check243_0

def face243 : Ticket ledger :=
  PaidTree.finishCover rows243_0 1805180648687260507423042768470016 (by decide +kernel)

def witness244 : List (Row 7) := [(1,![-444,8531,-5854,3330,-7001,-541,887]), (1,![-6104,-3757,3170,8591,-306,-2721,-6084]), (1,![-5235,-3009,-1678,1755,-4016,-9410,2254]), (1,![5926,2010,7269,3464,-5895,-1933,7556])]

theorem check244_0 :
    Thirteen.Loss.Test (select ledger ![78,79,81,83,86,88,90,107,108,110,113]) witness244 := by
  decide +kernel

def rows244_0 : PaidTree.Certified ledger witness244 :=
  PaidTree.certify check244_0

def face244 : Ticket ledger :=
  PaidTree.finishCover rows244_0 12169447399983256377287225204801536 (by decide +kernel)

def witness245 : List (Row 7) := [(1,![7754,1029,3291,-5887,-45,2198,7942]), (1,![-1468,-4200,-4092,-7312,9088,4606,-5368]), (1,![6035,6339,-402,-2565,1367,8356,348]), (1,![-1133,6411,-8500,-2298,-3940,-2026,2822])]

theorem check245_0 :
    Thirteen.Loss.Test (select ledger ![78,79,81,83,86,88,90,95,107,108,113]) witness245 := by
  decide +kernel

def rows245_0 : PaidTree.Certified ledger witness245 :=
  PaidTree.certify check245_0

def face245 : Ticket ledger :=
  PaidTree.finishCover rows245_0 10871412799430806602323397894471680 (by decide +kernel)

def witness246 : List (Row 7) := [(1,![-5999,-8924,-1237,-4375,9039,-382,-6072]), (1,![-7620,115,-6731,1426,-1135,-3888,-5090]), (1,![409,2341,-6501,-7917,-3109,-5167,5837]), (1,![2400,3853,-3299,-4016,2705,7617,-1767])]

theorem check246_0 :
    Thirteen.Loss.Test (select ledger ![37,79,81,82,83,86,90,92,95,103,104,107,108,109,110,112]) witness246 := by
  decide +kernel

def rows246_0 : PaidTree.Certified ledger witness246 :=
  PaidTree.certify check246_0

def face246 : Ticket ledger :=
  PaidTree.finishCover rows246_0 7656655524060635983858786281455616 (by decide +kernel)

def witness248 : List (Row 7) := [(1,![-6846,-7801,2216,3948,2748,-3967,-5795]), (1,![2334,4799,-3109,-1957,-6614,-5464,8065]), (1,![-6889,-48,-7766,149,-2548,-7296,-1140]), (1,![-454,-4011,-5009,-8974,6495,1074,-236])]

theorem check248_0 :
    Thirteen.Loss.Test (select ledger ![78,79,81,82,86,90,92,95,104,107,108,110]) witness248 := by
  decide +kernel

def rows248_0 : PaidTree.Certified ledger witness248 :=
  PaidTree.certify check248_0

def face248 : Ticket ledger :=
  PaidTree.finishCover rows248_0 1805180344037953964536490742513664 (by decide +kernel)

def witness249 : List (Row 7) := [(1,![9664,4089,4036,-5701,937,6693,5875]), (1,![-2311,-3497,-5372,-7425,6678,2454,-4132]), (1,![676,6700,-4180,2923,-2403,4140,-2644]), (1,![890,5113,-6112,-1951,-6981,-5659,6435])]

theorem check249_0 :
    Thirteen.Loss.Test (select ledger ![78,79,81,82,83,90,95,107,108,110,112]) witness249 := by
  decide +kernel

def rows249_0 : PaidTree.Certified ledger witness249 :=
  PaidTree.certify check249_0

def face249 : Ticket ledger :=
  PaidTree.finishCover rows249_0 6977189773509126882702706440404992 (by decide +kernel)

def witness251 : List (Row 7) := [(1,![-559,1990,2395,5679,177,4279,-4983]), (1,![6550,-1678,9098,-2391,2692,4763,3581]), (1,![-4756,-8634,-481,-3213,9090,2074,-7856]), (1,![-5843,-4320,3352,7190,-3172,-7395,-777])]

theorem check251_0 :
    Thirteen.Loss.Test (select ledger ![78,79,81,82,83,90,95,96,108,109,112]) witness251 := by
  decide +kernel

def rows251_0 : PaidTree.Certified ledger witness251 :=
  PaidTree.certify check251_0

def face251 : Ticket ledger :=
  PaidTree.finishCover rows251_0 6165972617525574330082409932914688 (by decide +kernel)

def witness252 : List (Row 7) := [(1,![-8693,-7006,-4754,640,4878,-2973,-9230]), (1,![4871,-801,-472,-9341,7523,8555,-1002]), (1,![-511,-7060,8735,3449,3360,1436,-2375]), (1,![-647,638,-927,646,-2882,-3987,2853])]

theorem check252_0 :
    Thirteen.Loss.Test (select ledger ![78,79,81,82,83,86,95,96,108,109,112]) witness252 := by
  decide +kernel

def rows252_0 : PaidTree.Certified ledger witness252 :=
  PaidTree.certify check252_0

def face252 : Ticket ledger :=
  PaidTree.finishCover rows252_0 6165971456956787500038402214985728 (by decide +kernel)

def witness254 : List (Row 7) := [(1,![6432,2587,7416,5452,-7199,-1640,4127]), (1,![-3873,-5747,2596,773,-3273,-9790,3429]), (1,![1268,-3292,-2405,-6605,4403,-131,2599]), (1,![6480,7030,-5698,-5102,-4249,1199,8027])]

theorem check254_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,79,80,81,86,87,88,90,92]) witness254 := by
  decide +kernel

def rows254_0 : PaidTree.Certified ledger witness254 :=
  PaidTree.certify check254_0

def face254 : Ticket ledger :=
  PaidTree.finishCover rows254_0 6735624651312563977218686976 (by decide +kernel)

def witness255 : List (Row 7) := [(1,![-7705,-4744,-3628,-3445,1796,-6201,850]), (1,![-2742,-2656,6519,8298,-7162,-6412,-814]), (1,![-5371,7360,-5401,3081,-2331,2914,-4625]), (1,![2060,4031,-3893,-3126,-6326,-3451,8787])]

theorem check255_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,79,80,85,86,87,88,90,92,100,103]) witness255 := by
  decide +kernel

def rows255_0 : PaidTree.Certified ledger witness255 :=
  PaidTree.certify check255_0

def face255 : Ticket ledger :=
  PaidTree.finishCover rows255_0 11415627294479965616322788720640 (by decide +kernel)

def witness256 : List (Row 7) := [(1,![1264,-2192,-4505,-7625,-1612,-4348,8889]), (1,![-5293,2694,-7462,-3138,7340,6523,-3436]), (1,![-7069,-9281,945,-5343,6223,-5983,959]), (1,![-4516,1338,-4807,-1854,-2188,-1650,2871])]

theorem check256_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,77,79,80,81,87,90,101,114]) witness256 := by
  decide +kernel

def rows256_0 : PaidTree.Certified ledger witness256 :=
  PaidTree.certify check256_0

def face256 : Ticket ledger :=
  PaidTree.finishCover rows256_0 20771724132499114594738349086343168 (by decide +kernel)

def witness257 : List (Row 7) := [(1,![2347,-823,7878,7170,-2610,-632,-4914]), (1,![5065,-568,2172,-147,-8511,-5752,7104]), (1,![-3812,-9948,1380,-6160,4394,-7544,3695]), (1,![-7365,5,-5595,-3254,-1192,-3095,3422])]

theorem check257_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,79,80,81,85,87,90,101,114]) witness257 := by
  decide +kernel

def rows257_0 : PaidTree.Certified ledger witness257 :=
  PaidTree.certify check257_0

def face257 : Ticket ledger :=
  PaidTree.finishCover rows257_0 20771724171165851356475004096086016 (by decide +kernel)

def witness258 : List (Row 7) := [(1,![8343,3743,499,-1741,-6430,-791,7870]), (1,![261,-4199,9030,3857,-6207,-7817,2968]), (1,![-5244,-7981,-3336,-7083,4315,-5941,2901]), (1,![1675,-2155,-2656,-5648,1223,-1717,4563])]

theorem check258_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,77,79,81,87,88,90,92,100,101,103]) witness258 := by
  decide +kernel

def rows258_0 : PaidTree.Certified ledger witness258 :=
  PaidTree.certify check258_0

def face258 : Ticket ledger :=
  PaidTree.finishCover rows258_0 13950813798099288481373244882944 (by decide +kernel)

def witness259 : List (Row 7) := [(1,![6429,-584,7054,3379,-7103,-2955,3906]), (1,![-602,-9751,4039,-3713,1776,-7377,3985]), (1,![-7438,1262,-2644,2615,-6731,-5508,1266]), (1,![1722,-1721,-5189,-8242,1031,-2547,8200])]

theorem check259_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,77,79,85,87,90,92,101,115]) witness259 := by
  decide +kernel

def rows259_0 : PaidTree.Certified ledger witness259 :=
  PaidTree.certify check259_0

def face259 : Ticket ledger :=
  PaidTree.finishCover rows259_0 41540916553457431019205680066199552 (by decide +kernel)

def witness260 : List (Row 7) := [(1,![8826,-1322,8162,1577,-3043,87,3649]), (1,![4191,-407,-4026,-7870,7156,4154,2422]), (1,![-2103,-9285,598,-5663,960,-8556,6227]), (1,![309,3442,-4097,-1870,-6213,-3085,6482])]

theorem check260_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,79,85,87,88,90,92,94,100,101,115]) witness260 := by
  decide +kernel

def rows260_0 : PaidTree.Certified ledger witness260 :=
  PaidTree.certify check260_0

def face260 : Ticket ledger :=
  PaidTree.finishCover rows260_0 41542204320564408170105165299318784 (by decide +kernel)

def witness261 : List (Row 7) := [(1,![1613,-1872,-4942,-6812,-1520,-4156,7951]), (1,![475,-6786,454,-6371,5946,-1753,1750]), (1,![-5476,-97,-6743,-2912,7884,5605,-5328]), (1,![8196,7101,-5466,-2124,-397,6944,2305])]

theorem check261_0 :
    Thirteen.Loss.Test (select ledger ![74,76,77,78,79,80,81,86,87,92,115]) witness261 := by
  decide +kernel

def rows261_0 : PaidTree.Certified ledger witness261 :=
  PaidTree.certify check261_0

def face261 : Ticket ledger :=
  PaidTree.finishCover rows261_0 41538380056931570416437952730103808 (by decide +kernel)

def witness262 : List (Row 7) := [(1,![-292,-4101,2867,-522,7310,5555,-6441]), (1,![8494,7447,-8021,-8490,968,7003,5927]), (1,![-3516,-4632,-1662,-3095,6641,1764,-4541]), (1,![-3922,-2501,-4967,-4248,1227,-4119,1655])]

theorem check262_0 :
    Thirteen.Loss.Test (select ledger ![76,78,79,80,81,86,87,88,90,92,115]) witness262 := by
  decide +kernel

def rows262_0 : PaidTree.Certified ledger witness262 :=
  PaidTree.certify check262_0

def face262 : Ticket ledger :=
  PaidTree.finishCover rows262_0 41538381604186614329779989126316032 (by decide +kernel)

def witness263 : List (Row 7) := [(1,![-2240,-1329,5732,4737,4492,3719,-8485]), (1,![-4823,5284,-494,7838,-5670,-103,-4000]), (1,![6093,3543,6878,3935,-6348,20,2784]), (1,![5880,7599,-4425,-785,2710,9281,-2058])]

theorem check263_0 :
    Thirteen.Loss.Test (select ledger ![76,77,78,79,80,81,87,88,90,92,115]) witness263 := by
  decide +kernel

def rows263_0 : PaidTree.Certified ledger witness263 :=
  PaidTree.certify check263_0

def face263 : Ticket ledger :=
  PaidTree.finishCover rows263_0 41538381526966477601895550591959040 (by decide +kernel)

def witness264 : List (Row 7) := [(1,![-5214,-3728,-580,-944,-6134,-9427,7002]), (1,![1068,-4329,-5067,-9470,7625,141,4301]), (1,![961,6776,-6611,-1951,-2012,2896,2931]), (1,![8410,-4629,5501,-2368,411,-1645,4885])]

theorem check264_0 :
    Thirteen.Loss.Test (select ledger ![74,76,77,79,80,85,86,87,100,101,115]) witness264 := by
  decide +kernel

def rows264_0 : PaidTree.Certified ledger witness264 :=
  PaidTree.certify check264_0

def face264 : Ticket ledger :=
  PaidTree.finishCover rows264_0 41542178092937641096656561190731776 (by decide +kernel)

def witness265 : List (Row 7) := [(1,![4042,-8315,5582,-3045,2225,-3865,3714]), (1,![-2294,5528,-1541,3869,-252,4245,-6051]), (1,![-4270,-213,7439,8702,-7163,-3760,-4082]), (1,![-7756,-492,-3332,92,-6608,-7272,5736])]

theorem check265_0 :
    Thirteen.Loss.Test (select ledger ![74,76,77,78,79,80,85,86,100,101,115]) witness265 := by
  decide +kernel

def rows265_0 : PaidTree.Certified ledger witness265 :=
  PaidTree.certify check265_0

def face265 : Ticket ledger :=
  PaidTree.finishCover rows265_0 41542177938497367640887684122017792 (by decide +kernel)

def witness266 : List (Row 7) := [(1,![-8803,4000,-6406,1317,-894,160,-2960]), (1,![-1542,79,-3551,-2835,-4830,-5294,7937]), (1,![-4040,-4545,6802,5355,-6537,-7818,560]), (1,![1945,-7957,-259,-7844,5755,-3288,5282])]

theorem check266_0 :
    Thirteen.Loss.Test (select ledger ![74,76,77,78,79,85,86,92,100,101,115]) witness266 := by
  decide +kernel

def rows266_0 : PaidTree.Certified ledger witness266 :=
  PaidTree.certify check266_0

def face266 : Ticket ledger :=
  PaidTree.finishCover rows266_0 41542182889048598962794154543808512 (by decide +kernel)

def witness267 : List (Row 7) := [(1,![-865,2782,-7550,-5632,-1169,-968,6309]), (1,![-4009,968,2744,6219,-9579,-6300,1446]), (1,![-9003,2852,-5751,1093,1622,1388,-5242]), (1,![-1450,-9120,1540,-5328,2057,-7578,5532])]

theorem check267_0 :
    Thirteen.Loss.Test (select ledger ![74,76,77,79,85,86,87,92,100,101,115]) witness267 := by
  decide +kernel

def rows267_0 : PaidTree.Certified ledger witness267 :=
  PaidTree.certify check267_0

def face267 : Ticket ledger :=
  PaidTree.finishCover rows267_0 41542183043488872418563031612522496 (by decide +kernel)

def witness268 : List (Row 7) := [(1,![-7146,-6036,2579,3520,-4144,-9385,913]), (1,![3808,-6215,272,-7409,7562,1003,2449]), (1,![5856,-1751,5561,1097,-4368,-2457,6017]), (1,![-337,4674,-7895,-5611,-2559,-2203,7546])]

theorem check268_0 :
    Thirteen.Loss.Test (select ledger ![76,78,79,80,85,86,87,88,90,92,115]) witness268 := by
  decide +kernel

def rows268_0 : PaidTree.Certified ledger witness268 :=
  PaidTree.certify check268_0

def face268 : Ticket ledger :=
  PaidTree.finishCover rows268_0 41538381640454388918218864367501312 (by decide +kernel)

def witness269 : List (Row 7) := [(1,![-4895,-4330,669,-83,6578,488,-5643]), (1,![1444,7781,3030,8858,-2810,6461,-7635]), (1,![-6674,-2208,1187,3280,-6873,-7606,1589]), (1,![5422,-3977,9431,3278,1251,393,-2703])]

theorem check269_0 :
    Thirteen.Loss.Test (select ledger ![77,79,80,85,87,88,90,94,100,101,115]) witness269 := by
  decide +kernel

def rows269_0 : PaidTree.Certified ledger witness269 :=
  PaidTree.certify check269_0

def face269 : Ticket ledger :=
  PaidTree.finishCover rows269_0 41542199369937618984472643115155456 (by decide +kernel)

def witness270 : List (Row 7) := [(1,![5928,6570,380,1534,3638,9544,-5664]), (1,![1190,-1275,-5498,-6658,7407,2832,417]), (1,![-2449,-3244,6287,4597,2240,764,-7373]), (1,![-7578,6683,-5484,5672,-5182,-536,-3656])]

theorem check270_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,80,85,88,90,94,100,101,115]) witness270 := by
  decide +kernel

def rows270_0 : PaidTree.Certified ledger witness270 :=
  PaidTree.certify check270_0

def face270 : Ticket ledger :=
  PaidTree.finishCover rows270_0 41542199215497345528703766046441472 (by decide +kernel)

def witness271 : List (Row 7) := [(1,![-745,-2234,6108,4451,3538,2822,-7659]), (1,![-5490,6808,-6950,3090,311,3748,-5990]), (1,![-4785,-6964,-3199,-5199,3616,-5253,2331]), (1,![6811,382,-2033,-6603,8619,7098,-81])]

theorem check271_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,85,88,90,92,94,100,101,115]) witness271 := by
  decide +kernel

def rows271_0 : PaidTree.Certified ledger witness271 :=
  PaidTree.certify check271_0

def face271 : Ticket ledger :=
  PaidTree.finishCover rows271_0 41542204166048576850610236468232192 (by decide +kernel)

def witness272 : List (Row 7) := [(1,![4678,7063,-2826,129,1958,7845,-1579]), (1,![-6498,5564,-4508,4193,-5295,-131,-2300]), (1,![5941,766,6718,3672,-8240,-2329,3236]), (1,![-755,-4306,-5151,-8301,-459,-5745,9040])]

theorem check272_0 :
    Thirteen.Loss.Test (select ledger ![76,77,79,80,85,87,88,92,94,100,115]) witness272 := by
  decide +kernel

def rows272_0 : PaidTree.Certified ledger witness272 :=
  PaidTree.certify check272_0

def face272 : Ticket ledger :=
  PaidTree.finishCover rows272_0 41539667782632838245536388729536512 (by decide +kernel)

def witness273 : List (Row 7) := [(1,![-2918,-6592,809,-2166,-3323,-7300,5948]), (1,![-2254,5165,5662,9132,-5945,1410,-6700]), (1,![-6530,5231,-8201,1664,175,1553,-3981]), (1,![6614,1579,-15,-3019,7319,6503,-1965])]

theorem check273_0 :
    Thirteen.Loss.Test (select ledger ![76,77,78,79,85,88,92,94,100,101,115]) witness273 := by
  decide +kernel

def rows273_0 : PaidTree.Certified ledger witness273 :=
  PaidTree.certify check273_0

def face273 : Ticket ledger :=
  PaidTree.finishCover rows273_0 41542202928184095428955875892527104 (by decide +kernel)

def witness274 : List (Row 7) := [(1,![4310,4123,6694,4963,754,6285,-7648]), (1,![3786,-7913,5341,-4004,-429,-4338,6307]), (1,![5147,-3869,1384,-4861,6707,2464,437]), (1,![6370,2324,-4972,-5974,7365,5966,1232])]

theorem check274_0 :
    Thirteen.Loss.Test (select ledger ![76,77,78,79,80,85,88,94,100,101,115]) witness274 := by
  decide +kernel

def rows274_0 : PaidTree.Certified ledger witness274 :=
  PaidTree.certify check274_0

def face274 : Ticket ledger :=
  PaidTree.finishCover rows274_0 41542197977632864107049405470736384 (by decide +kernel)

def witness275 : List (Row 7) := [(1,![716,1612,-2560,-3100,-1741,-424,4644]), (1,![-1493,6312,-2716,2586,3323,8577,-8702]), (1,![3485,-3907,7334,5220,-3087,-3794,147]), (1,![-9225,-6502,-5680,-7512,8740,-3440,-1631])]

theorem check275_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,77,79,81,83,84,85,86,87]) witness275 := by
  decide +kernel

def rows275_0 : PaidTree.Certified ledger witness275 :=
  PaidTree.certify check275_0

def face275 : Ticket ledger :=
  PaidTree.finishCover rows275_0 303081480870573967253962752 (by decide +kernel)

def witness276 : List (Row 7) := [(1,![-962,8750,-6179,2400,934,7862,-6083]), (1,![-787,-4372,-3342,-7279,5994,-565,1076]), (1,![6736,1839,-861,-6240,4383,5736,2573]), (1,![7284,956,7064,1515,-6631,-2226,7429])]

theorem check276_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,77,78,79,83,85,88,90,103]) witness276 := by
  decide +kernel

def rows276_0 : PaidTree.Certified ledger witness276 :=
  PaidTree.certify check276_0

def face276 : Ticket ledger :=
  PaidTree.finishCover rows276_0 10142801736165148342815108890624 (by decide +kernel)

def witness277 : List (Row 7) := [(1,![3940,879,-5616,-8884,7200,5997,934]), (1,![410,-6841,2663,-4174,-549,-7136,6133]), (1,![6111,-2197,7549,-431,-3218,-2733,6407]), (1,![-6852,-6898,-2087,-1856,6123,-2374,-4521])]

theorem check277_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,77,78,79,81,83,88,90,103]) witness277 := by
  decide +kernel

def rows277_0 : PaidTree.Certified ledger witness277 :=
  PaidTree.certify check277_0

def face277 : Ticket ledger :=
  PaidTree.finishCover rows277_0 10142765468390559903939867705344 (by decide +kernel)

def witness278 : List (Row 7) := [(1,![1471,1328,-7959,-9168,8375,6749,-1140]), (1,![-9073,-4956,-2550,1165,5286,-1348,-7653]), (1,![-994,8575,-4606,3817,-678,7237,-5830]), (1,![3810,342,2986,40,-1202,485,2472])]

theorem check278_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,78,79,81,83,86,88,90,92,103,120]) witness278 := by
  decide +kernel

def rows278_0 : PaidTree.Certified ledger witness278 :=
  PaidTree.certify check278_0

def face278 : Ticket ledger :=
  PaidTree.finishCover rows278_0 1329238143579364557333116538278903808 (by decide +kernel)

def witness279 : List (Row 7) := [(1,![-461,-987,2984,3394,-4074,-3696,1541]), (1,![-3440,-7274,-1955,-6277,7265,-2285,-773]), (1,![-9306,1754,-4817,4730,1284,863,-9276]), (1,![1152,6559,-8003,-5167,5381,8964,-3312])]

theorem check279_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,78,79,83,85,86,88,90,103]) witness279 := by
  decide +kernel

def rows279_0 : PaidTree.Certified ledger witness279 :=
  PaidTree.certify check279_0

def face279 : Ticket ledger :=
  PaidTree.finishCover rows279_0 10142878956301876227253643247616 (by decide +kernel)

def witness280 : List (Row 7) := [(1,![6399,1710,1225,-2820,2280,5252,1614]), (1,![-7107,-6429,3722,4402,5068,-202,-8733]), (1,![-2908,-5275,-5600,-8114,6966,-950,264]), (1,![262,-5281,7299,2610,-4536,-8453,4587])]

theorem check280_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,78,79,81,86,87,88,90,103]) witness280 := by
  decide +kernel

def rows280_0 : PaidTree.Certified ledger witness280 :=
  PaidTree.certify check280_0

def face280 : Ticket ledger :=
  PaidTree.finishCover rows280_0 10142987759625641543879366803456 (by decide +kernel)

def witness281 : List (Row 7) := [(1,![4293,8951,503,6118,-4956,5451,-1817]), (1,![4600,-2410,7930,1132,-7929,-7986,7336]), (1,![-6276,-1434,5943,7730,-1476,-2211,-6224]), (1,![-4583,-3464,-1234,-1228,3221,-1266,-2029])]

theorem check281_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,77,78,79,81,90,100,103,115]) witness281 := by
  decide +kernel

def rows281_0 : PaidTree.Certified ledger witness281 :=
  PaidTree.certify check281_0

def face281 : Ticket ledger :=
  PaidTree.finishCover rows281_0 41549784965190823439287305082241024 (by decide +kernel)

def witness282 : List (Row 7) := [(1,![8723,4792,2245,-1322,1598,7697,905]), (1,![-2534,8065,-3307,6425,-2996,4523,-5624]), (1,![4164,3329,485,-247,-8213,-3975,8106]), (1,![-366,940,-9153,-7543,4582,2115,1351])]

theorem check282_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,78,79,81,88,90,100,103,115]) witness282 := by
  decide +kernel

def rows282_0 : PaidTree.Certified ledger witness282 :=
  PaidTree.certify check282_0

def face282 : Ticket ledger :=
  PaidTree.finishCover rows282_0 41549785274656943794700895226167296 (by decide +kernel)

def witness283 : List (Row 7) := [(1,![9174,4574,2709,-664,-795,5993,2906]), (1,![1276,-6980,8719,3389,1856,-1342,-2171]), (1,![-3138,4568,2138,9380,-7253,-924,-3652]), (1,![-2085,3078,-3473,259,6580,7837,-8572])]

theorem check283_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,78,79,85,86,88,90,100,103]) witness283 := by
  decide +kernel

def rows283_0 : PaidTree.Certified ledger witness283 :=
  PaidTree.certify check283_0

def face283 : Ticket ledger :=
  PaidTree.finishCover rows283_0 11410519885123548711716948803584 (by decide +kernel)

def witness284 : List (Row 7) := [(1,![-5945,-3418,-6483,-6448,7470,-403,-337]), (1,![-7555,554,1233,6419,-3707,-2615,-4828]), (1,![1664,4906,601,4091,4805,8881,-8746]), (1,![-2186,7995,-7488,684,-2713,3755,-262])]

theorem check284_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,77,79,85,87,88,90,100,103]) witness284 := by
  decide +kernel

def rows284_0 : PaidTree.Certified ledger witness284 :=
  PaidTree.certify check284_0

def face284 : Ticket ledger :=
  PaidTree.finishCover rows284_0 11410597105260276596155483160576 (by decide +kernel)

def witness285 : List (Row 7) := [(1,![-1199,-6059,-48,-4857,615,-5975,5761]), (1,![-3377,2631,-3012,1156,4393,4776,-6567]), (1,![7836,-7506,8184,-2690,1691,-3173,4500]), (1,![5072,1,-4892,-8235,8800,5604,1846])]

theorem check285_0 :
    Thirteen.Loss.Test (select ledger ![37,74,76,77,78,79,85,90,100,103,115]) witness285 := by
  decide +kernel

def rows285_0 : PaidTree.Certified ledger witness285 :=
  PaidTree.certify check285_0

def face285 : Ticket ledger :=
  PaidTree.finishCover rows285_0 41549785001458598027726180323426304 (by decide +kernel)

def witness286 : List (Row 7) := [(1,![5050,3603,4724,3047,-5876,882,2235]), (1,![-7560,4137,-6850,2810,-2837,-1436,-2661]), (1,![-320,7867,1094,7099,730,7551,-9374]), (1,![-4150,-2828,5436,5692,-7542,-6334,159])]

theorem check286_0 :
    Thirteen.Loss.Test (select ledger ![37,76,77,78,79,85,88,94,100,103,115]) witness286 := by
  decide +kernel

def rows286_0 : PaidTree.Certified ledger witness286 :=
  PaidTree.certify check286_0

def face286 : Ticket ledger :=
  PaidTree.finishCover rows286_0 41549803880025307663843893954215936 (by decide +kernel)

def witness287 : List (Row 7) := [(1,![-319,-3917,-5738,-9432,5454,-1603,4106]), (1,![1255,-6224,5398,-817,7038,1957,-3554]), (1,![1266,-6319,5269,-1048,-4493,-8331,7234]), (1,![-9834,-2443,-3185,3042,-719,-4916,-4260])]

theorem check287_0 :
    Thirteen.Loss.Test (select ledger ![37,77,78,79,85,88,90,94,100,103,115]) witness287 := by
  decide +kernel

def rows287_0 : PaidTree.Certified ledger witness287 :=
  PaidTree.certify check287_0

def face287 : Ticket ledger :=
  PaidTree.finishCover rows287_0 41549805117889789085498254529921024 (by decide +kernel)

def witness288 : List (Row 7) := [(1,![5087,-5007,7837,1519,-662,-6562,3750]), (1,![-3016,-2407,1640,1379,6188,2564,-6281]), (1,![7828,6697,3929,9659,-3544,7095,-4037]), (1,![-1931,-4927,4521,1573,6978,132,-5493])]

theorem check288_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,77,79,80,81,84,85,86,87,103]) witness288 := by
  decide +kernel

def rows288_0 : PaidTree.Certified ledger witness288 :=
  PaidTree.certify check288_0

def face288 : Ticket ledger :=
  PaidTree.finishCover rows288_0 10141499383047036620579494952960 (by decide +kernel)

def witness289 : List (Row 7) := [(1,![2762,-6916,9060,2322,3992,-4831,1974]), (1,![2348,4069,509,5635,138,6574,-4161]), (1,![-7892,-5123,-4199,-7849,4230,-4215,-1456]), (1,![4954,3057,-27,-1106,-8132,-3957,8755])]

theorem check289_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,77,79,81,83,84,85,86,103]) witness289 := by
  decide +kernel

def rows289_0 : PaidTree.Certified ledger witness289 :=
  PaidTree.certify check289_0

def face289 : Ticket ledger :=
  PaidTree.finishCover rows289_0 10141353103022863250449355505664 (by decide +kernel)

def witness290 : List (Row 7) := [(1,![-1316,-7450,-752,-7597,5293,-4260,3710]), (1,![-1470,-854,3301,3738,6463,5535,-9116]), (1,![8807,761,-540,-5152,5401,6130,1646]), (1,![4303,-6570,9393,1322,1017,-3689,644])]

theorem check290_0 :
    Thirteen.Loss.Test (select ledger ![74,75,77,78,79,80,85,86,87,92,115]) witness290 := by
  decide +kernel

def rows290_0 : PaidTree.Certified ledger witness290 :=
  PaidTree.certify check290_0

def face290 : Ticket ledger :=
  PaidTree.finishCover rows290_0 41538380093161566073013870809579520 (by decide +kernel)

def witness291 : List (Row 7) := [(1,![-7353,-5248,1160,1034,4175,-2767,-5118]), (1,![3597,-1341,-1969,-6990,8582,5855,-473]), (1,![4615,-8138,6498,-1689,929,-6528,5139]), (1,![-3417,2101,-7248,-6870,-2833,-3929,6867])]

theorem check291_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,79,80,85,86,87,90,92,115]) witness291 := by
  decide +kernel

def rows291_0 : PaidTree.Certified ledger witness291 :=
  PaidTree.certify check291_0

def face291 : Ticket ledger :=
  PaidTree.finishCover rows291_0 41538381330648258176038797207142400 (by decide +kernel)

def witness292 : List (Row 7) := [(1,![-7046,-1814,-6366,-5127,-2951,-6271,4924]), (1,![-5124,2146,-3762,1057,5792,6228,-6781]), (1,![-4474,-3077,5384,5595,255,-2821,-4948]), (1,![2017,-9090,4039,-6424,7593,-3729,2296])]

theorem check292_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,77,79,80,85,87,90,92,115]) witness292 := by
  decide +kernel

def rows292_0 : PaidTree.Certified ledger witness292 :=
  PaidTree.certify check292_0

def face292 : Ticket ledger :=
  PaidTree.finishCover rows292_0 41538381253428121448154358672785408 (by decide +kernel)

def witness293 : List (Row 7) := [(1,![-1675,-1266,-3395,-4241,-3958,-7211,8262]), (1,![-7867,-5653,5608,7352,-1647,-6209,-4767]), (1,![3210,534,-1293,-3699,1478,1629,2386]), (1,![4999,-8132,7438,-3775,8912,2601,-1816])]

theorem check293_0 :
    Thirteen.Loss.Test (select ledger ![75,78,79,80,85,86,87,88,90,92,115]) witness293 := by
  decide +kernel

def rows293_0 : PaidTree.Certified ledger witness293 :=
  PaidTree.certify check293_0

def face293 : Ticket ledger :=
  PaidTree.finishCover rows293_0 41538381640416609986355907205791744 (by decide +kernel)

def witness294 : List (Row 7) := [(1,![-2198,-8865,312,-7131,4395,-6156,3908]), (1,![608,-4518,9556,4733,1764,-1108,-3992]), (1,![7804,-863,1922,-4556,-1928,-1555,7538]), (1,![5820,-482,2207,-2444,8593,7645,-3457])]

theorem check294_0 :
    Thirteen.Loss.Test (select ledger ![75,77,78,79,80,85,87,88,90,92,115,116]) witness294 := by
  decide +kernel

def rows294_0 : PaidTree.Certified ledger witness294 :=
  PaidTree.certify check294_0

def face294 : Ticket ledger :=
  PaidTree.finishCover rows294_0 124615131299753715314959409938956288 (by decide +kernel)

def witness295 : List (Row 7) := [(1,![-2564,-381,2672,5652,-7635,-6908,2011]), (1,![99,-436,-5273,-8149,-2333,-5445,8717]), (1,![-7794,-7231,177,-913,4905,-4543,-3852]), (1,![-5714,6882,-8062,886,-3491,1407,-2260])]

theorem check295_0 :
    Thirteen.Loss.Test (select ledger ![37,75,79,80,85,86,87,88,90,92,115]) witness295 := by
  decide +kernel

def rows295_0 : PaidTree.Certified ledger witness295 :=
  PaidTree.certify check295_0

def face295 : Ticket ledger :=
  PaidTree.finishCover rows295_0 41538381640114378531452387351068672 (by decide +kernel)

def witness296 : List (Row 7) := [(1,![-8034,-830,292,5375,-1760,-2985,-4747]), (1,![4638,6971,2692,7381,-6157,4046,-1507]), (1,![-2564,5909,-5037,2512,2393,7780,-6190]), (1,![2711,-3973,8202,3211,7297,3765,-6071])]

theorem check296_0 :
    Thirteen.Loss.Test (select ledger ![37,75,77,79,80,85,87,88,90,92,103,104,115]) witness296 := by
  decide +kernel

def rows296_0 : PaidTree.Certified ledger witness296 :=
  PaidTree.certify check296_0

def face296 : Ticket ledger :=
  PaidTree.finishCover rows296_0 41568805177299719309203869693640704 (by decide +kernel)

def witness297 : List (Row 7) := [(1,![-864,-8590,2819,-4935,6890,-2647,316]), (1,![9126,1664,5447,646,-74,4616,2592]), (1,![-3835,-4840,7888,8656,126,-2712,-5674]), (1,![1114,4,372,-528,-7245,-8019,7808])]

theorem check297_0 :
    Thirteen.Loss.Test (select ledger ![37,75,78,79,80,81,86,87,88,90,92,103,104,115]) witness297 := by
  decide +kernel

def rows297_0 : PaidTree.Certified ledger witness297 :=
  PaidTree.certify check297_0

def face297 : Ticket ledger :=
  PaidTree.finishCover rows297_0 41568805218554312903553090280488960 (by decide +kernel)

def witness298 : List (Row 7) := [(1,![-1939,5708,-8003,166,-8109,-2314,4122]), (1,![-216,-1372,5838,4228,-5256,-5440,1694]), (1,![6990,7889,1252,4638,-2440,7601,-1638]), (1,![6879,-1811,-529,-7783,-806,-2692,8800])]

theorem check298_0 :
    Thirteen.Loss.Test (select ledger ![75,77,78,79,80,81,87,88,90,92,115]) witness298 := by
  decide +kernel

def rows298_0 : PaidTree.Certified ledger witness298 :=
  PaidTree.certify check298_0

def face298 : Ticket ledger :=
  PaidTree.finishCover rows298_0 41538381526928698670032593430249472 (by decide +kernel)

def witness299 : List (Row 7) := [(1,![5912,4427,6546,6997,2750,8766,-6021]), (1,![-3558,7114,-4588,6541,-6901,2065,-2821]), (1,![6943,1982,1192,-2226,-6434,-2114,7281]), (1,![2042,5084,-5887,-1813,-1846,3795,1659])]

theorem check299_0 :
    Thirteen.Loss.Test (select ledger ![37,75,77,79,80,81,87,88,92,110,115]) witness299 := by
  decide +kernel

def rows299_0 : PaidTree.Certified ledger witness299 :=
  PaidTree.certify check299_0

def face299 : Ticket ledger :=
  PaidTree.finishCover rows299_0 42836454503320134836881422758707200 (by decide +kernel)

def witness300 : List (Row 7) := [(1,![-6202,2433,-7963,-1012,2657,3453,-3998]), (1,![-853,1926,5449,8506,2669,5796,-8982]), (1,![7485,8346,-2108,1283,-3469,6857,1512]), (1,![2184,-4548,1560,-4997,8588,2727,-1015])]

theorem check300_0 :
    Thirteen.Loss.Test (select ledger ![37,77,79,80,81,87,88,90,92,110,115]) witness300 := by
  decide +kernel

def rows300_0 : PaidTree.Certified ledger witness300 :=
  PaidTree.certify check300_0

def face300 : Ticket ledger :=
  PaidTree.finishCover rows300_0 42836455741222395190398740496121856 (by decide +kernel)

def witness319 : List (Row 7) := [(1,![-6695,-2311,-292,1538,4928,3704,-7685]), (1,![-1633,2614,-911,2872,-2437,449,-1403]), (1,![6795,9181,-6980,-3336,-5712,3239,6234]), (1,![2512,1877,-7095,-8845,6093,8693,-318])]

theorem check319_0 :
    Thirteen.Loss.Test (select ledger ![74,75,78,79,80,81,86,87,90,92,104,115]) witness319 := by
  decide +kernel

def rows319_0 : PaidTree.Certified ledger witness319 :=
  PaidTree.certify check319_0

def face319 : Ticket ledger :=
  PaidTree.finishCover rows319_0 41558663704286366712927389071966208 (by decide +kernel)

def witness302 : List (Row 7) := [(1,![-5894,-1013,5830,7342,-2197,-3532,-4665]), (1,![-1288,3658,229,5175,5000,8794,-8569]), (1,![-7906,-3534,-4670,-2921,2671,-2294,-1086]), (1,![-1032,-8549,6643,-3280,7938,-2217,-1898])]

theorem check302_0 :
    Thirteen.Loss.Test (select ledger ![74,75,77,78,79,80,81,87,90,92,115]) witness302 := by
  decide +kernel

def rows302_0 : PaidTree.Certified ledger witness302 :=
  PaidTree.certify check302_0

def face302 : Ticket ledger :=
  PaidTree.finishCover rows302_0 41538381217462578314619003286323200 (by decide +kernel)

def witness303 : List (Row 7) := [(1,![4524,8635,-9067,-6477,-4405,4624,5552]), (1,![-2371,1338,1116,5285,-3130,-1339,-2179]), (1,![-8565,-4530,-4025,-5125,7501,877,-5028]), (1,![-730,1763,-557,1958,3810,8720,-6255])]

theorem check303_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,79,80,81,86,87,90,92,103,104,115]) witness303 := by
  decide +kernel

def rows303_0 : PaidTree.Certified ledger witness303 :=
  PaidTree.certify check303_0

def face303 : Ticket ledger :=
  PaidTree.finishCover rows303_0 41568804908785961093235842842886144 (by decide +kernel)

def witness304 : List (Row 7) := [(1,![-9784,-7158,-2475,-5916,8201,-2136,-2895]), (1,![902,-3527,4296,-185,-320,-5329,2039]), (1,![-1777,5027,-2102,5383,905,8102,-6559]), (1,![535,3322,-8425,-5997,-5639,-1172,6665])]

theorem check304_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,77,79,80,81,87,90,101,115]) witness304 := by
  decide +kernel

def rows304_0 : PaidTree.Certified ledger witness304 :=
  PaidTree.certify check304_0

def face304 : Ticket ledger :=
  PaidTree.finishCover rows304_0 41540911566600646176997377241513984 (by decide +kernel)

def witness305 : List (Row 7) := [(1,![4303,100,705,-2228,-3115,-2939,5135]), (1,![-6690,-4122,-6373,-7023,8421,1694,-2754]), (1,![-3949,-9087,6617,-1297,2736,-8737,786]), (1,![-4594,-644,3885,6634,3446,3484,-8087])]

theorem check305_0 :
    Thirteen.Loss.Test (select ledger ![37,74,77,79,81,87,90,92,101,103,104,110,115]) witness305 := by
  decide +kernel

def rows305_0 : PaidTree.Certified ledger witness305 :=
  PaidTree.certify check305_0

def face305 : Ticket ledger :=
  PaidTree.finishCover rows305_0 42869414346153282979809435460829184 (by decide +kernel)

def witness315 : List (Row 7) := [(1,![8811,5573,4450,4878,-5426,3154,1636]), (1,![-4109,3196,395,7977,4643,8517,-9648]), (1,![2217,7575,-8546,574,-6553,4144,1994]), (1,![743,1151,2644,3494,-2456,-569,-490])]

theorem check315_0 :
    Thirteen.Loss.Test (select ledger ![74,75,77,79,81,87,92,101,102,104,110,115,117,118]) witness315 := by
  decide +kernel

def rows315_0 : PaidTree.Certified ledger witness315 :=
  PaidTree.certify check315_0

def face315 : Ticket ledger :=
  PaidTree.finishCover rows315_0 541324840925193562047613641076768768 (by decide +kernel)

def witness309 : List (Row 7) := [(1,![-5457,-1307,-7388,-4942,2497,272,-611]), (1,![4021,9761,-5089,5214,-6368,7691,-943]), (1,![811,-820,-4259,-6339,-4243,-5390,6617]), (1,![-7306,-1523,-1164,2860,5932,3420,-7411])]

theorem check309_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,77,79,81,87,102,103,104,110,115,117,118]) witness309 := by
  decide +kernel

def rows309_0 : PaidTree.Certified ledger witness309 :=
  PaidTree.certify check309_0

def face309 : Ticket ledger :=
  PaidTree.finishCover rows309_0 541332441877034774282501659138457600 (by decide +kernel)

def witness310 : List (Row 7) := [(1,![7191,-3769,5159,-3259,-628,-3330,7422]), (1,![-6784,-6027,-1587,-3706,1074,-8064,1713]), (1,![997,7028,-6961,-3103,-7485,-1261,6477]), (1,![1119,252,-4732,-8124,6512,4720,18])]

theorem check310_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,79,85,86,87,88,90,92,103,104]) witness310 := by
  decide +kernel

def rows310_0 : PaidTree.Certified ledger witness310 :=
  PaidTree.certify check310_0

def face310 : Ticket ledger :=
  PaidTree.finishCover rows310_0 30430385051198655161187000385536 (by decide +kernel)

def witness311 : List (Row 7) := [(1,![747,1757,-1746,-1145,7307,8692,-6842]), (1,![3180,-7301,2819,-6740,6501,-1370,3020]), (1,![-6836,-6510,5161,5828,2077,-3907,-6565]), (1,![6526,-1100,7896,4390,133,2700,-976])]

theorem check311_0 :
    Thirteen.Loss.Test (select ledger ![74,75,78,79,85,86,87,88,90,92,104]) witness311 := by
  decide +kernel

def rows311_0 : PaidTree.Certified ledger witness311 :=
  PaidTree.certify check311_0

def face311 : Ticket ledger :=
  PaidTree.finishCover rows311_0 20289180551604274852733229465600 (by decide +kernel)

def witness312 : List (Row 7) := [(1,![2576,-3783,421,-5429,9248,3467,-1026]), (1,![-9388,-1561,-2564,1562,2320,-1155,-4978]), (1,![1636,-9053,7195,-2619,1560,-7853,3701]), (1,![-1591,-1133,-6439,-7824,-2575,-4996,7775])]

theorem check312_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,77,78,79,85,87,90,103,115]) witness312 := by
  decide +kernel

def rows312_0 : PaidTree.Certified ledger witness312 :=
  PaidTree.certify check312_0

def face312 : Ticket ledger :=
  PaidTree.finishCover rows312_0 41548517505563095777134260820901888 (by decide +kernel)

def witness314 : List (Row 7) := [(1,![-5936,5230,-4053,5941,187,4657,-8258]), (1,![-5493,-8346,3186,-756,4337,-5064,-2200]), (1,![1039,715,7077,7946,-3250,144,-3212]), (1,![5788,-1569,4830,-990,8401,7254,-4077])]

theorem check314_0 :
    Thirteen.Loss.Test (select ledger ![75,77,78,79,85,88,90,92,104,115,116]) witness314 := by
  decide +kernel

def rows314_0 : PaidTree.Certified ledger witness314 :=
  PaidTree.certify check314_0

def face314 : Ticket ledger :=
  PaidTree.finishCover rows314_0 124635413553405936255096193653145600 (by decide +kernel)

def witness317 : List (Row 7) := [(1,![4234,6350,2381,7198,-7821,1315,1034]), (1,![-3110,-4986,7426,5247,5731,673,-6723]), (1,![4567,-4960,5397,-4376,-960,-6526,7253]), (1,![7178,3192,3168,1217,2246,7431,-1049])]

theorem check317_0 :
    Thirteen.Loss.Test (select ledger ![37,75,77,79,81,87,88,90,92,103,104,115]) witness317 := by
  decide +kernel

def rows317_0 : PaidTree.Certified ledger witness317 :=
  PaidTree.certify check317_0

def face317 : Ticket ledger :=
  PaidTree.finishCover rows317_0 41568805139823018901150365277749248 (by decide +kernel)

def witness318 : List (Row 7) := [(1,![8415,4814,4965,4243,-4366,2578,2428]), (1,![-2956,-5146,8069,3839,6512,-873,-4877]), (1,![-787,6882,-2786,8199,-1052,8890,-6563]), (1,![4450,1723,1567,-117,-6116,-3680,5219])]

theorem check318_0 :
    Thirteen.Loss.Test (select ledger ![74,75,77,79,81,92,102,103,104,110,115]) witness318 := by
  decide +kernel

def rows318_0 : PaidTree.Certified ledger witness318 :=
  PaidTree.certify check318_0

def face318 : Ticket ledger :=
  PaidTree.finishCover rows318_0 42871948254708974174422439328481280 (by decide +kernel)

def witness320 : List (Row 7) := [(1,![2938,1170,5403,4350,-6534,-4711,3572]), (1,![6631,-2327,2782,-6714,-41,-3056,7250]), (1,![-6862,-9296,2460,-3769,4863,-7497,-423]), (1,![543,2603,-7549,-4666,-5800,-3499,5871])]

theorem check320_0 :
    Thirteen.Loss.Test (select ledger ![74,75,77,78,79,81,90,92,100,104,115]) witness320 := by
  decide +kernel

def rows320_0 : PaidTree.Certified ledger witness320 :=
  PaidTree.certify check320_0

def face320 : Ticket ledger :=
  PaidTree.finishCover rows320_0 41559931121715027484157283703717888 (by decide +kernel)

def witness321 : List (Row 7) := [(1,![764,-5613,9700,1997,2267,-4598,-236]), (1,![-9239,-3908,-858,1495,3788,-1779,-5345]), (1,![2856,7285,1590,9133,-5225,5049,-3126]), (1,![-2426,-365,1622,3217,7294,7084,-7848])]

theorem check321_0 :
    Thirteen.Loss.Test (select ledger ![74,75,77,79,81,87,90,92,100,104,115]) witness321 := by
  decide +kernel

def rows321_0 : PaidTree.Certified ledger witness321 :=
  PaidTree.certify check321_0

def face321 : Ticket ledger :=
  PaidTree.finishCover rows321_0 41559931276155300939926160772431872 (by decide +kernel)

def witness322 : List (Row 7) := [(1,![6914,-655,-909,-7357,-2308,-2953,9266]), (1,![-2126,-8970,3927,-4690,8806,-1916,-1632]), (1,![-1112,2670,-8125,-4131,2563,4098,-629]), (1,![6813,3458,4208,2607,3246,8414,-3326])]

theorem check322_0 :
    Thirteen.Loss.Test (select ledger ![75,77,78,79,81,87,88,90,92,104,115]) witness322 := by
  decide +kernel

def rows322_0 : PaidTree.Certified ledger witness322 :=
  PaidTree.certify check322_0

def face322 : Ticket ledger :=
  PaidTree.finishCover rows322_0 41558663935323424520841911506829312 (by decide +kernel)

def witness323 : List (Row 7) := [(1,![5025,5110,-4000,-8932,-899,3393,5762]), (1,![-1958,-244,-2255,-2655,8191,6736,-7443]), (1,![-179,-8034,3931,-3531,3943,-4955,2651]), (1,![-8418,3042,-7966,-827,-4065,-4305,-2086])]

theorem check323_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,78,79,83,85,86,88,103,110]) witness323 := by
  decide +kernel

def rows323_0 : PaidTree.Certified ledger witness323 :=
  PaidTree.certify check323_0

def face323 : Ticket ledger :=
  PaidTree.finishCover rows323_0 1308215855612190566116645664718848 (by decide +kernel)

def witness324 : List (Row 7) := [(1,![560,-4302,8827,7647,2684,-71,-2716]), (1,![-7200,845,-3545,5872,-1895,-1464,-5753]), (1,![5198,8227,-2537,1353,-2348,8422,-421]), (1,![-4561,-3617,-1750,-2278,9147,5187,-7703])]

theorem check324_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,78,79,81,86,88,103,105,106,110]) witness324 := by
  decide +kernel

def rows324_0 : PaidTree.Certified ledger witness324 :=
  PaidTree.certify check324_0

def face324 : Ticket ledger :=
  PaidTree.finishCover rows324_0 1429910267294919443304420533600256 (by decide +kernel)

def witness325 : List (Row 7) := [(1,![-1574,-1186,-429,-189,7715,7803,-7433]), (1,![2698,-6835,8679,-902,4118,-2530,2843]), (1,![9472,7200,818,-2080,-3694,5326,5914]), (1,![-709,-96,4878,9737,-3139,-2079,-1292])]

theorem check325_0 :
    Thirteen.Loss.Test (select ledger ![74,75,78,79,81,83,86,88,105,106,110]) witness325 := by
  decide +kernel

def rows325_0 : PaidTree.Certified ledger witness325 :=
  PaidTree.certify check325_0

def face325 : Ticket ledger :=
  PaidTree.finishCover rows325_0 1419769072164500165009342866653184 (by decide +kernel)

def witness326 : List (Row 7) := [(1,![7109,6348,-2633,-4662,-2459,4105,5816]), (1,![730,5233,2303,8827,-6188,1564,-2106]), (1,![-659,2867,-3049,-542,6672,8862,-7511]), (1,![-6963,4907,-8857,194,-3335,-1466,-2303])]

theorem check326_0 :
    Thirteen.Loss.Test (select ledger ![37,74,78,79,83,85,86,88,90,103,110]) witness326 := by
  decide +kernel

def rows326_0 : PaidTree.Certified ledger witness326 :=
  PaidTree.certify check326_0

def face326 : Ticket ledger :=
  PaidTree.finishCover rows326_0 1308217093514450919633963402133504 (by decide +kernel)

def witness327 : List (Row 7) := [(1,![5185,8813,-5839,-3126,-3093,6789,2156]), (1,![1847,835,-633,-2250,-7039,-7307,7890]), (1,![-2578,4348,-1148,8131,-5159,372,-3278]), (1,![-7940,-1643,-8010,-4363,3775,-593,-4725])]

theorem check327_0 :
    Thirteen.Loss.Test (select ledger ![37,74,79,81,83,86,88,90,92,103,110]) witness327 := by
  decide +kernel

def rows327_0 : PaidTree.Certified ledger witness327 :=
  PaidTree.certify check327_0

def face327 : Ticket ledger :=
  PaidTree.finishCover rows327_0 1308222008704602017812530463768576 (by decide +kernel)

def witness328 : List (Row 7) := [(1,![1620,8641,-867,8727,-8806,9232,-5044]), (1,![-4925,-1936,340,2467,1108,-2532,-5111]), (1,![-1663,-4086,5945,4209,3407,-2264,-4106]), (1,![-8386,2207,-7986,-131,-3099,-1793,-5618])]

theorem check328_0 :
    Thirteen.Loss.Test (select ledger ![74,78,81,83,86,90,92,110,111,119,120]) witness328 := by
  decide +kernel

def rows328_0 : PaidTree.Certified ledger witness328 :=
  PaidTree.certify check328_0

def face328 : Ticket ledger :=
  PaidTree.finishCover rows328_0 1997736222600756758076327531965841408 (by decide +kernel)

def witness329 : List (Row 7) := [(1,![7490,2788,6227,661,-6475,-4371,9542]), (1,![-2115,2476,-1081,5825,-4168,-1758,-1474]), (1,![-3646,-1014,2362,7338,-4630,-6842,-178]), (1,![5110,9222,-7380,-3430,-4386,5566,2593])]

theorem check329_0 :
    Thirteen.Loss.Test (select ledger ![74,78,79,81,83,86,90,92,110,119,120]) witness329 := by
  decide +kernel

def rows329_0 : PaidTree.Certified ledger witness329 :=
  PaidTree.certify check329_0

def face329 : Ticket ledger :=
  PaidTree.finishCover rows329_0 1995140074172093807171869598388584448 (by decide +kernel)

def witness330 : List (Row 7) := [(1,![1462,-3397,-1447,-8491,9105,5407,-2176]), (1,![-8379,-7167,1749,3648,1658,-6396,-4152]), (1,![4722,864,1144,-3723,-3748,-3329,7926]), (1,![-2312,6028,-9670,-846,-524,4330,-3897])]

theorem check330_0 :
    Thirteen.Loss.Test (select ledger ![74,78,79,81,83,86,88,90,92,110,120]) witness330 := by
  decide +kernel

def rows330_0 : PaidTree.Certified ledger witness330 :=
  PaidTree.certify check330_0

def face330 : Ticket ledger :=
  PaidTree.finishCover rows330_0 1330526076589120880541311136973193216 (by decide +kernel)

def witness331 : List (Row 7) := [(1,![-6254,-7896,-87,-984,6683,-2877,-4294]), (1,![7137,2562,1993,-3876,-5279,-4749,9017]), (1,![3150,5217,635,2536,-3002,4765,257]), (1,![35,-1964,9777,8807,-4293,-6815,412])]

theorem check331_0 :
    Thirteen.Loss.Test (select ledger ![74,78,79,81,83,86,90,92,103,111,120]) witness331 := by
  decide +kernel

def rows331_0 : PaidTree.Certified ledger witness331 :=
  PaidTree.certify check331_0

def face331 : Ticket ledger :=
  PaidTree.finishCover rows331_0 1331834291699071403462310665956360192 (by decide +kernel)

def witness333 : List (Row 7) := [(1,![-2112,2270,-6922,-6059,4414,3297,-1387]), (1,![5015,-8670,6184,-6702,6517,-2655,4788]), (1,![-4283,-476,-1013,2871,5823,3590,-8282]), (1,![-7213,-4409,-3576,-3177,-2031,-8317,2558])]

theorem check333_0 :
    Thirteen.Loss.Test (select ledger ![37,74,77,79,83,85,88,90,92,103,104,110]) witness333 := by
  decide +kernel

def rows333_0 : PaidTree.Certified ledger witness333 :=
  PaidTree.certify check333_0

def face333 : Ticket ledger :=
  PaidTree.finishCover rows333_0 1328504377355891548790914421882880 (by decide +kernel)

def witness334 : List (Row 7) := [(1,![9143,5901,74,-2529,-7614,-1391,9123]), (1,![-3482,-2367,-1550,-970,2132,-1248,-1930]), (1,![1247,7585,-5797,2228,-1754,9188,-3479]), (1,![1644,1423,7998,9364,-5865,-3473,957])]

theorem check334_0 :
    Thirteen.Loss.Test (select ledger ![37,74,77,79,81,83,90,92,103,104,110,115]) witness334 := by
  decide +kernel

def rows334_0 : PaidTree.Certified ledger witness334 :=
  PaidTree.certify check334_0

def face334 : Ticket ledger :=
  PaidTree.finishCover rows334_0 42866878899881728167250941089677312 (by decide +kernel)

def witness338 : List (Row 7) := [(1,![-869,374,-352,1201,-7551,-7827,5192]), (1,![-5877,-9886,2038,-3787,6420,-5866,-1518]), (1,![5929,-511,390,-8020,-882,-2039,8050]), (1,![-5434,1357,-9775,-4459,980,380,-2433])]

theorem check338_0 :
    Thirteen.Loss.Test (select ledger ![37,77,79,81,83,88,90,92,103,104,108,110,115]) witness338 := by
  decide +kernel

def rows338_0 : PaidTree.Certified ledger witness338 :=
  PaidTree.certify check338_0

def face338 : Ticket ledger :=
  PaidTree.finishCover rows338_0 43191397763006275249447687254179840 (by decide +kernel)

def witness337 : List (Row 7) := [(1,![4510,6071,-4257,-3561,-3266,2545,4860]), (1,![312,6100,1580,9146,-6094,2375,-3163]), (1,![-4788,5057,-7338,880,3789,6295,-8060]), (1,![-7525,577,-5051,1698,-6149,-6945,1176])]

theorem check337_0 :
    Thirteen.Loss.Test (select ledger ![74,77,78,79,83,85,88,90,92,104,110]) witness337 := by
  decide +kernel

def rows337_0 : PaidTree.Certified ledger witness337 :=
  PaidTree.certify check337_0

def face337 : Ticket ledger :=
  PaidTree.finishCover rows337_0 1318363172856297168482460650962944 (by decide +kernel)

def witness339 : List (Row 7) := [(1,![-1437,-8591,6257,-2871,1462,-7757,3916]), (1,![-4970,-4707,1604,1893,7637,3191,-8329]), (1,![110,-1727,-5437,-8535,5864,2776,-429]), (1,![-8555,-1017,-5357,3913,-2267,-4682,-3884])]

theorem check339_0 :
    Thirteen.Loss.Test (select ledger ![74,77,78,79,81,83,88,90,92,107,110]) witness339 := by
  decide +kernel

def rows339_0 : PaidTree.Certified ledger witness339 :=
  PaidTree.certify check339_0

def face339 : Ticket ledger :=
  PaidTree.finishCover rows339_0 1460340003814084273011216168779776 (by decide +kernel)

def witness340 : List (Row 7) := [(1,![-7125,-8244,1362,-1550,1937,-8276,73]), (1,![-4183,4714,-1674,8524,-5608,-140,-3876]), (1,![5592,713,4675,89,-7427,-5522,8326]), (1,![657,-3048,8572,4991,3102,983,-3951])]

theorem check340_0 :
    Thirteen.Loss.Test (select ledger ![74,77,78,79,81,88,90,92,104,107,110]) witness340 := by
  decide +kernel

def rows340_0 : PaidTree.Certified ledger witness340 :=
  PaidTree.certify check340_0

def face340 : Ticket ledger :=
  PaidTree.finishCover rows340_0 1480622403746329386518130022416384 (by decide +kernel)

def witness341 : List (Row 7) := [(1,![-3883,-7492,1072,-5089,2034,-7628,2786]), (1,![3799,-558,6121,6138,5613,5026,-5323]), (1,![-1471,-1857,-662,-2410,7539,2547,-3435]), (1,![-8265,6332,-7805,5531,-2741,3170,-7217])]

theorem check341_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,77,79,83,85,88,92,103,104,110]) witness341 := by
  decide +kernel

def rows341_0 : PaidTree.Certified ledger witness341 :=
  PaidTree.certify check341_0

def face341 : Ticket ledger :=
  PaidTree.finishCover rows341_0 1328503139453631195273596684468224 (by decide +kernel)

def witness342 : List (Row 7) := [(1,![2187,2814,4030,8646,503,5050,-3997]), (1,![-4097,-1116,-4586,-3525,-1880,-3758,930]), (1,![-4854,-9512,5239,-2910,8251,-5118,-1830]), (1,![7406,-568,5938,-2081,-5302,-5845,8931])]

theorem check342_0 :
    Thirteen.Loss.Test (select ledger ![37,74,75,77,79,81,83,88,103,108,110]) witness342 := by
  decide +kernel

def rows342_0 : PaidTree.Certified ledger witness342 :=
  PaidTree.certify check342_0

def face342 : Ticket ledger :=
  PaidTree.finishCover rows342_0 1632734295480474521672830616076288 (by decide +kernel)

def witness343 : List (Row 7) := [(1,![-5785,732,-325,7427,409,1422,-6973]), (1,![1720,9178,-6854,2631,-6727,4379,298]), (1,![6163,2264,4930,2470,-6628,-2437,5620]), (1,![-5057,-3175,-5347,-5639,-3259,-8535,4436])]

theorem check343_0 :
    Thirteen.Loss.Test (select ledger ![37,75,77,79,81,88,92,103,104,106,108,110,115]) witness343 := by
  decide +kernel

def rows343_0 : PaidTree.Certified ledger witness343 :=
  PaidTree.certify check343_0

def face343 : Ticket ledger :=
  PaidTree.finishCover rows343_0 43272526153847215020709125124259840 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint58Alt
