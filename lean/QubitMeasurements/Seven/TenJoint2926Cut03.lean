import QubitMeasurements.Seven.TenJoint2926Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2926
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness221 : List (Row 7) := [(1,![-3093,3806,-8616,-6022,497,-1716,5407]), (1,![-6859,-2615,-2955,-4014,2147,1724,-6356]), (1,![-4946,-8406,2630,2612,-253,-7856,-1798]), (1,![4345,-2823,-3172,6383,9749,5686,5205])]

theorem check221_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,8,9,11,12,13,14,15,30,34,69,101,102,108]) witness221 := by
  decide +kernel

def rows221_0 : PaidTree.Certified ledger witness221 :=
  PaidTree.certify check221_0

def face221 : Ticket ledger :=
  PaidTree.finishCover rows221_0 332124457260386399002513199135695 (by decide +kernel)

def witness222 : List (Row 7) := [(1,![58,630,7604,-618,-8474,-1808,-6447]), (1,![-8657,-8616,257,-167,1122,-5602,-3499]), (1,![2168,-4777,5275,7479,5130,8061,-6696]), (1,![4490,-1594,3761,6606,633,552,951])]

theorem check222_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,9,11,12,13,14,15,16,17,30,34,61,66,69,70]) witness222 := by
  decide +kernel

def rows222_0 : PaidTree.Certified ledger witness222 :=
  PaidTree.certify check222_0

theorem check222_1 :
    Thirteen.Loss.Test (select ledger ![102,103,115]) witness222 := by
  decide +kernel

def rows222_1 : PaidTree.Certified ledger witness222 :=
  PaidTree.certify check222_1

def face222 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows222_0 rows222_1) 41553586675483206761312329494952855 (by decide +kernel)

def witness223 : List (Row 7) := [(1,![2922,7745,-6865,-4531,2469,6100,1173]), (1,![-268,-5639,-4850,4977,9621,3621,1895]), (1,![9036,902,1719,7386,1141,967,6125]), (1,![3115,2713,5134,329,55,6979,-7581])]

theorem check223_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,6,8,9,11,12,13,14,15,34,66,69,101,108]) witness223 := by
  decide +kernel

def rows223_0 : PaidTree.Certified ledger witness223 :=
  PaidTree.certify check223_0

def face223 : Ticket ledger :=
  PaidTree.finishCover rows223_0 327053854859547268372820150778701 (by decide +kernel)

def witness224 : List (Row 7) := [(1,![809,-6254,1848,6128,977,-4868,5752]), (1,![-8623,-4609,-7311,-4468,3063,-3222,2354]), (1,![4531,3868,-6564,1124,5174,4918,7196]), (1,![-2098,4963,-36,-6416,-7928,-6457,3090])]

theorem check224_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,8,9,11,12,13,14,15,30,34,66,69,101,108]) witness224 := by
  decide +kernel

def rows224_0 : PaidTree.Certified ledger witness224 :=
  PaidTree.certify check224_0

def face224 : Ticket ledger :=
  PaidTree.finishCover rows224_0 327053854859547268372821224520461 (by decide +kernel)

def witness225 : List (Row 7) := [(1,![4169,2362,-4372,882,8668,9432,-3266]), (1,![3667,-272,2956,3086,-688,-711,4169]), (1,![-5568,4487,-7632,-8700,-2148,1381,-4842]), (1,![6175,8612,-3722,-3739,-4443,2929,6962])]

theorem check225_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,5,6,7,8,9,11,12,13,14,15,30,34,69,70,102,111]) witness225 := by
  decide +kernel

def rows225_0 : PaidTree.Certified ledger witness225 :=
  PaidTree.certify check225_0

def face225 : Ticket ledger :=
  PaidTree.finishCover rows225_0 2601219031670097619302329348062187 (by decide +kernel)

def witness226 : List (Row 7) := [(1,![-4181,-7192,7184,2183,-9018,-8495,-1205]), (1,![-8755,138,-3659,-8429,-453,78,-6283]), (1,![1424,6942,-5576,-4551,-1848,-1030,6056]), (1,![-1949,125,-1971,-1853,-3876,-5170,4729])]

theorem check226_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,8,9,11,12,13,14,15,16,30,34,69,70,77,102,107]) witness226 := by
  decide +kernel

def rows226_0 : PaidTree.Certified ledger witness226 :=
  PaidTree.certify check226_0

theorem check226_1 :
    Thirteen.Loss.Test (select ledger ![111]) witness226 := by
  decide +kernel

def rows226_1 : PaidTree.Certified ledger witness226 :=
  PaidTree.certify check226_1

def face226 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows226_0 rows226_1) 2763478308650426710145736005254122 (by decide +kernel)

def witness260 : List (Row 7) := [(1,![8484,5723,179,5519,5665,8293,-823]), (1,![-1425,-3042,-4326,526,8228,5222,-2385]), (1,![4610,2729,-1131,3332,202,-637,6017]), (1,![2165,-7108,8940,7624,-333,1868,-7577])]

theorem check260_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,7,8,9,11,12,13,14,15,16,30,34,69,77,85,102,104,105]) witness260 := by
  decide +kernel

def rows260_0 : PaidTree.Certified ledger witness260 :=
  PaidTree.certify check260_0

theorem check260_1 :
    Thirteen.Loss.Test (select ledger ![106,107]) witness260 := by
  decide +kernel

def rows260_1 : PaidTree.Certified ledger witness260 :=
  PaidTree.certify check260_1

def face260 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows260_0 rows260_1) 309306785293020224895534778940330 (by decide +kernel)

def witness229 : List (Row 7) := [(1,![-7717,-5604,-7223,-3759,2636,-3693,562]), (1,![5460,-2508,-793,8489,7530,5015,2365]), (1,![-1633,-5653,4359,3253,4747,5041,-9660]), (1,![2816,5506,-5306,-1785,3713,5979,859])]

theorem check229_0 :
    Thirteen.Loss.Test (select ledger ![0,5,7,8,9,11,12,13,14,15,16,30,34,66,69,70,71,108]) witness229 := by
  decide +kernel

def rows229_0 : PaidTree.Certified ledger witness229 :=
  PaidTree.certify check229_0

def face229 : Ticket ledger :=
  PaidTree.finishCover rows229_0 324518553662632584431980052085665 (by decide +kernel)

def witness230 : List (Row 7) := [(1,![-918,855,-6523,-1496,6290,5524,-254]), (1,![-1482,2164,4075,-3030,-1666,4591,-7382]), (1,![4444,-5996,5207,8590,6461,6927,-3293]), (1,![8783,7654,3679,3843,-3974,-554,5866])]

theorem check230_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,7,8,11,12,13,14,15,16,30,34,66,69,70,71,108]) witness230 := by
  decide +kernel

def rows230_0 : PaidTree.Certified ledger witness230 :=
  PaidTree.certify check230_0

def face230 : Ticket ledger :=
  PaidTree.finishCover rows230_0 324518553662632584431980052085217 (by decide +kernel)

def witness231 : List (Row 7) := [(1,![6804,-401,-5570,7038,5812,2250,7213]), (1,![4173,-2734,8084,6140,399,720,-214]), (1,![3983,1873,1405,2517,7317,9545,-6484]), (1,![-4515,-9424,1267,2527,3534,-1808,-2417])]

theorem check231_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,8,9,11,12,13,14,15,16,34,66,69,70,71,102,108,110]) witness231 := by
  decide +kernel

def rows231_0 : PaidTree.Certified ledger witness231 :=
  PaidTree.certify check231_0

def face231 : Ticket ledger :=
  PaidTree.finishCover rows231_0 1627663370697252409170589873470305 (by decide +kernel)

def witness232 : List (Row 7) := [(1,![-1727,-2308,-4665,380,347,-4656,5825]), (1,![-1933,-3398,-3016,1089,8792,5935,-6126]), (1,![3501,9114,-7141,-4516,-411,4733,3164]), (1,![-8999,-123,-4254,-8845,-4729,-4544,-4301])]

theorem check232_0 :
    Thirteen.Loss.Test (select ledger ![0,5,6,7,8,9,11,12,13,14,15,30,34,69,70,71,108]) witness232 := by
  decide +kernel

def rows232_0 : PaidTree.Certified ledger witness232 :=
  PaidTree.certify check232_0

def face232 : Ticket ledger :=
  PaidTree.finishCover rows232_0 324518553662558797455685213813729 (by decide +kernel)

def witness235 : List (Row 7) := [(1,![-127,2002,6536,-2307,-6981,-4884,-1745]), (1,![8780,3599,6714,7432,807,5629,-2598]), (1,![947,-4174,-1295,5686,7044,6224,-5360]), (1,![4686,8098,-3238,-2660,-973,2384,7838])]

theorem check235_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,7,8,9,11,12,13,14,15,16,30,34,66,70,74,102,105,111]) witness235 := by
  decide +kernel

def rows235_0 : PaidTree.Certified ledger witness235 :=
  PaidTree.certify check235_0

def face235 : Ticket ledger :=
  PaidTree.finishCover rows235_0 2641783850895773917247638564109225 (by decide +kernel)

def witness239 : List (Row 7) := [(1,![5503,2948,4161,2948,2263,7187,-4220]), (1,![8012,2463,1217,6090,1358,1703,8239]), (1,![1217,8740,-5087,-7316,-3139,3110,1140]), (1,![-1999,-2969,-7436,805,9118,5977,-3600])]

theorem check239_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,8,9,11,12,13,14,15,30,70,85,102,111]) witness239 := by
  decide +kernel

def rows239_0 : PaidTree.Certified ledger witness239 :=
  PaidTree.certify check239_0

def face239 : Ticket ledger :=
  PaidTree.finishCover rows239_0 2601219070355133551160087053138793 (by decide +kernel)

def witness240 : List (Row 7) := [(1,![-510,7141,1976,-7846,-6114,327,-3781]), (1,![8588,4166,4204,5591,2853,8130,-3333]), (1,![-97,2423,-8279,-2586,4667,4242,2757]), (1,![-5092,-5073,-3137,-670,5715,3971,-8183])]

theorem check240_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,8,9,11,12,13,14,15,16,30,70,85,102,111]) witness240 := by
  decide +kernel

def rows240_0 : PaidTree.Certified ledger witness240 :=
  PaidTree.certify check240_0

def face240 : Ticket ledger :=
  PaidTree.finishCover rows240_0 2601219070355133551160087053204265 (by decide +kernel)

def witness241 : List (Row 7) := [(1,![-6875,-3111,-2852,-4911,-4054,-8339,2844]), (1,![5169,8328,-2948,-2880,-2443,1450,5352]), (1,![1895,-4353,-6167,7067,6856,1025,5159]), (1,![-4731,-1404,-6716,-4197,5528,5222,-6051])]

theorem check241_0 :
    Thirteen.Loss.Test (select ledger ![0,3,5,6,8,9,11,12,13,14,15,16,70,85,102,111]) witness241 := by
  decide +kernel

def rows241_0 : PaidTree.Certified ledger witness241 :=
  PaidTree.certify check241_0

def face241 : Ticket ledger :=
  PaidTree.finishCover rows241_0 2601219070355133551160085979462505 (by decide +kernel)

def witness242 : List (Row 7) := [(1,![-230,714,-5002,-670,8387,7017,-4223]), (1,![5398,-4977,7605,8479,3341,2883,-2412]), (1,![6709,1989,-4128,5192,4193,1601,8306]), (1,![5076,8410,287,-822,936,6312,-2703])]

theorem check242_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,8,9,11,12,13,14,15,16,30,71,77,102,107]) witness242 := by
  decide +kernel

def rows242_0 : PaidTree.Certified ledger witness242 :=
  PaidTree.certify check242_0

def face242 : Ticket ledger :=
  PaidTree.finishCover rows242_0 167329879383603191690829366426474 (by decide +kernel)

def witness247 : List (Row 7) := [(1,![1980,7591,-5600,-4270,3131,7282,-3028]), (1,![-5454,4115,500,-8184,-9349,-6233,642]), (1,![1810,2808,-6006,-625,200,-1552,9477]), (1,![7938,4185,5681,3788,-1648,2382,744])]

theorem check247_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,8,9,11,12,13,14,15,16,30,66,71,77,102,105,107]) witness247 := by
  decide +kernel

def rows247_0 : PaidTree.Certified ledger witness247 :=
  PaidTree.certify check247_0

def face247 : Ticket ledger :=
  PaidTree.finishCover rows247_0 207894698590980319515018707204906 (by decide +kernel)

def witness250 : List (Row 7) := [(1,![-5208,-3637,-5595,-2773,812,-5889,6481]), (1,![-7604,-8355,2581,253,1513,2234,-7094]), (1,![1852,2944,-5974,-1650,9735,7735,-110]), (1,![-3400,2867,-5130,-9460,1491,-690,2758])]

theorem check250_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,7,8,9,11,12,13,14,15,16,17,21,30,34,61,62,70]) witness250 := by
  decide +kernel

def rows250_0 : PaidTree.Certified ledger witness250 :=
  PaidTree.certify check250_0

theorem check250_1 :
    Thirteen.Loss.Test (select ledger ![85,105,107]) witness250 := by
  decide +kernel

def rows250_1 : PaidTree.Certified ledger witness250 :=
  PaidTree.certify check250_1

def face250 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows250_0 rows250_1) 202824134723330441057369411812270 (by decide +kernel)

def witness251 : List (Row 7) := [(1,![3103,1510,-8959,2429,6692,3904,8216]), (1,![6751,-3139,2402,9331,7212,8572,-946]), (1,![-1814,800,-3720,-2462,-400,-2314,3035]), (1,![-6439,-9337,303,-966,1736,-2427,-4728])]

theorem check251_0 :
    Thirteen.Loss.Test (select ledger ![2,3,6,7,8,9,11,12,13,14,15,16,31,66,71,105,113,114]) witness251 := by
  decide +kernel

def rows251_0 : PaidTree.Certified ledger witness251 :=
  PaidTree.certify check251_0

def face251 : Ticket ledger :=
  PaidTree.finishCover rows251_0 31194345970418704082248604286319564 (by decide +kernel)

def witness252 : List (Row 7) := [(1,![-2604,1162,6133,-3328,-6652,-1025,-8828]), (1,![7459,8724,-94,-646,-1766,4200,2017]), (1,![-4379,4535,-7792,-7893,2197,2748,-374]), (1,![4285,-1394,1272,5115,6912,8587,-4220])]

theorem check252_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,8,9,11,12,13,14,15,16,30,71,102,105,113]) witness252 := by
  decide +kernel

def rows252_0 : PaidTree.Certified ledger witness252 :=
  PaidTree.certify check252_0

def face252 : Ticket ledger :=
  PaidTree.finishCover rows252_0 10430229138680232698756309870312206 (by decide +kernel)

def witness253 : List (Row 7) := [(1,![-3083,957,72,-4107,915,3951,-6069]), (1,![-4217,-9539,7268,3094,-2997,-2345,-7367]), (1,![6706,2507,6794,5282,-2301,3011,-2785]), (1,![-5263,1329,982,-6754,-9211,-8354,1047])]

theorem check253_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,7,8,9,11,12,13,14,15,16,30,102,105,113]) witness253 := by
  decide +kernel

def rows253_0 : PaidTree.Certified ledger witness253 :=
  PaidTree.certify check253_0

def face253 : Ticket ledger :=
  PaidTree.finishCover rows253_0 10430229138677871515514875047705486 (by decide +kernel)

def witness255 : List (Row 7) := [(1,![-3631,6446,-4662,-8882,-776,522,-258]), (1,![-1342,-2479,2910,489,2482,4484,-6744]), (1,![4054,1406,-3153,3197,7745,7921,-1938]), (1,![8279,7091,-7734,3257,5763,4103,7118])]

theorem check255_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,7,8,9,11,12,13,14,15,16,17,85,105,107]) witness255 := by
  decide +kernel

def rows255_0 : PaidTree.Certified ledger witness255 :=
  PaidTree.certify check255_0

def face255 : Ticket ledger :=
  PaidTree.finishCover rows255_0 202824134722142931907606103718862 (by decide +kernel)

def witness256 : List (Row 7) := [(1,![8393,-600,4174,8515,981,2235,1669]), (1,![4846,9886,1008,-3911,-2299,5628,-3353]), (1,![2457,-1272,-637,3457,-3566,-7204,8291]), (1,![-25,493,-9007,-458,9000,3374,4145])]

theorem check256_0 :
    Thirteen.Loss.Test (select ledger ![2,3,6,8,9,11,12,13,14,15,16,30,77,85,105,107]) witness256 := by
  decide +kernel

def rows256_0 : PaidTree.Certified ledger witness256 :=
  PaidTree.certify check256_0

def face256 : Ticket ledger :=
  PaidTree.finishCover rows256_0 202824134873258659359435824167756 (by decide +kernel)

def witness257 : List (Row 7) := [(1,![8520,2536,-2503,7455,8041,6762,1807]), (1,![-1024,2952,-3947,-2739,-4575,-5855,6667]), (1,![4977,1139,-2795,4595,723,-1789,6980]), (1,![-1243,-9139,8385,3970,-3721,-4093,-1878])]

theorem check257_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,8,9,11,12,13,14,15,16,17,85,105,106]) witness257 := by
  decide +kernel

def rows257_0 : PaidTree.Certified ledger witness257 :=
  PaidTree.certify check257_0

def face257 : Ticket ledger :=
  PaidTree.finishCover rows257_0 121694496307536250211817098574826 (by decide +kernel)

def witness258 : List (Row 7) := [(1,![-934,-5811,4381,4006,5508,8580,-7599]), (1,![-167,5871,-5109,-5268,2480,1592,1667]), (1,![-8660,-2304,4771,-7443,-4479,-391,-5904]), (1,![-4905,-5139,5648,-878,-6589,-4864,-2140])]

theorem check258_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,11,12,13,14,15,16,17,34,66,72,85,105]) witness258 := by
  decide +kernel

def rows258_0 : PaidTree.Certified ledger witness258 :=
  PaidTree.certify check258_0

theorem check258_1 :
    Thirteen.Loss.Test (select ledger ![117]) witness258 := by
  decide +kernel

def rows258_1 : PaidTree.Certified ledger witness258 :=
  PaidTree.certify check258_1

def face258 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows258_0 rows258_1) 166194064331012209834951092291762686 (by decide +kernel)

def witness259 : List (Row 7) := [(1,![2442,3467,6490,348,-7368,-3249,-800]), (1,![-8758,-5210,-2483,-5252,4108,4104,-8030]), (1,![2270,-1300,2489,2898,5294,8511,-5703]), (1,![3485,-7688,6744,7991,881,355,-1527])]

theorem check259_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,8,11,12,13,14,15,16,30,85,105,106]) witness259 := by
  decide +kernel

def rows259_0 : PaidTree.Certified ledger witness259 :=
  PaidTree.certify check259_0

def face259 : Ticket ledger :=
  PaidTree.finishCover rows259_0 121694496307536250211818172185066 (by decide +kernel)

def witness261 : List (Row 7) := [(1,![-1243,7942,-8872,-6820,9598,9581,-3187]), (1,![9796,5520,-488,7259,1699,603,8085]), (1,![-1412,-1521,-2505,-554,913,-1612,2074]), (1,![673,2023,3837,-660,-2027,2280,-4487])]

theorem check261_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,7,8,9,11,12,13,14,15,16,30,85,106]) witness261 := by
  decide +kernel

def rows261_0 : PaidTree.Certified ledger witness261 :=
  PaidTree.certify check261_0

def face261 : Ticket ledger :=
  PaidTree.finishCover rows261_0 81129677100232909363923669613546 (by decide +kernel)

def witness263 : List (Row 7) := [(1,![-5895,4265,-7941,-9584,-5076,-6760,1172]), (1,![-3041,-4345,-4706,245,8455,-1597,2104]), (1,![-918,1656,1940,-2284,-382,5908,-6338]), (1,![-7425,-7756,3317,-1684,-1603,-4100,-7347])]

theorem check263_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,8,9,11,12,13,14,15,30,85,103,115]) witness263 := by
  decide +kernel

def rows263_0 : PaidTree.Certified ledger witness263 :=
  PaidTree.certify check263_0

def face263 : Ticket ledger :=
  PaidTree.finishCover rows263_0 41548516111766073091124078923807699 (by decide +kernel)

def witness264 : List (Row 7) := [(1,![6968,8142,-2905,1223,2933,5674,4216]), (1,![-4501,1980,-9468,-6223,-703,-5641,6815]), (1,![-4626,-2177,1326,-3239,-1134,20,-5880]), (1,![3123,-5001,338,7017,9464,5995,-1080])]

theorem check264_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,7,8,9,11,12,13,14,15,16,17,30,34,61,85,103,115]) witness264 := by
  decide +kernel

def rows264_0 : PaidTree.Certified ledger witness264 :=
  PaidTree.certify check264_0

def face264 : Ticket ledger :=
  PaidTree.finishCover rows264_0 41548516111766075396967105317567379 (by decide +kernel)

def witness265 : List (Row 7) := [(1,![-7385,-2989,3931,-5103,-7255,-5854,-8454]), (1,![-3822,3186,-6317,-6362,970,130,-172]), (1,![-4816,-1143,-6407,-3953,254,-7996,4521]), (1,![-2764,-8920,1886,4220,6806,1319,-2832])]

theorem check265_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,8,9,11,12,13,14,15,72,85,103,116]) witness265 := by
  decide +kernel

def rows265_0 : PaidTree.Certified ledger witness265 :=
  PaidTree.certify check265_0

def face265 : Ticket ledger :=
  PaidTree.finishCover rows265_0 83086890980049416485850918129040327 (by decide +kernel)

def witness266 : List (Row 7) := [(1,![5473,-2765,5077,7961,539,253,2013]), (1,![-3027,-2207,-4064,-901,-2045,-8863,5979]), (1,![4824,-624,-5344,5328,9598,4443,5165]), (1,![6130,9330,-5395,-2719,-1835,1267,5787])]

theorem check266_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,8,9,11,12,13,14,15,16,17,34,72,91,103,115,116]) witness266 := by
  decide +kernel

def rows266_0 : PaidTree.Certified ledger witness266 :=
  PaidTree.certify check266_0

theorem check266_1 :
    Thirteen.Loss.Test (select ledger ![118]) witness266 := by
  decide +kernel

def rows266_1 : PaidTree.Certified ledger witness266 :=
  PaidTree.certify check266_1

def face266 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows266_0 rows266_1) 456932267231751458083139087220603847 (by decide +kernel)

def witness267 : List (Row 7) := [(1,![-798,5052,-7692,-5651,-2268,-4356,6106]), (1,![-2529,-5796,-5017,2048,8654,1573,851]), (1,![-7196,-1694,1593,-7575,-4460,-3316,-7726]), (1,![6414,6162,3617,2541,-194,8217,-1503])]

theorem check267_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,8,9,11,12,13,14,15,17,30,72,85,103,116]) witness267 := by
  decide +kernel

def rows267_0 : PaidTree.Certified ledger witness267 :=
  PaidTree.certify check267_0

def face267 : Ticket ledger :=
  PaidTree.finishCover rows267_0 83086890980049416485850919202913237 (by decide +kernel)

def witness269 : List (Row 7) := [(1,![342,-2131,-4722,2789,9797,3390,1849]), (1,![9712,5277,-3908,3624,1091,1693,7491]), (1,![2148,5586,1678,-4268,-506,9146,-5870]), (1,![952,-6030,7719,7800,1595,1395,-2444])]

theorem check269_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,6,7,8,9,11,12,13,14,15,17,19,103,118]) witness269 := by
  decide +kernel

def rows269_0 : PaidTree.Certified ledger witness269 :=
  PaidTree.certify check269_0

def face269 : Ticket ledger :=
  PaidTree.finishCover rows269_0 332317140151030794061163738696448967 (by decide +kernel)

def witness272 : List (Row 7) := [(1,![4400,5015,-6899,377,-1395,-3463,8747]), (1,![-5292,-4773,-897,-1615,-2308,-6659,1060]), (1,![-6928,-3133,4690,-5018,-7616,-5659,-4393]), (1,![2144,-6498,5437,8487,5889,3406,-1740])]

theorem check272_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,7,8,9,11,12,13,14,15,16,17,19,34,66,72,103,116]) witness272 := by
  decide +kernel

def rows272_0 : PaidTree.Certified ledger witness272 :=
  PaidTree.certify check272_0

theorem check272_1 :
    Thirteen.Loss.Test (select ledger ![117,118]) witness272 := by
  decide +kernel

def rows272_1 : PaidTree.Certified ledger witness272 :=
  PaidTree.certify check272_1

def face272 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows272_0 rows272_1) 581547389360707316384086744162368467 (by decide +kernel)

def witness271 : List (Row 7) := [(1,![7503,-1740,-2478,8440,6997,3344,6034]), (1,![-6247,-4199,-1533,-2789,-3403,-7721,1995]), (1,![1554,6725,-9312,-3515,2796,2173,5038]), (1,![1490,5837,-2181,-2930,-5622,-4944,5847])]

theorem check271_0 :
    Thirteen.Loss.Test (select ledger ![0,1,6,7,8,11,12,13,14,15,16,17,34,85,115,116]) witness271 := by
  decide +kernel

def rows271_0 : PaidTree.Certified ledger witness271 :=
  PaidTree.certify check271_0

def face271 : Ticket ledger :=
  PaidTree.finishCover rows271_0 124615124643521489312400062672009667 (by decide +kernel)

def witness274 : List (Row 7) := [(1,![-1978,-7302,-3960,6017,5307,-5329,5121]), (1,![3364,3333,-8121,385,5673,3229,5101]), (1,![4934,-954,4266,7381,4397,7459,-2025]), (1,![7771,5884,339,3021,-4504,-2344,6604])]

theorem check274_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,8,9,11,12,13,14,15,16,17,94,115]) witness274 := by
  decide +kernel

def rows274_0 : PaidTree.Certified ledger witness274 :=
  PaidTree.certify check274_0

def face274 : Ticket ledger :=
  PaidTree.finishCover rows274_0 41538394675319249594328369020009429 (by decide +kernel)

def witness283 : List (Row 7) := [(1,![4003,8521,-7640,-1410,391,-478,6832]), (1,![469,2123,-4626,-966,-599,-2409,4445]), (1,![-7762,938,-4396,-9580,-673,-885,-4079]), (1,![-4844,-4687,-930,-2297,-9949,-9651,4108])]

theorem check283_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,9,11,12,13,14,15,16,17,30,31,34,40,61,62]) witness283 := by
  decide +kernel

def rows283_0 : PaidTree.Certified ledger witness283 :=
  PaidTree.certify check283_0

theorem check283_1 :
    Thirteen.Loss.Test (select ledger ![85,91]) witness283 := by
  decide +kernel

def rows283_1 : PaidTree.Certified ledger witness283 :=
  PaidTree.certify check283_1

def face283 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows283_0 rows283_1) 2514565711715958830942911474 (by decide +kernel)

def witness277 : List (Row 7) := [(1,![6920,3748,-5228,2941,8036,6495,2601]), (1,![-6824,-3298,2269,-3369,3328,2832,-7435]), (1,![-967,6639,-7371,-8092,-4469,-2475,2477]), (1,![-2140,-5565,-3629,3807,2083,-6606,5638])]

theorem check277_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,6,8,9,11,12,13,14,15,16,17,40,62,91,103]) witness277 := by
  decide +kernel

def rows277_0 : PaidTree.Certified ledger witness277 :=
  PaidTree.certify check277_0

def face277 : Ticket ledger :=
  PaidTree.finishCover rows277_0 10143680681909017659641363168083 (by decide +kernel)

def witness279 : List (Row 7) := [(1,![4555,6390,4237,-357,1384,9069,-5648]), (1,![-5443,2786,2411,-8450,-8161,-3345,-4279]), (1,![5001,334,8518,5303,-3017,525,-307]), (1,![4958,7159,-1909,-551,-4727,-2498,7047])]

theorem check279_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,8,9,11,12,13,14,15,16,17,30,40,62,91,103]) witness279 := by
  decide +kernel

def rows279_0 : PaidTree.Certified ledger witness279 :=
  PaidTree.certify check279_0

def face279 : Ticket ledger :=
  PaidTree.finishCover rows279_0 10143680681909017659642436909905 (by decide +kernel)

def witness281 : List (Row 7) := [(1,![8276,7203,7448,3612,-2148,4665,619]), (1,![-3477,4529,2573,-7769,-3419,2522,-7373]), (1,![-1244,3991,-4544,-4731,-7787,-6941,6547]), (1,![4223,3412,-4149,2045,4798,4864,1533])]

theorem check281_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,8,9,11,12,13,14,15,17,30,31,40,62]) witness281 := by
  decide +kernel

def rows281_0 : PaidTree.Certified ledger witness281 :=
  PaidTree.certify check281_0

def face281 : Ticket ledger :=
  PaidTree.finishCover rows281_0 4611687121160436593 (by decide +kernel)

def witness282 : List (Row 7) := [(1,![4651,-1828,3133,6658,4520,4993,-67]), (1,![-5584,-3713,5409,-3379,-5651,-3894,-5232]), (1,![-5505,-37,-6929,-6137,662,-1833,-239]), (1,![-4105,-9101,3587,2559,6867,7517,-8516])]

theorem check282_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,11,12,13,14,15,16,30,31,34,62]) witness282 := by
  decide +kernel

def rows282_0 : PaidTree.Certified ledger witness282 :=
  PaidTree.certify check282_0

def face282 : Ticket ledger :=
  PaidTree.finishCover rows282_0 4611686038828612083 (by decide +kernel)

def witness286 : List (Row 7) := [(1,![-3848,-5352,1368,-904,7802,6195,-8998]), (1,![-8443,-7359,-4905,-5449,-1399,-7621,840]), (1,![-2109,3210,805,-5414,-3098,1424,-4136]), (1,![-3073,2622,-8567,-6336,5248,1214,1086])]

theorem check286_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,11,12,13,14,15,16,17,30,31,61,71]) witness286 := by
  decide +kernel

def rows286_0 : PaidTree.Certified ledger witness286 :=
  PaidTree.certify check286_0

def face286 : Ticket ledger :=
  PaidTree.finishCover rows286_0 2363489084447257786864 (by decide +kernel)

def witness287 : List (Row 7) := [(1,![4070,6107,3285,-173,-4518,459,139]), (1,![8005,5397,-3423,4544,5395,4569,5527]), (1,![1821,-1000,-803,2677,5771,5101,-1693]), (1,![-4001,5704,-8764,-8492,-4139,-7270,8156])]

theorem check287_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,7,8,11,12,13,14,15,16,17,21,30,31,61,62,66,85]) witness287 := by
  decide +kernel

def rows287_0 : PaidTree.Certified ledger witness287 :=
  PaidTree.certify check287_0

theorem check287_1 :
    Thirteen.Loss.Test (select ledger ![105]) witness287 := by
  decide +kernel

def rows287_1 : PaidTree.Certified ledger witness287 :=
  PaidTree.certify check287_1

def face287 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows287_0 rows287_1) 40564857893010273021353796041139 (by decide +kernel)

def witness288 : List (Row 7) := [(1,![3850,4824,6210,821,-4598,1807,-2084]), (1,![-6944,-7767,3695,-2245,-817,-1416,-7985]), (1,![3546,-3973,2091,7800,8293,6615,-2461]), (1,![4910,545,6571,5772,3021,7137,-5069])]

theorem check288_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,7,8,11,12,13,14,15,16,17,30,31,61,71,85]) witness288 := by
  decide +kernel

def rows288_0 : PaidTree.Certified ledger witness288 :=
  PaidTree.certify check288_0

def face288 : Ticket ledger :=
  PaidTree.finishCover rows288_0 38687989716752580848384433 (by decide +kernel)

def witness289 : List (Row 7) := [(1,![2786,-1642,2367,4145,-858,-1719,2854]), (1,![-3495,181,8087,-3866,-3946,773,-7284]), (1,![-7694,-152,-2465,-8078,-8795,-9813,2453]), (1,![4559,9858,-4784,-1600,-2512,-311,5722])]

theorem check289_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,11,12,13,14,15,16,17,31,66,72,85,91]) witness289 := by
  decide +kernel

def rows289_0 : PaidTree.Certified ledger witness289 :=
  PaidTree.certify check289_0

def face289 : Ticket ledger :=
  PaidTree.finishCover rows289_0 2514570500951887850020010481 (by decide +kernel)

def witness290 : List (Row 7) := [(1,![7056,-2129,-300,9506,8641,6115,1620]), (1,![-6233,-9642,8697,1538,-1037,-2084,-6021]), (1,![1716,-157,2947,1984,4828,6961,-4919]), (1,![2893,1559,-3943,1812,-949,-3125,6073])]

theorem check290_0 :
    Thirteen.Loss.Test (select ledger ![0,1,4,5,6,7,8,11,12,13,14,15,16,17,31,91]) witness290 := by
  decide +kernel

def rows290_0 : PaidTree.Certified ledger witness290 :=
  PaidTree.certify check290_0

def face290 : Ticket ledger :=
  PaidTree.finishCover rows290_0 2475880078570760551945992691 (by decide +kernel)

def witness291 : List (Row 7) := [(1,![-3048,-4511,-8478,849,4710,-2710,3365]), (1,![3811,7649,-4945,-3109,-5546,-3386,7484]), (1,![1784,-3784,1877,5849,-1659,-5373,5314]), (1,![8542,2606,-312,7441,6653,7231,2095])]

theorem check291_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,11,12,13,14,15,16,17,31,71,85]) witness291 := by
  decide +kernel

def rows291_0 : PaidTree.Certified ledger witness291 :=
  PaidTree.certify check291_0

def face291 : Ticket ledger :=
  PaidTree.finishCover rows291_0 38687987410909570560948721 (by decide +kernel)

def witness292 : List (Row 7) := [(1,![-5598,-1750,3356,-4038,-3865,-494,-5792]), (1,![-4278,5093,-7428,-8896,-2246,-7417,5317]), (1,![2333,4864,4270,-2064,-8806,-6620,476]), (1,![6702,6878,-3911,526,1517,958,6134])]

theorem check292_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,11,12,13,14,15,16,61,62,66,85]) witness292 := by
  decide +kernel

def rows292_0 : PaidTree.Certified ledger witness292 :=
  PaidTree.certify check292_0

def face292 : Ticket ledger :=
  PaidTree.finishCover rows292_0 38685706932173456070015383 (by decide +kernel)

def witness293 : List (Row 7) := [(1,![8838,3202,-4190,6523,3484,-164,4913]), (1,![-2650,830,-4851,-3716,4411,1861,1611]), (1,![-3109,-9434,5005,6177,2998,8154,-8552]), (1,![-2273,-102,-5816,-2332,7706,5475,286])]

theorem check293_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,7,8,11,12,13,14,15,16,61,62,66,85]) witness293 := by
  decide +kernel

def rows293_0 : PaidTree.Certified ledger witness293 :=
  PaidTree.certify check293_0

def face293 : Ticket ledger :=
  PaidTree.finishCover rows293_0 38685706932173456070015414 (by decide +kernel)

def witness297 : List (Row 7) := [(1,![2948,404,5853,2974,-5779,-4365,1444]), (1,![-8241,-8628,-444,-716,-12,-5616,-1938]), (1,![-4144,754,7263,-5457,-5110,2931,-9090]), (1,![-2484,4976,-3575,-7798,-6360,-6385,3392])]

theorem check297_0 :
    Thirteen.Loss.Test (select ledger ![0,2,4,6,7,8,11,12,13,14,15,16,17,34,66,72,85,117]) witness297 := by
  decide +kernel

def rows297_0 : PaidTree.Certified ledger witness297 :=
  PaidTree.certify check297_0

def face297 : Ticket ledger :=
  PaidTree.finishCover rows297_0 166153499511804906494103197789190613 (by decide +kernel)

def witness308 : List (Row 7) := [(1,![4030,-5155,5537,7715,-1295,-3064,3276]), (1,![559,6737,3065,-4681,-9065,-2533,-674]), (1,![364,133,-7740,252,52,-5885,9340]), (1,![-9126,-5290,47,-4298,-4012,-7037,-1235])]

theorem check308_0 :
    Thirteen.Loss.Test (select ledger ![0,4,6,8,11,12,13,14,15,16,17,31,34,46,59,61]) witness308 := by
  decide +kernel

def rows308_0 : PaidTree.Certified ledger witness308 :=
  PaidTree.certify check308_0

def face308 : Ticket ledger :=
  PaidTree.finishCover rows308_0 2882374149588908369 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2926
