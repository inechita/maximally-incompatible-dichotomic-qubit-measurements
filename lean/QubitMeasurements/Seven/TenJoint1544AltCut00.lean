import QubitMeasurements.Seven.TenJoint1544AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![-2206,-945,1115,-2413,4528,3991,-3339]), (1,![4434,6404,6909,648,5992,9123,2151]), (1,![-6749,-6192,-4743,-5815,3480,-893,-6862]), (1,![-5267,-4306,-5339,-7741,5609,190,-5993])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,9,10,11,12,13,14,15]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

def face0 : Ticket ledger :=
  PaidTree.finishCover rows0_0 65278 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![3112,4388,-3157,4348,-8463,-7082,2769]), (1,![7965,7850,-4411,-1705,643,203,7948]), (1,![572,876,7188,8463,-4637,2054,558]), (1,![-5151,-4281,-4346,-2558,-2539,-6750,-5370])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,10,11,12,13,14,15]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

def face1 : Ticket ledger :=
  PaidTree.finishCover rows1_0 65526 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![-4071,-4164,2884,2041,2462,3450,-3552]), (1,![-3372,-3649,2898,-1815,7599,7212,-2012]), (1,![-5783,-5753,-8914,-5610,2461,-5133,-6001]), (1,![6212,6019,-1948,-7813,5487,3116,6877])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,10,11,12,13,14,15]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 64767 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![1696,2542,-3296,3903,-9514,-8519,836]), (1,![-4550,-4445,-1524,-750,500,-2433,-4620]), (1,![-8037,-7874,-1341,-241,712,-3473,-8140]), (1,![3437,3430,-9219,-9172,2951,-3070,3418])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,10,11,12,13,14,15]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

def face3 : Ticket ledger :=
  PaidTree.finishCover rows3_0 65015 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![-1388,632,74,-3480,3352,514,-3955]), (1,![8771,9978,7819,-4589,-347,7345,321]), (1,![2220,131,-3355,4426,-8609,-5258,4270]), (1,![4023,71,5251,6872,-3809,4256,8124])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![16,17,19,20,21,22,23,25,26,27,28,29,30,206,207,210,211,213,214,216]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

theorem check4_1 :
    Thirteen.Loss.Test (select ledger ![217,218,219,220,221,222]) witness4 := by
  decide +kernel

def rows4_1 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_1

def face4 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows4_0 rows4_1) 13419398197058932999906677740476922871353895247216650081834414833664 (by decide +kernel)

def witness70 : List (Row 7) := [(1,![7302,8572,2965,-2491,-4905,3777,1579]), (1,![-5550,234,5769,-4445,5614,-517,-7951]), (1,![-2740,2003,3334,-5066,3143,-546,-5809]), (1,![-2890,-4737,-6840,6953,-5875,-9228,720])]

theorem check70_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,11,12,13,14,16,17,20,21,22,23,24,25,26]) witness70 := by
  decide +kernel

def rows70_0 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_0

theorem check70_1 :
    Thirteen.Loss.Test (select ledger ![27,28,30,31,32,53,56,57,77,78,79,81,82,83,84,85,87,88,89,91]) witness70 := by
  decide +kernel

def rows70_1 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_1

theorem check70_2 :
    Thirteen.Loss.Test (select ledger ![93,96,97,98,100,101,139,154,155,156,159,160,161,162,164,165,166,168,169,174]) witness70 := by
  decide +kernel

def rows70_2 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_2

theorem check70_3 :
    Thirteen.Loss.Test (select ledger ![182,183,185,186,187,188,189,191,192,196,202,205]) witness70 := by
  decide +kernel

def rows70_3 : PaidTree.Certified ledger witness70 :=
  PaidTree.certify check70_3

def face70 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows70_0 rows70_1) (PaidTree.union rows70_2 rows70_3)) 57961157524458431566890724526323320940509726824528243317766649 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![-4718,-7873,2944,7945,-1668,-2128,-664]), (1,![7141,4590,-3209,2152,-6267,388,7408]), (1,![2542,4068,8927,-947,4663,9762,509]), (1,![4501,611,-1151,5597,-6014,113,6663])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![17,20,21,22,23,24,25,26,27,28,29,30,31]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

def face6 : Ticket ledger :=
  PaidTree.finishCover rows6_0 4294049792 (by decide +kernel)

def witness7 : List (Row 7) := [(1,![-5677,-1560,2740,1648,-2564,-7067,-5993]), (1,![-7988,-4815,2962,-3327,8926,1840,-6083]), (1,![-87,-1779,9100,2983,1953,6378,1483]), (1,![1983,8438,-942,-8792,3151,2445,-4986])]

theorem check7_0 :
    Thirteen.Loss.Test (select ledger ![16,17,20,21,22,23,24,25,26,27,28,29,31,33,34,38,39,40,41,43]) witness7 := by
  decide +kernel

def rows7_0 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_0

theorem check7_1 :
    Thirteen.Loss.Test (select ledger ![44,45,46,48,50,52,77,82,83,84,85,86,87,88,89,90,91,92,97]) witness7 := by
  decide +kernel

def rows7_1 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_1

def face7 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows7_0 rows7_1) 168355160755266757766293946368 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![-5389,-3048,-8770,-5737,1690,-8960,-5129]), (1,![-7352,-4542,982,-562,8241,591,-6409]), (1,![2682,5436,3879,-5031,4390,3867,-3645]), (1,![-3113,-6365,-2656,6438,-3152,-2098,4395])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![16,17,18,19,21,22,23,25,26,27,28,29,30,206,207,209,210,212,213,214]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

theorem check8_1 :
    Thirteen.Loss.Test (select ledger ![216,217,218,219,220,222]) witness8 := by
  decide +kernel

def rows8_1 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_1

def face8 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows8_0 rows8_1) 10053518625058406040678688277555862413411709034063162471354834288640 (by decide +kernel)

def witness9 : List (Row 7) := [(1,![3402,1469,-8211,-1896,-5666,-6123,3443]), (1,![4484,2953,4853,2713,-544,7397,3651]), (1,![6856,9128,-174,-5825,-1007,349,1552]), (1,![-4614,2404,2997,-7423,8159,-2768,-8508])]

theorem check9_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,8,11,12,13,14,15,17,18,21,22,23,24,25,26,27]) witness9 := by
  decide +kernel

def rows9_0 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_0

theorem check9_1 :
    Thirteen.Loss.Test (select ledger ![28,30,31,32,56,57]) witness9 := by
  decide +kernel

def rows9_1 : PaidTree.Certified ledger witness9 :=
  PaidTree.certify check9_1

def face9 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows9_0 rows9_1) 216172790165207525 (by decide +kernel)

def witness10 : List (Row 7) := [(1,![-578,3722,-2837,-8379,2916,-4176,-4145]), (1,![-4990,-7442,-1701,4831,-2524,-3366,-1384]), (1,![5674,4511,4268,2321,-340,6933,5007]), (1,![-6522,-3223,8416,-1026,9219,4811,-7470])]

theorem check10_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,8,11,12,13,14,15,17,18,21,22,23,24,25,26,27]) witness10 := by
  decide +kernel

def rows10_0 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_0

theorem check10_1 :
    Thirteen.Loss.Test (select ledger ![28,29,30,31,54,57]) witness10 := by
  decide +kernel

def rows10_1 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_1

def face10 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows10_0 rows10_1) 162129590878665189 (by decide +kernel)

def witness11 : List (Row 7) := [(1,![443,-12,2718,663,4009,4878,591]), (1,![-8663,-9374,1114,4524,3505,-2163,-3169]), (1,![4841,-3468,-1662,8547,-7961,3695,9304]), (1,![-1141,294,9412,2454,2869,7606,-1740])]

theorem check11_0 :
    Thirteen.Loss.Test (select ledger ![16,17,18,21,22,23,24,25,26,27,28,31,32]) witness11 := by
  decide +kernel

def rows11_0 : PaidTree.Certified ledger witness11 :=
  PaidTree.certify check11_0

def face11 : Ticket ledger :=
  PaidTree.finishCover rows11_0 6977683456 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![-328,-3279,-5242,-593,2380,-1044,2286]), (1,![5763,6267,181,-4117,3083,6427,2164]), (1,![6333,6357,-8296,-3280,-6955,-6121,2758]), (1,![5152,-3089,1909,8480,-6036,4485,9081])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![16,17,18,21,22,23,24,25,26,27,28,29,31]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 3219587072 (by decide +kernel)

def witness13 : List (Row 7) := [(1,![-2166,492,-304,-4741,5755,1415,-6224]), (1,![-7615,-9394,-7031,6255,-2508,-9087,2242]), (1,![5196,3183,6187,5006,-6864,2934,5466]), (1,![3210,1164,3489,3649,-3670,2608,5133])]

theorem check13_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,11,12,13,14,33,34,35,37,38,39,40,42,43,44]) witness13 := by
  decide +kernel

def rows13_0 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_0

theorem check13_1 :
    Thirteen.Loss.Test (select ledger ![45,46,47,54,56,226]) witness13 := by
  decide +kernel

def rows13_1 : PaidTree.Certified ledger witness13 :=
  PaidTree.certify check13_1

def face13 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows13_0 rows13_1) 107839786668602559178668060348078522694548577690162380275605632481499 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![5400,7445,6960,5660,-5978,5188,1617]), (1,![-3658,5314,6379,-6291,5840,5920,-7594]), (1,![-7511,-3957,2041,38,222,-5829,-6264]), (1,![1011,810,2585,5326,-5486,-2010,671])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![35,38,39,40,41,42,43,44,45,46,47,50,51,60,61,63,64,65,66,67]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

theorem check47_1 :
    Thirteen.Loss.Test (select ledger ![68,69,70,71,72,73,156,157,159,160,161,162,163,164,165,166,167,168,178]) witness47 := by
  decide +kernel

def rows47_1 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_1

def face47 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows47_0 rows47_1) 383871717335523970976545104770436692677287865254674432 (by decide +kernel)

def witness15 : List (Row 7) := [(1,![818,3897,-2146,-8070,5517,8563,-2237]), (1,![2471,-4038,-6204,1147,2275,2474,5493]), (1,![-7390,-7837,-5700,-2976,7710,-4117,-976]), (1,![-6213,2659,4939,-4969,2221,-1890,-7991])]

theorem check15_0 :
    Thirteen.Loss.Test (select ledger ![33,35,38,39,40,41,42,43,44,45,48,50,51,156,157,159,160,161,162,163]) witness15 := by
  decide +kernel

def rows15_0 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_0

theorem check15_1 :
    Thirteen.Loss.Test (select ledger ![164,165,166,168,177,178]) witness15 := by
  decide +kernel

def rows15_1 : PaidTree.Certified ledger witness15 :=
  PaidTree.certify check15_1

def face15 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows15_0 rows15_1) 575246587734181722697808411505618772701860717949616128 (by decide +kernel)

def witness16 : List (Row 7) := [(1,![-1149,-9470,2925,5995,2239,5011,5786]), (1,![5476,3097,5207,7691,-8351,-2094,2803]), (1,![-7304,-383,7976,-912,2821,980,-6438]), (1,![-3914,755,831,2014,-4155,-8338,-4148])]

theorem check16_0 :
    Thirteen.Loss.Test (select ledger ![33,35,38,39,40,41,42,43,44,45,46,48,50]) witness16 := by
  decide +kernel

def rows16_0 : PaidTree.Certified ledger witness16 :=
  PaidTree.certify check16_0

def face16 : Ticket ledger :=
  PaidTree.finishCover rows16_0 1547880443674624 (by decide +kernel)

def witness19 : List (Row 7) := [(1,![3874,-2021,-3997,3534,-451,4218,7338]), (1,![-4055,-359,-4257,-7307,9895,2678,-4929]), (1,![6981,9696,1924,-5640,-1308,8584,-533]), (1,![-4448,-1327,7886,1512,-404,1156,-4644])]

theorem check19_0 :
    Thirteen.Loss.Test (select ledger ![33,34,35,38,39,40,41,43,44,45,47,48,50,51,154,155,157,159,160,161]) witness19 := by
  decide +kernel

def rows19_0 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_0

theorem check19_1 :
    Thirteen.Loss.Test (select ledger ![162,164,165,168,169,174,183]) witness19 := by
  decide +kernel

def rows19_1 : PaidTree.Certified ledger witness19 :=
  PaidTree.certify check19_1

def face19 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows19_0 rows19_1) 12285113367547076295080705190219769532125652108200378368 (by decide +kernel)

def witness49 : List (Row 7) := [(1,![5306,1923,-6825,-5035,3192,1627,7405]), (1,![-7000,-9230,-5379,4196,-31,-8818,-2069]), (1,![-2287,-3155,-4255,-4672,6208,574,-515]), (1,![-4194,-1066,2522,-5933,7159,4387,-6372])]

theorem check49_0 :
    Thirteen.Loss.Test (select ledger ![34,35,38,39,40,41,43,44,45,46,47,48,50,59,61,63,64,65,66,67]) witness49 := by
  decide +kernel

def rows49_0 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_0

theorem check49_1 :
    Thirteen.Loss.Test (select ledger ![69,70,71,72,73,74]) witness49 := by
  decide +kernel

def rows49_1 : PaidTree.Certified ledger witness49 :=
  PaidTree.certify check49_1

def face49 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows49_0 rows49_1) 37477444573730946678784 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![1870,6614,7113,-1797,1379,6059,-3810]), (1,![2129,3587,-5506,-9004,9516,4409,-899]), (1,![-9106,-4546,769,1443,-963,-6500,-5587]), (1,![3004,-4765,-4298,3687,-2567,-1257,7311])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![33,34,35,38,39,40,41,44,46,48,49,50,52,154,155,156,157,159,160,161]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

theorem check128_1 :
    Thirteen.Loss.Test (select ledger ![162,165,167,168,169,170,171,183,185,192,203]) witness128 := by
  decide +kernel

def rows128_1 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_1

def face128 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows128_0 rows128_1) 12861842761486253871703709737106315454704243141941644278890496 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![6141,6433,-2564,1651,-8863,-6137,393]), (1,![1710,-5788,2511,4634,1617,6020,7641]), (1,![-5756,-4970,9166,8467,-4123,-4236,-1420]), (1,![5120,-627,-1758,2024,-1347,2850,6279])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![33,34,35,38,39,40,41,43,44,46,49,50,52,154,155,157,159,160,161,162]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

theorem check22_1 :
    Thirteen.Loss.Test (select ledger ![164,165,167,168,170,183]) witness22 := by
  decide +kernel

def rows22_1 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_1

def face22 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows22_0 rows22_1) 12262103485768938559536506376213484372266616827917893632 (by decide +kernel)

def witness23 : List (Row 7) := [(1,![9809,8857,8325,-853,-3189,7588,1923]), (1,![1863,-824,1929,5931,-7998,-1051,5145]), (1,![474,3766,1191,-5587,5079,1851,-6267]), (1,![248,-2582,5054,5732,218,6153,5526])]

theorem check23_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,11,12,13,14,33,34,35,36,37,39,40,43,44,45]) witness23 := by
  decide +kernel

def rows23_0 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_0

theorem check23_1 :
    Thirteen.Loss.Test (select ledger ![46,50,51,54,56,226]) witness23 := by
  decide +kernel

def rows23_1 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_1

def face23 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows23_0 rows23_1) 107839786668602559178668060348078522694548577690162383507963659712719 (by decide +kernel)

def witness24 : List (Row 7) := [(1,![-827,-3226,-6099,1638,-5080,-6983,4232]), (1,![-4022,-776,-6528,-8751,8459,-5011,-6921]), (1,![9073,9222,3689,-4280,-1395,5104,1908]), (1,![-896,1980,2563,-1547,823,218,-5525])]

theorem check24_0 :
    Thirteen.Loss.Test (select ledger ![34,35,36,37,39,40,43,44,45,46,47,50,51,59,61,62,63,65,66,69]) witness24 := by
  decide +kernel

def rows24_0 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_0

theorem check24_1 :
    Thirteen.Loss.Test (select ledger ![70,71,72,73,75,76]) witness24 := by
  decide +kernel

def rows24_1 : PaidTree.Certified ledger witness24 :=
  PaidTree.certify check24_1

def face24 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows24_0 rows24_1) 131763367188535986618368 (by decide +kernel)

def witness432 : List (Row 7) := [(1,![4036,6613,5253,1194,-4130,1521,-2363]), (1,![-8165,444,-3201,-9840,7715,-3717,-9043]), (1,![-3938,-6200,-7603,1313,-3499,-9013,2052]), (1,![1231,4197,2084,-120,-3340,-1618,-2901])]

theorem check432_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,7,9,11,12,13,14,33,35,36,37,39,40,42,43,44,45]) witness432 := by
  decide +kernel

def rows432_0 : PaidTree.Certified ledger witness432 :=
  PaidTree.certify check432_0

theorem check432_1 :
    Thirteen.Loss.Test (select ledger ![46,47,50,53,54,60,61,62,63,65,66,68,69,70,71,72,73,76,226]) witness432 := by
  decide +kernel

def rows432_1 : PaidTree.Certified ledger witness432 :=
  PaidTree.certify check432_1

def face432 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows432_0 rows432_1) 107839786668602559178668060348078522694548577784442474390112329300686 (by decide +kernel)

def witness26 : List (Row 7) := [(1,![313,1240,-9332,-6458,4555,-7651,-711]), (1,![-3792,-8239,-2166,6942,-4528,-5726,1419]), (1,![-9037,-5047,2859,-3174,6819,-1908,-9805]), (1,![-1959,-2255,191,92,3497,2238,-1151])]

theorem check26_0 :
    Thirteen.Loss.Test (select ledger ![34,35,36,39,40,41,42,43,44,45,46,47,48,59,61,62,65,66,67,69]) witness26 := by
  decide +kernel

def rows26_0 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_0

theorem check26_1 :
    Thirteen.Loss.Test (select ledger ![70,71,72,73,74,76]) witness26 := by
  decide +kernel

def rows26_1 : PaidTree.Certified ledger witness26 :=
  PaidTree.certify check26_1

def face26 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows26_0 rows26_1) 113012248747845114396672 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![7893,8488,1861,-2658,63,5955,3438]), (1,![-1798,-5169,2846,6655,-4203,4418,2101]), (1,![-632,208,-7187,-4733,6882,-6521,-1064]), (1,![5835,-1078,-6063,5120,-5912,-1576,9089])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![34,35,36,39,40,41,42,44,45,47,48,49,51]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

def face27 : Ticket ledger :=
  PaidTree.finishCover rows27_0 3298105386598400 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![4644,2835,6872,4627,-9415,9475,3975]), (1,![1179,-5728,-4719,7678,-1944,1450,7203]), (1,![8763,7594,-5512,-3625,-117,-1263,5371]), (1,![478,-1211,-311,2544,-2746,-2550,1858])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![34,35,36,39,40,41,42,43,44,45,47,49,51]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

def face28 : Ticket ledger :=
  PaidTree.finishCover rows28_0 3025426502909952 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![-1700,-3384,-9082,-5830,5787,-8010,551]), (1,![-165,-3419,-1820,-436,4828,5609,1934]), (1,![8704,-2703,-3694,7531,-6028,2079,9759]), (1,![4615,8338,737,-3015,-2615,183,-834])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![33,35,36,39,40,41,42,43,44,45,48,50,51,154,156,157,158,160,161,162]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

theorem check29_1 :
    Thirteen.Loss.Test (select ledger ![163,164,165,166,168,169,174]) witness29 := by
  decide +kernel

def rows29_1 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_1

def face29 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows29_0 rows29_1) 25253949034370087089026281269194478866107245359267840 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![-6963,-3202,8869,2846,-5,2444,-5990]), (1,![-6737,-7725,-4248,375,6659,-3688,-1475]), (1,![2345,-3068,1660,5506,-487,8834,5876]), (1,![774,-4542,723,7837,-7443,-1539,5233])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![33,34,35,36,39,40,41,43,44,45,48,50,51,154,155,157,158,160,161,162]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

theorem check30_1 :
    Thirteen.Loss.Test (select ledger ![164,165,168,169,174,183]) witness30 := by
  decide +kernel

def rows30_1 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_1

def face30 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows30_0 rows30_1) 12285113002171666962354975639298561353054756250570457088 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![-7062,-3133,-161,-2743,3648,-2743,-4710]), (1,![-6575,-2283,2922,-3608,7689,4220,-4738]), (1,![2158,-4679,-8236,-3563,5246,601,4636]), (1,![-1490,7941,-4856,-8170,-151,-8619,-5818])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![33,35,36,39,40,41,42,43,44,45,46,48,50,154,157,158,160,161,162,163]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

theorem check31_1 :
    Thirteen.Loss.Test (select ledger ![164,165,166,167,168,169]) witness31 := by
  decide +kernel

def rows31_1 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_1

def face31 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows31_0 rows31_1) 1495687074066596069274792898256537328710246375358464 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![8595,3786,-1819,3317,-8525,-378,7434]), (1,![-5062,-5152,4075,5555,-4600,-4538,-1828]), (1,![-43,6921,2178,-4159,-2264,-3659,-6094]), (1,![-692,-3346,8679,6390,-1005,8115,2058])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![33,34,35,36,39,40,41,43,44,45,46,48,50,154,155,157,158,160,161,162]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

theorem check32_1 :
    Thirteen.Loss.Test (select ledger ![164,165,167,168,169,171,183,185,192,201,203,204]) witness32 := by
  decide +kernel

def rows32_1 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_1

def face32 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows32_0 rows32_1) 41786727556674428461767811350535989337215659902752317557964800 (by decide +kernel)

def witness33 : List (Row 7) := [(1,![-7404,-8577,-5993,-4633,2627,-8029,-3708]), (1,![1530,-4215,-5150,-2025,2365,927,4151]), (1,![2964,-2916,-5206,6916,-7762,-5883,5075]), (1,![5834,385,-3232,5157,-5219,-207,6576])]

theorem check33_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,9,11,12,13,14,53,54]) witness33 := by
  decide +kernel

def rows33_0 : PaidTree.Certified ledger witness33 :=
  PaidTree.certify check33_0

def face33 : Ticket ledger :=
  PaidTree.finishCover rows33_0 27021597764254712 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![-678,1484,3233,-2205,2807,2638,-2948]), (1,![-5104,-1889,3768,-5622,9128,3809,-7188]), (1,![-7406,-9515,-6400,2237,284,-8575,-2666]), (1,![4316,1917,-5863,-7649,2948,2232,5702])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,11,12,13,14,54,57]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

def face35 : Ticket ledger :=
  PaidTree.finishCover rows35_0 162129586585369081 (by decide +kernel)

def witness36 : List (Row 7) := [(1,![-903,-6242,-8889,-5931,2398,-3147,5660]), (1,![551,-1389,-4532,5410,-8966,-7038,2337]), (1,![-7844,-7563,335,5931,3598,-1833,-2953]), (1,![-6110,-1376,554,596,-943,-6097,-7332])]

theorem check36_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,7,8,11,12,13,15,53,54,57,58,78,79,82,83,84]) witness36 := by
  decide +kernel

def rows36_0 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_0

theorem check36_1 :
    Thirteen.Loss.Test (select ledger ![85,87,88,90,92,94,95,97,98,99,100,102,103,104,105,108,113,114,115,116]) witness36 := by
  decide +kernel

def rows36_1 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_1

theorem check36_2 :
    Thirteen.Loss.Test (select ledger ![117,118,119,120,121,122,123,124,125,126,127,128,130,132,133,134,135,136,137,139]) witness36 := by
  decide +kernel

def rows36_2 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_2

theorem check36_3 :
    Thirteen.Loss.Test (select ledger ![140,142,148,155,156,159,160,161,162,164,165,167,169,172,179,182,183,185,186,187]) witness36 := by
  decide +kernel

def rows36_3 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_3

theorem check36_4 :
    Thirteen.Loss.Test (select ledger ![188,189,190,191,192,196,197,198,199,200,202,205]) witness36 := by
  decide +kernel

def rows36_4 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_4

def face36 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows36_0 rows36_1) (PaidTree.union rows36_2 (PaidTree.union rows36_3 rows36_4))) 60975736380886092530940492222554910043798328854925542500121081 (by decide +kernel)

def witness37 : List (Row 7) := [(1,![-522,1011,2404,-444,2469,2962,-1039]), (1,![-6432,-6481,-3228,-4969,3602,-5777,-4100]), (1,![7608,625,-1723,8665,-8314,1285,8050]), (1,![-672,7521,8989,97,3433,7495,-4157])]

theorem check37_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,8,9,11,12,13,14,53,54]) witness37 := by
  decide +kernel

def rows37_0 : PaidTree.Certified ledger witness37 :=
  PaidTree.certify check37_0

def face37 : Ticket ledger :=
  PaidTree.finishCover rows37_0 27021597764254700 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![556,100,-3685,-2450,-252,-2416,950]), (1,![1497,-3772,-1274,8834,-8589,-988,8950]), (1,![1012,1067,-6562,-3885,-4099,-6682,261]), (1,![9819,9198,6459,-920,-3057,6965,4347])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,7,11,12,13,14,15,54,56]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

def face38 : Ticket ledger :=
  PaidTree.finishCover rows38_0 90071992547473645 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![3840,-2395,2134,8298,-1541,7285,7824]), (1,![-1644,2763,7720,562,8502,3957,-5613]), (1,![-8932,-8552,-5984,3289,3150,-4882,6]), (1,![-1656,-3670,132,4471,3924,2724,2693])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,7,11,12,13,15,53,56,57,206,207,208,209,210,212,213]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

theorem check39_1 :
    Thirteen.Loss.Test (select ledger ![214,216,217,218,222,223]) witness39 := by
  decide +kernel

def rows39_1 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_1

def face39 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows39_0 rows39_1) 21006408334727683758772701898953226712203044639686903616748252084461 (by decide +kernel)

def witness40 : List (Row 7) := [(1,![2702,6819,9268,3198,-1173,3764,-5971]), (1,![4494,5155,-2670,-9381,-1211,-1768,-1391]), (1,![-2153,-4556,516,-1134,9527,5214,3541]), (1,![-8237,-2479,-2585,679,-2523,-7449,-7061])]

theorem check40_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,5,6,7,11,12,13,15,53,54,57]) witness40 := by
  decide +kernel

def rows40_0 : PaidTree.Certified ledger witness40 :=
  PaidTree.certify check40_0

def face40 : Ticket ledger :=
  PaidTree.finishCover rows40_0 171136785840126189 (by decide +kernel)

def witness43 : List (Row 7) := [(1,![-3020,-7170,-3297,5609,1896,241,3027]), (1,![7775,3040,-4980,-4788,-5380,148,7257]), (1,![1484,5886,7512,-916,6583,6577,-3796]), (1,![5311,2163,2806,6690,-4910,7526,4873])]

theorem check43_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,8,11,12,13,15,53,56,57]) witness43 := by
  decide +kernel

def rows43_0 : PaidTree.Certified ledger witness43 :=
  PaidTree.certify check43_0

def face43 : Ticket ledger :=
  PaidTree.finishCover rows43_0 225179981368572389 (by decide +kernel)

def witness216 : List (Row 7) := [(1,![4011,8504,709,-9020,1906,214,-4986]), (1,![-3296,3128,7339,1718,1700,3700,-7134]), (1,![-7820,-4103,-1793,-3415,5947,-2508,-4123]), (1,![-3445,-1019,6511,2001,7621,8942,-2688])]

theorem check216_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,7,8,11,12,15,53,54,55,57,58,77,78,79,80,84,85,87]) witness216 := by
  decide +kernel

def rows216_0 : PaidTree.Certified ledger witness216 :=
  PaidTree.certify check216_0

theorem check216_1 :
    Thirteen.Loss.Test (select ledger ![88,90,97,102,131,138,139,144,147,149,150,152,153]) witness216 := by
  decide +kernel

def rows216_1 : PaidTree.Certified ledger witness216 :=
  PaidTree.certify check216_1

def face216 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows216_0 rows216_1) 19469598628007355723849337917025264081798470053 (by decide +kernel)

def witness46 : List (Row 7) := [(1,![-1756,-8556,-4914,-2586,6928,2113,6647]), (1,![5026,1263,-8542,-8783,-4637,-4900,4298]), (1,![6995,5015,1102,-3419,-323,4017,2710]), (1,![-4766,195,-1284,2114,-5512,-7441,-5475])]

theorem check46_0 :
    Thirteen.Loss.Test (select ledger ![0,2,5,6,7,8,11,12,15,53,54,55,58]) witness46 := by
  decide +kernel

def rows46_0 : PaidTree.Certified ledger witness46 :=
  PaidTree.certify check46_0

def face46 : Ticket ledger :=
  PaidTree.finishCover rows46_0 351280770934938085 (by decide +kernel)

def witness48 : List (Row 7) := [(1,![6188,8742,4933,-5349,-267,9513,-157]), (1,![5504,4826,2139,1998,-5504,1739,3230]), (1,![3770,-406,-7858,-5962,6684,1527,6449]), (1,![4144,-297,-3054,5642,-4994,-2033,6923])]

theorem check48_0 :
    Thirteen.Loss.Test (select ledger ![59,61,63,64,65,66,67,69,70,71,73,74,75]) witness48 := by
  decide +kernel

def rows48_0 : PaidTree.Certified ledger witness48 :=
  PaidTree.certify check48_0

def face48 : Ticket ledger :=
  PaidTree.finishCover rows48_0 70534008269589987721216 (by decide +kernel)

def witness50 : List (Row 7) := [(1,![-7409,-9732,-6687,1156,4986,-8695,114]), (1,![4387,1914,-5087,-8785,6839,4482,4398]), (1,![-4117,522,4449,-1787,2888,1097,-6816]), (1,![-2983,1158,3095,-4275,4473,1757,-5845])]

theorem check50_0 :
    Thirteen.Loss.Test (select ledger ![59,60,61,63,64,65,66,67,69,70,71,74,75]) witness50 := by
  decide +kernel

def rows50_0 : PaidTree.Certified ledger witness50 :=
  PaidTree.certify check50_0

def face50 : Ticket ledger :=
  PaidTree.finishCover rows50_0 61090428225355304140800 (by decide +kernel)

def witness51 : List (Row 7) := [(1,![738,2817,-732,-2479,-3375,-4642,-2277]), (1,![-4652,-5822,-5220,-6046,8798,-1292,-92]), (1,![8759,5910,-1798,-7567,2696,6915,6295]), (1,![1037,-4819,-8304,165,-1979,-5379,7427])]

theorem check51_0 :
    Thirteen.Loss.Test (select ledger ![59,60,61,63,64,65,66,67,69,70,71,72,74]) witness51 := by
  decide +kernel

def rows51_0 : PaidTree.Certified ledger witness51 :=
  PaidTree.certify check51_0

def face51 : Ticket ledger :=
  PaidTree.finishCover rows51_0 28033862845267787644928 (by decide +kernel)

def witness53 : List (Row 7) := [(1,![-293,-4543,-4093,-1583,1793,-1892,2055]), (1,![7915,4472,2637,9699,-9508,2533,5625]), (1,![-5835,-523,843,-1778,-774,-6154,-5568]), (1,![1788,-7685,-8693,481,-2402,-7219,5754])]

theorem check53_0 :
    Thirteen.Loss.Test (select ledger ![60,61,62,65,66,67,68,69,70,71,72,75,76]) witness53 := by
  decide +kernel

def rows53_0 : PaidTree.Certified ledger witness53 :=
  PaidTree.certify check53_0

def face53 : Ticket ledger :=
  PaidTree.finishCover rows53_0 122752705516995604381696 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![29,-4466,1556,5915,-2520,1666,2483]), (1,![6163,2846,-1999,-327,908,4974,5298]), (1,![-4408,4446,7419,-3504,5679,6220,-7385]), (1,![6524,7223,6207,7254,-7782,5811,3349])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![61,62,65,66,67,68,69,70,71,72,73,75,76]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 132196285561230287962112 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
