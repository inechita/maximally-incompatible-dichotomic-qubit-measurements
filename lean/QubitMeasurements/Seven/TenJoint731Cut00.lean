import QubitMeasurements.Seven.TenJoint731Book
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint731
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness0 : List (Row 7) := [(1,![9258,-4796,4152,-972,-8689,558,5658]), (1,![476,-7362,-1215,6885,-3287,-8892,2791]), (1,![-1747,-1899,-5215,-5823,-2385,-807,4856]), (1,![-3314,-4378,-7353,-4210,-2827,-4467,6049])]

theorem check0_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,20,26]) witness0 := by
  decide +kernel

def rows0_0 : PaidTree.Certified ledger witness0 :=
  PaidTree.certify check0_0

def face0 : Ticket ledger :=
  PaidTree.finishCover rows0_0 68419071 (by decide +kernel)

def witness1 : List (Row 7) := [(1,![-5540,709,-3649,2802,2749,-2758,-2190]), (1,![7914,-4675,5541,280,-6484,-699,4389]), (1,![2460,8741,5747,3122,6499,8122,-8286]), (1,![-785,1106,-4789,-9072,2853,5092,2696])]

theorem check1_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,8,10,11,12,13,14,15,16,17,18,20,26]) witness1 := by
  decide +kernel

def rows1_0 : PaidTree.Certified ledger witness1 :=
  PaidTree.certify check1_0

def face1 : Ticket ledger :=
  PaidTree.finishCover rows1_0 68681087 (by decide +kernel)

def witness2 : List (Row 7) := [(1,![214,6858,-447,-5768,5249,7785,-2727]), (1,![-3213,-7089,-6447,-4814,-5619,-5547,8707]), (1,![9406,-1580,7437,-262,-6292,1135,2236]), (1,![1067,445,-1703,-6592,-1127,2702,3427])]

theorem check2_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,8,10,11,12,13,14,15,16,17,18,20,24,26]) witness2 := by
  decide +kernel

def rows2_0 : PaidTree.Certified ledger witness2 :=
  PaidTree.certify check2_0

def face2 : Ticket ledger :=
  PaidTree.finishCover rows2_0 85458399 (by decide +kernel)

def witness3 : List (Row 7) := [(1,![-1811,9786,-339,-2268,8984,8439,-6503]), (1,![5197,-1577,5854,2912,-2396,801,-442]), (1,![-5818,-392,-8085,-4870,656,-2311,3359]), (1,![5987,-1253,468,-7915,-3618,4773,6798])]

theorem check3_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,10,11,12,13,14,15,16,17,18,20,22,24]) witness3 := by
  decide +kernel

def rows3_0 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_0

theorem check3_1 :
    Thirteen.Loss.Test (select ledger ![26]) witness3 := by
  decide +kernel

def rows3_1 : PaidTree.Certified ledger witness3 :=
  PaidTree.certify check3_1

def face3 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows3_0 rows3_1) 89652727 (by decide +kernel)

def witness4 : List (Row 7) := [(1,![-1271,-2835,-4628,-3696,-4788,-2445,4557]), (1,![-8271,-2552,-7618,419,-5627,-7466,1857]), (1,![-3737,5370,3456,5076,5691,1100,-7945]), (1,![-4000,7522,-2930,-7771,3607,6087,-3555])]

theorem check4_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,26]) witness4 := by
  decide +kernel

def rows4_0 : PaidTree.Certified ledger witness4 :=
  PaidTree.certify check4_0

def face4 : Ticket ledger :=
  PaidTree.finishCover rows4_0 67895294 (by decide +kernel)

def witness5 : List (Row 7) := [(1,![3516,4366,4051,686,4190,4700,-4149]), (1,![3703,-3124,6624,8875,-1901,-3331,-1845]), (1,![-1973,-8425,-3871,-1356,-8571,-7214,8294]), (1,![-8367,424,-4971,4347,2312,-3840,-3251])]

theorem check5_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,24,25]) witness5 := by
  decide +kernel

def rows5_0 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_0

theorem check5_1 :
    Thirteen.Loss.Test (select ledger ![26,27,34,39,46,47,49,50]) witness5 := by
  decide +kernel

def rows5_1 : PaidTree.Certified ledger witness5 :=
  PaidTree.certify check5_1

def face5 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows5_0 rows5_1) 1900523281186782 (by decide +kernel)

def witness6 : List (Row 7) := [(1,![8573,423,8498,128,851,5661,142]), (1,![2778,-4822,-2994,-8402,-3400,660,7045]), (1,![4089,-4720,3822,5084,-2430,-2001,2355]), (1,![1423,7367,2043,1873,9044,7967,-6692])]

theorem check6_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,25,26]) witness6 := by
  decide +kernel

def rows6_0 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_0

theorem check6_1 :
    Thirteen.Loss.Test (select ledger ![46]) witness6 := by
  decide +kernel

def rows6_1 : PaidTree.Certified ledger witness6 :=
  PaidTree.certify check6_1

def face6 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows6_0 rows6_1) 70368845889406 (by decide +kernel)

def witness7 : List (Row 7) := [(1,![7770,3833,4900,-3504,5876,8842,-1513]), (1,![-2315,-1086,-5035,-4505,-974,-542,2919]), (1,![-2538,1387,-7106,-8164,2373,2841,2246]), (1,![5274,-9065,354,-868,-7673,-3665,9172])]

theorem check7_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,22,24]) witness7 := by
  decide +kernel

def rows7_0 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_0

theorem check7_1 :
    Thirteen.Loss.Test (select ledger ![25,26,46,47,49,50]) witness7 := by
  decide +kernel

def rows7_1 : PaidTree.Certified ledger witness7 :=
  PaidTree.certify check7_1

def face7 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows7_0 rows7_1) 1899956215480314 (by decide +kernel)

def witness8 : List (Row 7) := [(1,![-7108,-3290,-5843,150,-5827,-7410,2486]), (1,![-5356,6506,407,5677,6246,712,-9447]), (1,![-3757,-1304,-4738,-1501,-2291,-2851,1898]), (1,![2578,-6718,6574,8092,-4664,-6036,977])]

theorem check8_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,22,24]) witness8 := by
  decide +kernel

def rows8_0 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_0

theorem check8_1 :
    Thirteen.Loss.Test (select ledger ![25,26,47,49,50]) witness8 := by
  decide +kernel

def rows8_1 : PaidTree.Certified ledger witness8 :=
  PaidTree.certify check8_1

def face8 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows8_0 rows8_1) 1829587471302646 (by decide +kernel)

def witness31 : List (Row 7) := [(1,![-5840,-2307,-2401,4520,-2067,-6096,-503]), (1,![7434,-2986,2269,5854,3761,2474,245]), (1,![3230,-8720,1527,2117,-8624,-6974,7905]), (1,![-394,-3111,-9313,-6388,2681,2838,6096])]

theorem check31_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,21,22,24]) witness31 := by
  decide +kernel

def rows31_0 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_0

theorem check31_1 :
    Thirteen.Loss.Test (select ledger ![25,27,30,32,34,35,36,37,38,39,40,41,42,43,44,47,48,50]) witness31 := by
  decide +kernel

def rows31_1 : PaidTree.Certified ledger witness31 :=
  PaidTree.certify check31_1

def face31 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows31_0 rows31_1) 1583285124725754 (by decide +kernel)

def witness10 : List (Row 7) := [(1,![6014,3846,9330,6695,-4989,677,-6895]), (1,![-4460,-4594,1439,6718,-7418,-8497,1546]), (1,![-6069,6799,-3296,-709,2120,-1984,-6485]), (1,![-2662,-4226,-53,3086,-3946,-4836,2828])]

theorem check10_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,21,22]) witness10 := by
  decide +kernel

def rows10_0 : PaidTree.Certified ledger witness10 :=
  PaidTree.certify check10_0

def face10 : Ticket ledger :=
  PaidTree.finishCover rows10_0 6815707 (by decide +kernel)

def witness27 : List (Row 7) := [(1,![3752,-4045,6617,8595,-7124,-8041,80]), (1,![8384,-691,4472,-3374,-3347,3143,2785]), (1,![-3184,5822,291,2822,5724,3113,-6563]), (1,![2339,7017,6010,2598,2294,3969,-7011])]

theorem check27_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,11,12,13,14,15,16,17,18,19,21,22,24]) witness27 := by
  decide +kernel

def rows27_0 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_0

theorem check27_1 :
    Thirteen.Loss.Test (select ledger ![31]) witness27 := by
  decide +kernel

def rows27_1 : PaidTree.Certified ledger witness27 :=
  PaidTree.certify check27_1

def face27 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows27_0 rows27_1) 2171599355 (by decide +kernel)

def witness12 : List (Row 7) := [(1,![-7587,1373,-3428,1775,-233,-5890,-2861]), (1,![27,7684,7023,2592,1518,4674,-9503]), (1,![-4046,-927,-1559,2894,-2277,-5163,-1152]), (1,![5104,-6180,6040,9041,-9614,-4096,394])]

theorem check12_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18,22]) witness12 := by
  decide +kernel

def rows12_0 : PaidTree.Certified ledger witness12 :=
  PaidTree.certify check12_0

def face12 : Ticket ledger :=
  PaidTree.finishCover rows12_0 4718075 (by decide +kernel)

def witness22 : List (Row 7) := [(1,![1399,8975,3119,2847,6941,7163,-8457]), (1,![-5414,3439,-7318,-5514,6876,3642,-740]), (1,![-7265,-2207,-6058,589,639,-5068,966]), (1,![-3992,1654,-54,7818,2028,-3118,-5193])]

theorem check22_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,8,10,11,12,13,14,15,16,17,18,22,24,29]) witness22 := by
  decide +kernel

def rows22_0 : PaidTree.Certified ledger witness22 :=
  PaidTree.certify check22_0

def face22 : Ticket ledger :=
  PaidTree.finishCover rows22_0 558366031 (by decide +kernel)

def witness23 : List (Row 7) := [(1,![-4707,-3467,-4805,-5807,-4140,-4519,5137]), (1,![7624,380,8679,1018,-3442,2268,-136]), (1,![-3305,7596,218,4524,5086,1757,-8460]), (1,![-2963,-5488,1234,6690,-6718,-8445,1417])]

theorem check23_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,8,9,10,11,12,13,14,15,16,17,18,22,24,29]) witness23 := by
  decide +kernel

def rows23_0 : PaidTree.Certified ledger witness23 :=
  PaidTree.certify check23_0

def face23 : Ticket ledger :=
  PaidTree.finishCover rows23_0 558366542 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![200,4320,-4619,-4604,6445,5962,-694]), (1,![7668,5666,7316,6340,1714,5201,-6752]), (1,![3488,-7013,4883,-3067,-7307,-3535,6722]), (1,![5383,156,1131,-5402,1454,4989,2954])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,6,8,9,10,11,12,13,14,15,16,17,18,21,22,23,24]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

theorem check98_1 :
    Thirteen.Loss.Test (select ledger ![26,29,46]) witness98 := by
  decide +kernel

def rows98_1 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_1

def face98 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows98_0 rows98_1) 70369380138839 (by decide +kernel)

def witness99 : List (Row 7) := [(1,![6071,374,1987,-4845,812,4629,1828]), (1,![-3772,-3599,-3863,-8384,-1814,-2220,5879]), (1,![3670,-4611,7785,1687,-9215,-5981,3566]), (1,![-5952,-8101,-4527,-1838,-3335,-6153,7026])]

theorem check99_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,8,9,10,11,12,13,14,15,16,17,18,21,23,24,26]) witness99 := by
  decide +kernel

def rows99_0 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_0

theorem check99_1 :
    Thirteen.Loss.Test (select ledger ![29]) witness99 := by
  decide +kernel

def rows99_1 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_1

def face99 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows99_0 rows99_1) 631766863 (by decide +kernel)

def witness38 : List (Row 7) := [(1,![-5693,-5102,-7092,-3729,-3963,-4782,6118]), (1,![2073,2175,-3720,-9081,947,6348,3795]), (1,![-3997,5664,-3710,-1866,5798,4856,-3867]), (1,![6877,-6094,4699,-353,-7054,-3637,5762])]

theorem check38_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,5,6,7,8,11,12,13,14,15,16,17,18,19,21,22,24]) witness38 := by
  decide +kernel

def rows38_0 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_0

theorem check38_1 :
    Thirteen.Loss.Test (select ledger ![25,26,27,30,31,32,34,35,37,38,39]) witness38 := by
  decide +kernel

def rows38_1 : PaidTree.Certified ledger witness38 :=
  PaidTree.certify check38_1

def face38 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows38_0 rows38_1) 1021387471351 (by decide +kernel)

def witness28 : List (Row 7) := [(1,![-152,-5974,-5268,726,-1166,-3748,4626]), (1,![1043,3367,6172,5030,1413,-807,-5083]), (1,![1501,-1479,3604,8608,978,-5336,-2680]), (1,![9829,-7125,4597,227,-9781,-7537,6749])]

theorem check28_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,7,8,11,12,13,14,15,16,17,19,21,31]) witness28 := by
  decide +kernel

def rows28_0 : PaidTree.Certified ledger witness28 :=
  PaidTree.certify check28_0

def face28 : Ticket ledger :=
  PaidTree.finishCover rows28_0 2150365695 (by decide +kernel)

def witness29 : List (Row 7) := [(1,![5269,3928,1853,-7489,-920,6065,1342]), (1,![8479,-1973,9261,4699,-6821,-5279,-333]), (1,![-163,-7210,-2991,-4557,-6153,-4614,8535]), (1,![547,-5354,-1354,-1027,-3841,-3746,5023])]

theorem check29_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,8,11,12,13,14,15,16,17,18,19,21,24,26]) witness29 := by
  decide +kernel

def rows29_0 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_0

theorem check29_1 :
    Thirteen.Loss.Test (select ledger ![31,45]) witness29 := by
  decide +kernel

def rows29_1 : PaidTree.Certified ledger witness29 :=
  PaidTree.certify check29_1

def face29 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows29_0 rows29_1) 35186606602719 (by decide +kernel)

def witness30 : List (Row 7) := [(1,![-4723,7361,-5576,-5653,5864,6989,-3999]), (1,![-3921,5810,6063,2736,-1328,-2463,-6641]), (1,![7763,3112,5661,1542,3613,5978,-3008]), (1,![-1427,-1533,272,-7626,-7126,-3053,5553])]

theorem check30_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,9,11,12,13,14,15,16,17,18,19,21,22,25]) witness30 := by
  decide +kernel

def rows30_0 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_0

theorem check30_1 :
    Thirteen.Loss.Test (select ledger ![27,28,30,32,34,35,36,37,38,39,40,42,47,50]) witness30 := by
  decide +kernel

def rows30_1 : PaidTree.Certified ledger witness30 :=
  PaidTree.certify check30_1

def face30 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows30_0 rows30_1) 1273223097351038 (by decide +kernel)

def witness32 : List (Row 7) := [(1,![2994,4439,6438,6112,6461,2706,-8725]), (1,![8621,-6225,2190,6993,2507,-1787,1322]), (1,![2085,2810,-7253,-3343,6947,9001,-465]), (1,![-3515,5799,1066,-1597,1923,2907,-4679])]

theorem check32_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,21,23,27,33]) witness32 := by
  decide +kernel

def rows32_0 : PaidTree.Certified ledger witness32 :=
  PaidTree.certify check32_0

def face32 : Ticket ledger :=
  PaidTree.finishCover rows32_0 8734899198 (by decide +kernel)

def witness60 : List (Row 7) := [(1,![8635,-6446,4114,6495,149,-2601,1873]), (1,![-5002,-3583,3618,3372,-6735,-9378,851]), (1,![61,-5776,-8174,527,1114,-890,4849]), (1,![631,-3499,-1775,-6793,-7304,-2117,8499])]

theorem check60_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,7,8,9,12,13,14,15,16,17,19,21,23,25,28]) witness60 := by
  decide +kernel

def rows60_0 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_0

theorem check60_1 :
    Thirteen.Loss.Test (select ledger ![33,34,35,36,40,41,42,47,50,51]) witness60 := by
  decide +kernel

def rows60_1 : PaidTree.Certified ledger witness60 :=
  PaidTree.certify check60_1

def face60 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows60_0 rows60_1) 3526262952555518 (by decide +kernel)

def witness34 : List (Row 7) := [(1,![-2644,-9025,1804,3013,-7957,-9539,5642]), (1,![728,444,4125,-1517,-4934,-2770,1133]), (1,![-4054,-4180,-5617,239,1418,-337,3003]), (1,![-8719,-928,-6939,-9410,-3212,1095,7606])]

theorem check34_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,11,12,13,14,15,16,17,18,21,23,27,33]) witness34 := by
  decide +kernel

def rows34_0 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_0

theorem check34_1 :
    Thirteen.Loss.Test (select ledger ![45]) witness34 := by
  decide +kernel

def rows34_1 : PaidTree.Certified ledger witness34 :=
  PaidTree.certify check34_1

def face34 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows34_0 rows34_1) 35193107250142 (by decide +kernel)

def witness35 : List (Row 7) := [(1,![4554,6609,-2648,-3505,8258,9903,-2938]), (1,![8074,-5618,1136,-671,-2234,-20,5506]), (1,![-3047,-3836,-5570,5646,4674,-1230,-1164]), (1,![2184,3166,7788,7441,2224,-637,-7725])]

theorem check35_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,9,12,13,14,15,16,17,18,19,21,23,24,25]) witness35 := by
  decide +kernel

def rows35_0 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_0

theorem check35_1 :
    Thirteen.Loss.Test (select ledger ![30,33,34,35,36,40,41,42,43,44,47,48,50]) witness35 := by
  decide +kernel

def rows35_1 : PaidTree.Certified ledger witness35 :=
  PaidTree.certify check35_1

def face35 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows35_0 rows35_1) 1582327216993246 (by decide +kernel)

def witness36 : List (Row 7) := [(1,![-4666,3971,-7211,-7373,-2115,705,3119]), (1,![-8547,2456,-3107,365,-3126,-5414,-2931]), (1,![2049,-8264,3656,-908,-9153,-6708,8342]), (1,![-978,-3143,4997,6683,-1400,-5018,-3474])]

theorem check36_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,11,12,13,14,15,16,17,18,21,22,23,24]) witness36 := by
  decide +kernel

def rows36_0 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_0

theorem check36_1 :
    Thirteen.Loss.Test (select ledger ![25,27,33]) witness36 := by
  decide +kernel

def rows36_1 : PaidTree.Certified ledger witness36 :=
  PaidTree.certify check36_1

def face36 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows36_0 rows36_1) 8789687286 (by decide +kernel)

def witness57 : List (Row 7) := [(1,![-4465,-4827,-6626,-3969,-5524,-4199,6129]), (1,![4871,472,-5463,-4430,4847,6369,2515]), (1,![-7091,2598,-3009,6383,4307,-1773,-6564]), (1,![-2457,8349,-4146,-4885,5237,6216,-3606])]

theorem check57_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,9,12,13,14,15,16,17,18,19,21,22,23,24]) witness57 := by
  decide +kernel

def rows57_0 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_0

theorem check57_1 :
    Thirteen.Loss.Test (select ledger ![25,30,33,34,35,36,40,41,42,43,44,47,48,50]) witness57 := by
  decide +kernel

def rows57_1 : PaidTree.Certified ledger witness57 :=
  PaidTree.certify check57_1

def face57 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows57_0 rows57_1) 1582327221187574 (by decide +kernel)

def witness39 : List (Row 7) := [(1,![5501,-6246,3613,4565,-3939,-4704,2821]), (1,![-1092,-4032,3986,341,-8505,-7523,3351]), (1,![1306,-4182,-5094,-8470,-3464,1039,8716]), (1,![8175,5217,6715,-2700,-356,4491,-2196])]

theorem check39_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,7,8,12,13,14,15,16,17,18,19,21,24,27,30,32,34]) witness39 := by
  decide +kernel

def rows39_0 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_0

theorem check39_1 :
    Thirteen.Loss.Test (select ledger ![35,37,38,39]) witness39 := by
  decide +kernel

def rows39_1 : PaidTree.Certified ledger witness39 :=
  PaidTree.certify check39_1

def face39 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows39_0 rows39_1) 1019135128014 (by decide +kernel)

def witness42 : List (Row 7) := [(1,![-8007,-2148,-5328,-4732,-4776,-3943,4493]), (1,![3310,-5891,3960,8483,-2314,-7355,489]), (1,![4415,-7558,-4457,-1685,-3025,-1838,8302]), (1,![2329,-1882,6004,-1671,-7916,-5191,3260])]

theorem check42_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,12,13,14,15,16,17,19,21,25,27,32,34,35]) witness42 := by
  decide +kernel

def rows42_0 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_0

theorem check42_1 :
    Thirteen.Loss.Test (select ledger ![39]) witness42 := by
  decide +kernel

def rows42_1 : PaidTree.Certified ledger witness42 :=
  PaidTree.certify check42_1

def face42 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows42_0 rows42_1) 605761040878 (by decide +kernel)

def witness47 : List (Row 7) := [(1,![-3542,-8676,-4974,1220,-4219,-8218,6045]), (1,![-6158,3086,-3630,2197,5884,1142,-4066]), (1,![2368,-1827,-4220,-9356,-1195,4053,6580]), (1,![-6626,3441,-6652,-2475,6792,3836,-1900])]

theorem check47_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,12,13,14,15,16,17,18,19,24,27,30,35,37]) witness47 := by
  decide +kernel

def rows47_0 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_0

theorem check47_1 :
    Thirteen.Loss.Test (select ledger ![38,39]) witness47 := by
  decide +kernel

def rows47_1 : PaidTree.Certified ledger witness47 :=
  PaidTree.certify check47_1

def face47 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows47_0 rows47_1) 997658194414 (by decide +kernel)

def witness54 : List (Row 7) := [(1,![-7037,-4137,-7750,3093,-946,-6795,1923]), (1,![1929,-521,5380,9297,903,-2452,-3638]), (1,![6625,-8153,2476,955,-7820,-4579,7873]), (1,![-1687,-4016,-2201,-1749,-6092,-5179,4589])]

theorem check54_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,8,12,13,14,15,16,17,19,24,25,27,34,35,38,39]) witness54 := by
  decide +kernel

def rows54_0 : PaidTree.Certified ledger witness54 :=
  PaidTree.certify check54_0

def face54 : Ticket ledger :=
  PaidTree.finishCover rows54_0 876358660588 (by decide +kernel)

def witness61 : List (Row 7) := [(1,![4301,-3684,-1880,6663,5859,693,-1936]), (1,![-3673,-7970,-2839,2173,-4958,-7206,4873]), (1,![3249,-3330,7578,1789,-6360,-5297,1817]), (1,![7578,-3435,-5564,-6903,-791,4418,8317])]

theorem check61_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,9,12,13,14,15,16,17,19,21,30,35]) witness61 := by
  decide +kernel

def rows61_0 : PaidTree.Certified ledger witness61 :=
  PaidTree.certify check61_0

def face61 : Ticket ledger :=
  PaidTree.finishCover rows61_0 35436360686 (by decide +kernel)

def witness69 : List (Row 7) := [(1,![1341,4992,2676,-9488,-1178,4906,7]), (1,![9521,-3184,6945,905,-1438,2293,3587]), (1,![-125,-7885,-5544,-2551,-4856,-4529,8978]), (1,![2742,1658,-3721,1622,8541,7081,-2553])]

theorem check69_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,9,10,12,13,14,15,16,17,18,19,24,25,28,34]) witness69 := by
  decide +kernel

def rows69_0 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_0

theorem check69_1 :
    Thirteen.Loss.Test (select ledger ![35,36,40,41,43,44,46,47,49,50]) witness69 := by
  decide +kernel

def rows69_1 : PaidTree.Certified ledger witness69 :=
  PaidTree.certify check69_1

def face69 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows69_0 rows69_1) 1929763485644668 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![8475,-2660,6559,687,-1395,1155,2752]), (1,![662,-7604,-7286,3476,-532,-3092,5300]), (1,![-4773,-4770,1969,4375,-7144,-9378,2256]), (1,![-2221,3513,97,8263,6835,1066,-7696])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,8,9,12,13,14,15,16,17,18,19,24,25,35,36,40]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

theorem check71_1 :
    Thirteen.Loss.Test (select ledger ![41,42,43,44]) witness71 := by
  decide +kernel

def rows71_1 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_1

def face71 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows71_0 rows71_1) 34187991053292 (by decide +kernel)

def witness92 : List (Row 7) := [(1,![3638,-9418,-2967,-1153,-5646,-4269,9423]), (1,![3896,-259,2395,5600,2921,676,-2552]), (1,![7940,2527,6945,-7212,-3714,3403,2162]), (1,![-2920,-2199,6099,3908,-6765,-8350,71])]

theorem check92_0 :
    Thirteen.Loss.Test (select ledger ![2,3,5,6,7,8,12,13,14,15,16,17,18,24,30,35,36,40]) witness92 := by
  decide +kernel

def rows92_0 : PaidTree.Certified ledger witness92 :=
  PaidTree.certify check92_0

def face92 : Ticket ledger :=
  PaidTree.finishCover rows92_0 1203681882604 (by decide +kernel)

def witness93 : List (Row 7) := [(1,![6097,4850,8543,-1765,-2078,2850,-2185]), (1,![5199,-8299,680,-4204,-8823,-3746,8821]), (1,![-1605,648,931,1790,111,-1069,-1655]), (1,![5762,2678,-5066,-8717,4219,8757,3829])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,7,8,12,13,14,15,16,17,18,24,30,36,40]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

def face93 : Ticket ledger :=
  PaidTree.finishCover rows93_0 1169322144238 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![-711,7964,1510,4788,8106,6859,-8614]), (1,![9869,-1261,7125,-267,-4485,1011,2060]), (1,![701,3722,6450,4344,-2405,-2719,-4594]), (1,![-1257,4594,-2308,-7623,2894,6673,-650])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,5,6,8,11,12,13,14,15,16,17,18,19,21,22]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 7338367 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![-1534,5797,3978,7172,2244,-218,-7652]), (1,![5613,5071,-1655,-6110,6545,9208,-702]), (1,![8028,1087,8982,-65,-3559,877,-27]), (1,![-1293,6283,-859,3347,6280,3792,-6398])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,8,9,12,13,14,15,16,17,18,19,21,22,23,24]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

def face97 : Ticket ledger :=
  PaidTree.finishCover rows97_0 32502606 (by decide +kernel)

def witness103 : List (Row 7) := [(1,![4202,6316,2584,-4360,123,4526,-934]), (1,![-5852,-4677,-1430,-6117,-7292,-6837,9600]), (1,![2326,-3681,5972,6466,-5349,-5606,-1911]), (1,![-6532,-4966,-7456,1324,4263,-1151,1814])]

theorem check103_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,4,6,7,8,9,10,11,13,14,15,16,17,18,21,45]) witness103 := by
  decide +kernel

def rows103_0 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_0

def face103 : Ticket ledger :=
  PaidTree.finishCover rows103_0 35184374706143 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint731
