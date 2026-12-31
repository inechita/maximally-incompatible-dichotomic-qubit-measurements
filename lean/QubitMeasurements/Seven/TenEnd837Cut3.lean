import QubitMeasurements.Seven.TenEnd837Book0
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness93 : List (Row 7) := [(1,![9011,5707,2128,4080,-4091,7138,1491]), (1,![-2175,3071,-836,-4631,6712,-4156,3614]), (1,![-283,-7527,8637,-6250,4768,4161,-1309]), (1,![-3734,-1135,-4486,4776,3930,3798,-9109])]

theorem check93_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,8,10,15,16,73,87,90,91]) witness93 := by
  decide +kernel

def rows93_0 : PaidTree.Certified ledger witness93 :=
  PaidTree.certify check93_0

def face93 : Ticket ledger :=
  PaidTree.finishCover rows93_0 3868572067499779098350290270 (by decide +kernel)

def witness94 : List (Row 7) := [(1,![-1579,7190,-5788,-160,5767,-4251,2093]), (1,![4331,2695,1266,2678,2113,8377,-3029]), (1,![-8872,-5845,-2813,-1566,6491,-2610,-7107]), (1,![22,2615,-7546,9503,-4484,2212,-5991])]

theorem check94_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,8,10,15,16,73,87,88,91]) witness94 := by
  decide +kernel

def rows94_0 : PaidTree.Certified ledger witness94 :=
  PaidTree.certify check94_0

def face94 : Ticket ledger :=
  PaidTree.finishCover rows94_0 2940117038035743892175947226 (by decide +kernel)

def witness101 : List (Row 7) := [(1,![8374,1244,7484,-1870,-5088,4375,7742]), (1,![-5398,-5254,4345,-8893,2696,-7874,3508]), (1,![793,8400,-4500,-1770,6311,-3870,5260]), (1,![278,-500,-2198,3774,-5193,-1959,-234])]

theorem check101_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,8,13,15,16,20,21,22,29,47,72,73,76,78,87,88]) witness101 := by
  decide +kernel

def rows101_0 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_0

theorem check101_1 :
    Thirteen.Loss.Test (select ledger ![91]) witness101 := by
  decide +kernel

def rows101_1 : PaidTree.Certified ledger witness101 :=
  PaidTree.certify check101_1

def face101 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows101_0 rows101_1) 2940499549720997071470830042 (by decide +kernel)

def witness103 : List (Row 7) := [(1,![-693,-238,-4649,8027,-431,5669,-8327]), (1,![4231,-6860,8838,-983,-5902,7137,-330]), (1,![6474,5064,79,4278,-4244,4077,2488]), (1,![6298,5215,-479,4031,-6851,528,4931])]

theorem check103_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,10,15,16,18,19,22,25,26,29,70,71,73,87,88,94]) witness103 := by
  decide +kernel

def rows103_0 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_0

theorem check103_1 :
    Thirteen.Loss.Test (select ledger ![95,96,99,119,127,128,129,131,132]) witness103 := by
  decide +kernel

def rows103_1 : PaidTree.Certified ledger witness103 :=
  PaidTree.certify check103_1

def face103 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows103_0 rows103_1) 9358429705096639028194570744936073626970 (by decide +kernel)

def witness96 : List (Row 7) := [(1,![-5203,-8730,1959,-497,-288,1199,-7114]), (1,![2929,-4222,9334,-7207,-3842,-837,6994]), (1,![2537,-805,-169,4609,-7861,1023,-52]), (1,![7608,2296,2994,5151,-4829,9839,-646])]

theorem check96_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,8,15,16,19,22,25,26,29,71,73,87]) witness96 := by
  decide +kernel

def rows96_0 : PaidTree.Certified ledger witness96 :=
  PaidTree.certify check96_0

def face96 : Ticket ledger :=
  PaidTree.finishCover rows96_0 154754310826879709117776346 (by decide +kernel)

def witness97 : List (Row 7) := [(1,![-4038,-8688,7116,-7074,-672,-2618,186]), (1,![-4975,-4111,-4436,5228,-791,592,-9741]), (1,![5986,120,4582,1658,-1968,9549,-305]), (1,![-4803,2750,-2941,-4454,9747,-1255,-2224])]

theorem check97_0 :
    Thirteen.Loss.Test (select ledger ![1,3,6,7,8,10,13,15,20,21,29,47,72,76,78,87,88,91]) witness97 := by
  decide +kernel

def rows97_0 : PaidTree.Certified ledger witness97 :=
  PaidTree.certify check97_0

def face97 : Ticket ledger :=
  PaidTree.finishCover rows97_0 2940490104988031332176143818 (by decide +kernel)

def witness98 : List (Row 7) := [(1,![7112,5655,-2211,8153,-4893,9126,-3425]), (1,![-6337,-5398,-3722,2253,1414,-501,-8916]), (1,![-613,5874,-3095,-1311,8152,-73,608]), (1,![-2974,2083,-8464,5167,-2751,-4052,-2893])]

theorem check98_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,15,16,21,72,78,91]) witness98 := by
  decide +kernel

def rows98_0 : PaidTree.Certified ledger witness98 :=
  PaidTree.certify check98_0

def face98 : Ticket ledger :=
  PaidTree.finishCover rows98_0 2476187032392147076739334622 (by decide +kernel)

def witness99 : List (Row 7) := [(1,![1352,-5937,4365,811,-7703,366,363]), (1,![7623,4227,7663,-3702,1052,5313,8085]), (1,![6310,6182,-4708,8519,-5070,7526,-2999]), (1,![-455,2937,150,-3611,3718,-3867,5046])]

theorem check99_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,6,7,8,13,15,16,21,72,78,91]) witness99 := by
  decide +kernel

def rows99_0 : PaidTree.Certified ledger witness99 :=
  PaidTree.certify check99_0

def face99 : Ticket ledger :=
  PaidTree.finishCover rows99_0 2476187032392147076739342812 (by decide +kernel)

def witness100 : List (Row 7) := [(1,![7843,9048,-2292,4525,-796,4978,2812]), (1,![-1469,-1787,-4301,6624,-1471,3887,-9277]), (1,![-3626,2331,-8346,4407,-2507,-7731,-388]), (1,![4811,-3076,2562,4022,-9533,547,2417])]

theorem check100_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,7,8,10,13,15,21,72,78,91]) witness100 := by
  decide +kernel

def rows100_0 : PaidTree.Certified ledger witness100 :=
  PaidTree.certify check100_0

def face100 : Ticket ledger :=
  PaidTree.finishCover rows100_0 2476187032392147076739278286 (by decide +kernel)

def witness102 : List (Row 7) := [(1,![2864,7122,-7268,9625,-4982,3157,-4633]), (1,![-6997,-4951,-4801,-1721,-1509,-9237,951]), (1,![-6043,-4295,-4905,1658,5695,109,-7809]), (1,![-2506,-2505,196,-1267,6358,2160,-4076])]

theorem check102_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,7,8,10,12,15,73,89,95]) witness102 := by
  decide +kernel

def rows102_0 : PaidTree.Certified ledger witness102 :=
  PaidTree.certify check102_0

def face102 : Ticket ledger :=
  PaidTree.finishCover rows102_0 40233060721507824673512003038 (by decide +kernel)

def witness105 : List (Row 7) := [(1,![-850,8967,-7643,1776,6547,-2883,459]), (1,![579,2179,-4393,5138,-4573,-5641,1684]), (1,![5346,316,-453,8074,-4726,7716,-3183]), (1,![8386,3835,4694,-2283,-3721,538,9316])]

theorem check105_0 :
    Thirteen.Loss.Test (select ledger ![1,3,6,8,10,13,14,15,18,19,25,28,71]) witness105 := by
  decide +kernel

def rows105_0 : PaidTree.Certified ledger witness105 :=
  PaidTree.certify check105_0

def face105 : Ticket ledger :=
  PaidTree.finishCover rows105_0 2361183241435125441866 (by decide +kernel)

def witness106 : List (Row 7) := [(1,![6963,6770,1925,-1276,1847,1897,4776]), (1,![1815,-2399,5049,-4378,1054,1065,2360]), (1,![-6444,-6192,-3317,1729,-9581,-8802,254]), (1,![-2580,3167,-7730,8728,1909,4213,-8457])]

theorem check106_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,10,12,13,15,16,73,89]) witness106 := by
  decide +kernel

def rows106_0 : PaidTree.Certified ledger witness106 :=
  PaidTree.certify check106_0

def face106 : Ticket ledger :=
  PaidTree.finishCover rows106_0 618979464375655876740101620 (by decide +kernel)

def witness107 : List (Row 7) := [(1,![4575,2822,3446,-3463,-902,-1117,6343]), (1,![237,5499,-7445,8183,-2289,1092,-3660]), (1,![-6096,-2679,-5477,4393,-379,-902,-6459]), (1,![-6466,-7388,-1631,-1309,-9683,-9834,2146])]

theorem check107_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,10,12,15,16,73,89]) witness107 := by
  decide +kernel

def rows107_0 : PaidTree.Certified ledger witness107 :=
  PaidTree.certify check107_0

def face107 : Ticket ledger :=
  PaidTree.finishCover rows107_0 618979464375655876740093430 (by decide +kernel)

def witness108 : List (Row 7) := [(1,![-4148,-5615,290,-830,-6479,-5780,691]), (1,![8824,2570,8556,-8704,2227,2390,8446]), (1,![-1944,-7862,5128,-4239,-6002,-3083,1416]), (1,![1056,147,603,2355,4124,7164,-5112])]

theorem check108_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,7,8,12,13,15,21,73,87,89]) witness108 := by
  decide +kernel

def rows108_0 : PaidTree.Certified ledger witness108 :=
  PaidTree.certify check108_0

def face108 : Ticket ledger :=
  PaidTree.finishCover rows108_0 773721969286328411104522738 (by decide +kernel)

def witness110 : List (Row 7) := [(1,![-39,-1958,1979,-2722,-3522,-3457,4103]), (1,![-7428,-8648,842,-4827,7534,-1886,-3821]), (1,![-6399,-2124,-9272,5358,-4190,-5559,-4203]), (1,![1959,4101,-3059,6367,3638,7318,-7131])]

theorem check110_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,7,8,10,12,15,73,89,95]) witness110 := by
  decide +kernel

def rows110_0 : PaidTree.Certified ledger witness110 :=
  PaidTree.certify check110_0

def face110 : Ticket ledger :=
  PaidTree.finishCover rows110_0 40233060721507824673512003062 (by decide +kernel)

def witness111 : List (Row 7) := [(1,![-7781,2017,-8098,2630,5435,-1747,-6716]), (1,![-2398,4229,-769,-7215,5041,-4018,3959]), (1,![-4638,-5661,-252,-415,-3977,-5860,334]), (1,![-3485,-6780,5807,-6389,5403,6813,-6250])]

theorem check111_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,8,10,13,15,70,74,76,99,102]) witness111 := by
  decide +kernel

def rows111_0 : PaidTree.Certified ledger witness111 :=
  PaidTree.certify check111_0

def face111 : Ticket ledger :=
  PaidTree.finishCover rows111_0 5704427796654953584845480043882 (by decide +kernel)

def witness113 : List (Row 7) := [(1,![1441,-5416,1590,4487,-4562,3467,-3899]), (1,![9611,5537,4803,-1401,403,5788,4850]), (1,![1629,-4123,4784,-3321,-6465,-5390,7519]), (1,![1694,4792,-7175,8175,-6099,-5038,2168])]

theorem check113_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,8,10,13,15,16,70,73,74,83,89,97,99,107]) witness113 := by
  decide +kernel

def rows113_0 : PaidTree.Certified ledger witness113 :=
  PaidTree.certify check113_0

def face113 : Ticket ledger :=
  PaidTree.finishCover rows113_0 163052187125296996892619579696486 (by decide +kernel)

def witness114 : List (Row 7) := [(1,![-3396,-4101,1074,-3281,-3888,-7641,4104]), (1,![-3967,-2050,-6617,8730,-4409,-3519,-4548]), (1,![-6397,-6833,2084,-3593,5060,4122,-7625]), (1,![-5636,5679,-7119,-253,6308,-3493,-2071])]

theorem check114_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,8,10,13,15,70,73,74,76,83,99]) witness114 := by
  decide +kernel

def rows114_0 : PaidTree.Certified ledger witness114 :=
  PaidTree.certify check114_0

def face114 : Ticket ledger :=
  PaidTree.finishCover rows114_0 633835076593325861631355299170 (by decide +kernel)

def witness115 : List (Row 7) := [(1,![6694,6853,1377,-703,-1367,-629,7776]), (1,![3436,1622,-5108,6932,-8199,-5574,2997]), (1,![5569,4942,-4160,7107,-881,8256,-4060]), (1,![-3510,5094,-7394,950,5486,-581,-3746])]

theorem check115_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,8,10,13,15,70,74,83,99,104]) witness115 := by
  decide +kernel

def rows115_0 : PaidTree.Certified ledger witness115 :=
  PaidTree.certify check115_0

def face115 : Ticket ledger :=
  PaidTree.finishCover rows115_0 20916244595242399593924992738606 (by decide +kernel)

def witness118 : List (Row 7) := [(1,![2711,-5754,7042,-2767,3007,6874,-2797]), (1,![3100,5770,2931,-2846,5463,4255,497]), (1,![-6644,-5053,3468,-9099,3929,-5668,5152]), (1,![-6233,2831,-5454,1190,6756,1576,-8083])]

theorem check118_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,10,13,15,70,76,82,99]) witness118 := by
  decide +kernel

def rows118_0 : PaidTree.Certified ledger witness118 :=
  PaidTree.certify check118_0

def face118 : Ticket ledger :=
  PaidTree.finishCover rows118_0 633830212555848505896785192062 (by decide +kernel)

def witness120 : List (Row 7) := [(1,![-386,-5244,2130,-1921,-6181,-5235,5223]), (1,![-8557,-7590,-585,-4140,6810,-832,-4604]), (1,![-4822,3580,-9104,3739,-2674,-7053,-185]), (1,![1827,-1428,-3492,8072,-2868,4703,-7172])]

theorem check120_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,10,15,70,71,76,83,99]) witness120 := by
  decide +kernel

def rows120_0 : PaidTree.Certified ledger witness120 :=
  PaidTree.certify check120_0

def face120 : Ticket ledger :=
  PaidTree.finishCover rows120_0 633835050620310205848306615422 (by decide +kernel)

def witness121 : List (Row 7) := [(1,![6832,1879,-1891,8801,-8390,6913,-3128]), (1,![5451,6686,620,-1773,-1760,-3253,9290]), (1,![-4852,1431,-8086,4119,-1672,-6430,-1943]), (1,![-171,7048,-5533,1547,4865,-495,-323])]

theorem check121_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,8,10,13,15,73,99,105,106]) witness121 := by
  decide +kernel

def rows121_0 : PaidTree.Certified ledger witness121 :=
  PaidTree.certify check121_0

def face121 : Ticket ledger :=
  PaidTree.finishCover rows121_0 122328282931468870210171149788510 (by decide +kernel)

def witness123 : List (Row 7) := [(1,![-5183,-1037,-4837,1117,-2690,-9895,1562]), (1,![961,5048,2719,-7009,5152,-912,6166]), (1,![5261,8293,-5693,7029,-3580,-1074,2301]), (1,![-6671,2150,-6063,435,7305,246,-7362])]

theorem check123_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,6,8,10,13,15,73,83,95,99,105]) witness123 := by
  decide +kernel

def rows123_0 : PaidTree.Certified ledger witness123 :=
  PaidTree.certify check123_0

def face123 : Ticket ledger :=
  PaidTree.finishCover rows123_0 41238268269525877600212314269006 (by decide +kernel)

def witness124 : List (Row 7) := [(1,![9020,3197,6326,-1973,4270,7841,537]), (1,![3515,4895,-4741,5406,-5578,-2715,3429]), (1,![-266,-7281,5262,-1919,-6941,-2200,2223]), (1,![2485,3573,3127,-7947,1557,-5126,9109])]

theorem check124_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,10,13,15,16,73,97,99,103,107]) witness124 := by
  decide +kernel

def rows124_0 : PaidTree.Certified ledger witness124 :=
  PaidTree.certify check124_0

def face124 : Ticket ledger :=
  PaidTree.finishCover rows124_0 173192763265626574945226365969780 (by decide +kernel)

def witness125 : List (Row 7) := [(1,![2832,5179,-3581,925,-2855,-4884,6177]), (1,![-2463,-5944,-3725,8779,-7745,-436,-4273]), (1,![7900,-91,8447,-3236,-1776,2250,4795]), (1,![4845,6148,-1380,3401,5354,8418,-4533])]

theorem check125_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,10,13,15,73,83,99,103,107]) witness125 := by
  decide +kernel

def rows125_0 : PaidTree.Certified ledger witness125 :=
  PaidTree.certify check125_0

def face125 : Ticket ledger :=
  PaidTree.finishCover rows125_0 173034316612004603187072675652980 (by decide +kernel)

def witness126 : List (Row 7) := [(1,![-3831,-9125,4663,-5027,-1751,-2185,134]), (1,![-3336,-1752,224,-2448,4487,-195,-1618]), (1,![8370,3069,8830,-7646,4542,3099,7146]), (1,![2025,2051,448,3197,7492,9249,-6801])]

theorem check126_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,8,10,15,16,73,83,89,100]) witness126 := by
  decide +kernel

def rows126_0 : PaidTree.Certified ledger witness126 :=
  PaidTree.certify check126_0

def face126 : Ticket ledger :=
  PaidTree.finishCover rows126_0 1268279251099161974406840943990 (by decide +kernel)

def witness127 : List (Row 7) := [(1,![3484,3906,2941,-3129,9104,5246,-430]), (1,![6319,520,3349,4591,-1572,8137,-3112]), (1,![-5967,-1333,-5969,5773,3634,2335,-9148]), (1,![-3506,-9091,6668,-5980,1186,882,-2532])]

theorem check127_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,10,15,16,73,76,83,87,89,93,99,100,108,141,142,143]) witness127 := by
  decide +kernel

def rows127_0 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_0

theorem check127_1 :
    Thirteen.Loss.Test (select ledger ![144]) witness127 := by
  decide +kernel

def rows127_1 : PaidTree.Certified ledger witness127 :=
  PaidTree.certify check127_1

def face127 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows127_0 rows127_1) 41813897247571349106927488822114636915639666 (by decide +kernel)

def witness128 : List (Row 7) := [(1,![1647,-4515,3874,3316,-578,8603,-6870]), (1,![3893,-4123,8823,-6276,-4340,-1011,6036]), (1,![-8850,-7874,-1236,-299,-2675,-4807,-4034]), (1,![-1943,761,2361,-7034,8581,1352,-230])]

theorem check128_0 :
    Thirteen.Loss.Test (select ledger ![4,6,8,10,13,15,16,19,71,73,76,83,89,93,96,99,108,109,118,142]) witness128 := by
  decide +kernel

def rows128_0 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_0

theorem check128_1 :
    Thirteen.Loss.Test (select ledger ![143,144]) witness128 := by
  decide +kernel

def rows128_1 : PaidTree.Certified ledger witness128 :=
  PaidTree.certify check128_1

def face128 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows128_0 rows128_1) 39026304430709868690603488025056666140124496 (by decide +kernel)

def witness134 : List (Row 7) := [(1,![-3303,4953,-8713,7160,3267,612,-5493]), (1,![2654,3581,-3567,3877,-7293,-6917,6638]), (1,![-7676,-1267,-3237,-3465,1611,-7112,558]), (1,![4805,7810,917,-4654,5788,1082,5041])]

theorem check134_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,8,10,13,15,16,70,73,76,83,89,93,99,108,109,111,112,142]) witness134 := by
  decide +kernel

def rows134_0 : PaidTree.Certified ledger witness134 :=
  PaidTree.certify check134_0

theorem check134_1 :
    Thirteen.Loss.Test (select ledger ![143,144]) witness134 := by
  decide +kernel

def rows134_1 : PaidTree.Certified ledger witness134 :=
  PaidTree.certify check134_1

def face134 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows134_0 rows134_1) 39026304106191235804013066385942334608090466 (by decide +kernel)

def witness71 : List (Row 7) := [(1,![-2487,4341,-9268,7341,-1662,-1392,-4623]), (1,![4458,2273,705,5713,1216,9031,-6082]), (1,![-7154,-8156,491,-3650,9772,842,-6256]), (1,![-4767,-3071,-3650,330,-479,-3970,-1570])]

theorem check71_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,8,10,15,70,73,82,87,99]) witness71 := by
  decide +kernel

def rows71_0 : PaidTree.Certified ledger witness71 :=
  PaidTree.certify check71_0

def face71 : Ticket ledger :=
  PaidTree.finishCover rows71_0 633984888947628418256114582902 (by decide +kernel)

def witness131 : List (Row 7) := [(1,![8572,4504,6280,1923,-1250,8054,470]), (1,![-2123,-4744,-806,513,-2933,-2348,-492]), (1,![4685,7210,-3590,5107,-9439,-3114,4900]), (1,![-187,2275,-6854,8362,840,4459,-8689])]

theorem check131_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,6,8,10,15,72,73,83,95,96,119]) witness131 := by
  decide +kernel

def rows131_0 : PaidTree.Certified ledger witness131 :=
  PaidTree.certify check131_0

def face131 : Ticket ledger :=
  PaidTree.finishCover rows131_0 664614116744387281504775562789422462 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness132 : List (Row 7) := [(1,![-6504,-8285,2744,-4927,-242,-2410,-1405]), (1,![-2252,-1591,-5024,7607,-6198,-2989,-1224]), (1,![-7094,4512,-7494,-266,2942,-5736,404]), (1,![1503,-2904,3323,-4211,-7268,-7233,9814])]

theorem check132_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,9,10,13,15,19,70,71,96,99,109,117]) witness132 := by
  decide +kernel

def rows132_0 : PaidTree.Certified ledger witness132 :=
  PaidTree.certify check132_0

def face132 : Ticket ledger :=
  PaidTree.finishCover rows132_0 166803249633897507720442688706225778 (by decide +kernel)

def witness133 : List (Row 7) := [(1,![-752,3571,91,-3558,8022,3974,-2463]), (1,![-8735,-4851,-4057,2275,-410,-1630,-4786]), (1,![3354,7168,-8639,8979,2458,6098,-4749]), (1,![-3442,-3506,2979,-1227,5422,6657,-6960])]

theorem check133_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,8,9,10,13,15,19,70,71,96,99,109,117]) witness133 := by
  decide +kernel

def rows133_0 : PaidTree.Certified ledger witness133 :=
  PaidTree.certify check133_0

def face133 : Ticket ledger :=
  PaidTree.finishCover rows133_0 166803249633897507720442688706225970 (by decide +kernel)

def witness135 : List (Row 7) := [(1,![4986,-1232,1532,6336,-4403,5029,-1694]), (1,![3411,2591,4556,-5380,6874,8414,-1313]), (1,![3791,-5380,8674,-5209,-5228,-409,5863]), (1,![7006,7924,-1271,1933,-2447,-1924,7810])]

theorem check135_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,8,9,10,13,15,70,76,96,99,111,112]) witness135 := by
  decide +kernel

def rows135_0 : PaidTree.Certified ledger witness135 :=
  PaidTree.certify check135_0

def face135 : Ticket ledger :=
  PaidTree.finishCover rows135_0 7789158341341608277180718124148578 (by decide +kernel)

def witness137 : List (Row 7) := [(1,![-5334,4684,-7156,-1325,5094,-6758,1844]), (1,![7589,6991,-184,-108,-1893,-1365,8177]), (1,![3731,4186,1570,-1568,8309,6560,-1669]), (1,![33,3409,-6801,9784,-1179,3064,-5188])]

theorem check137_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,8,13,15,99,109,110,111,113,114,115]) witness137 := by
  decide +kernel

def rows137_0 : PaidTree.Certified ledger witness137 :=
  PaidTree.certify check137_0

def face137 : Ticket ledger :=
  PaidTree.finishCover rows137_0 77236049596005675089091881248792914 (by decide +kernel)

def witness138 : List (Row 7) := [(1,![801,2821,-5736,8495,492,5399,-6400]), (1,![-9925,-3795,-3129,-3628,6298,-5217,-6266]), (1,![-50,-2343,-472,3813,-5128,-728,-1277]), (1,![899,-8492,7553,295,-5811,6563,-4255])]

theorem check138_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,13,15,18,19,71,96,99,116]) witness138 := by
  decide +kernel

def rows138_0 : PaidTree.Certified ledger witness138 :=
  PaidTree.certify check138_0

def face138 : Ticket ledger :=
  PaidTree.finishCover rows138_0 83077462790022231618767717986509146 (by decide +kernel)

def witness141 : List (Row 7) := [(1,![-646,1483,2370,-8795,4856,-3992,5300]), (1,![-8340,-3407,-5051,244,-2458,-8071,-790]), (1,![2913,-5791,7600,-4297,-7399,-1157,4409]), (1,![4638,7254,-3327,2022,-3950,-4188,7198])]

theorem check141_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,8,10,15,16,19,71,95,96,98,99,109,117,128,132,133]) witness141 := by
  decide +kernel

def rows141_0 : PaidTree.Certified ledger witness141 :=
  PaidTree.certify check141_0

def face141 : Ticket ledger :=
  PaidTree.finishCover rows141_0 16674002782732145337346674105298885117266 (by decide +kernel)

def witness142 : List (Row 7) := [(1,![3926,5180,2669,-7422,3966,-1333,6750]), (1,![8340,-90,5949,794,-1252,7611,463]), (1,![3214,-1299,1551,713,-9092,-6018,7157]), (1,![-2159,-8452,7419,-6614,40,2012,-1724])]

theorem check142_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,8,10,13,15,41,63,76,87,95,98,99,109,112,117,119,132,135]) witness142 := by
  decide +kernel

def rows142_0 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_0

theorem check142_1 :
    Thirteen.Loss.Test (select ledger ![136,138,139,147]) witness142 := by
  decide +kernel

def rows142_1 : PaidTree.Certified ledger witness142 :=
  PaidTree.certify check142_1

def face142 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows142_0 rows142_1) 179587422802804305315704184767158816186869090 (by decide +kernel)

def witness143 : List (Row 7) := [(1,![-8189,-9884,835,-4746,3108,-2876,-2940]), (1,![-2733,1453,-4004,2915,6959,3880,-7045]), (1,![4940,279,7017,-1277,5727,8601,-3194]), (1,![-1016,-281,-5831,8204,-3011,1630,-5611])]

theorem check143_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,6,8,10,15,72,93,95,96,98,119,122,123,128]) witness143 := by
  decide +kernel

def rows143_0 : PaidTree.Certified ledger witness143 :=
  PaidTree.certify check143_0

def face143 : Ticket ledger :=
  PaidTree.finishCover rows143_0 356897717313908330739775577518602487158 (by decide +kernel)

def witness146 : List (Row 7) := [(1,![-8222,-2382,-7646,2671,-49,-7228,-4236]), (1,![-3103,1905,1374,-7634,5804,-1593,2418]), (1,![4668,8478,-5655,5876,-3003,-2396,4905]), (1,![-969,4334,-2763,-125,7566,6280,-7219])]

theorem check146_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,8,10,13,15,70,72,119,120]) witness146 := by
  decide +kernel

def rows146_0 : PaidTree.Certified ledger witness146 :=
  PaidTree.certify check146_0

def face146 : Ticket ledger :=
  PaidTree.finishCover rows146_0 1993841993677379712313814177477076334 (by decide +kernel)

def witness147 : List (Row 7) := [(1,![4175,1035,-1703,7471,-4395,2296,-1180]), (1,![-3658,-8428,1979,-897,-7052,-6434,3024]), (1,![-7640,-4564,-3234,1497,3300,1345,-9288]), (1,![-3283,2650,-9093,6411,-4474,-7175,1778])]

theorem check147_0 :
    Thirteen.Loss.Test (select ledger ![1,2,5,6,8,10,13,15,70,72,93,95,98,105,119,120,122,128]) witness147 := by
  decide +kernel

def rows147_0 : PaidTree.Certified ledger witness147 :=
  PaidTree.certify check147_0

def face147 : Ticket ledger :=
  PaidTree.finishCover rows147_0 347593161829004965599117059115010008422 (by decide +kernel)

def witness148 : List (Row 7) := [(1,![-1185,-5395,1790,776,-1235,1523,-4087]), (1,![1817,5122,2174,-4289,8163,9154,-3956]), (1,![9342,2380,5945,1393,-5192,3721,7980]), (1,![2825,6241,-7529,8889,-2201,-34,-1980])]

theorem check148_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,5,6,8,10,13,15,70,72,96,120]) witness148 := by
  decide +kernel

def rows148_0 : PaidTree.Certified ledger witness148 :=
  PaidTree.certify check148_0

def face148 : Ticket ledger :=
  PaidTree.finishCover rows148_0 1329228075013084290126248240880854382 (by decide +kernel)

def witness149 : List (Row 7) := [(1,![1046,1915,-3694,2992,-1894,-1201,216]), (1,![-9056,-8590,7006,-8684,4571,-3458,-1436]), (1,![3844,3187,4196,-3620,877,-29,5359]), (1,![-1440,3513,-4430,1576,8643,9303,-8314])]

theorem check149_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,5,8,10,13,15,70,72,96,119]) witness149 := by
  decide +kernel

def rows149_0 : PaidTree.Certified ledger witness149 :=
  PaidTree.certify check149_0

def face149 : Ticket ledger :=
  PaidTree.finishCover rows149_0 664614077120626353674344710740682046 (by decide +kernel)

def witness150 : List (Row 7) := [(1,![-6310,-2078,-1049,-136,7779,6437,-9247]), (1,![-3739,-4909,4659,-6170,-1529,-5435,3636]), (1,![6574,7068,1748,-1612,5613,5383,438]), (1,![1717,4646,-8608,7699,-2368,99,-1021])]

theorem check150_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,5,8,10,13,15,70,72,96,98,119]) witness150 := by
  decide +kernel

def rows150_0 : PaidTree.Certified ledger witness150 :=
  PaidTree.certify check150_0

def face150 : Ticket ledger :=
  PaidTree.finishCover rows150_0 664614394033276410731695084916483382 (by decide +kernel)

def witness151 : List (Row 7) := [(1,![-3575,6369,-4367,-5080,8857,-5974,3040]), (1,![-2773,2278,-8574,7231,666,334,-6556]), (1,![-3191,296,-2300,-1836,-156,-7892,3071]), (1,![8325,7356,-1441,4301,-4588,1367,6189])]

theorem check151_0 :
    Thirteen.Loss.Test (select ledger ![3,4,6,8,10,13,15,16,95,121,122,124,125,127,128]) witness151 := by
  decide +kernel

def rows151_0 : PaidTree.Certified ledger witness151 :=
  PaidTree.certify check151_0

def face151 : Ticket ledger :=
  PaidTree.finishCover rows151_0 582201862193407233588999661199563007320 (by decide +kernel)

def witness152 : List (Row 7) := [(1,![-3474,-8200,7480,-7850,3618,-953,694]), (1,![-2551,1254,-1607,-665,8283,2864,-4522]), (1,![-7381,-5305,-5683,3746,-1228,-2765,-7452]), (1,![5187,-1732,3023,4885,-4093,9122,-4847])]

theorem check152_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,8,10,15,16,95,121,122,124]) witness152 := by
  decide +kernel

def rows152_0 : PaidTree.Certified ledger witness152 :=
  PaidTree.certify check152_0

def face152 : Ticket ledger :=
  PaidTree.finishCover rows152_0 29243015946882230461015924122939655518 (by decide +kernel)

def witness153 : List (Row 7) := [(1,![4228,-3446,2853,5056,-7566,7309,-4548]), (1,![3835,6870,-7032,7767,-4435,1678,-751]), (1,![7706,4110,6409,-3398,-214,3073,8610]), (1,![2827,4898,-1139,1588,4796,5855,-2141])]

theorem check153_0 :
    Thirteen.Loss.Test (select ledger ![1,2,3,4,6,8,13,15,21,93,122,124,126]) witness153 := by
  decide +kernel

def rows153_0 : PaidTree.Certified ledger witness153 :=
  PaidTree.certify check153_0

def face153 : Ticket ledger :=
  PaidTree.finishCover rows153_0 111655151655836453638202835262744076638 (by decide +kernel)

def witness154 : List (Row 7) := [(1,![4288,6506,-5537,6203,-4680,-828,2945]), (1,![-3340,-4571,2740,-5017,-2497,-7197,4379]), (1,![-3418,-5717,-2373,5922,-5334,1522,-8257]), (1,![-7664,2013,-7494,-1115,6586,-6720,-1984])]

theorem check154_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,13,15,21,93,121,122,124,126]) witness154 := by
  decide +kernel

def rows154_0 : PaidTree.Certified ledger witness154 :=
  PaidTree.certify check154_0

def face154 : Ticket ledger :=
  PaidTree.finishCover rows154_0 114313607647406285384010449383304765786 (by decide +kernel)

def witness155 : List (Row 7) := [(1,![8801,6189,1990,2445,-6781,2251,7365]), (1,![-1725,1472,-7040,6546,-4177,-2285,-2697]), (1,![3758,-4057,4420,4193,-5204,8099,-4900]), (1,![-2325,-6560,5186,-5792,-3073,-4907,3799])]

theorem check155_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,10,15,16,72,95,96,119,121,122,127,128,129,132,134]) witness155 := by
  decide +kernel

def rows155_0 : PaidTree.Certified ledger witness155 :=
  PaidTree.certify check155_0

def face155 : Ticket ledger :=
  PaidTree.finishCover rows155_0 28422217619989805900859417455704429135194 (by decide +kernel)

def witness159 : List (Row 7) := [(1,![-1842,-9838,6135,-1209,-3074,4232,-4834]), (1,![-2349,-185,-73,-1455,6468,3323,-4085]), (1,![1753,884,-5136,9798,-5028,5145,-6427]), (1,![-9380,-1534,-5995,-612,4838,-6674,-4312])]

theorem check159_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,10,13,15,95,119,122,127,128,130]) witness159 := by
  decide +kernel

def rows159_0 : PaidTree.Certified ledger witness159 :=
  PaidTree.certify check159_0

def face159 : Ticket ledger :=
  PaidTree.finishCover rows159_0 1877534544085807751733759641442758731098 (by decide +kernel)

def witness157 : List (Row 7) := [(1,![113,-5502,8983,-7837,1876,1529,2016]), (1,![-8541,-240,-3925,-5389,7074,-8327,356]), (1,![-5038,-8275,527,2559,-3779,961,-7674]), (1,![-1275,1076,-1890,1716,5668,5230,-6073])]

theorem check157_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,13,15,95,119,122,127,128,129,130]) witness157 := by
  decide +kernel

def rows157_0 : PaidTree.Certified ledger witness157 :=
  PaidTree.certify check157_0

def face157 : Ticket ledger :=
  PaidTree.finishCover rows157_0 2558099277927684678660508856306295152986 (by decide +kernel)

def witness175 : List (Row 7) := [(1,![-8752,-4676,-612,-6372,3892,-9106,-1231]), (1,![3046,1363,-420,2812,-4814,-1137,2991]), (1,![3089,-5779,9959,-4944,-5789,1572,4552]), (1,![-2130,-6545,475,5197,-5303,3644,-8294])]

theorem check175_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,8,13,15,18,72,87,94,95,96,129,131]) witness175 := by
  decide +kernel

def rows175_0 : PaidTree.Certified ledger witness175 :=
  PaidTree.certify check175_0

def face175 : Ticket ledger :=
  PaidTree.finishCover rows175_0 3402823669348188666260985820510391935322 (by decide +kernel)

def witness161 : List (Row 7) := [(1,![-1723,315,821,-1823,8399,4221,-3905]), (1,![-4861,-9834,3479,-2516,-3709,-1733,-2133]), (1,![-7410,-1011,-9317,8312,-3692,-2186,-7379]), (1,![-4295,-1463,-613,-4607,-1426,-8624,5070])]

theorem check161_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,8,10,13,15,93,98,105,122,128]) witness161 := by
  decide +kernel

def rows161_0 : PaidTree.Certified ledger witness161 :=
  PaidTree.certify check161_0

def face161 : Ticket ledger :=
  PaidTree.finishCover rows161_0 345599319795713504629671076140760999254 (by decide +kernel)

def witness162 : List (Row 7) := [(1,![3402,114,6154,-7728,-262,-3647,8948]), (1,![8798,7164,4403,-1910,9450,9165,1524]), (1,![2951,745,1878,-1096,-3155,-1067,3797]), (1,![1510,6933,-6259,5948,791,1233,-1778])]

theorem check162_0 :
    Thirteen.Loss.Test (select ledger ![1,2,4,6,8,10,13,15,72,96,98,125,128]) witness162 := by
  decide +kernel

def rows162_0 : PaidTree.Certified ledger witness162 :=
  PaidTree.certify check162_0

def face162 : Ticket ledger :=
  PaidTree.finishCover rows162_0 382817663182196588689984604198104245590 (by decide +kernel)

def witness163 : List (Row 7) := [(1,![-5607,-4752,1020,-5476,-1933,-8654,3196]), (1,![6334,2277,4335,-3740,-4053,-2326,8356]), (1,![-4991,-5095,-4164,5806,-8588,-3458,-4331]), (1,![1866,-6799,7924,-4720,-2459,2776,1079])]

theorem check163_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,8,10,13,15,72,95,96,98,125,128]) witness163 := by
  decide +kernel

def rows163_0 : PaidTree.Certified ledger witness163 :=
  PaidTree.certify check163_0

def face163 : Ticket ledger :=
  PaidTree.finishCover rows163_0 382817663221810669947116772994876220754 (by decide +kernel)

def witness174 : List (Row 7) := [(1,![3519,253,2205,1953,933,6307,-3418]), (1,![3940,4817,-3782,7373,-6182,-1936,2275]), (1,![-5873,7605,-8986,2349,7787,-75,-8208]), (1,![-6129,-4342,-200,-6022,476,-7512,3967])]

theorem check174_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,9,10,13,15,16,70,72,95,96,98,99,119,122]) witness174 := by
  decide +kernel

def rows174_0 : PaidTree.Certified ledger witness174 :=
  PaidTree.certify check174_0

def face174 : Ticket ledger :=
  PaidTree.finishCover rows174_0 5981527050612321273593792871161505402 (by decide +kernel)

def witness165 : List (Row 7) := [(1,![4144,-2374,9314,-8412,-153,77,6333]), (1,![-5881,1193,-3372,-4626,2575,-8679,3543]), (1,![-6895,-9304,1298,-31,-1900,-378,-5961]), (1,![-815,2517,404,-2792,9471,4948,-3431])]

theorem check165_0 :
    Thirteen.Loss.Test (select ledger ![4,6,8,10,13,15,16,95,96,98,99,122,124]) witness165 := by
  decide +kernel

def rows165_0 : PaidTree.Certified ledger witness165 :=
  PaidTree.certify check165_0

def face165 : Ticket ledger :=
  PaidTree.finishCover rows165_0 26584560985278511400644698718450328912 (by decide +kernel)

def witness166 : List (Row 7) := [(1,![-5155,-1645,-3170,-2299,-3696,-9923,4791]), (1,![-4565,-1148,1564,-7027,7627,-1171,-833]), (1,![-6746,-8171,-1253,3693,-3779,-348,-7723]), (1,![2653,-5401,9268,-5626,-3723,-40,4082])]

theorem check166_0 :
    Thirteen.Loss.Test (select ledger ![4,6,8,10,13,15,16,72,96,98,99,122,124]) witness166 := by
  decide +kernel

def rows166_0 : PaidTree.Certified ledger witness166 :=
  PaidTree.certify check166_0

def face166 : Ticket ledger :=
  PaidTree.finishCover rows166_0 26584560945664434865879012791323567440 (by decide +kernel)

def witness167 : List (Row 7) := [(1,![9764,6960,2591,1780,-256,4802,4102]), (1,![807,-4500,5221,577,4914,8519,-7641]), (1,![-1653,1805,66,-4577,8614,-594,558]), (1,![1111,-5293,8123,-8690,-1243,-1991,4944])]

theorem check167_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,8,15,16,95,98,119,122,128,132,134]) witness167 := by
  decide +kernel

def rows167_0 : PaidTree.Certified ledger witness167 :=
  PaidTree.certify check167_0

def face167 : Ticket ledger :=
  PaidTree.finishCover rows167_0 27568853246933574393275599852915434553682 (by decide +kernel)

def witness169 : List (Row 7) := [(1,![-6645,-8569,1803,-451,868,2355,-7509]), (1,![-43,-4665,4170,-4212,-6362,-5229,5280]), (1,![3781,-1581,-216,7574,-7060,4774,-3640]), (1,![6442,-1507,8904,-4966,2982,6654,1562])]

theorem check169_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,8,10,13,15,95,98,119,135,136,137]) witness169 := by
  decide +kernel

def rows169_0 : PaidTree.Certified ledger witness169 :=
  PaidTree.certify check169_0

def face169 : Ticket ledger :=
  PaidTree.finishCover rows169_0 304893665375515282452434289681565405455698 (by decide +kernel)

def witness171 : List (Row 7) := [(1,![7400,3776,-153,6921,-2492,7852,-2022]), (1,![2568,478,5839,-6332,6752,4264,1271]), (1,![1291,9241,-5992,-10,4408,-4108,5161]), (1,![-6078,-274,-5471,3459,5359,1802,-8223])]

theorem check171_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,8,10,13,15,83,87,95,119,132,135,136,137]) witness171 := by
  decide +kernel

def rows171_0 : PaidTree.Certified ledger witness171 :=
  PaidTree.certify check171_0

def face171 : Ticket ledger :=
  PaidTree.finishCover rows171_0 310338183245933549631702693639667281077586 (by decide +kernel)

def witness172 : List (Row 7) := [(1,![357,-3075,3051,-3177,-6804,-6401,5155]), (1,![7776,5040,5442,-6410,2996,2120,8538]), (1,![4480,-5150,6579,472,-6680,6321,-290]), (1,![4392,6211,-4214,6968,-269,3813,-638])]

theorem check172_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,8,13,15,21,70,72,95,96,129,132]) witness172 := by
  decide +kernel

def rows172_0 : PaidTree.Certified ledger witness172 :=
  PaidTree.certify check172_0

def face172 : Ticket ledger :=
  PaidTree.finishCover rows172_0 6125082604695734592015097543749202387282 (by decide +kernel)

def witness173 : List (Row 7) := [(1,![9212,5959,2527,2431,-3904,2193,8268]), (1,![2348,-4890,9261,-5784,790,6422,-372]), (1,![2996,2046,-2274,6532,-508,5078,-4329]), (1,![-784,6029,-1625,-4235,9156,5303,-3567])]

theorem check173_0 :
    Thirteen.Loss.Test (select ledger ![1,3,5,6,8,9,10,13,15,70,72,96,99]) witness173 := by
  decide +kernel

def rows173_0 : PaidTree.Certified ledger witness173 :=
  PaidTree.certify check173_0

def face173 : Ticket ledger :=
  PaidTree.finishCover rows173_0 713053468531337141928952113002 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness176 : List (Row 7) := [(1,![2815,3703,-563,2707,281,2608,-427]), (1,![-914,4152,-4662,6486,9190,7582,-8273]), (1,![-9370,-6032,-7665,4366,-1926,-5840,-5588]), (1,![1845,5712,-4377,5613,-3424,-1252,331])]

theorem check176_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,10,15,18,53,87,93,96,140,141,143]) witness176 := by
  decide +kernel

def rows176_0 : PaidTree.Certified ledger witness176 :=
  PaidTree.certify check176_0

def face176 : Ticket ledger :=
  PaidTree.finishCover rows176_0 15331762323989892696231139779505274889733490 (by decide +kernel)

def witness177 : List (Row 7) := [(1,![-7982,-1892,-6182,1774,-527,-6540,-2736]), (1,![5403,3836,5198,-7284,2861,-918,7899]), (1,![-2257,-8676,5389,-6280,-7064,-5832,3916]), (1,![1401,2529,-2386,2079,-6450,-4726,3840])]

theorem check177_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,15,16,93,96,108,141,142,144]) witness177 := by
  decide +kernel

def rows177_0 : PaidTree.Certified ledger witness177 :=
  PaidTree.certify check177_0

def face177 : Ticket ledger :=
  PaidTree.finishCover rows177_0 30663524648304214504952867899054445828343152 (by decide +kernel)

def witness178 : List (Row 7) := [(1,![-517,-3940,6581,-7044,7575,3391,-1309]), (1,![2288,-5007,4904,1681,-3003,5410,-3655]), (1,![9630,7193,3101,668,1259,4966,4200]), (1,![1314,-2762,4795,-6860,-5654,-5876,8201])]

theorem check178_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,10,15,16,53,93,99,101,141,142]) witness178 := by
  decide +kernel

def rows178_0 : PaidTree.Certified ledger witness178 :=
  PaidTree.certify check178_0

def face178 : Ticket ledger :=
  PaidTree.finishCover rows178_0 8362779449452162708096779217796275770590578 (by decide +kernel)

def witness181 : List (Row 7) := [(1,![4447,-3725,6120,3220,-6244,4517,-158]), (1,![-5564,-2998,-1068,-1003,6766,5781,-9802]), (1,![-1216,-3005,-1323,2949,-3696,-1892,-1473]), (1,![-6910,-8250,7721,-8938,1240,-6524,1297])]

theorem check181_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,8,9,10,13,15,20,63,72,96,139,147]) witness181 := by
  decide +kernel

def rows181_0 : PaidTree.Certified ledger witness181 :=
  PaidTree.certify check181_0

def face181 : Ticket ledger :=
  PaidTree.finishCover rows181_0 179102859875699146333625983231399653389936442 (by decide +kernel)

def witness182 : List (Row 7) := [(1,![1822,4329,-2884,4545,2244,3903,-3060]), (1,![-5657,-7780,830,-1580,7592,4908,-9237]), (1,![2610,3686,-4254,8151,-2552,2284,-2294]), (1,![-7604,2665,-8536,-3220,5547,-7445,-63])]

theorem check182_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,9,10,11,15,63,139,145,147]) witness182 := by
  decide +kernel

def rows182_0 : PaidTree.Certified ledger witness182 :=
  PaidTree.certify check182_0

def face182 : Ticket ledger :=
  PaidTree.finishCover rows182_0 223704350272760313388530183145875913211678578 (by decide +kernel)

def witness184 : List (Row 7) := [(1,![5177,-5054,5826,2146,-6513,3729,971]), (1,![4648,1950,6020,-7006,5555,7530,1136]), (1,![-4435,-813,-3832,4074,5163,5377,-9458]), (1,![5646,8364,-3885,5448,-167,666,2877])]

theorem check184_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,8,9,10,13,15,20,41,63,72,112,139,147]) witness184 := by
  decide +kernel

def rows184_0 : PaidTree.Certified ledger witness184 :=
  PaidTree.certify check184_0

def face184 : Ticket ledger :=
  PaidTree.finishCover rows184_0 179102859880891363963998296595594755198461794 (by decide +kernel)

def witness185 : List (Row 7) := [(1,![-888,1922,2043,-8230,6694,-139,1709]), (1,![532,14,707,-3671,-6366,-8128,8017]), (1,![-5778,-9465,3879,-4010,1327,1601,-5260]), (1,![-8093,2585,-8958,1634,3585,-5596,-2257])]

theorem check185_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,8,9,10,15,19,41,63,109,139,147]) witness185 := by
  decide +kernel

def rows185_0 : PaidTree.Certified ledger witness185 :=
  PaidTree.certify check185_0

def face185 : Ticket ledger :=
  PaidTree.finishCover rows185_0 179102859876348104212775600054147701264648034 (by decide +kernel)

def witness186 : List (Row 7) := [(1,![-1721,-9193,7347,-5356,-737,1640,-1257]), (1,![-8437,-2600,-5721,-3901,9712,-121,-8405]), (1,![1764,-2377,3561,1369,1523,7175,-4386]), (1,![4767,1744,757,7361,-1666,6766,-2917])]

theorem check186_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,8,9,10,11,15,19,20,63,72,145]) witness186 := by
  decide +kernel

def rows186_0 : PaidTree.Certified ledger witness186 :=
  PaidTree.certify check186_0

def face186 : Ticket ledger :=
  PaidTree.finishCover rows186_0 44601490397061246283076168135151629513559906 (by decide +kernel)

def witness187 : List (Row 7) := [(1,![-1603,1819,-2220,-3410,-3643,-8796,7127]), (1,![-864,-8287,5456,-2589,-6375,-2118,1492]), (1,![-2885,-3455,4437,-8529,6545,2634,-2407]), (1,![-9398,-4006,-6751,2980,1791,-3342,-6414])]

theorem check187_0 :
    Thirteen.Loss.Test (select ledger ![1,5,6,8,9,10,15,20,72,109,145,148,149]) witness187 := by
  decide +kernel

def rows187_0 : PaidTree.Certified ledger witness187 :=
  PaidTree.certify check187_0

def face187 : Ticket ledger :=
  PaidTree.finishCover rows187_0 1115037259927180194184107489452467256986470242 (by decide +kernel)

def witness188 : List (Row 7) := [(1,![1879,-2212,-2032,9127,-6086,3083,-3747]), (1,![-3148,-8262,6294,-3831,-5377,-3722,1582]), (1,![4107,-2789,7439,-849,1740,8347,-3761]), (1,![-8346,-4362,-937,-1125,5566,2634,-8323])]

theorem check188_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,8,10,13,15,63,109,112,139,146,147]) witness188 := by
  decide +kernel

def rows188_0 : PaidTree.Certified ledger witness188 :=
  PaidTree.certify check188_0

def face188 : Ticket ledger :=
  PaidTree.finishCover rows188_0 268305840675662893637453300773269444594017586 (by decide +kernel)

def witness189 : List (Row 7) := [(1,![-7917,-3831,-1812,-6319,1615,-8306,2605]), (1,![1429,-8101,8222,-1681,-2216,3640,-1931]), (1,![-5859,2812,-3338,-5412,9493,1492,-7088]), (1,![953,3427,-4235,5284,1523,3936,-6261])]

theorem check189_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,9,11,13,15,20,63,72,94,139]) witness189 := by
  decide +kernel

def rows189_0 : PaidTree.Certified ledger witness189 :=
  PaidTree.certify check189_0

def face189 : Ticket ledger :=
  PaidTree.finishCover rows189_0 696898287454101780218351351959566184131194 (by decide +kernel)

def witness191 : List (Row 7) := [(1,![-1533,3955,-1538,-6350,1255,-7596,8391]), (1,![-7877,-4120,933,-5680,6547,-183,-4759]), (1,![511,-8166,7168,-3239,-6208,-1606,2622]), (1,![-5941,-817,-6734,4109,-4121,-6296,152])]

theorem check191_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,10,13,15,63,109,112,139,146,147]) witness191 := by
  decide +kernel

def rows191_0 : PaidTree.Certified ledger witness191 :=
  PaidTree.certify check191_0

def face191 : Ticket ledger :=
  PaidTree.finishCover rows191_0 268305840675662893637453300773269444594017394 (by decide +kernel)

def witness192 : List (Row 7) := [(1,![4133,8068,-5774,6667,640,3000,39]), (1,![2085,5734,1551,-6395,6777,-2571,6731]), (1,![-8001,1105,-7939,2286,7314,-3559,-7047]), (1,![3810,872,1093,3066,-358,8466,-2234])]

theorem check192_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,8,13,15,18,19,20,21,63,72,139,147]) witness192 := by
  decide +kernel

def rows192_0 : PaidTree.Certified ledger witness192 :=
  PaidTree.certify check192_0

def face192 : Ticket ledger :=
  PaidTree.finishCover rows192_0 179102859875699067105463468967062059848868178 (by decide +kernel)

def witness194 : List (Row 7) := [(1,![-8022,-4958,-218,-3785,5745,-1653,-4680]), (1,![-3938,-5453,-2716,5878,-6394,-438,-5869]), (1,![4264,-4858,6438,387,-2973,9081,-2379]), (1,![-1383,4695,-7148,7137,4151,3817,-6161])]

theorem check194_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,8,10,13,15,18,19,63,110,112,139,145,146,147]) witness194 := by
  decide +kernel

def rows194_0 : PaidTree.Certified ledger witness194 :=
  PaidTree.certify check194_0

def face194 : Ticket ledger :=
  PaidTree.finishCover rows194_0 312907331073373177027841590772132479647917394 (by decide +kernel)

def witness193 : List (Row 7) := [(1,![-4830,-1598,-5744,6279,-6192,-4947,-2213]), (1,![-2841,6437,-5895,-2338,5338,-6715,3923]), (1,![7046,7429,-2457,4975,242,3054,2413]), (1,![-4348,884,-5116,5506,5751,4591,-8594])]

theorem check193_0 :
    Thirteen.Loss.Test (select ledger ![1,4,6,8,13,15,109,110,112,139,145,146,147]) witness193 := by
  decide +kernel

def rows193_0 : PaidTree.Certified ledger witness193 :=
  PaidTree.certify check193_0

def face193 : Ticket ledger :=
  PaidTree.finishCover rows193_0 312907331074022214135158435002326754833506642 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
