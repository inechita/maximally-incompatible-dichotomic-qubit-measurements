import QubitMeasurements.Seven.TenJoint1947AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness285 : List (Row 7) := [(1,![6281,2124,9429,6475,832,4485,-3352]), (1,![2760,2398,2742,1860,-8460,6580,9221]), (1,![6737,9278,1826,-7370,3991,5957,1734]), (1,![2745,1906,474,525,3434,-1043,-843])]

theorem check285_0 :
    Thirteen.Loss.Test (select ledger ![0,5,7,8,9,12,13,126,127,128,129,144,145,151,159,160,164]) witness285 := by
  decide +kernel

def rows285_0 : PaidTree.Certified ledger witness285 :=
  PaidTree.certify check285_0

def face285 : Ticket ledger :=
  PaidTree.finishCover rows285_0 25579200052187867456149544989616324557205233742753 (by decide +kernel)

def witness258 : List (Row 7) := [(1,![-287,4640,3944,-5499,9,9391,-7550]), (1,![-7476,-478,-7070,-6378,4369,-2582,-3758]), (1,![-4800,-2511,-2869,-1704,681,-2062,-2642]), (1,![-4579,-8480,5119,5114,-8968,930,-4677])]

theorem check258_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,7,8,9,126,127,129,130,134,139,147]) witness258 := by
  decide +kernel

def rows258_0 : PaidTree.Certified ledger witness258 :=
  PaidTree.certify check258_0

def face258 : Ticket ledger :=
  PaidTree.finishCover rows258_0 179126934853158723501748771130682950945866639 (by decide +kernel)

def witness262 : List (Row 7) := [(1,![60,-608,561,1458,-8986,1986,4532]), (1,![5491,-2550,3952,9832,-887,-3399,2749]), (1,![7377,8388,-565,-541,4259,660,6648]), (1,![-3925,-4770,-9150,943,550,-9168,5261])]

theorem check262_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,8,126,127,129,130,131,133,134,136,138,139,149,151]) witness262 := by
  decide +kernel

def rows262_0 : PaidTree.Certified ledger witness262 :=
  PaidTree.certify check262_0

def face262 : Ticket ledger :=
  PaidTree.finishCover rows262_0 3569289377754149079786949603055043833894011269 (by decide +kernel)

def witness266 : List (Row 7) := [(1,![-5377,4286,-3834,-9157,-4126,6026,385]), (1,![3155,4884,4012,-2308,5495,4337,-5153]), (1,![-633,-3590,8314,3079,-7257,6533,-4243]), (1,![7792,6699,242,1154,309,1473,7435])]

theorem check266_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,7,8,126,127,131,132,133,136,137,138,139,151,154,166]) witness266 := by
  decide +kernel

def rows266_0 : PaidTree.Certified ledger witness266 :=
  PaidTree.certify check266_0

def face266 : Ticket ledger :=
  PaidTree.finishCover rows266_0 93561796573641807342061835942197205680177350181255 (by decide +kernel)

def witness272 : List (Row 7) := [(1,![8531,7591,3522,-700,2760,6125,2395]), (1,![3959,-3299,8115,7870,-6655,2403,1081]), (1,![-1736,2142,2661,-5371,6215,7473,-8814]), (1,![2920,5186,-3827,-2952,3074,-921,3922])]

theorem check272_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,4,7,8,126,129,136,137,138,146,149]) witness272 := by
  decide +kernel

def rows272_0 : PaidTree.Certified ledger witness272 :=
  PaidTree.certify check272_0

def face272 : Ticket ledger :=
  PaidTree.finishCover rows272_0 803437378783950326933355017704725464328700311 (by decide +kernel)

def witness274 : List (Row 7) := [(1,![3161,3072,-3966,-203,8702,-5056,3104]), (1,![7342,4383,1402,3986,-3001,411,8246]), (1,![-5149,597,-8413,-6417,-614,-2544,3792]), (1,![3093,8424,3391,-6547,3858,8233,-2822])]

theorem check274_0 :
    Thirteen.Loss.Test (select ledger ![0,2,7,8,126,129,133,136,137,138,149,151,152]) witness274 := by
  decide +kernel

def rows274_0 : PaidTree.Certified ledger witness274 :=
  PaidTree.certify check274_0

def face274 : Ticket ledger :=
  PaidTree.finishCover rows274_0 9277731443261328590747758789298540653184024965 (by decide +kernel)

def witness276 : List (Row 7) := [(1,![761,-1549,-1881,3574,-8886,-2631,7001]), (1,![5071,8756,-5040,-4894,4263,-374,6691]), (1,![-6743,-4024,-7840,-1887,-52,-8407,1885]), (1,![-5312,2174,-3095,-7726,-1686,4715,-1627])]

theorem check276_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,7,8,126,131,133,136,138,151,152,154]) witness276 := by
  decide +kernel

def rows276_0 : PaidTree.Certified ledger witness276 :=
  PaidTree.certify check276_0

def face276 : Ticket ledger :=
  PaidTree.finishCover rows276_0 31399898497326044752288678848214354792401600903 (by decide +kernel)

def witness277 : List (Row 7) := [(1,![-8258,-9004,-7675,1716,-516,-8600,-1247]), (1,![3474,-2728,4709,8801,-1708,-1669,882]), (1,![-1808,669,-2252,-4402,6549,-1538,-9448]), (1,![-4056,-3318,3718,-448,-7342,4568,-2896])]

theorem check277_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,7,8,9,12,126,127,128,129,149,151]) witness277 := by
  decide +kernel

def rows277_0 : PaidTree.Certified ledger witness277 :=
  PaidTree.certify check277_0

def face277 : Ticket ledger :=
  PaidTree.finishCover rows277_0 3568120507823775656164952911278515710087664537 (by decide +kernel)

def witness282 : List (Row 7) := [(1,![5393,8887,1075,-6727,4039,4795,1671]), (1,![447,59,4662,-688,5088,1517,-9349]), (1,![-5878,-4213,-8382,-3389,5429,-8112,-3099]), (1,![-6012,-1801,-2615,-6540,-5320,2980,430])]

theorem check282_0 :
    Thirteen.Loss.Test (select ledger ![0,7,8,9,13,126,127,128,129,150,151,159,160]) witness282 := by
  decide +kernel

def rows282_0 : PaidTree.Certified ledger witness282 :=
  PaidTree.certify check282_0

def face282 : Ticket ledger :=
  PaidTree.finishCover rows282_0 2196534200350531132902221344970427792762177856385 (by decide +kernel)

def witness295 : List (Row 7) := [(1,![-4948,-6900,290,3343,2571,-5159,-9019]), (1,![-1357,1649,2595,-4154,-5420,7126,1502]), (1,![-8482,-4793,-8819,-3919,-2665,-4568,2673]), (1,![-1305,-5165,3922,7496,-7542,1311,3040])]

theorem check295_0 :
    Thirteen.Loss.Test (select ledger ![0,3,7,8,9,13,126,127,129,135,148,151,160]) witness295 := by
  decide +kernel

def rows295_0 : PaidTree.Certified ledger witness295 :=
  PaidTree.certify check295_0

def face295 : Ticket ledger :=
  PaidTree.finishCover rows295_0 1464712989131410802848770073983774305416487379849 (by decide +kernel)

def witness296 : List (Row 7) := [(1,![-4748,-7131,2980,3011,-8908,1133,-4397]), (1,![1809,-4268,-653,7626,-206,-6225,3922]), (1,![-8595,-5184,-9036,-4356,3503,-6377,-2253]), (1,![-548,2010,3003,-3713,2882,4392,-7758])]

theorem check296_0 :
    Thirteen.Loss.Test (select ledger ![0,3,7,8,126,127,129,135,139,150,151,158,160]) witness296 := by
  decide +kernel

def rows296_0 : PaidTree.Certified ledger witness296 :=
  PaidTree.certify check296_0

def face296 : Ticket ledger :=
  PaidTree.finishCover rows296_0 1831159531131953456392458169631128201944054628745 (by decide +kernel)

def witness297 : List (Row 7) := [(1,![6176,4079,3049,3846,-3451,2778,7648]), (1,![2565,3918,-5534,-2559,7458,-4627,2795]), (1,![7089,3563,7390,4238,5425,1974,-5547]), (1,![2236,7436,2333,-7790,-1737,8183,1706])]

theorem check297_0 :
    Thirteen.Loss.Test (select ledger ![0,3,7,8,13,126,127,129,131,135,139,140,151,158,160]) witness297 := by
  decide +kernel

def rows297_0 : PaidTree.Certified ledger witness297 :=
  PaidTree.certify check297_0

def face297 : Ticket ledger :=
  PaidTree.finishCover rows297_0 1829733679958081340042853937351067606784411705737 (by decide +kernel)

def witness305 : List (Row 7) := [(1,![-5118,-8539,1064,5184,-2705,-2944,-5148]), (1,![-7482,-4434,-8789,-4057,-4585,-4054,4668]), (1,![-3602,846,1320,-7512,7,5060,-5780]), (1,![2199,2586,4457,462,-8464,7019,4275])]

theorem check305_0 :
    Thirteen.Loss.Test (select ledger ![0,7,8,13,126,129,130,133,134,139,150,151,165]) witness305 := by
  decide +kernel

def rows305_0 : PaidTree.Certified ledger witness305 :=
  PaidTree.certify check305_0

def face305 : Ticket ledger :=
  PaidTree.finishCover rows305_0 46772334869359170733909020566950654744558586306945 (by decide +kernel)

def witness307 : List (Row 7) := [(1,![-2983,-718,1715,-2940,3370,1172,-7663]), (1,![8032,8759,2130,-1250,3750,3675,2375]), (1,![2386,1178,-6122,952,7646,-8701,2528]), (1,![-4569,4621,-7418,-9427,-4012,3065,5406])]

theorem check307_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,13,126,131,132,133,136,138,139,151]) witness307 := by
  decide +kernel

def rows307_0 : PaidTree.Certified ledger witness307 :=
  PaidTree.certify check307_0

def face307 : Ticket ledger :=
  PaidTree.finishCover rows307_0 2855646986012171948111547864414191234335121795 (by decide +kernel)

def witness310 : List (Row 7) := [(1,![7471,8248,4600,-3384,2054,7333,1837]), (1,![-4212,-1432,-7331,-3343,-6497,-701,7160]), (1,![-3585,-5425,-124,4500,-461,-4150,-2914]), (1,![-3684,-681,-5006,-7557,7303,-5338,-6070])]

theorem check310_0 :
    Thirteen.Loss.Test (select ledger ![0,4,7,8,9,13,126,127,129,130,134,161,163]) witness310 := by
  decide +kernel

def rows310_0 : PaidTree.Certified ledger witness310 :=
  PaidTree.certify check310_0

def face310 : Ticket ledger :=
  PaidTree.finishCover rows310_0 14615016397384006641693244617196583672356926399377 (by decide +kernel)

def witness319 : List (Row 7) := [(1,![-33,2884,4477,-4111,1669,6971,-5981]), (1,![2429,-4221,4711,6856,7128,-5203,-6735]), (1,![4887,7547,-4713,-4100,6792,-2384,3584]), (1,![-8378,-4110,-5960,-4390,504,-4315,-2448])]

theorem check319_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,13,126,131,132,133,136,138,151,166,167]) witness319 := by
  decide +kernel

def rows319_0 : PaidTree.Certified ledger witness319 :=
  PaidTree.certify check319_0

def face319 : Ticket ledger :=
  PaidTree.finishCover rows319_0 280611169317621085012973626256399557944912086311299 (by decide +kernel)

def witness330 : List (Row 7) := [(1,![-8295,-6306,-6068,601,-5379,-4625,2735]), (1,![-5340,-3260,-3869,-2560,3166,-5749,-4661]), (1,![321,3606,-5012,-6886,6881,-3698,-2763]), (1,![-1598,-6048,4802,6757,3698,-5644,-7946])]

theorem check330_0 :
    Thirteen.Loss.Test (select ledger ![0,1,7,8,13,126,127,130,131,134,144,151,167,170]) witness330 := by
  decide +kernel

def rows330_0 : PaidTree.Certified ledger witness330 :=
  PaidTree.certify check330_0

def face330 : Ticket ledger :=
  PaidTree.finishCover rows330_0 1683652763027447443882212212467629211402656771219843 (by decide +kernel)

def witness333 : List (Row 7) := [(1,![8815,1188,5856,4422,-3714,4897,5292]), (1,![3620,5287,3005,-3149,7078,612,-8135]), (1,![2935,-5292,-2371,6307,2499,-8260,2150]), (1,![-744,-6527,7143,5544,-5462,2719,1085])]

theorem check333_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,12,171,172,173,175,176,177,178,180,182,184]) witness333 := by
  decide +kernel

def rows333_0 : PaidTree.Certified ledger witness333 :=
  PaidTree.certify check333_0

def face333 : Ticket ledger :=
  PaidTree.finishCover rows333_0 32921715730437327252116130764895020919184592978315320832 (by decide +kernel)

def witness335 : List (Row 7) := [(1,![2166,3139,5812,-610,-2585,5868,1297]), (1,![-9539,-5296,-6073,-4478,-5646,467,1410]), (1,![27,808,-5017,-790,7163,-6682,-5475]), (1,![-2073,7838,2037,-8884,3180,4547,-8144])]

theorem check335_0 :
    Thirteen.Loss.Test (select ledger ![9,12,171,173,175,176,177,178,179,180,182,184,187]) witness335 := by
  decide +kernel

def rows335_0 : PaidTree.Certified ledger witness335 :=
  PaidTree.certify check335_0

def face335 : Ticket ledger :=
  PaidTree.finishCover rows335_0 229841406420997538172810761460634945118944059479212167680 (by decide +kernel)

def witness336 : List (Row 7) := [(1,![-6471,229,-7921,-4512,926,-2306,-4768]), (1,![-511,75,5891,-414,-5139,6996,4576]), (1,![-7240,-5439,1293,-63,-8172,4399,4516]), (1,![-2329,8387,-927,-8913,2434,5135,-5993])]

theorem check336_0 :
    Thirteen.Loss.Test (select ledger ![9,171,172,173,175,176,177,178,179,182,183,184,187]) witness336 := by
  decide +kernel

def rows336_0 : PaidTree.Certified ledger witness336 :=
  PaidTree.certify check336_0

def face336 : Ticket ledger :=
  PaidTree.finishCover rows336_0 240574861517765267559672152943761915299523744034193408512 (by decide +kernel)

def witness337 : List (Row 7) := [(1,![-2943,3850,-7767,-4782,3071,-3295,-1418]), (1,![-5138,-8217,-510,2578,-8855,1858,7971]), (1,![7661,-4171,-1610,8153,3474,-8990,5303]), (1,![2496,-491,6067,1998,262,2203,-2513])]

theorem check337_0 :
    Thirteen.Loss.Test (select ledger ![171,172,173,175,176,178,179,180,182,184,186,187,188]) witness337 := by
  decide +kernel

def rows337_0 : PaidTree.Certified ledger witness337 :=
  PaidTree.certify check337_0

def face337 : Ticket ledger :=
  PaidTree.finishCover rows337_0 720054403866180244118539979063414901124236746887387938816 (by decide +kernel)

def witness338 : List (Row 7) := [(1,![-398,-3613,9334,2329,-3435,5490,-1041]), (1,![128,-5531,155,4111,-5998,1531,7793]), (1,![9200,2606,3555,4291,7193,-5071,-2569]), (1,![3894,-7039,-444,7697,-685,-6464,5619])]

theorem check338_0 :
    Thirteen.Loss.Test (select ledger ![171,172,173,176,178,179,180,182,183,184,186,187,188]) witness338 := by
  decide +kernel

def rows338_0 : PaidTree.Certified ledger witness338 :=
  PaidTree.certify check338_0

def face338 : Ticket ledger :=
  PaidTree.finishCover rows338_0 732266477707455295958583056936018927431198574267288518656 (by decide +kernel)

def witness339 : List (Row 7) := [(1,![1733,-8068,-569,9251,-5272,-3527,8994]), (1,![-618,-2013,1834,1535,-4665,2863,3682]), (1,![-374,1027,6149,-1039,-6194,8453,2168]), (1,![9821,5457,7647,3311,3473,2809,-909])]

theorem check339_0 :
    Thirteen.Loss.Test (select ledger ![9,171,173,175,176,178,179,180,182,183,184,187,188]) witness339 := by
  decide +kernel

def rows339_0 : PaidTree.Certified ledger witness339 :=
  PaidTree.certify check339_0

def face339 : Ticket ledger :=
  PaidTree.finishCover rows339_0 634228667266983960672119583249922780946338845345410187776 (by decide +kernel)

def witness340 : List (Row 7) := [(1,![-7089,-5635,-786,-648,-3380,-194,-904]), (1,![-4106,-3283,-7305,-152,311,-8103,4797]), (1,![4752,-5579,4274,9744,-7440,1520,8550]), (1,![3207,5130,-5266,-2141,5753,-5654,1748])]

theorem check340_0 :
    Thirteen.Loss.Test (select ledger ![9,10,11,12,172,173,174,175,176,178,179,180,181]) witness340 := by
  decide +kernel

def rows340_0 : PaidTree.Certified ledger witness340 :=
  PaidTree.certify check340_0

def face340 : Ticket ledger :=
  PaidTree.finishCover rows340_0 5932433910148811947785632437132642191274103398765436416 (by decide +kernel)

def witness343 : List (Row 7) := [(1,![412,-295,3939,-146,4134,-1758,-3972]), (1,![-4733,-7830,-545,4956,-8338,-3161,3461]), (1,![-3873,-6173,5908,1290,3653,-9109,-7124]), (1,![-7899,-698,-7018,-8587,127,-1975,-4633])]

theorem check343_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,18,19,20,21,22,45,189,192]) witness343 := by
  decide +kernel

def rows343_0 : PaidTree.Certified ledger witness343 :=
  PaidTree.certify check343_0

def face343 : Ticket ledger :=
  PaidTree.finishCover rows343_0 7061739452310015859315263101108624718115149910206419156992 (by decide +kernel)

def witness345 : List (Row 7) := [(1,![1922,-1701,3937,4220,-1120,2044,1274]), (1,![7178,7465,-7201,641,-2141,3014,8169]), (1,![-6091,887,-5274,-7283,-4313,9301,-325]), (1,![-2769,-6370,-2192,5359,-8691,-458,5615])]

theorem check345_0 :
    Thirteen.Loss.Test (select ledger ![14,15,18,19,20,21,22,45,189,190,191,192]) witness345 := by
  decide +kernel

def rows345_0 : PaidTree.Certified ledger witness345 :=
  PaidTree.certify check345_0

def face345 : Ticket ledger :=
  PaidTree.finishCover rows345_0 11769565753850026432192105168514374530191916493554444976128 (by decide +kernel)

def witness346 : List (Row 7) := [(1,![5401,-1245,9076,6452,7991,-8679,-4115]), (1,![-1403,-7618,1980,6185,-4876,-3395,2580]), (1,![1092,1856,494,-912,3428,-2830,-1874]), (1,![-8225,-6078,3665,-4389,776,2262,-8537])]

theorem check346_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,19,20,21,22,45,189,190,192]) witness346 := by
  decide +kernel

def rows346_0 : PaidTree.Certified ledger witness346 :=
  PaidTree.certify check346_0

def face346 : Ticket ledger :=
  PaidTree.finishCover rows346_0 8631014886156686050274210456910541322140738771322427523072 (by decide +kernel)

def witness372 : List (Row 7) := [(1,![-8195,-8695,-4629,-331,1294,-9456,-5957]), (1,![1895,222,1499,2272,2879,-2641,-876]), (1,![-4592,996,-4663,-8823,812,1484,-3183]), (1,![-2853,-4831,-7386,4106,-9453,-1176,7321])]

theorem check372_0 :
    Thirteen.Loss.Test (select ledger ![14,16,18,19,20,21,22,42,43,44,45,190]) witness372 := by
  decide +kernel

def rows372_0 : PaidTree.Certified ledger witness372 :=
  PaidTree.certify check372_0

def face372 : Ticket ledger :=
  PaidTree.finishCover rows372_0 1569275433846670190958947355801916604025588927086714503168 (by decide +kernel)

def witness348 : List (Row 7) := [(1,![-7227,-7151,3488,-1119,2229,-3389,-8112]), (1,![6030,-620,9198,7983,-777,7159,882]), (1,![2087,2828,-1575,-1440,4889,-6084,-1616]), (1,![2651,6361,848,-5738,8397,-484,-5549])]

theorem check348_0 :
    Thirteen.Loss.Test (select ledger ![15,16,18,19,20,21,22,23,42,43,45,190]) witness348 := by
  decide +kernel

def rows348_0 : PaidTree.Certified ledger witness348 :=
  PaidTree.certify check348_0

def face348 : Ticket ledger :=
  PaidTree.finishCover rows348_0 1569275433846670190958947355801916604025588909494536863744 (by decide +kernel)

def witness354 : List (Row 7) := [(1,![-1232,-3345,1882,5225,-3754,913,1197]), (1,![6789,6961,1041,1860,-3958,7136,8066]), (1,![-7151,-5090,-9715,-2788,-3719,-6654,2925]), (1,![-1111,-3797,991,7839,-7510,1985,4992])]

theorem check354_0 :
    Thirteen.Loss.Test (select ledger ![16,19,21,22,23,42,43,44,45,190]) witness354 := by
  decide +kernel

def rows354_0 : PaidTree.Certified ledger witness354 :=
  PaidTree.certify check354_0

def face354 : Ticket ledger :=
  PaidTree.finishCover rows354_0 1569275433846670190958947355801916604025588927086721564672 (by decide +kernel)

def witness356 : List (Row 7) := [(1,![4314,1521,-2133,5736,-5168,256,9001]), (1,![4929,4006,8130,1917,-1308,7589,435]), (1,![3015,-2220,4559,7464,6322,-5602,-4331]), (1,![-6928,-8757,-2925,2774,-5620,-3306,104])]

theorem check356_0 :
    Thirteen.Loss.Test (select ledger ![14,16,19,21,22,23,42,44,45,190]) witness356 := by
  decide +kernel

def rows356_0 : PaidTree.Certified ledger witness356 :=
  PaidTree.certify check356_0

def face356 : Ticket ledger :=
  PaidTree.finishCover rows356_0 1569275433846670190958947355801916604025588918290628558848 (by decide +kernel)

def witness357 : List (Row 7) := [(1,![8681,3547,7524,5354,6090,295,-2798]), (1,![-4848,-8151,5092,5021,1801,-4152,-8149]), (1,![-930,-4288,-2049,5374,-65,-6595,1197]), (1,![-496,1608,-3640,-4151,7723,-6258,-4931])]

theorem check357_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,19,21,22,23,45,190,194]) witness357 := by
  decide +kernel

def rows357_0 : PaidTree.Certified ledger witness357 :=
  PaidTree.certify check357_0

def face357 : Ticket ledger :=
  PaidTree.finishCover rows357_0 26677682375393393246302105048632582268435010674156534087680 (by decide +kernel)

def witness358 : List (Row 7) := [(1,![-5921,-1800,-386,-2636,-3580,3605,-244]), (1,![7803,2216,9191,3334,5765,1174,-7170]), (1,![-1627,9552,-3067,-8977,4803,2366,-6181]), (1,![1177,-769,-2440,1153,5555,-8945,-3211])]

theorem check358_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,19,22,23,42,190,194,195]) witness358 := by
  decide +kernel

def rows358_0 : PaidTree.Certified ledger witness358 :=
  PaidTree.certify check358_0

def face358 : Ticket ledger :=
  PaidTree.finishCover rows358_0 76894496258486839356988420434293913597253854199082482515968 (by decide +kernel)

def witness359 : List (Row 7) := [(1,![8805,7817,-1039,4231,5929,-3919,4533]), (1,![-3194,859,-4580,-4107,-3111,1374,2448]), (1,![2265,-4002,8825,5231,5669,-2435,-8525]), (1,![2668,-4703,224,6152,4797,-8764,-878])]

theorem check359_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,19,21,22,23,42,190,195]) witness359 := by
  decide +kernel

def rows359_0 : PaidTree.Certified ledger witness359 :=
  PaidTree.certify check359_0

def face359 : Ticket ledger :=
  PaidTree.finishCover rows359_0 51786089316940116301645262741463247932844432421226346561536 (by decide +kernel)

def witness360 : List (Row 7) := [(1,![-4371,-2484,7705,-1994,384,6206,-5685]), (1,![-7376,-2813,1225,-4955,3922,-2144,-7049]), (1,![4941,8873,-2210,-6584,7212,-1781,-3123]), (1,![1436,-2676,5850,5300,-5696,7327,2867])]

theorem check360_0 :
    Thirteen.Loss.Test (select ledger ![15,19,20,21,22,23,42,43,44,190]) witness360 := by
  decide +kernel

def rows360_0 : PaidTree.Certified ledger witness360 :=
  PaidTree.certify check360_0

def face360 : Ticket ledger :=
  PaidTree.finishCover rows360_0 1569275433846670190958947355801916604025588891902350491648 (by decide +kernel)

def witness361 : List (Row 7) := [(1,![-1490,-3497,-4180,3807,-9806,2090,8011]), (1,![5751,3728,8414,3462,68,4649,1291]), (1,![4081,8127,3116,-5432,-990,8147,2460]), (1,![-6930,-2795,1413,-6633,-1685,2761,-5299])]

theorem check361_0 :
    Thirteen.Loss.Test (select ledger ![14,19,20,21,22,23,42,44,45,190]) witness361 := by
  decide +kernel

def rows361_0 : PaidTree.Certified ledger witness361 :=
  PaidTree.certify check361_0

def face361 : Ticket ledger :=
  PaidTree.finishCover rows361_0 1569275433846670190958947355801916604025588918290629541888 (by decide +kernel)

def witness362 : List (Row 7) := [(1,![-4993,-6249,2478,3055,-9457,4930,3711]), (1,![5652,453,-1994,5252,1267,-4188,3497]), (1,![-4324,-7645,8805,3569,2699,-6114,-6574]), (1,![4941,-1510,-3513,7094,-1283,-4556,5546])]

theorem check362_0 :
    Thirteen.Loss.Test (select ledger ![14,15,19,20,21,22,27,45,190,194]) witness362 := by
  decide +kernel

def rows362_0 : PaidTree.Certified ledger witness362 :=
  PaidTree.certify check362_0

def face362 : Ticket ledger :=
  PaidTree.finishCover rows362_0 26677682375393393246302105048632582268435010674156660899840 (by decide +kernel)

def witness363 : List (Row 7) := [(1,![-3929,6387,-6018,-9169,-3495,7462,709]), (1,![1449,1550,-681,351,6871,-6380,-4186]), (1,![-8960,-7445,3301,-3916,-3605,1532,-6801]), (1,![1470,1167,7239,667,5250,-1119,-5976])]

theorem check363_0 :
    Thirteen.Loss.Test (select ledger ![14,15,19,20,21,22,27,42,190,194]) witness363 := by
  decide +kernel

def rows363_0 : PaidTree.Certified ledger witness363 :=
  PaidTree.certify check363_0

def face363 : Ticket ledger :=
  PaidTree.finishCover rows363_0 26677682375393393246302105048632582268435010643370335322112 (by decide +kernel)

def witness365 : List (Row 7) := [(1,![-9375,-6198,5122,-4606,-6963,6213,-4532]), (1,![1033,-6862,8222,6334,3834,-5307,-4912]), (1,![-3201,3804,2451,-6149,2472,2771,-6357]), (1,![880,-50,368,919,5540,-5052,-3860])]

theorem check365_0 :
    Thirteen.Loss.Test (select ledger ![14,15,20,21,22,23,27,45,190,194,196]) witness365 := by
  decide +kernel

def rows365_0 : PaidTree.Certified ledger witness365 :=
  PaidTree.certify check365_0

def face365 : Ticket ledger :=
  PaidTree.finishCover rows365_0 127111310141580285467674735819955244926072697785581220970496 (by decide +kernel)

def witness366 : List (Row 7) := [(1,![-8210,-3445,-1600,-5855,-9720,7518,1064]), (1,![-4285,381,5156,-4753,901,3706,-7889]), (1,![2902,8586,-4319,-3674,-1986,5406,6047]), (1,![-2405,3773,-7223,-5441,860,-706,186])]

theorem check366_0 :
    Thirteen.Loss.Test (select ledger ![14,15,21,22,27,42,190,194,196,197]) witness366 := by
  decide +kernel

def rows366_0 : PaidTree.Certified ledger witness366 :=
  PaidTree.certify check366_0

def face366 : Ticket ledger :=
  PaidTree.finishCover rows366_0 327978565673954069910419997362600570241348071977643990368256 (by decide +kernel)

def witness367 : List (Row 7) := [(1,![-6645,3555,-7204,-7106,-3027,3223,1335]), (1,![-2811,6625,4119,-6716,2934,5299,-9074]), (1,![-222,-3017,4433,2037,-72,63,-2120]), (1,![6918,5861,-3386,474,9067,-7843,-3371])]

theorem check367_0 :
    Thirteen.Loss.Test (select ledger ![14,15,22,23,27,42,190,194,195,197]) witness367 := by
  decide +kernel

def rows367_0 : PaidTree.Certified ledger witness367 :=
  PaidTree.certify check367_0

def face367 : Ticket ledger :=
  PaidTree.finishCover rows367_0 277761751790860623799733681976939238912529228421931720556544 (by decide +kernel)

def witness368 : List (Row 7) := [(1,![3048,-4174,-2369,6165,-1332,-3983,5409]), (1,![-5499,486,-2707,-5727,-6579,5376,2094]), (1,![2179,-4139,4145,5294,5750,-5408,-4713]), (1,![7463,8073,-8358,1074,4676,-5096,6642])]

theorem check368_0 :
    Thirteen.Loss.Test (select ledger ![14,15,21,22,23,27,190,193,195,197]) witness368 := by
  decide +kernel

def rows368_0 : PaidTree.Certified ledger witness368 :=
  PaidTree.certify check368_0

def face368 : Ticket ledger :=
  PaidTree.finishCover rows368_0 265207548320087262272062103130523906080324517528605607116800 (by decide +kernel)

def witness369 : List (Row 7) := [(1,![-2208,3777,3094,-5166,1347,4250,-5487]), (1,![8977,4315,1592,6031,5095,-3118,3546]), (1,![-2330,-7841,8930,3550,-1362,668,-5314]), (1,![-3014,2370,-2850,-4932,-8388,8470,5391])]

theorem check369_0 :
    Thirteen.Loss.Test (select ledger ![14,15,21,22,27,42,190,193,195,197]) witness369 := by
  decide +kernel

def rows369_0 : PaidTree.Certified ledger witness369 :=
  PaidTree.certify check369_0

def face369 : Ticket ledger :=
  PaidTree.finishCover rows369_0 265207548320087262272062103130523906080324517533003645239296 (by decide +kernel)

def witness373 : List (Row 7) := [(1,![-5645,3495,-5268,-9500,-514,4763,-3162]), (1,![1274,-2411,918,2978,5837,-8631,-3311]), (1,![-747,236,-7990,-124,-6525,1109,7785]), (1,![8120,9050,-2748,916,4803,-1251,4291])]

theorem check373_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,19,20,21,22,42,45,190]) witness373 := by
  decide +kernel

def rows373_0 : PaidTree.Certified ledger witness373 :=
  PaidTree.certify check373_0

def face373 : Ticket ledger :=
  PaidTree.finishCover rows373_0 1569275433846670190958947355801916604025588900698435207168 (by decide +kernel)

def witness374 : List (Row 7) := [(1,![-2541,-8532,3555,8432,-8151,-3126,2235]), (1,![-3526,-4524,4813,2356,-1834,2090,-2494]), (1,![-295,-766,-6175,1670,-4843,-6073,5149]), (1,![9000,2474,-5104,4533,-2594,-6997,7890])]

theorem check374_0 :
    Thirteen.Loss.Test (select ledger ![14,15,17,18,20,21,22,36,45,46,48,189,199]) witness374 := by
  decide +kernel

def rows374_0 : PaidTree.Certified ledger witness374 :=
  PaidTree.certify check374_0

def face374 : Ticket ledger :=
  PaidTree.finishCover rows374_0 804253659846418472866460519848482259563114291709051242201088 (by decide +kernel)

def witness383 : List (Row 7) := [(1,![-9300,-3902,-2069,-5993,-162,2776,-6342]), (1,![-3576,-6274,-2444,3615,-8153,-7269,3199]), (1,![-821,4009,-1144,-5419,4448,4956,-2826]), (1,![-149,5414,-9403,-4651,-3701,-3858,6445])]

theorem check383_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,17,18,20,21,22,45,48,59,189,198,199,209]) witness383 := by
  decide +kernel

def rows383_0 : PaidTree.Certified ledger witness383 :=
  PaidTree.certify check383_0

def face383 : Ticket ledger :=
  PaidTree.finishCover rows383_0 823958266831514187119236542321609025401561598433334995965165568 (by decide +kernel)

def witness376 : List (Row 7) := [(1,![-362,-9845,4302,6887,-5649,-2105,4]), (1,![-5647,-441,-7673,-3859,-6864,-3360,4168]), (1,![-7468,-1360,-379,-4898,-3885,4517,-4359]), (1,![-3491,1003,4739,-3697,2422,7991,-7975])]

theorem check376_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,17,20,22,36,48,189,198]) witness376 := by
  decide +kernel

def rows376_0 : PaidTree.Certified ledger witness376 :=
  PaidTree.certify check376_0

def face376 : Ticket ledger :=
  PaidTree.finishCover rows376_0 402519148781670903980969996763191608932563543157799914815488 (by decide +kernel)

def witness377 : List (Row 7) := [(1,![-4214,-1980,5801,-3392,3884,8944,-8850]), (1,![4054,-3778,7232,6493,4019,2196,-3261]), (1,![675,-6825,3684,5418,-3368,191,-788]), (1,![-8083,-5934,-670,-4118,-7576,3888,-3224])]

theorem check377_0 :
    Thirteen.Loss.Test (select ledger ![15,16,17,20,21,22,36,48,189,198]) witness377 := by
  decide +kernel

def rows377_0 : PaidTree.Certified ledger witness377 :=
  PaidTree.certify check377_0

def face377 : Ticket ledger :=
  PaidTree.finishCover rows377_0 402519148781670903980969996763191608932563543157799916896256 (by decide +kernel)

def witness379 : List (Row 7) := [(1,![-3305,-3477,6094,-250,4923,6520,-9392]), (1,![8683,1700,7661,6679,3239,3339,-676]), (1,![-3610,-8833,520,7207,-6865,-6719,-226]), (1,![797,2642,-1973,-1836,-4258,1087,3357])]

theorem check379_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,17,21,22,36,48,189,198]) witness379 := by
  decide +kernel

def rows379_0 : PaidTree.Certified ledger witness379 :=
  PaidTree.certify check379_0

def face379 : Ticket ledger :=
  PaidTree.finishCover rows379_0 402519148781670903980969996763191608932563543157799915864064 (by decide +kernel)

def witness385 : List (Row 7) := [(1,![-1906,-4845,8369,2652,3084,3745,-6896]), (1,![8505,6359,2650,2604,1545,8059,3442]), (1,![-3544,-4657,-2294,2086,-7323,-62,3787]), (1,![-3385,3792,-4201,-9045,5869,-4584,-5122])]

theorem check385_0 :
    Thirteen.Loss.Test (select ledger ![15,16,18,20,21,22,23,43,45,189,199]) witness385 := by
  decide +kernel

def rows385_0 : PaidTree.Certified ledger witness385 :=
  PaidTree.certify check385_0

def face385 : Ticket ledger :=
  PaidTree.finishCover rows385_0 804253659846418472866460519848482259563114291365934903164928 (by decide +kernel)

def witness384 : List (Row 7) := [(1,![-3520,-3346,4564,-2770,5811,-869,-9065]), (1,![-9288,-8560,-7836,-1538,-3826,-9106,109]), (1,![-703,1934,-2722,-4834,3466,-2607,-1767]), (1,![-915,3431,-3215,-8159,6290,-3083,-3829])]

theorem check384_0 :
    Thirteen.Loss.Test (select ledger ![16,20,21,22,23,43,44,45,189,199]) witness384 := by
  decide +kernel

def rows384_0 : PaidTree.Certified ledger witness384 :=
  PaidTree.certify check384_0

def face384 : Ticket ledger :=
  PaidTree.finishCover rows384_0 804253659846418472866460519848482259563114291383527088914432 (by decide +kernel)

def witness388 : List (Row 7) := [(1,![-9973,-7886,5489,58,-1139,1166,-6043]), (1,![656,-1937,2971,4723,-8562,5113,4317]), (1,![181,5119,7318,-7721,3826,8067,-5857]), (1,![232,2800,2735,-4249,3278,2719,-3245])]

theorem check388_0 :
    Thirteen.Loss.Test (select ledger ![14,20,21,22,23,36,44,53,55,57,189,199,203,204,205,206,207,208,211,212]) witness388 := by
  decide +kernel

def rows388_0 : PaidTree.Certified ledger witness388 :=
  PaidTree.certify check388_0

theorem check388_1 :
    Thirteen.Loss.Test (select ledger ![214,215,216]) witness388 := by
  decide +kernel

def rows388_1 : PaidTree.Certified ledger witness388 :=
  PaidTree.certify check388_1

def face388 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows388_0 rows388_1) 194980238791868690491632378896827154021893585568109442263820550144 (by decide +kernel)

def witness430 : List (Row 7) := [(1,![-5407,2530,-7808,-8632,-2900,1929,958]), (1,![-3182,-5652,-403,3025,-9171,625,3048]), (1,![79,-2942,-6195,3634,-2162,-9276,5526]), (1,![7785,7279,-690,1765,-1668,3135,7696])]

theorem check430_0 :
    Thirteen.Loss.Test (select ledger ![14,16,20,21,22,45,53,189,199,201,202,203,213]) witness430 := by
  decide +kernel

def rows430_0 : PaidTree.Certified ledger witness430 :=
  PaidTree.certify check430_0

def face430 : Ticket ledger :=
  PaidTree.finishCover rows430_0 13187337844849120619570207390271428798556760881281962344539308032 (by decide +kernel)

def witness391 : List (Row 7) := [(1,![6289,8840,664,-2129,4407,5276,1770]), (1,![-2462,442,3222,-3837,7750,2396,-8273]), (1,![6450,1680,-861,5020,3941,-8118,4377]), (1,![3570,-4333,9403,7451,2217,710,-3036])]

theorem check391_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,20,21,22,45,189,194,199,201,209]) witness391 := by
  decide +kernel

def rows391_0 : PaidTree.Certified ledger witness391 :=
  PaidTree.certify check391_0

def face391 : Ticket ledger :=
  PaidTree.finishCover rows391_0 826795516815908966824490319140898890621639862517490512284467200 (by decide +kernel)

def witness392 : List (Row 7) := [(1,![-6967,-1631,-8497,-5988,-4242,-1828,1936]), (1,![1863,7622,-2654,-6060,7531,-1648,-2898]), (1,![-4378,-6158,3129,306,4629,-5169,-7838]), (1,![5367,1143,-3309,5226,1962,-8197,5138])]

theorem check392_0 :
    Thirteen.Loss.Test (select ledger ![16,20,21,22,23,53,189,199,201,202,203,213,214]) witness392 := by
  decide +kernel

def rows392_0 : PaidTree.Certified ledger witness392 :=
  PaidTree.certify check392_0

def face392 : Ticket ledger :=
  PaidTree.finishCover rows392_0 39515410761988417294049714311189036878280534731419204973753335808 (by decide +kernel)

def witness394 : List (Row 7) := [(1,![-3717,-8544,-2214,4365,-1700,-8431,-113]), (1,![5522,288,614,6770,-4926,-264,7720]), (1,![-2783,2396,-9702,-5020,-5156,-622,5849]), (1,![6922,4599,-759,3147,6800,-5333,2483])]

theorem check394_0 :
    Thirteen.Loss.Test (select ledger ![14,16,20,21,22,53,189,199,202,203,206,214]) witness394 := by
  decide +kernel

def rows394_0 : PaidTree.Certified ledger witness394 :=
  PaidTree.certify check394_0

def face394 : Ticket ledger :=
  PaidTree.finishCover rows394_0 26451004462162826353893562500455384919775024391965099222744776704 (by decide +kernel)

def witness432 : List (Row 7) := [(1,![-2811,1931,3859,-5726,5391,4160,-8671]), (1,![8040,9394,-157,-146,3963,2144,4230]), (1,![4130,-2036,9141,6465,789,2040,-1724]), (1,![-3221,1965,-1226,-5037,-7388,8598,1980])]

theorem check432_0 :
    Thirteen.Loss.Test (select ledger ![14,16,20,21,22,53,189,203,204,206,207,214]) witness432 := by
  decide +kernel

def rows432_0 : PaidTree.Certified ledger witness432 :=
  PaidTree.certify check432_0

def face432 : Ticket ledger :=
  PaidTree.finishCover rows432_0 26675172319336955497331666212336977102826871709597798823269318656 (by decide +kernel)

def witness66 : List (Row 7) := [(1,![2135,5080,1221,-5410,8132,754,-5115]), (1,![-934,4512,-4006,-7318,-5697,5836,5710]), (1,![-7824,-5652,-105,-3800,-1177,270,-6282]), (1,![-5774,-4676,-9079,-1650,-20,-8079,1323])]

theorem check66_0 :
    Thirteen.Loss.Test (select ledger ![14,16,21,22,23,53,189,199,205,208]) witness66 := by
  decide +kernel

def rows66_0 : PaidTree.Certified ledger witness66 :=
  PaidTree.certify check66_0

def face66 : Ticket ledger :=
  PaidTree.finishCover rows66_0 463602410406435617828951543114103311785957576509773490258264064 (by decide +kernel)

def witness433 : List (Row 7) := [(1,![-5455,-5768,-6989,-434,-9106,-942,5124]), (1,![-7252,-6615,-2,-3446,2779,-3009,-8475]), (1,![3609,1649,6952,3446,-323,3843,-397]), (1,![2148,-4497,-1673,8720,3039,-8676,1320])]

theorem check433_0 :
    Thirteen.Loss.Test (select ledger ![14,16,20,21,22,23,57,189,199,208,216]) witness433 := by
  decide +kernel

def rows433_0 : PaidTree.Certified ledger witness433 :=
  PaidTree.certify check433_0

def face433 : Ticket ledger :=
  PaidTree.finishCover rows433_0 105724472061547334626929636439829618427400342481392943362661761024 (by decide +kernel)

def witness402 : List (Row 7) := [(1,![8887,5539,367,4517,4227,-3660,5131]), (1,![-2212,-5118,722,2485,-7185,1489,2171]), (1,![2479,137,-5888,2898,-2078,-7037,7277]), (1,![3156,-6565,8041,8062,5115,-5902,-3997])]

theorem check402_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,20,21,22,42,189,199,201,213]) witness402 := by
  decide +kernel

def rows402_0 : PaidTree.Certified ledger witness402 :=
  PaidTree.certify check402_0

def face402 : Ticket ledger :=
  PaidTree.finishCover rows402_0 13168054588318012736263703845163334847326494445347530844935405568 (by decide +kernel)

def witness403 : List (Row 7) := [(1,![2916,-8050,5440,8468,3744,-6056,-2240]), (1,![2882,1965,-8308,1490,-2440,-3947,9226]), (1,![2563,1782,-297,1279,4284,-3102,-447]), (1,![8752,5304,-1130,4942,7852,-6173,3106])]

theorem check403_0 :
    Thirteen.Loss.Test (select ledger ![14,15,20,21,22,23,42,189,199,201]) witness403 := by
  decide +kernel

def rows403_0 : PaidTree.Certified ledger witness403 :=
  PaidTree.certify check403_0

def face403 : Ticket ledger :=
  PaidTree.finishCover rows403_0 4018129748364399023950384704530807464607520278891938154856448 (by decide +kernel)

def witness414 : List (Row 7) := [(1,![-6079,-5885,-8539,-516,-7074,-7353,3865]), (1,![4246,1233,-2154,6279,-6900,-2842,8582]), (1,![-6473,-4776,-4547,-3898,864,-4158,-2952]), (1,![1760,6404,-1321,-6715,1256,4532,1638])]

theorem check414_0 :
    Thirteen.Loss.Test (select ledger ![14,16,18,20,21,22,36,43,44,45,53,199]) witness414 := by
  decide +kernel

def rows414_0 : PaidTree.Certified ledger witness414 :=
  PaidTree.certify check414_0

def face414 : Ticket ledger :=
  PaidTree.finishCover rows414_0 803469022129495137770981046170581301261101505960237050707968 (by decide +kernel)

def witness411 : List (Row 7) := [(1,![-7354,-8981,1616,857,-3959,-436,-5701]), (1,![4004,-1131,-1632,4751,4141,-7670,3766]), (1,![-5359,4164,-6448,-8749,1257,1871,-476]), (1,![1075,839,7289,-354,8098,6121,-7285])]

theorem check411_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,20,21,22,36,59,199,209]) witness411 := by
  decide +kernel

def rows411_0 : PaidTree.Certified ledger witness411 :=
  PaidTree.certify check411_0

def face411 : Ticket ledger :=
  PaidTree.finishCover rows411_0 823555747682732516215255572324845833792629034890142149122310144 (by decide +kernel)

def witness412 : List (Row 7) := [(1,![-1856,-3879,-3969,5072,-7485,-3254,6720]), (1,![-7507,-4537,-8814,-5658,1120,-9220,-1173]), (1,![2293,5654,-2283,-6020,6027,-1304,-1366]), (1,![-5910,-5690,1151,-2447,2525,-1638,-7182])]

theorem check412_0 :
    Thirteen.Loss.Test (select ledger ![16,20,21,22,23,36,43,44,45,199]) witness412 := by
  decide +kernel

def rows412_0 : PaidTree.Certified ledger witness412 :=
  PaidTree.certify check412_0

def face412 : Ticket ledger :=
  PaidTree.finishCover rows412_0 803469022129495137770981046170581301261101496953037804077056 (by decide +kernel)

def witness416 : List (Row 7) := [(1,![534,602,4927,-381,2804,2507,-4290]), (1,![6396,1240,3456,8996,6180,-4536,349]), (1,![-7664,-9671,-5610,-112,903,-8018,-3860]), (1,![194,-2136,-5682,4347,-7288,-2971,8158])]

theorem check416_0 :
    Thirteen.Loss.Test (select ledger ![14,16,20,21,22,23,36,44,199,212]) witness416 := by
  decide +kernel

def rows416_0 : PaidTree.Certified ledger witness416 :=
  PaidTree.certify check416_0

def face416 : Ticket ledger :=
  PaidTree.finishCover rows416_0 6582821698306953663757647711275572601232204564031228510733418496 (by decide +kernel)

def witness428 : List (Row 7) := [(1,![1479,-4234,130,7352,5748,-8405,-2056]), (1,![-3477,-5586,-2198,2175,-5984,-1048,2067]), (1,![-6730,-4106,1029,-6059,3535,-364,-9161]), (1,![6356,5830,9699,2116,4317,5301,-2749])]

theorem check428_0 :
    Thirteen.Loss.Test (select ledger ![14,16,20,21,22,23,44,57,199,212,216]) witness428 := by
  decide +kernel

def rows428_0 : PaidTree.Certified ledger witness428 :=
  PaidTree.certify check428_0

def face428 : Ticket ledger :=
  PaidTree.finishCover rows428_0 111895113366864140361675675394946004920127299964724454884400775168 (by decide +kernel)

def witness44 : List (Row 7) := [(1,![253,3164,6972,-4162,2467,9790,-6095]), (1,![-8043,-1369,-35,-5282,4838,1779,-7344]), (1,![3108,7808,-6106,-7095,7950,-286,-138]), (1,![5056,5209,-3752,-2103,2697,-948,2980])]

theorem check44_0 :
    Thirteen.Loss.Test (select ledger ![14,15,20,21,22,36,45,53,199,200]) witness44 := by
  decide +kernel

def rows44_0 : PaidTree.Certified ledger witness44 :=
  PaidTree.certify check44_0

def face44 : Ticket ledger :=
  PaidTree.finishCover rows44_0 2410407066388485413312943138511743903783304499716641606647808 (by decide +kernel)

def witness420 : List (Row 7) := [(1,![4562,4922,1028,-683,-5164,5964,5132]), (1,![-2385,-7823,6238,7337,-4089,28,-4511]), (1,![-12,-2364,-4176,4316,-5632,-7374,7203]), (1,![-8572,-2995,-6525,-5200,-4987,-3166,1190])]

theorem check420_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,21,22,36,45,194,199,200]) witness420 := by
  decide +kernel

def rows420_0 : PaidTree.Certified ledger witness420 :=
  PaidTree.certify check420_0

def face420 : Ticket ledger :=
  PaidTree.finishCover rows420_0 2435515473330032136368286296204574569447713912487298488975360 (by decide +kernel)

def witness421 : List (Row 7) := [(1,![-6008,-6145,3671,-336,-7549,4734,-4944]), (1,![7690,634,7216,6717,2873,723,381]), (1,![2042,-3479,-3878,5480,-4380,-7988,7167]), (1,![-753,-7051,4403,4972,3943,-3639,-4901])]

theorem check421_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,20,21,22,36,194,199,209]) witness421 := by
  decide +kernel

def rows421_0 : PaidTree.Certified ledger witness421 :=
  PaidTree.certify check421_0

def face421 : Ticket ledger :=
  PaidTree.finishCover rows421_0 823580856089674062938310915482538664458293443735459252956938240 (by decide +kernel)

def witness426 : List (Row 7) := [(1,![3661,8248,2118,-3967,-100,6376,1757]), (1,![5479,714,-2874,7795,1591,-6476,6217]), (1,![-5077,-2893,-8714,-3624,-9474,-746,6227]), (1,![5549,4804,3362,3217,-2772,4103,4411])]

theorem check426_0 :
    Thirteen.Loss.Test (select ledger ![14,16,20,21,22,23,36,199,212,216]) witness426 := by
  decide +kernel

def rows426_0 : PaidTree.Certified ledger witness426 :=
  PaidTree.certify check426_0

def face426 : Ticket ledger :=
  PaidTree.finishCover rows426_0 111895113366864140361675675394946004920127299964580322172858351616 (by decide +kernel)

def witness435 : List (Row 7) := [(1,![-7493,-3288,4356,-4846,-2556,7878,-9117]), (1,![-5554,-5762,-4752,-435,-4171,-4488,782]), (1,![-2669,7475,-7390,-8583,-881,2845,2647]), (1,![-2422,-279,-1949,-1622,-8675,3112,3038])]

theorem check435_0 :
    Thirteen.Loss.Test (select ledger ![14,15,16,20,21,22,36,42,199,213]) witness435 := by
  decide +kernel

def rows435_0 : PaidTree.Certified ledger witness435 :=
  PaidTree.certify check435_0

def face435 : Ticket ledger :=
  PaidTree.finishCover rows435_0 13164839927591777832377524441504974621163148026565534769979965440 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1947Alt
