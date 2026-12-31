import QubitMeasurements.Seven.TenJoint1544AltBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness249 : List (Row 7) := [(1,![-3190,-1676,-1556,-6149,6285,807,-1215]), (1,![2186,3660,7918,-864,3786,6981,-1634]), (1,![-1803,-9079,264,5963,6717,6355,7180]), (1,![9043,1162,-5899,-5086,-1016,3194,6654])]

theorem check249_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,83,84,87,88,97,112,116,139,141,143]) witness249 := by
  decide +kernel

def rows249_0 : PaidTree.Certified ledger witness249 :=
  PaidTree.certify check249_0

def face249 : Ticket ledger :=
  PaidTree.finishCover rows249_0 14634864124804926982349457825050615730929664 (by decide +kernel)

def witness251 : List (Row 7) := [(1,![-2683,-5569,2,-2660,9492,5000,4062]), (1,![-9222,-3285,-4419,1220,-1389,-7855,-4742]), (1,![718,7159,6263,-4453,316,550,-7787]), (1,![2685,2631,-6421,-8461,-2803,-3602,-594])]

theorem check251_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,83,84,87,88,97,102,116,139,142,143]) witness251 := by
  decide +kernel

def rows251_0 : PaidTree.Certified ledger witness251 :=
  PaidTree.certify check251_0

def face251 : Ticket ledger :=
  PaidTree.finishCover rows251_0 17422457269434028618907507898207151402778624 (by decide +kernel)

def witness265 : List (Row 7) := [(1,![4511,53,3473,5754,860,9296,5091]), (1,![3036,-3958,-5307,4427,-7949,-623,7045]), (1,![-984,-5749,-7326,-573,223,-3627,4101]), (1,![-8333,-7160,2465,6851,6000,120,-2759])]

theorem check265_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,80,82,83,84,85,87,88,91,93,97,139,154,155,156,158,160,161]) witness265 := by
  decide +kernel

def rows265_0 : PaidTree.Certified ledger witness265 :=
  PaidTree.certify check265_0

theorem check265_1 :
    Thirteen.Loss.Test (select ledger ![162,164,165,168,169,174,183,195,202]) witness265 := by
  decide +kernel

def rows265_1 : PaidTree.Certified ledger witness265 :=
  PaidTree.certify check265_1

def face265 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows265_0 rows265_1) 6477981276031965376790062145747816657605151501200661852192768 (by decide +kernel)

def witness231 : List (Row 7) := [(1,![7095,6876,-1273,335,-8293,-1951,2585]), (1,![6659,-10,-6378,-821,-126,2326,7965]), (1,![-1313,3402,-7591,-6451,-1934,-9016,-4404]), (1,![-1888,-6413,-243,7588,-5240,-3079,3234])]

theorem check231_0 :
    Thirteen.Loss.Test (select ledger ![77,78,80,82,83,84,85,87,88,90,91,95,97,102,113,131,139,144,147,149]) witness231 := by
  decide +kernel

def rows231_0 : PaidTree.Certified ledger witness231 :=
  PaidTree.certify check231_0

theorem check231_1 :
    Thirteen.Loss.Test (select ledger ![150,151,154,155,158,160,161,162,164,165,167,168,169,183,195,202]) witness231 := by
  decide +kernel

def rows231_1 : PaidTree.Certified ledger witness231 :=
  PaidTree.certify check231_1

def face231 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows231_0 rows231_1) 6477981252273708612562924652956583039564361889279316338933760 (by decide +kernel)

def witness267 : List (Row 7) := [(1,![896,4654,-2518,-2533,-9665,-7658,-3505]), (1,![-7934,-5286,4304,8259,1966,450,-2086]), (1,![2893,-6756,-7051,1511,955,1155,8743]), (1,![5278,2174,5040,4803,-1337,6308,2626])]

theorem check267_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,80,82,83,84,85,87,88,97,139,144,145]) witness267 := by
  decide +kernel

def rows267_0 : PaidTree.Certified ledger witness267 :=
  PaidTree.certify check267_0

def face267 : Ticket ledger :=
  PaidTree.finishCover rows267_0 67599133883046110393134974363313316175020032 (by decide +kernel)

def witness275 : List (Row 7) := [(1,![7152,764,-7788,-5436,-5294,-1364,6134]), (1,![6860,5593,5293,-71,298,6795,1493]), (1,![-1327,696,3306,-5786,6128,3594,-1894]), (1,![89,-8224,-615,6078,5857,6248,7519])]

theorem check275_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,82,83,84,85,87,95,97,139,145,148]) witness275 := by
  decide +kernel

def rows275_0 : PaidTree.Certified ledger witness275 :=
  PaidTree.certify check275_0

def face275 : Ticket ledger :=
  PaidTree.finishCover rows275_0 402110311861005496819558069944247837637214208 (by decide +kernel)

def witness281 : List (Row 7) := [(1,![5797,2128,8326,5434,3278,8890,3091]), (1,![4495,1593,-779,-6742,4302,3372,2471]), (1,![-1599,-8703,-4794,3458,5179,2641,9072]), (1,![6604,4144,-2659,-3611,-6626,-1611,1417])]

theorem check281_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,80,82,83,84,87,88,95,97,139,144,145,147,148,149,150,151,206]) witness281 := by
  decide +kernel

def rows281_0 : PaidTree.Certified ledger witness281 :=
  PaidTree.certify check281_0

theorem check281_1 :
    Thirteen.Loss.Test (select ledger ![207,208,209,210,212,213,214,216,217,218,221,223]) witness281 := by
  decide +kernel

def rows281_1 : PaidTree.Certified ledger witness281 :=
  PaidTree.certify check281_1

def face281 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows281_0 rows281_1) 17636415001333853784444923197018891518687470975605991484261771771904 (by decide +kernel)

def witness304 : List (Row 7) := [(1,![-3754,5204,4881,-16,-3526,-3821,-9441]), (1,![1457,-151,4062,-443,7746,8570,1739]), (1,![-8779,-7313,2947,7503,3168,402,-2314]), (1,![-2587,-4404,-7139,-6595,4184,-3431,1568])]

theorem check304_0 :
    Thirteen.Loss.Test (select ledger ![78,79,80,83,84,85,87,88,90,97,102,131,139,144,147,149,150,151,152,155]) witness304 := by
  decide +kernel

def rows304_0 : PaidTree.Certified ledger witness304 :=
  PaidTree.certify check304_0

theorem check304_1 :
    Thirteen.Loss.Test (select ledger ![156,158,160,161,162,164,165,167,169,183,195,202]) witness304 := by
  decide +kernel

def rows304_1 : PaidTree.Certified ledger witness304 :=
  PaidTree.certify check304_1

def face304 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows304_0 rows304_1) 6477981251899638410286234205425618941846057753901119523782656 (by decide +kernel)

def witness287 : List (Row 7) := [(1,![3878,-12,-7516,-7069,6880,681,3841]), (1,![4084,9469,1681,-6248,1099,1153,-4284]), (1,![4935,2879,5248,650,4278,9904,2344]), (1,![6627,-1423,-3623,3249,-5756,-317,7834])]

theorem check287_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,83,84,85,88,95,97,102,113,139,149]) witness287 := by
  decide +kernel

def rows287_0 : PaidTree.Certified ledger witness287 :=
  PaidTree.certify check287_0

def face287 : Ticket ledger :=
  PaidTree.finishCover rows287_0 714320744650823885270435495568205895855767552 (by decide +kernel)

def witness248 : List (Row 7) := [(1,![2259,4461,-3204,-9058,4650,1150,-1723]), (1,![3138,-2665,5027,3829,4491,9676,5654]), (1,![-1218,6252,6429,-50,-3193,-1392,-6930]), (1,![9140,5822,-4807,-1806,-6927,-1760,4125])]

theorem check248_0 :
    Thirteen.Loss.Test (select ledger ![77,78,83,84,85,87,88,95,97,113,139,146,149]) witness248 := by
  decide +kernel

def rows248_0 : PaidTree.Certified ledger witness248 :=
  PaidTree.certify check248_0

def face248 : Ticket ledger :=
  PaidTree.finishCover rows248_0 803523725444941307388315497742058574841905152 (by decide +kernel)

def witness292 : List (Row 7) := [(1,![5854,8555,-1384,-3652,-8558,-3746,-1736]), (1,![5,1081,-1891,-7966,1746,-841,-872]), (1,![-2359,4974,9666,1142,4790,4554,-6130]), (1,![7755,-936,1018,4677,861,8031,7657])]

theorem check292_0 :
    Thirteen.Loss.Test (select ledger ![77,79,83,84,85,87,88,95,97,113,139,146,149]) witness292 := by
  decide +kernel

def rows292_0 : PaidTree.Certified ledger witness292 :=
  PaidTree.certify check292_0

def face292 : Ticket ledger :=
  PaidTree.finishCover rows292_0 803523725444941307388617729196962232135581696 (by decide +kernel)

def witness293 : List (Row 7) := [(1,![5876,1924,5258,5658,-416,6349,3502]), (1,![2965,5587,-3823,-4799,-9946,-6783,-3316]), (1,![-880,6862,7597,-678,-237,292,-8399]), (1,![-7475,-4239,-57,6669,-908,-3684,-2484])]

theorem check293_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,83,84,87,88,95,97,113,139,146,149]) witness293 := by
  decide +kernel

def rows293_0 : PaidTree.Certified ledger witness293 :=
  PaidTree.certify check293_0

def face293 : Ticket ledger :=
  PaidTree.finishCover rows293_0 803523725444941307350234334424197755838660608 (by decide +kernel)

def witness423 : List (Row 7) := [(1,![-2487,-3591,-5952,-6688,6750,269,2746]), (1,![-7128,-2731,-2744,4352,-3483,-5986,-3025]), (1,![-3903,-8767,-1628,5647,5779,3402,8701]), (1,![5268,1661,7373,2103,2983,7246,2755])]

theorem check423_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,83,84,87,88,95,97,102,113,139,149,206,207,208,210,213,214,216]) witness423 := by
  decide +kernel

def rows423_0 : PaidTree.Certified ledger witness423 :=
  PaidTree.certify check423_0

theorem check423_1 :
    Thirteen.Loss.Test (select ledger ![217,218,219,221,223,224]) witness423 := by
  decide +kernel

def rows423_1 : PaidTree.Certified ledger witness423 :=
  PaidTree.certify check423_1

def face423 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows423_0 rows423_1) 45431455231325005645500701280987909756799670953592972348678589120512 (by decide +kernel)

def witness296 : List (Row 7) := [(1,![827,-4800,4285,6620,2696,8463,5043]), (1,![6819,4301,-2883,-7402,7995,4058,2237]), (1,![-6888,-3909,-1176,-1156,5354,-1980,-2642]), (1,![-2315,6570,8481,194,361,2822,-7910])]

theorem check296_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,80,83,84,85,88,90,97,102,131,139,154,155,156,158,160,161,162]) witness296 := by
  decide +kernel

def rows296_0 : PaidTree.Certified ledger witness296 :=
  PaidTree.certify check296_0

theorem check296_1 :
    Thirteen.Loss.Test (select ledger ![165,167,169,183,195,202]) witness296 := by
  decide +kernel

def rows296_1 : PaidTree.Certified ledger witness296 :=
  PaidTree.certify check296_1

def face296 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows296_0 rows296_1) 6477981251876266314987620972617740551540483909239324587065344 (by decide +kernel)

def witness418 : List (Row 7) := [(1,![-9612,-5985,-7497,-7237,3907,-6993,-3986]), (1,![315,-7920,-3469,4977,1477,1853,8241]), (1,![2735,-1174,-4130,4746,-7322,-4216,4010]), (1,![-60,255,-3832,551,-5378,-5465,-317])]

theorem check418_0 :
    Thirteen.Loss.Test (select ledger ![77,79,80,83,84,87,88,90,97,102,113,131,139,206,208,209,210,212,213,214]) witness418 := by
  decide +kernel

def rows418_0 : PaidTree.Certified ledger witness418 :=
  PaidTree.certify check418_0

theorem check418_1 :
    Thirteen.Loss.Test (select ledger ![215,216,217,218,219,220]) witness418 := by
  decide +kernel

def rows418_1 : PaidTree.Certified ledger witness418 :=
  PaidTree.certify check418_1

def face418 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows418_0 rows418_1) 3366393792174689836116163590411166409248983140684539348819466256384 (by decide +kernel)

def witness299 : List (Row 7) := [(1,![-1049,-1191,8381,6110,4415,8069,219]), (1,![-936,7811,3342,-6800,-1257,-3383,-8075]), (1,![-3391,-5536,-2705,-1153,8882,2350,2287]), (1,![9301,2626,-3355,-3883,115,4230,5430])]

theorem check299_0 :
    Thirteen.Loss.Test (select ledger ![77,78,79,80,83,84,85,87,88,97,131,152,153]) witness299 := by
  decide +kernel

def rows299_0 : PaidTree.Certified ledger witness299 :=
  PaidTree.certify check299_0

def face299 : Ticket ledger :=
  PaidTree.finishCover rows299_0 17126975034730454099197658465461690544399843328 (by decide +kernel)

def witness392 : List (Row 7) := [(1,![4220,7524,2088,772,-9199,-5189,-4488]), (1,![-2819,5268,-1273,-3709,-3512,-7751,-7146]), (1,![6615,3658,-9031,-9208,1358,-2092,965]), (1,![-5520,1497,3527,918,-1088,-2931,-5276])]

theorem check392_0 :
    Thirteen.Loss.Test (select ledger ![77,78,80,83,84,85,87,88,90,131,138,152,153,154,155,157,160,161,162,164]) witness392 := by
  decide +kernel

def rows392_0 : PaidTree.Certified ledger witness392 :=
  PaidTree.certify check392_0

theorem check392_1 :
    Thirteen.Loss.Test (select ledger ![165,167,193,201,203,204]) witness392 := by
  decide +kernel

def rows392_1 : PaidTree.Certified ledger witness392 :=
  PaidTree.certify check392_1

def face392 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows392_0 rows392_1) 41792943354472243648167641336867966546382694359581029077876736 (by decide +kernel)

def witness303 : List (Row 7) := [(1,![3007,6124,-5567,-6882,-5109,-8289,-4045]), (1,![-5450,4720,6158,3608,-6041,-5400,-8715]), (1,![-3867,-5202,-4842,-3159,6102,-192,2479]), (1,![-6803,-3625,2762,5442,-384,-1438,-1232])]

theorem check303_0 :
    Thirteen.Loss.Test (select ledger ![78,79,80,83,84,85,87,88,90,131,138,152,153,155,156,157,160,161,162,164]) witness303 := by
  decide +kernel

def rows303_0 : PaidTree.Certified ledger witness303 :=
  PaidTree.certify check303_0

theorem check303_1 :
    Thirteen.Loss.Test (select ledger ![165,167,193,201,203,204]) witness303 := by
  decide +kernel

def rows303_1 : PaidTree.Certified ledger witness303 :=
  PaidTree.certify check303_1

def face303 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows303_0 rows303_1) 41792943354472312156056891222942257344562575117703061390229504 (by decide +kernel)

def witness305 : List (Row 7) := [(1,![-7228,-5873,1316,2966,-1726,-5825,-2189]), (1,![-6480,5967,-1015,-8992,6134,-2385,-8794]), (1,![1537,3171,2235,3175,-7699,-5263,-729]), (1,![-1840,4452,9603,492,319,5716,-4162])]

theorem check305_0 :
    Thirteen.Loss.Test (select ledger ![154,156,157,159,160,161,162,163,165,166,167,168,172,173,176]) witness305 := by
  decide +kernel

def rows305_0 : PaidTree.Certified ledger witness305 :=
  PaidTree.certify check305_0

def face305 : Ticket ledger :=
  PaidTree.finishCover rows305_0 114464374352457733941908754379404573452931176410906624 (by decide +kernel)

def witness306 : List (Row 7) := [(1,![-7778,-5999,-2104,-1505,2828,-7054,-3727]), (1,![-112,5833,8421,3206,-5232,280,-4184]), (1,![1638,-5471,1804,7883,-3812,613,5481]), (1,![-6066,172,4624,-5030,7076,7055,-6209])]

theorem check306_0 :
    Thirteen.Loss.Test (select ledger ![156,157,159,161,162,163,164,165,166,167,168,176,177]) witness306 := by
  decide +kernel

def rows306_0 : PaidTree.Certified ledger witness306 :=
  PaidTree.certify check306_0

def face306 : Ticket ledger :=
  PaidTree.finishCover rows306_0 288089284529768586426230211888690768713114124459966464 (by decide +kernel)

def witness375 : List (Row 7) := [(1,![2721,2119,6160,8594,-8855,-6160,601]), (1,![7833,1480,-7104,1434,-3599,180,5533]), (1,![-2562,7325,961,-4245,-2638,-6784,-8258]), (1,![-4966,-6296,-3262,2459,1287,-3998,899])]

theorem check375_0 :
    Thirteen.Loss.Test (select ledger ![154,156,157,159,160,161,162,163,164,165,166,169,172,173,183,184]) witness375 := by
  decide +kernel

def rows375_0 : PaidTree.Certified ledger witness375 :=
  PaidTree.certify check375_0

def face375 : Ticket ledger :=
  PaidTree.finishCover rows375_0 36798786840065447930915062047405841801081329367967072256 (by decide +kernel)

def witness311 : List (Row 7) := [(1,![1696,-6940,-6162,-1062,4188,3570,5821]), (1,![3484,-4256,6026,8327,-1095,7474,5340]), (1,![-2145,-5692,-2716,-3132,6476,5002,2221]), (1,![-8965,-1142,4279,-4438,6269,2521,-5714])]

theorem check311_0 :
    Thirteen.Loss.Test (select ledger ![154,156,157,160,161,162,163,164,165,166,167,169,171,180,181,183,185,192,203]) witness311 := by
  decide +kernel

def rows311_0 : PaidTree.Certified ledger witness311 :=
  PaidTree.certify check311_0

def face311 : Ticket ledger :=
  PaidTree.finishCover rows311_0 12861847357229990094927016491473308877466604106808878331592704 (by decide +kernel)

def witness312 : List (Row 7) := [(1,![-12,314,8128,4034,-109,4345,-229]), (1,![-3804,-7616,-2966,-5316,9067,6771,2756]), (1,![-9030,2434,4535,-5509,3926,-1412,-7836]), (1,![1995,-5995,2131,5010,1529,5768,5561])]

theorem check312_0 :
    Thirteen.Loss.Test (select ledger ![154,156,160,161,162,163,164,165,166,167,169,172,175,179,180,181,183,185,187,188]) witness312 := by
  decide +kernel

def rows312_0 : PaidTree.Certified ledger witness312 :=
  PaidTree.certify check312_0

theorem check312_1 :
    Thirteen.Loss.Test (select ledger ![189,190,191,192,196,197,198,199,200,205]) witness312 := by
  decide +kernel

def rows312_1 : PaidTree.Certified ledger witness312 :=
  PaidTree.certify check312_1

def face312 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows312_0 rows312_1) 54547884639634934964339102999064175557627455301219943547142144 (by decide +kernel)

def witness313 : List (Row 7) := [(1,![-749,-6771,-2441,519,3717,3306,3489]), (1,![-4146,-141,-7754,-8926,4554,-5069,-3140]), (1,![-2392,7297,2907,-929,-4568,-7035,-6243]), (1,![-8747,-932,5045,-4379,6675,3725,-6243])]

theorem check313_0 :
    Thirteen.Loss.Test (select ledger ![154,156,157,160,161,162,163,164,165,166,167,176,181]) witness313 := by
  decide +kernel

def rows313_0 : PaidTree.Certified ledger witness313 :=
  PaidTree.certify check313_0

def face313 : Ticket ledger :=
  PaidTree.finishCover rows313_0 3161145032820935233447887943253336988878650069913436160 (by decide +kernel)

def witness354 : List (Row 7) := [(1,![3349,6944,8358,458,-497,6815,-3452]), (1,![8221,4150,-2006,452,-5309,1006,6448]), (1,![862,-4621,-2695,-1455,7372,6969,6521]), (1,![4522,3631,-4341,-9872,4146,1989,1990])]

theorem check354_0 :
    Thirteen.Loss.Test (select ledger ![155,156,157,159,160,161,162,164,165,167,169,171,175,183,185,190,192,194,199,200]) witness354 := by
  decide +kernel

def rows354_0 : PaidTree.Certified ledger witness354 :=
  PaidTree.certify check354_0

theorem check354_1 :
    Thirteen.Loss.Test (select ledger ![203]) witness354 := by
  decide +kernel

def rows354_1 : PaidTree.Certified ledger witness354 :=
  PaidTree.certify check354_1

def face354 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows354_0 rows354_1) 15298927556293257424772637220397481978074251696007053695778816 (by decide +kernel)

def witness366 : List (Row 7) := [(1,![-182,222,-7350,-3945,-656,-4857,-412]), (1,![2289,7212,-1515,-7441,-1021,-2994,-7115]), (1,![-7078,-6857,-5934,-1974,7259,-248,2953]), (1,![6679,-947,-2908,-5014,6768,8208,6362])]

theorem check366_0 :
    Thirteen.Loss.Test (select ledger ![154,155,156,160,161,164,165,167,169,175,183,190,199,200]) witness366 := by
  decide +kernel

def rows366_0 : PaidTree.Certified ledger witness366 :=
  PaidTree.certify check366_0

def face366 : Ticket ledger :=
  PaidTree.finishCover rows366_0 2411988650687202145811032760327532368743490927571404553453568 (by decide +kernel)

def witness367 : List (Row 7) := [(1,![-42,-6115,-110,7130,-189,3572,6630]), (1,![3745,2088,-4902,-6921,6866,8940,2095]), (1,![7165,7624,5140,328,-6918,2590,36]), (1,![-5884,306,7037,-1063,2223,772,-7185])]

theorem check367_0 :
    Thirteen.Loss.Test (select ledger ![154,155,156,157,159,160,161,162,164,165,169,174,183,194]) witness367 := by
  decide +kernel

def rows367_0 : PaidTree.Certified ledger witness367 :=
  PaidTree.certify check367_0

def face367 : Ticket ledger :=
  PaidTree.finishCover rows367_0 25120691680861194827260272770265298560617858221105968316416 (by decide +kernel)

def witness360 : List (Row 7) := [(1,![-3357,3196,-2142,-6672,3907,-2845,-5979]), (1,![-752,4167,5481,3202,-7116,-2979,-4472]), (1,![871,6798,7500,-3534,4494,6987,-5378]), (1,![9348,5117,-3017,-5721,3725,5846,3912])]

theorem check360_0 :
    Thirteen.Loss.Test (select ledger ![154,155,156,157,159,160,161,162,165,167,169,170,183,194]) witness360 := by
  decide +kernel

def rows360_0 : PaidTree.Certified ledger witness360 :=
  PaidTree.certify check360_0

def face360 : Ticket ledger :=
  PaidTree.finishCover rows360_0 25120669395884228805652576000478969302734374507446553018368 (by decide +kernel)

def witness372 : List (Row 7) := [(1,![5272,589,-6675,-6097,5245,6190,4365]), (1,![-8121,-6525,3740,105,7510,4226,-790]), (1,![439,6707,-5510,-7878,166,-3851,-6669]), (1,![2457,-3475,-3328,-858,4005,5382,5985])]

theorem check372_0 :
    Thirteen.Loss.Test (select ledger ![154,155,157,159,160,161,162,164,165,167,170,183,194]) witness372 := by
  decide +kernel

def rows372_0 : PaidTree.Certified ledger witness372 :=
  PaidTree.certify check372_0

def face372 : Ticket ledger :=
  PaidTree.finishCover rows372_0 25120668670888072837191547139063561973413229069375515918336 (by decide +kernel)

def witness374 : List (Row 7) := [(1,![-784,-882,-8103,-7109,5576,554,516]), (1,![4235,1592,-2142,-6214,5279,5708,1274]), (1,![-4026,4096,-2241,-2685,-3622,-8184,-8453]), (1,![8076,8938,4971,-1905,-5282,347,-5161])]

theorem check374_0 :
    Thirteen.Loss.Test (select ledger ![154,156,157,159,160,161,164,165,167,169,183,184,194]) witness374 := by
  decide +kernel

def rows374_0 : PaidTree.Certified ledger witness374 :=
  PaidTree.certify check374_0

def face374 : Ticket ledger :=
  PaidTree.finishCover rows374_0 25145187845452754122345965614590458389771474597233509269504 (by decide +kernel)

def witness376 : List (Row 7) := [(1,![9834,3959,-2047,2901,-7810,-1531,5935]), (1,![750,-4875,-8597,-3388,4732,-3064,5476]), (1,![-1627,-7735,678,8753,-4055,-4830,5883]), (1,![-124,-552,-4628,-1864,-372,-8057,395])]

theorem check376_0 :
    Thirteen.Loss.Test (select ledger ![154,156,157,161,162,164,165,167,169,172,183,184,185]) witness376 := by
  decide +kernel

def rows376_0 : PaidTree.Certified ledger witness376 :=
  PaidTree.certify check376_0

def face376 : Ticket ledger :=
  PaidTree.finishCover rows376_0 85826751178200111175885284430889506923808531126773874688 (by decide +kernel)

def witness380 : List (Row 7) := [(1,![7049,-2942,3378,9461,-4241,6278,6901]), (1,![-4398,-8571,622,-371,8646,7673,3139]), (1,![-2322,-701,284,-1470,2185,503,-1082]), (1,![-5056,4167,9386,2859,-1573,1199,-6429])]

theorem check380_0 :
    Thirteen.Loss.Test (select ledger ![154,156,157,158,160,161,162,163,164,165,166,167,169]) witness380 := by
  decide +kernel

def rows380_0 : PaidTree.Certified ledger witness380 :=
  PaidTree.certify check380_0

def face380 : Ticket ledger :=
  PaidTree.finishCover rows380_0 1121633998762218103647037311383213641819381854896128 (by decide +kernel)

def witness385 : List (Row 7) := [(1,![1344,-4606,-7338,-2831,9044,2896,5958]), (1,![7070,5897,-5313,-6838,-2633,-4760,1204]), (1,![-1199,5824,2546,-6229,1867,-1969,-7028]), (1,![-6838,-3173,-3379,-2531,2786,-8066,-3693])]

theorem check385_0 :
    Thirteen.Loss.Test (select ledger ![154,155,156,157,158,160,161,162,164,165,169,174,183]) witness385 := by
  decide +kernel

def rows385_0 : PaidTree.Certified ledger witness385 :=
  PaidTree.certify check385_0

def face385 : Ticket ledger :=
  PaidTree.finishCover rows385_0 12284738949096362584389347883711688029365688335847129088 (by decide +kernel)

def witness386 : List (Row 7) := [(1,![-6447,-9034,2249,7595,5365,5936,3237]), (1,![2010,-3230,-6272,-1215,1677,-1479,4920]), (1,![2725,1829,6434,6370,-6386,3983,563]), (1,![-6852,2143,3767,501,-5254,-6833,-8061])]

theorem check386_0 :
    Thirteen.Loss.Test (select ledger ![154,155,156,157,158,160,161,162,164,165,169,193,201,203]) witness386 := by
  decide +kernel

def rows386_0 : PaidTree.Certified ledger witness386 :=
  PaidTree.certify check386_0

def face386 : Ticket ledger :=
  PaidTree.finishCover rows386_0 16081934646890055460169496612980535568045214070449416016232448 (by decide +kernel)

def witness390 : List (Row 7) := [(1,![3671,-5759,1166,3271,5285,9218,7820]), (1,![-7338,-161,9692,7790,-2780,515,-4300]), (1,![-2742,-4314,-454,5345,-2993,-2293,2502]), (1,![5013,6941,2119,-130,-7441,-3080,-3751])]

theorem check390_0 :
    Thirteen.Loss.Test (select ledger ![154,155,156,157,160,161,162,165,167,169,193,201,203]) witness390 := by
  decide +kernel

def rows390_0 : PaidTree.Certified ledger witness390 :=
  PaidTree.certify check390_0

def face390 : Ticket ledger :=
  PaidTree.finishCover rows390_0 16081934647053378268141225014089797348101258697895966477910016 (by decide +kernel)

def witness393 : List (Row 7) := [(1,![4875,5487,6166,3784,-8356,-270,-1237]), (1,![1704,-4266,-1221,1629,5329,9704,6135]), (1,![-3606,4168,4232,-3355,157,-2213,-7736]), (1,![7765,5857,-6523,-8471,1315,-912,983])]

theorem check393_0 :
    Thirteen.Loss.Test (select ledger ![154,155,156,157,160,161,162,164,165,169,171,183,185,192,203]) witness393 := by
  decide +kernel

def rows393_0 : PaidTree.Certified ledger witness393 :=
  PaidTree.certify check393_0

def face393 : Ticket ledger :=
  PaidTree.finishCover rows393_0 12861842759451112841720427423507684325146819030504689520082944 (by decide +kernel)

def witness395 : List (Row 7) := [(1,![-263,7249,3699,-3684,-1604,-1906,-8288]), (1,![-1664,-1293,-7119,-7599,7259,-5164,-235]), (1,![7281,6698,-1385,-5314,70,-44,-126]), (1,![-6642,-951,5805,646,6687,8347,-5587])]

theorem check395_0 :
    Thirteen.Loss.Test (select ledger ![154,155,156,161,162,164,165,167,169,171,185,192,203]) witness395 := by
  decide +kernel

def rows395_0 : PaidTree.Certified ledger witness395 :=
  PaidTree.certify check395_0

def face395 : Ticket ledger :=
  PaidTree.finishCover rows395_0 12861830499672213934845918864478559635824228488710558492655616 (by decide +kernel)

def witness413 : List (Row 7) := [(1,![-3504,-5652,-6036,-3493,7156,-1366,2354]), (1,![9291,3248,-5702,-2776,-3987,-2280,6635]), (1,![582,1571,5546,631,4611,9593,-1080]), (1,![-1025,-7417,-517,8926,-3407,939,7018])]

theorem check413_0 :
    Thirteen.Loss.Test (select ledger ![154,155,156,158,161,162,164,165,167,169,183,195,202]) witness413 := by
  decide +kernel

def rows413_0 : PaidTree.Certified ledger witness413 :=
  PaidTree.certify check413_0

def face413 : Ticket ledger :=
  PaidTree.finishCover rows413_0 6477981251898188838847963969996115667032957598451267121709056 (by decide +kernel)

def witness417 : List (Row 7) := [(1,![-2841,-1796,-7635,-8011,4283,-4047,-237]), (1,![3768,2510,-783,3028,-6945,-4155,261]), (1,![-8595,-993,6316,2736,2507,799,-4433]), (1,![-1960,9459,1087,-4376,-5207,-8106,-8956])]

theorem check417_0 :
    Thirteen.Loss.Test (select ledger ![154,156,158,160,161,162,164,165,167,169,183,195,202]) witness417 := by
  decide +kernel

def rows417_0 : PaidTree.Certified ledger witness417 :=
  PaidTree.certify check417_0

def face417 : Ticket ledger :=
  PaidTree.finishCover rows417_0 6477981251899604668559128282198125486714651497626558806360064 (by decide +kernel)

def witness422 : List (Row 7) := [(1,![-3862,-7273,-2439,2328,6481,2613,6420]), (1,![5326,6827,3687,-3142,-2849,675,-4527]), (1,![5308,51,-2248,-6783,6981,4896,4702]), (1,![5341,684,8682,6219,1060,8290,4020])]

theorem check422_0 :
    Thirteen.Loss.Test (select ledger ![206,207,208,209,210,213,214,216,217,218,219,223,224]) witness422 := by
  decide +kernel

def rows422_0 : PaidTree.Certified ledger witness422 :=
  PaidTree.certify check422_0

def face422 : Ticket ledger :=
  PaidTree.finishCover rows422_0 42062284650209836274187687558957083773962132776333966368175684583424 (by decide +kernel)

def witness424 : List (Row 7) := [(1,![-4724,3825,-647,-5623,0,-4834,-8682]), (1,![-3252,-1951,-6096,1795,-4222,-7548,-1394]), (1,![6935,9029,7603,1596,-4364,2734,-1898]), (1,![-4357,-115,2144,-7912,7944,3487,-4365])]

theorem check424_0 :
    Thirteen.Loss.Test (select ledger ![206,208,210,211,212,213,214,215,216,217,218,219,220]) witness424 := by
  decide +kernel

def rows424_0 : PaidTree.Certified ledger witness424 :=
  PaidTree.certify check424_0

def face424 : Ticket ledger :=
  PaidTree.finishCover rows424_0 3368862049010671645179395344564445655732467421909948473981899112448 (by decide +kernel)

def witness427 : List (Row 7) := [(1,![-2782,1186,-996,3589,-6401,-6424,-4824]), (1,![1510,-3979,4032,7272,252,4472,7621]), (1,![5064,2920,2708,-5796,4556,5919,1159]), (1,![8020,8615,8683,790,-6179,1917,-4157])]

theorem check427_0 :
    Thirteen.Loss.Test (select ledger ![206,207,208,210,211,213,214,216,217,218,219,223,225]) witness427 := by
  decide +kernel

def rows427_0 : PaidTree.Certified ledger witness427 :=
  PaidTree.certify check427_0

def face427 : Ticket ledger :=
  PaidTree.finishCover rows427_0 69024699574196457877917935099750550473356751302672989219074317746176 (by decide +kernel)

def witness428 : List (Row 7) := [(1,![3869,6713,5883,4392,-8961,-2177,-5941]), (1,![8630,4457,7734,-2948,3747,8647,2394]), (1,![252,-4946,2314,6816,2373,4502,7539]), (1,![3235,3254,-454,-5054,7,451,-1452])]

theorem check428_0 :
    Thirteen.Loss.Test (select ledger ![206,207,208,210,213,214,216,217,218,219,221,223,225]) witness428 := by
  decide +kernel

def rows428_0 : PaidTree.Certified ledger witness428 :=
  PaidTree.certify check428_0

def face428 : Ticket ledger :=
  PaidTree.finishCover rows428_0 72391401898475645440167002047262889606551428883759293619485571809280 (by decide +kernel)

def witness429 : List (Row 7) := [(1,![-1871,-945,-2037,1215,-2189,-4308,-998]), (1,![3021,8092,7175,-5208,2565,6011,-4954]), (1,![7281,-1040,3452,5740,-2006,6243,8619]), (1,![5860,5703,5694,6200,-9197,-2512,393])]

theorem check429_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,9,11,12,13,14,53,54,226]) witness429 := by
  decide +kernel

def rows429_0 : PaidTree.Certified ledger witness429 :=
  PaidTree.certify check429_0

def face429 : Ticket ledger :=
  PaidTree.finishCover rows429_0 107839786668602559178668060348078522694548577690162316946012205251290 (by decide +kernel)

def witness431 : List (Row 7) := [(1,![-7930,-9262,-6174,5579,276,-4759,4635]), (1,![5386,2248,5792,2775,-1442,5548,4115]), (1,![-1003,3020,1984,3117,-8092,-6728,-6913]), (1,![-2663,-165,-4938,-7172,5687,-1136,-3712])]

theorem check431_0 :
    Thirteen.Loss.Test (select ledger ![0,1,3,4,6,7,11,12,13,53,54,56,226]) witness431 := by
  decide +kernel

def rows431_0 : PaidTree.Certified ledger witness431 :=
  PaidTree.certify check431_0

def face431 : Ticket ledger :=
  PaidTree.finishCover rows431_0 107839786668602559178668060348078522694548577690162389003606243162331 (by decide +kernel)

def witness435 : List (Row 7) := [(1,![-4663,1343,2741,5289,-8539,-6128,-6311]), (1,![-5114,-2939,-5274,-1644,1322,-4706,-755]), (1,![5069,2948,8025,4784,-3343,5553,699]), (1,![5136,8992,494,-6813,-3760,-3073,-7687])]

theorem check435_0 :
    Thirteen.Loss.Test (select ledger ![0,1,2,3,6,7,11,12,13,53,54,57,226]) witness435 := by
  decide +kernel

def rows435_0 : PaidTree.Certified ledger witness435 :=
  PaidTree.certify check435_0

def face435 : Ticket ledger :=
  PaidTree.finishCover rows435_0 107839786668602559178668060348078522694548577690162461061200281090255 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
