import QubitMeasurements.Seven.TenJLastBook
import QubitMeasurements.Seven.TenPaidCover

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness359 : List (Row 7) := [(1,![9620,2349,4134,-3999,-7807,-1225,7549]), (1,![-432,-5747,1280,-8629,-3055,4037,-5060]), (1,![-81,4325,-3453,-1539,5425,3133,-2502]), (1,![2686,-6536,8325,2676,-518,8506,-3334])]

theorem check359_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,6,7,8,10,11,13,14,16,20,21,23,26,34,39,48,49,101]) witness359 := by
  decide +kernel

def rows359_0 : PaidTree.Certified ledger witness359 :=
  PaidTree.certify check359_0

theorem check359_1 :
    Thirteen.Loss.Test (select ledger ![102,108,109,111,119,141,149,153,154,155,156,164,165,166,236,243,246,265,272,288]) witness359 := by
  decide +kernel

def rows359_1 : PaidTree.Certified ledger witness359 :=
  PaidTree.certify check359_1

theorem check359_2 :
    Thirteen.Loss.Test (select ledger ![295,304,305]) witness359 := by
  decide +kernel

def rows359_2 : PaidTree.Certified ledger witness359 :=
  PaidTree.certify check359_2

def face359 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows359_0 (PaidTree.union rows359_1 rows359_2)) 97841881569200030654993114034589428787293800684766655006111859830310623148917890631639068122 (by decide +kernel)

def witness333 : List (Row 7) := [(1,![-3374,-5528,1406,428,-4245,-3115,-344]), (1,![-6188,6783,-9161,5943,6414,-6826,1186]), (1,![-2432,-2860,2496,6263,4840,4568,-4447]), (1,![6661,3900,2797,5024,-4169,-4774,8869])]

theorem check333_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,11,22,23,265,270]) witness333 := by
  decide +kernel

def rows333_0 : PaidTree.Certified ledger witness333 :=
  PaidTree.certify check333_0

def face333 : Ticket ledger :=
  PaidTree.finishCover rows333_0 1956423139753694437876655362706790891088849660910662970010675339397700238408944122 (by decide +kernel)

def witness335 : List (Row 7) := [(1,![-365,-3791,4172,5302,-2216,-1391,1882]), (1,![-389,5480,-4673,139,-2792,-9404,5656]), (1,![-6437,-6209,-3524,-5437,1875,1957,-7573]), (1,![-7632,4125,-6950,6502,9151,-2399,-2661])]

theorem check335_0 :
    Thirteen.Loss.Test (select ledger ![1,3,4,5,6,7,8,11,13,23,153,270]) witness335 := by
  decide +kernel

def rows335_0 : PaidTree.Certified ledger witness335 :=
  PaidTree.certify check335_0

def face335 : Ticket ledger :=
  PaidTree.finishCover rows335_0 1897137590064188545819787018382342693685956970409534049688760811981609807091083770 (by decide +kernel)

def witness360 : List (Row 7) := [(1,![-5109,-3701,2143,4220,7304,5277,-6968]), (1,![7853,1902,6222,5987,407,1966,4523]), (1,![3103,-7692,6714,-5652,-4904,7355,-5015]), (1,![-1600,-4846,3402,3790,-4732,-3763,2406])]

theorem check360_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,13,23,24,40,45,102,103,111,124,140,156,238,239,265,266,267]) witness360 := by
  decide +kernel

def rows360_0 : PaidTree.Certified ledger witness360 :=
  PaidTree.certify check360_0

theorem check360_1 :
    Thirteen.Loss.Test (select ledger ![273,275,282,297,305,307,313]) witness360 := by
  decide +kernel

def rows360_1 : PaidTree.Certified ledger witness360 :=
  PaidTree.certify check360_1

def face360 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows360_0 rows360_1) 17013579111689645674629477447359798548058823401986102735366345704168756376842765003609356640624 (by decide +kernel)

def witness353 : List (Row 7) := [(1,![1084,-7404,2079,-8369,-8058,1946,-2579]), (1,![4343,4599,-1450,1434,-5093,-8762,9191]), (1,![-7422,-2464,-4900,-3278,-1748,-3856,-2165]), (1,![-4984,4234,-8338,-4139,2459,-2128,-2040])]

theorem check353_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,13,14,23,45,156,164,166,265,275,276,288]) witness353 := by
  decide +kernel

def rows353_0 : PaidTree.Certified ledger witness353 :=
  PaidTree.certify check353_0

def face353 : Ticket ledger :=
  PaidTree.finishCover rows353_0 497505420903982493761673004568929869563174172151546419217232639428202940637181219206512 (by decide +kernel)

def witness339 : List (Row 7) := [(1,![8003,-2451,5542,-6459,-7345,4470,286]), (1,![-3363,-9053,6784,3639,5367,7187,-7189]), (1,![-3055,-2315,-3533,-5186,2263,3723,-6778]), (1,![-3908,2575,-3278,4256,3477,-3804,1501])]

theorem check339_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,8,10,13,14,21,23,26,45,102,103,109,111,123,140,141,149]) witness339 := by
  decide +kernel

def rows339_0 : PaidTree.Certified ledger witness339 :=
  PaidTree.certify check339_0


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check339_1 :
    Thirteen.Loss.Test (select ledger ![154,155,156,164,165,166,167,168,239,243,244,269,272,275,282,283,288,289,290,296]) witness339 := by
  decide +kernel

def rows339_1 : PaidTree.Certified ledger witness339 :=
  PaidTree.certify check339_1

theorem check339_2 :
    Thirteen.Loss.Test (select ledger ![297,304,305,309,312]) witness339 := by
  decide +kernel

def rows339_2 : PaidTree.Certified ledger witness339 :=
  PaidTree.certify check339_2

def face339 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows339_0 (PaidTree.union rows339_1 rows339_2)) 9484824954702857031102933032519414028134688595870713465813771334318109728983060584825582806392 (by decide +kernel)

def witness365 : List (Row 7) := [(1,![5981,1249,6193,7389,-2533,-2376,7175]), (1,![-2577,-2969,-2327,-4059,-6626,-6565,1957]), (1,![-5701,-5863,1432,1368,3153,4030,-6358]), (1,![-5005,7431,-7358,5197,6300,-5914,2057])]

theorem check365_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,14,23,26,45,102,103,111,141,155,156,166,265,272,273,275]) witness365 := by
  decide +kernel

def rows365_0 : PaidTree.Certified ledger witness365 :=
  PaidTree.certify check365_0

theorem check365_1 :
    Thirteen.Loss.Test (select ledger ![282,297]) witness365 := by
  decide +kernel

def rows365_1 : PaidTree.Certified ledger witness365 :=
  PaidTree.certify check365_1

def face365 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows365_0 rows365_1) 254637351250719176213641297026296717354680020570746608269371891549862408684143447059219824 (by decide +kernel)

def witness345 : List (Row 7) := [(1,![-2088,-501,-5404,-7260,-7317,-6062,1776]), (1,![7825,3383,4198,5828,-3328,-5122,9408]), (1,![4319,-8260,7272,-3630,-5642,5859,-2614]), (1,![3965,4476,-497,-337,1877,1625,1213])]

theorem check345_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,12,23,164,165,167,265]) witness345 := by
  decide +kernel

def rows345_0 : PaidTree.Certified ledger witness345 :=
  PaidTree.certify check345_0

def face345 : Ticket ledger :=
  PaidTree.finishCover rows345_0 59285549689505892056868344324705433109044471062411817318760348823510966511605232 (by decide +kernel)

def witness346 : List (Row 7) := [(1,![1467,-8511,7201,-1882,-3123,6048,-3842]), (1,![-4499,-4723,-4316,-9391,-5215,-1822,-3455]), (1,![5190,-2024,4313,-2813,-1993,5047,-1001]), (1,![7116,1059,3296,563,-7683,-5881,8501])]

theorem check346_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,10,23,140,164,165,167,265]) witness346 := by
  decide +kernel

def rows346_0 : PaidTree.Certified ledger witness346 :=
  PaidTree.certify check346_0

def face346 : Ticket ledger :=
  PaidTree.finishCover rows346_0 59285549689505892056868344324705433110438267637319981265106331215551489105724912 (by decide +kernel)

def witness347 : List (Row 7) := [(1,![4298,-5583,7955,863,-4888,2691,936]), (1,![7514,6723,934,3865,-2840,-5084,9165]), (1,![-3105,3154,-1431,8827,8246,1382,-1655]), (1,![3922,-3694,5810,-2523,-84,8060,-3514])]

theorem check347_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,11,13,14,23,140,164,165,166,265,272,288]) witness347 := by
  decide +kernel

def rows347_0 : PaidTree.Certified ledger witness347 :=
  PaidTree.certify check347_0

def face347 : Ticket ledger :=
  PaidTree.finishCover rows347_0 497330884245696588415457584163238694083082228348152615415414302597874141900906881378808 (by decide +kernel)

def witness349 : List (Row 7) := [(1,![-424,2484,3315,8093,8948,3369,-1306]), (1,![-735,1205,-3168,-3121,-1549,-1243,65]), (1,![9961,-86,6652,2370,-4039,-257,5613]), (1,![120,9609,-5890,4371,1091,-9327,8170])]

theorem check349_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,23,119,149,168,171,174,175,284]) witness349 := by
  decide +kernel

def rows349_0 : PaidTree.Certified ledger witness349 :=
  PaidTree.certify check349_0

def face349 : Ticket ledger :=
  PaidTree.finishCover rows349_0 31082702275611665134711390509176377709307473547621809022774172405802704630046607283568 (by decide +kernel)

def witness350 : List (Row 7) := [(1,![-3027,-9219,1574,-6481,-7455,266,-3581]), (1,![8110,-56,7048,5398,-4842,-2871,8127]), (1,![-5002,2226,-4342,2825,816,-6967,2525]), (1,![-7,3165,-5382,-4564,-4502,-6565,3835])]

theorem check350_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,23,155,166,265,272,282]) witness350 := by
  decide +kernel

def rows350_0 : PaidTree.Certified ledger witness350 :=
  PaidTree.certify check350_0

def face350 : Ticket ledger :=
  PaidTree.finishCover rows350_0 7778323404812862543753183643711929539089296847500131794210622178328668889551231522160 (by decide +kernel)

def witness352 : List (Row 7) := [(1,![3786,4478,2458,6622,7025,3382,542]), (1,![1182,6659,-6342,-1689,-2174,-7136,6053]), (1,![1271,5318,-1101,7296,1840,-6114,6528]), (1,![9090,-2698,7245,143,-6519,472,4517])]

theorem check352_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,23,140,144,159,174,273,292,293,300,302]) witness352 := by
  decide +kernel

def rows352_0 : PaidTree.Certified ledger witness352 :=
  PaidTree.certify check352_0

def face352 : Ticket ledger :=
  PaidTree.finishCover rows352_0 10209051412197200910679195156516234352664851295312300094349431588672084245558716371967160688 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness355 : List (Row 7) := [(1,![5866,-4327,8630,2839,-5823,1353,3422]), (1,![-6172,-6899,-492,-3552,-1805,174,-5103]), (1,![-2712,-3934,2668,1909,6036,8310,-7590]), (1,![4483,-4261,4258,-8697,-5135,5389,-2147])]

theorem check355_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,7,8,11,13,23,154,265,269,270]) witness355 := by
  decide +kernel

def rows355_0 : PaidTree.Certified ledger witness355 :=
  PaidTree.certify check355_0

def face355 : Ticket ledger :=
  PaidTree.finishCover rows355_0 2904991934785788710786548871897962255058800458586948567554487378782446778539059696 (by decide +kernel)

def witness356 : List (Row 7) := [(1,![-465,7402,-4911,2593,-13,-7349,5289]), (1,![2606,-6166,5368,-4085,-2258,6525,-3409]), (1,![-2530,-2016,2641,8344,3258,-796,536]), (1,![-9303,-1759,-6329,2632,9179,1654,-7751])]

theorem check356_0 :
    Thirteen.Loss.Test (select ledger ![3,4,5,6,7,8,11,13,23,154,269,270]) witness356 := by
  decide +kernel

def rows356_0 : PaidTree.Certified ledger witness356 :=
  PaidTree.certify check356_0

def face356 : Ticket ledger :=
  PaidTree.finishCover rows356_0 2845706385096282818729680527573514046237926226438140598766285095770395256163412472 (by decide +kernel)

def witness376 : List (Row 7) := [(1,![2827,-444,-830,-4415,-9231,-4204,4610]), (1,![2502,-5948,5611,-4209,-1313,8911,-6825]), (1,![-8477,-1663,-6655,-6948,-671,-1186,-5564]), (1,![-3721,-7850,4847,3804,-3545,-1217,-1077])]

theorem check376_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,16,40,111,238,262,265,266,282,297,308,311]) witness376 := by
  decide +kernel

def rows376_0 : PaidTree.Certified ledger witness376 :=
  PaidTree.certify check376_0

def face376 : Ticket ledger :=
  PaidTree.finishCover rows376_0 4693585526742558589769420123162978392285199964152903681309979689901024755560572657861077832048 (by decide +kernel)

def witness381 : List (Row 7) := [(1,![7354,1677,3239,1806,-6537,-4805,8589]), (1,![547,9153,-3605,6185,6607,-3869,4778]), (1,![5675,-1682,8648,6375,3326,6497,-74]), (1,![-3657,-3246,1300,4219,-1588,-4439,1835])]

theorem check381_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,13,14,103,111,141,156,262,265,282,297,304,317]) witness381 := by
  decide +kernel

def rows381_0 : PaidTree.Certified ledger witness381 :=
  PaidTree.certify check381_0

def face381 : Ticket ledger :=
  PaidTree.finishCover rows381_0 267031226703002896152665108935726027152366460853325356945067768091500698550811959503036449060208 (by decide +kernel)

def witness366 : List (Row 7) := [(1,![5306,-4032,3081,-6503,-6745,3202,-811]), (1,![2756,4306,-2816,656,-5542,-9146,8792]), (1,![4954,7652,-219,4227,4853,181,3709]), (1,![6298,-2571,9082,6275,-450,2453,2873])]

theorem check366_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,12,13,103,124,140,142,143,149,275,299,310,320]) witness366 := by
  decide +kernel

def rows366_0 : PaidTree.Certified ledger witness366 :=
  PaidTree.certify check366_0

def face366 : Ticket ledger :=
  PaidTree.finishCover rows366_0 2138073979278725471793285782810793755713289986691796828592761807516768003656600546636659666466160 (by decide +kernel)

def witness384 : List (Row 7) := [(1,![4213,2312,2892,1866,5121,7154,-1795]), (1,![5272,1574,-57,-8120,-4520,1516,1309]), (1,![-4049,-8151,2266,-4808,336,6639,-9000]), (1,![-6166,5069,-9298,-2724,7293,-1552,-3745])]

theorem check384_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,11,13,14,39,49,101,102,154,236,265,273,295,304]) witness384 := by
  decide +kernel

def rows384_0 : PaidTree.Certified ledger witness384 :=
  PaidTree.certify check384_0

def face384 : Ticket ledger :=
  PaidTree.finishCover rows384_0 32656233010848616340804462142476657156338498469554113670788858003671315011379727871177156978 (by decide +kernel)

def witness369 : List (Row 7) := [(1,![1612,6427,-6337,-6932,-1217,-3298,2942]), (1,![5314,4699,1636,6611,-2262,-5034,9298]), (1,![3100,5134,-955,-490,7421,5709,-1995]), (1,![-7714,3196,-7498,2822,6187,-5582,-929])]

theorem check369_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,16,18,24,39,48,265,304]) witness369 := by
  decide +kernel

def rows369_0 : PaidTree.Certified ledger witness369 :=
  PaidTree.certify check369_0

def face369 : Ticket ledger :=
  PaidTree.finishCover rows369_0 32592575621411062929984636906606918921147942507475854242327055158458303079225720846059635058 (by decide +kernel)

def witness370 : List (Row 7) := [(1,![1180,-4304,5859,6510,-4844,-2994,4136]), (1,![3859,-4959,7667,37,843,9412,-4687]), (1,![-2112,-6702,1033,-7160,-6128,1211,-3894]), (1,![8900,3454,2404,-2514,-6184,-975,6763])]

theorem check370_0 :
    Thirteen.Loss.Test (select ledger ![1,4,5,6,8,13,24,39,49,101,236,265,273,304]) witness370 := by
  decide +kernel

def rows370_0 : PaidTree.Certified ledger witness370 :=
  PaidTree.certify check370_0

def face370 : Ticket ledger :=
  PaidTree.finishCover rows370_0 32592575636588163650608573214713864088805640059416090079661115447094014171652595430188917106 (by decide +kernel)

def witness372 : List (Row 7) := [(1,![4347,6558,834,5600,8281,1989,2558]), (1,![-8715,-207,-4813,1491,3756,-3896,-2281]), (1,![875,6908,-6299,-1205,-2898,-8216,7419]), (1,![-2085,3032,-6036,-8058,2981,3649,-5759])]

theorem check372_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,18,41,50,60,265,306]) witness372 := by
  decide +kernel

def rows372_0 : PaidTree.Certified ledger witness372 :=
  PaidTree.certify check372_0

def face372 : Ticket ledger :=
  PaidTree.finishCover rows372_0 130370302485466395070870029950257070651618425403440794272861796727468605469019650321650299248 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness374 : List (Row 7) := [(1,![755,-5804,5882,-1628,2700,9905,-8052]), (1,![122,-5812,1310,-7125,-8907,-99,-1204]), (1,![-7352,1558,-7839,-5387,3523,-398,-5130]), (1,![-6732,-5484,1481,4186,965,-1299,-2714])]

theorem check374_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,13,40,60,111,238,265,282,307]) witness374 := by
  decide +kernel

def rows374_0 : PaidTree.Certified ledger witness374 :=
  PaidTree.certify check374_0

def face374 : Ticket ledger :=
  PaidTree.finishCover rows374_0 260740612741549073495408549452499496335383853542873800151092337616046819762833880137290752368 (by decide +kernel)

def witness375 : List (Row 7) := [(1,![9387,1886,5120,2805,-3928,-473,6940]), (1,![560,-4254,7321,7684,3243,3503,-1295]), (1,![3141,6013,-1042,1178,8229,4873,-1546]), (1,![-1289,6493,-4367,5627,2509,-7982,6909])]

theorem check375_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,60,111,238,243,265,282,307,315]) witness375 := by
  decide +kernel

def rows375_0 : PaidTree.Certified ledger witness375 :=
  PaidTree.certify check375_0

def face375 : Ticket ledger :=
  PaidTree.finishCover rows375_0 67010335485269989148353971643769230152306566557194216209122762453235418202072823916865685303664 (by decide +kernel)

def witness377 : List (Row 7) := [(1,![5562,-1287,2700,-5778,-3045,5734,-2134]), (1,![951,6067,-2334,1641,9343,4066,-2188]), (1,![7113,6463,429,4450,-1279,-4836,9501]), (1,![4187,-4442,9329,6639,1328,5212,-584])]

theorem check377_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,111,238,265,266,282,305,307,308,311]) witness377 := by
  decide +kernel

def rows377_0 : PaidTree.Certified ledger witness377 :=
  PaidTree.certify check377_0

def face377 : Ticket ledger :=
  PaidTree.finishCover rows377_0 5019256653459027142117876689360920617240262917564142630101414043245457940574859606222339838320 (by decide +kernel)

def witness378 : List (Row 7) := [(1,![3812,-2822,982,-8235,-6525,3571,-2216]), (1,![-1435,-2290,-648,38,-7548,-6977,4892]), (1,![9129,3129,5185,5113,-635,-181,6632]), (1,![-207,-8773,8467,2450,-102,6205,-5209])]

theorem check378_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,40,124,140,239,282,313]) witness378 := by
  decide +kernel

def rows378_0 : PaidTree.Certified ledger witness378 :=
  PaidTree.certify check378_0

def face378 : Ticket ledger :=
  PaidTree.finishCover rows378_0 16687398725902785587614906786659862714792496356231349974495576944163284056044785195562462884208 (by decide +kernel)

def witness379 : List (Row 7) := [(1,![1399,-2897,4201,-414,4399,9821,-6317]), (1,![-6645,-6874,-2678,-7330,-2402,1080,-7076]), (1,![2342,4581,-4411,-6532,-412,380,17]), (1,![-6954,4830,-7462,1840,8641,-1482,-3160])]

theorem check379_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,14,111,141,243,246,265,275,282,304]) witness379 := by
  decide +kernel

def rows379_0 : PaidTree.Certified ledger witness379 :=
  PaidTree.certify check379_0

def face379 : Ticket ledger :=
  PaidTree.finishCover rows379_0 32592583452795034842167942714731402533455954963171344903995753256193604202537331341228262768 (by decide +kernel)

def witness382 : List (Row 7) := [(1,![3552,-498,4895,6322,-1139,-2632,5063]), (1,![9,-8706,7857,-858,1173,9261,-8072]), (1,![5585,4630,2977,5172,5583,2626,1783]), (1,![7493,-1573,2323,-5701,-8132,613,2447])]

theorem check382_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,12,13,119,126,144,273,310,318]) witness382 := by
  decide +kernel

def rows382_0 : PaidTree.Certified ledger witness382 :=
  PaidTree.certify check382_0

def face382 : Ticket ledger :=
  PaidTree.finishCover rows382_0 536082683820009211451814828435685790183739892965735277311672838352054866290089447686350074556784 (by decide +kernel)

def witness386 : List (Row 7) := [(1,![3043,4504,-2693,-2624,-9599,-5279,5894]), (1,![-2342,-5150,-457,-5398,-2179,5527,-7382]), (1,![7048,-4502,9596,5562,-330,3854,3243]), (1,![-5962,-5735,642,5744,1723,-5166,452])]

theorem check386_0 :
    Thirteen.Loss.Test (select ledger ![0,4,5,6,7,8,10,17,31,323,326,327]) witness386 := by
  decide +kernel

def rows386_0 : PaidTree.Certified ledger witness386 :=
  PaidTree.certify check386_0

def face386 : Ticket ledger :=
  PaidTree.finishCover rows386_0 427197407184182016479004341233910422920540904471330553989408321564443945156128110004592419534931441 (by decide +kernel)

def witness387 : List (Row 7) := [(1,![5046,8275,-4475,-6512,-8632,-1392,3468]), (1,![3753,-5214,5923,-1835,1172,9165,-5495]), (1,![4440,-462,6170,7057,-1169,-2355,7350]), (1,![-6380,-2023,-2604,2094,4766,-2910,-1926])]

theorem check387_0 :
    Thirteen.Loss.Test (select ledger ![0,3,4,5,6,8,10,19,31,323,326,327]) witness387 := by
  decide +kernel

def rows387_0 : PaidTree.Certified ledger witness387 :=
  PaidTree.certify check387_0

def face387 : Ticket ledger :=
  PaidTree.finishCover rows387_0 427197407184182016479004341233910422920540904471330553989408321564443945156128110004592419535324537 (by decide +kernel)

def witness389 : List (Row 7) := [(1,![2548,9659,-5813,-4601,-8470,-5490,5309]), (1,![-1585,2157,-5044,-7782,-1019,3936,-6294]), (1,![7229,1384,5326,1814,-4217,1172,5447]), (1,![6221,314,3515,-3867,-3065,7277,-1579])]

theorem check389_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,10,31,34,321,323,325,326,327,335,484,485,486]) witness389 := by
  decide +kernel

def rows389_0 : PaidTree.Certified ledger witness389 :=
  PaidTree.certify check389_0

def face389 : Ticket ledger :=
  PaidTree.finishCover rows389_0 349635837635391129914738889736834626243842992048968613055687454017242141094821308339592738189925355483692883426946437154502872707938082766712735229 (by decide +kernel)

def witness390 : List (Row 7) := [(1,![568,6896,-474,4330,-2524,-8237,8400]), (1,![-6179,-3979,893,6497,6482,-2732,90]), (1,![2492,-5890,8467,6187,4492,4915,747]), (1,![7432,1372,5221,854,-5603,704,5370])]

theorem check390_0 :
    Thirteen.Loss.Test (select ledger ![0,2,3,4,5,6,7,8,10,34,321,322,327]) witness390 := by
  decide +kernel

def rows390_0 : PaidTree.Certified ledger witness390 :=
  PaidTree.certify check390_0

def face390 : Ticket ledger :=
  PaidTree.finishCover rows390_0 286222262813401951040932908626719983356762405995791471172903575448177443254605833703076936829371901 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def witness391 : List (Row 7) := [(1,![5024,2339,6139,6344,-1048,-6956,9482]), (1,![7903,4922,-4050,-7635,-8355,-2579,3020]), (1,![836,1448,1201,1175,3054,4105,-812]), (1,![3402,-8256,6665,-205,-4442,5298,-529])]

theorem check391_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,10,12,17,19,32,34,322,327,343,488,489,516,537]) witness391 := by
  decide +kernel

def rows391_0 : PaidTree.Certified ledger witness391 :=
  PaidTree.certify check391_0

def face391 : Ticket ledger :=
  PaidTree.finishCover rows391_0 449891593979248914865494086635031858247180232651767607711761085775898428623162850908538523788979961072068961013053036788997944073400383754698891977405205521765620 (by decide +kernel)

def witness392 : List (Row 7) := [(1,![-8618,7761,-8161,-681,3818,-4876,-1841]), (1,![1391,2684,314,3239,-4438,-8700,9160]), (1,![651,781,-5727,-9156,-7706,-663,-2224]), (1,![-4831,-5649,677,2273,2511,237,-2780])]

theorem check392_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,7,8,10,12,17,32,58,325,330]) witness392 := by
  decide +kernel

def rows392_0 : PaidTree.Certified ledger witness392 :=
  PaidTree.certify check392_0

def face392 : Ticket ledger :=
  PaidTree.finishCover rows392_0 2255602309932481047009142921715047033020455975608625325064075937860264030424356421112478344251839924 (by decide +kernel)

def witness393 : List (Row 7) := [(1,![-8599,-4013,-2362,1876,-569,-5242,-881]), (1,![820,3536,-5093,-3630,-8006,-7385,5837]), (1,![2897,6219,1232,7602,4805,-4211,7389]), (1,![4118,-5716,8181,5046,-3529,452,3242])]

theorem check393_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,10,12,17,61,325,334,335]) witness393 := by
  decide +kernel

def rows393_0 : PaidTree.Certified ledger witness393 :=
  PaidTree.certify check393_0

def face393 : Ticket ledger :=
  PaidTree.finishCover rows393_0 105056386374734041492516747596243251204619419227589609837075294439128054992795024814635210293102384500 (by decide +kernel)

def witness394 : List (Row 7) := [(1,![-7018,-788,-6437,-2285,-4787,-7372,487]), (1,![-6732,-2165,-638,3660,8764,118,-3870]), (1,![-533,-8209,7607,6442,-281,737,474]), (1,![-2259,-5222,-501,-6312,-400,6712,-9193])]

theorem check394_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,10,17,58,61,325,334,335]) witness394 := by
  decide +kernel

def rows394_0 : PaidTree.Certified ledger witness394 :=
  PaidTree.certify check394_0

def face394 : Ticket ledger :=
  PaidTree.finishCover rows394_0 105056386374734041492516747596243251204619419227589609837075294439128054992795024814923440669254092148 (by decide +kernel)

def witness395 : List (Row 7) := [(1,![4362,8205,-2380,-2427,2029,1684,1610]), (1,![-6349,-5088,-4952,-4082,-9295,-7461,-1398]), (1,![2259,2346,-741,-3296,2494,5960,-3513]), (1,![-5960,1120,-8320,-8157,1795,2437,-9114])]

theorem check395_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,7,8,10,12,17,325,330,334]) witness395 := by
  decide +kernel

def rows395_0 : PaidTree.Certified ledger witness395 :=
  PaidTree.certify check395_0

def face395 : Ticket ledger :=
  PaidTree.finishCover rows395_0 37251613906460671836969178555596988878671166869900024307876405640419512017614371192400458796174022132 (by decide +kernel)

def witness399 : List (Row 7) := [(1,![5068,2740,3032,5475,-5152,-5381,9750]), (1,![171,-3697,547,-3319,-7984,-108,-862]), (1,![7850,5703,-228,-6106,-2902,4934,855]), (1,![3553,-6802,9509,4657,1119,6830,-1852])]

theorem check399_0 :
    Thirteen.Loss.Test (select ledger ![4,5,6,8,10,17,25,32,34,39,58,153,154,322,330,334,344]) witness399 := by
  decide +kernel

def rows399_0 : PaidTree.Certified ledger witness399 :=
  PaidTree.certify check399_0

def face399 : Ticket ledger :=
  PaidTree.finishCover rows399_0 35873107681114322255273738607042932691365790246897666596464397448521013465893266502618115822424055481712 (by decide +kernel)

def witness400 : List (Row 7) := [(1,![9869,313,4988,722,-2523,824,3609]), (1,![-891,7848,-4474,4515,2299,-6782,6316]), (1,![-322,3699,1588,7678,6059,-2244,2830]), (1,![1287,4959,-7249,-4483,-7183,-6947,6248])]

theorem check400_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,12,13,32,36,361,362]) witness400 := by
  decide +kernel

def rows400_0 : PaidTree.Certified ledger witness400 :=
  PaidTree.certify check400_0

def face400 : Ticket ledger :=
  PaidTree.finishCover rows400_0 14091255496642999367336883580736022164254095293449919224243745829193254150687650660782193990308612291206066556 (by decide +kernel)

def witness409 : List (Row 7) := [(1,![-7771,-6650,1084,-493,1697,2856,-6440]), (1,![3625,-6776,5657,-4860,-1283,8975,-7245]), (1,![3820,-2346,-219,-4965,-8582,-1743,2442]), (1,![3440,-2080,8169,7173,4667,2866,183])]

theorem check409_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,12,13,32,36,106,356,357,358,360,361,362,369,371,372]) witness409 := by
  decide +kernel

def rows409_0 : PaidTree.Certified ledger witness409 :=
  PaidTree.certify check409_0

def face409 : Ticket ledger :=
  PaidTree.finishCover rows409_0 15649366716402014349464810864168447948353649684491282688466114183119154075787123781122280209156188900471378817396 (by decide +kernel)

def witness402 : List (Row 7) := [(1,![-2811,3260,-8668,-5297,-3144,-3268,-659]), (1,![8210,-1578,3056,-8375,-6533,6637,-3173]), (1,![1474,1313,-483,-1069,-1744,-441,1105]), (1,![-4741,-9226,3905,784,6660,6711,-9393])]

theorem check402_0 :
    Thirteen.Loss.Test (select ledger ![2,3,4,5,6,8,10,13,32,36,106,325,327,336,337,343,351,352,353,354]) witness402 := by
  decide +kernel

def rows402_0 : PaidTree.Certified ledger witness402 :=
  PaidTree.certify check402_0


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

theorem check402_1 :
    Thirteen.Loss.Test (select ledger ![355,356,357,358,360,361,362,363,364,365,366,368,369,371,372,398,399,400,402,488]) witness402 := by
  decide +kernel

def rows402_1 : PaidTree.Certified ledger witness402 :=
  PaidTree.certify check402_1

theorem check402_2 :
    Thirteen.Loss.Test (select ledger ![490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509]) witness402 := by
  decide +kernel

def rows402_2 : PaidTree.Certified ledger witness402 :=
  PaidTree.certify check402_2

theorem check402_3 :
    Thirteen.Loss.Test (select ledger ![510,511,512,518,519,520,521,524]) witness402 := by
  decide +kernel

def rows402_3 : PaidTree.Certified ledger witness402 :=
  PaidTree.certify check402_3

def face402 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows402_0 rows402_1) (PaidTree.union rows402_2 rows402_3)) 67816692507252153243002736407224103055157417413273687664258030039593662955524512697682695768021542084826140581813495180484339176606338252716904143099986453884 (by decide +kernel)

def witness418 : List (Row 7) := [(1,![6726,-2985,5836,582,-3137,1765,2616]), (1,![-2916,1663,-7822,-6097,-3351,-3255,-1588]), (1,![2048,7616,-2159,2029,-3819,-9064,9438]), (1,![6482,-5503,250,-7638,-8019,2025,-1236])]

theorem check418_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,8,10,12,13,32,36,106,119,281,322,325,327,328,331,337,343,353]) witness418 := by
  decide +kernel

def rows418_0 : PaidTree.Certified ledger witness418 :=
  PaidTree.certify check418_0

theorem check418_1 :
    Thirteen.Loss.Test (select ledger ![356,357,363,364,365,366,367,368,373,377,379,383,390,393,398,399,400,401,402,403]) witness418 := by
  decide +kernel

def rows418_1 : PaidTree.Certified ledger witness418 :=
  PaidTree.certify check418_1

theorem check418_2 :
    Thirteen.Loss.Test (select ledger ![405,406,411,413,418,419,422,452,453,495,496,498,501,502,503,504,505,506,510,511]) witness418 := by
  decide +kernel

def rows418_2 : PaidTree.Certified ledger witness418 :=
  PaidTree.certify check418_2

theorem check418_3 :
    Thirteen.Loss.Test (select ledger ![512,524,530]) witness418 := by
  decide +kernel

def rows418_3 : PaidTree.Certified ledger witness418 :=
  PaidTree.certify check418_3

def face418 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union (PaidTree.union rows418_0 rows418_1) (PaidTree.union rows418_2 rows418_3)) 3569718660504239067713721947803786169139312875757885653461195232955941113310500905984623509411763482842401716640021038641289647402667071709107699915781232932148 (by decide +kernel)

def witness443 : List (Row 7) := [(1,![-396,2671,4259,9219,9212,1853,290]), (1,![-5365,5650,-7955,-1439,3078,-2941,-477]), (1,![7920,2484,2934,-350,-628,2503,1954]), (1,![-2881,-7398,3151,-3573,2286,9034,-9789])]

theorem check443_0 :
    Thirteen.Loss.Test (select ledger ![2,4,5,6,8,10,12,13,36,119,325,327,337,356,357,359,362,365,366,369]) witness443 := by
  decide +kernel

def rows443_0 : PaidTree.Certified ledger witness443 :=
  PaidTree.certify check443_0

theorem check443_1 :
    Thirteen.Loss.Test (select ledger ![399,400,402,498,503,504,505,506,511]) witness443 := by
  decide +kernel

def rows443_1 : PaidTree.Certified ledger witness443 :=
  PaidTree.certify check443_1

def face443 : Ticket ledger :=
  PaidTree.finishCover (PaidTree.union rows443_0 rows443_1) 7097529185570809609656098560146456064168065033252802300905389035948765995666714668636135734120453324185924571816633940311992113466247570888564360655943028 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3011.LastBranch
