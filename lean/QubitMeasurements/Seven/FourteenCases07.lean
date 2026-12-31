import QubitMeasurements.Seven.FourteenCases06

/-!
# Fourteen contacts, records 121 through 140
-/

namespace QubitSettings.Seven.Census.Fourteen

-- Key 844446942020789
def recipe120 : Recipe 8 where
  seeds := ![seed005, seed012, seed033, seed037, seed074, seed075, seed089, seed105]
  separators := 264023355437945346957481923071467022645945529954596315949668985547815566745361563561957856136035773775449583788560
  tree := fork 0 [(17, fork 1 [(52, fork 2 [(25, fork 3 [(5, fork 4 [(36, fork 5 [(28, fork 6 [(27, fork 7 [(63, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked120 : recipe120.Good 0 2704453 := by decide +kernel

-- Key 844498112367707
def recipe121 : Recipe 8 where
  seeds := ![seed006, seed009, seed017, seed020, seed032, seed033, seed043, seed075]
  separators := 87969548246231271310002173464833841862780449477750325272670444032159066531298539705585996126710612998064390029840
  tree := fork 0 [(23, fork 1 [(40, fork 2 [(43, fork 3 [(5, fork 4 [(42, fork 5 [(50, fork 6 [(39, fork 7 [(0, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked121 : recipe121.Good 1 889377 := by decide +kernel

-- Key 844536599305499
def recipe122 : Recipe 9 where
  seeds := ![seed001, seed002, seed005, seed006, seed012, seed027, seed037, seed074, seed075]
  separators := 1564746270843125691295422221657517131883335609985249188359548471865012462043232003935586190474444644168970665802553067650859890522878695899726930
  tree := fork 0 [(33, fork 2 [(47, fork 4 [(11, fork 5 [(7, fork 6 [(61, fork 1 [(25, fork 7 [(38, fork 8 [(24, leaf)])]), (38, fork 3 [(25, fork 8 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked122 : recipe122.Good 0 541929 := by decide +kernel

-- Key 845524451021253
def recipe123 : Recipe 8 where
  seeds := ![seed004, seed005, seed013, seed017, seed020, seed032, seed033, seed075]
  separators := 89143966393201421361080022809189060161189319463028555376157604179459166522580818739318514629176870182369740490000
  tree := fork 0 [(39, fork 1 [(23, fork 2 [(15, fork 3 [(59, fork 4 [(60, fork 5 [(49, fork 6 [(50, fork 7 [(30, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked123 : recipe123.Good 1 857617 := by decide +kernel

-- Key 1126064459100183
def recipe124 : Recipe 8 where
  seeds := ![seed005, seed006, seed009, seed012, seed020, seed033, seed035, seed075]
  separators := 87941512590821226758873506983847643151743014595476538085566904200262715343578984502380116312255416293272680695312
  tree := fork 0 [(46, fork 1 [(31, fork 2 [(56, fork 3 [(55, fork 4 [(36, fork 5 [(38, fork 6 [(33, fork 7 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked124 : recipe124.Good 1 640161 := by decide +kernel

-- Key 1126509809250599
def recipe125 : Recipe 9 where
  seeds := ![seed005, seed017, seed020, seed032, seed033, seed049, seed073, seed075, seed077]
  separators := 428363350558701591213710741197054697729476992662123147014555324357693460030106641421474458472656432044662234617170886997687912266611178462527760
  tree := fork 0 [(40, fork 5 [(3, fork 7 [(8, fork 1 [(9, fork 2 [(13, fork 3 [(34, fork 6 [(50, fork 8 [(59, leaf)])])])]), (59, fork 2 [(5, fork 3 [(49, fork 4 [(9, fork 6 [(48, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked125 : recipe125.Good 1 859141 := by decide +kernel

-- Key 1128126596055811
def recipe126 : Recipe 8 where
  seeds := ![seed002, seed005, seed006, seed009, seed012, seed020, seed032, seed049]
  separators := 1289650794280976828049449823249253306366845342082427876439388750922995091283707242532681864960356306030730152051729
  tree := fork 0 [(32, fork 1 [(47, fork 2 [(30, fork 3 [(56, fork 4 [(55, fork 5 [(5, fork 6 [(49, fork 7 [(3, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked126 : recipe126.Good 2 627812 := by decide +kernel

-- Key 1128876369838595
def recipe127 : Recipe 8 where
  seeds := ![seed005, seed012, seed013, seed017, seed020, seed060, seed075, seed080]
  separators := 257413009672362387743458941779683857451521717473494287927730243013530313373766385182827916356990153186279479607824
  tree := fork 0 [(19, fork 1 [(55, fork 2 [(15, fork 3 [(27, fork 4 [(37, fork 5 [(48, fork 6 [(26, fork 7 [(34, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked127 : recipe127.Good 2 822545 := by decide +kernel

-- Key 1134696001780251
def recipe128 : Recipe 10 where
  seeds := ![seed002, seed006, seed012, seed020, seed027, seed033, seed049, seed074, seed075, seed091]
  separators := 8233911483035190750202864261966575506792823942662401457438237384341613226398259707100879767625890644537191760633173629123832371175992030406864115392952256242303865741304623301649
  tree := fork 2 [(8, fork 0 [(46, fork 1 [(24, fork 3 [(12, fork 4 [(55, fork 5 [(9, fork 6 [(11, fork 9 [(14, leaf)])])])])])])]), (9, fork 3 [(13, fork 4 [(55, fork 6 [(11, fork 9 [(57, fork 0 [(25, fork 7 [(46, fork 8 [(24, leaf)])]), (46, fork 1 [(25, fork 8 [(8, leaf)])])])])])])]), (11, fork 3 [(60, fork 4 [(55, fork 5 [(9, fork 9 [(3, fork 0 [(27, fork 7 [(46, fork 8 [(24, leaf)])]), (46, fork 1 [(27, fork 8 [(8, leaf)])])])])])])]), (55, fork 3 [(5, fork 5 [(9, fork 6 [(11, fork 9 [(7, fork 0 [(31, fork 7 [(46, fork 8 [(24, leaf)])]), (46, fork 1 [(31, fork 8 [(8, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked128 : recipe128.Good 1 606317 := by decide +kernel

-- Key 1134696001780505
def recipe129 : Recipe 10 where
  seeds := ![seed002, seed006, seed011, seed012, seed033, seed034, seed037, seed038, seed074, seed075]
  separators := 32498508095277884553567893432974631077251861831283121926123368162649240448521527928013699451114669739992818659685540875871076844476631103116339069902473773156879715884744285651985
  tree := fork 2 [(37, fork 3 [(55, fork 4 [(45, fork 5 [(39, fork 7 [(58, fork 0 [(19, fork 8 [(44, fork 9 [(30, leaf)])]), (44, fork 1 [(19, fork 9 [(14, leaf)])])])])])])]), (39, fork 3 [(55, fork 4 [(57, fork 6 [(37, fork 7 [(35, fork 0 [(19, fork 8 [(44, fork 9 [(30, leaf)])]), (44, fork 1 [(19, fork 9 [(14, leaf)])])])])])])]), (55, fork 4 [(41, fork 5 [(39, fork 6 [(37, fork 7 [(43, fork 0 [(19, fork 8 [(44, fork 9 [(30, leaf)])]), (44, fork 1 [(19, fork 9 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked129 : recipe129.Good 0 607073 := by decide +kernel

-- Key 1134713181125401
def recipe130 : Recipe 9 where
  seeds := ![seed004, seed005, seed011, seed012, seed033, seed035, seed073, seed075, seed098]
  separators := 99103152215252738304365749759695222236758455960621673790889917613981072272628573508984295670627533821644865290812133544199030125610549886616848
  tree := fork 4 [(34, fork 5 [(33, fork 6 [(48, fork 7 [(14, fork 8 [(5, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(42, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked130 : recipe130.Good 1 85635 := by decide +kernel

-- Key 1134757206622247
def recipe131 : Recipe 9 where
  seeds := ![seed005, seed009, seed017, seed020, seed033, seed062, seed075, seed078, seed080]
  separators := 947201634754307737405581303873385529578411984418579282958069517101427582888496589748820601644895484557559577446184903494827355148311936675889680
  tree := fork 1 [(56, fork 2 [(11, fork 0 [(42, fork 3 [(53, fork 4 [(34, fork 5 [(35, fork 6 [(10, fork 7 [(27, leaf)])])])])])]), (27, fork 0 [(19, fork 3 [(37, fork 4 [(50, fork 5 [(51, fork 6 [(26, fork 8 [(11, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked131 : recipe131.Good 1 894209 := by decide +kernel

-- Key 1143492094802459
def recipe132 : Recipe 9 where
  seeds := ![seed005, seed013, seed017, seed020, seed032, seed049, seed075, seed081, seed092]
  separators := 256310375909942667834521419899916399363612785805516497930416348442758447120317875724272577799391414077984146793570359880712231788774944419103248
  tree := fork 6 [(24, fork 0 [(17, fork 1 [(47, fork 2 [(25, fork 3 [(29, fork 5 [(19, fork 7 [(23, fork 8 [(49, leaf)])])])])])]), (19, fork 1 [(47, fork 2 [(27, fork 3 [(60, fork 4 [(17, fork 7 [(23, fork 8 [(3, leaf)])])])])])]), (23, fork 1 [(47, fork 2 [(59, fork 3 [(5, fork 4 [(17, fork 5 [(19, fork 8 [(7, leaf)])])])])])]), (47, fork 2 [(9, fork 3 [(13, fork 4 [(17, fork 5 [(19, fork 7 [(23, fork 8 [(15, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked132 : recipe132.Good 2 791581 := by decide +kernel

-- Key 1213951033880595
def recipe133 : Recipe 8 where
  seeds := ![seed005, seed006, seed009, seed017, seed020, seed033, seed035, seed075]
  separators := 87941512590821226758352025773906012860984864702181319490087326090788417622815113220295238404034012135571531531792
  tree := fork 0 [(46, fork 1 [(31, fork 2 [(56, fork 3 [(59, fork 4 [(53, fork 5 [(34, fork 6 [(33, fork 7 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked133 : recipe133.Good 1 885921 := by decide +kernel

-- Key 1407976195764647
def recipe134 : Recipe 8 where
  seeds := ![seed005, seed013, seed017, seed020, seed033, seed074, seed075, seed080]
  separators := 255039006603093304434036204488422396402777414691635712718537597759455638024586431186111814831756228339432315437584
  tree := fork 0 [(19, fork 1 [(15, fork 2 [(27, fork 3 [(37, fork 4 [(50, fork 5 [(32, fork 6 [(26, fork 7 [(35, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked134 : recipe134.Good 1 853329 := by decide +kernel

-- Key 2251815128797203
def recipe135 : Recipe 9 where
  seeds := ![seed002, seed006, seed011, seed012, seed033, seed037, seed074, seed075, seed089]
  separators := 198219110815429127158508970010397852514403095518101884260738421582693285719595126238361008723172389766484274248911854859806182964785554598691857
  tree := fork 2 [(39, fork 3 [(43, fork 4 [(57, fork 5 [(5, fork 8 [(3, fork 0 [(31, fork 6 [(46, fork 7 [(28, leaf)])]), (46, fork 1 [(31, fork 7 [(12, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked135 : recipe135.Good 0 606821 := by decide +kernel

-- Key 2287645628370963
def recipe136 : Recipe 8 where
  seeds := ![seed005, seed017, seed020, seed033, seed074, seed075, seed080, seed081]
  separators := 78178623296072429447562331731135546112153424795506999924783300284784924648988943681204818822374026767202760802576
  tree := fork 0 [(19, fork 1 [(27, fork 2 [(37, fork 3 [(50, fork 4 [(32, fork 5 [(26, fork 6 [(35, fork 7 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked136 : recipe136.Good 1 853321 := by decide +kernel

-- Key 2421133195154179
def recipe137 : Recipe 9 where
  seeds := ![seed004, seed005, seed011, seed012, seed033, seed073, seed075, seed098, seed104]
  separators := 198206677287414183823361398143339345162204632129571042602194615566933837862278288004913489442308783198861974464217040147219170386128028689270032
  tree := fork 4 [(61, fork 5 [(48, fork 6 [(14, fork 7 [(5, fork 8 [(3, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(42, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked137 : recipe137.Good 1 85511 := by decide +kernel

-- Key 4506966886713691
def recipe138 : Recipe 8 where
  seeds := ![seed005, seed009, seed012, seed015, seed020, seed030, seed049, seed054]
  separators := 1489101602867702984256448862077164051836536362890733939775420311154208963068640241344399646549343419081413270471184
  tree := fork 0 [(16, fork 1 [(24, fork 2 [(55, fork 3 [(30, fork 4 [(5, fork 5 [(51, fork 6 [(26, fork 7 [(34, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked138 : recipe138.Good 2 1688644 := by decide +kernel

-- Key 4566319036170251
def recipe139 : Recipe 8 where
  seeds := ![seed005, seed009, seed013, seed017, seed020, seed033, seed035, seed075]
  separators := 87941512519149395008662004577883687844784140604947195019151906272873563774119023559270228660561303050233442238992
  tree := fork 0 [(17, fork 1 [(56, fork 2 [(15, fork 3 [(59, fork 4 [(53, fork 5 [(34, fork 6 [(33, fork 7 [(0, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked139 : recipe139.Good 1 885905 := by decide +kernel

def packets07 : List Packet :=
  [⟨844446942020789, 0, 2704453, _, recipe120, checked120⟩,
   ⟨844498112367707, 1, 889377, _, recipe121, checked121⟩,
   ⟨844536599305499, 0, 541929, _, recipe122, checked122⟩,
   ⟨845524451021253, 1, 857617, _, recipe123, checked123⟩,
   ⟨1126064459100183, 1, 640161, _, recipe124, checked124⟩,
   ⟨1126509809250599, 1, 859141, _, recipe125, checked125⟩,
   ⟨1128126596055811, 2, 627812, _, recipe126, checked126⟩,
   ⟨1128876369838595, 2, 822545, _, recipe127, checked127⟩,
   ⟨1134696001780251, 1, 606317, _, recipe128, checked128⟩,
   ⟨1134696001780505, 0, 607073, _, recipe129, checked129⟩,
   ⟨1134713181125401, 1, 85635, _, recipe130, checked130⟩,
   ⟨1134757206622247, 1, 894209, _, recipe131, checked131⟩,
   ⟨1143492094802459, 2, 791581, _, recipe132, checked132⟩,
   ⟨1213951033880595, 1, 885921, _, recipe133, checked133⟩,
   ⟨1407976195764647, 1, 853329, _, recipe134, checked134⟩,
   ⟨2251815128797203, 0, 606821, _, recipe135, checked135⟩,
   ⟨2287645628370963, 1, 853321, _, recipe136, checked136⟩,
   ⟨2421133195154179, 1, 85511, _, recipe137, checked137⟩,
   ⟨4506966886713691, 2, 1688644, _, recipe138, checked138⟩,
   ⟨4566319036170251, 1, 885905, _, recipe139, checked139⟩]

end QubitSettings.Seven.Census.Fourteen
