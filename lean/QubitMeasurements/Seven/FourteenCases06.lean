import QubitMeasurements.Seven.FourteenCases05

/-!
# Fourteen contacts, records 101 through 120
-/

namespace QubitSettings.Seven.Census.Fourteen

-- Key 283683664812817
def recipe100 : Recipe 8 where
  seeds := ![seed004, seed005, seed017, seed020, seed032, seed033, seed049, seed075]
  separators := 30251765803653353854638878924150712201613218298665451747813230796645063354133971889037058260431967418883503047952
  tree := fork 0 [(39, fork 1 [(40, fork 2 [(59, fork 3 [(5, fork 4 [(49, fork 5 [(50, fork 6 [(3, fork 7 [(30, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked100 : recipe100.Good 1 857605 := by decide +kernel

-- Key 283683731125507
def recipe101 : Recipe 8 where
  seeds := ![seed005, seed013, seed017, seed020, seed060, seed075, seed080, seed098]
  separators := 19555290131737373783785242641267868903806173147454555092744961448870912154796683645813439212329456742303014076944
  tree := fork 0 [(19, fork 1 [(15, fork 2 [(27, fork 3 [(37, fork 4 [(48, fork 5 [(26, fork 6 [(34, fork 7 [(1, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked101 : recipe101.Good 2 789779 := by decide +kernel

-- Key 284773516905945
def recipe102 : Recipe 8 where
  seeds := ![seed005, seed009, seed013, seed015, seed017, seed020, seed075, seed080]
  separators := 255737434636445804264398367123100816011522115057986499260746404886433792310460514470394753428898122807093010399760
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(62, fork 4 [(27, fork 5 [(37, fork 6 [(26, fork 7 [(35, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked102 : recipe102.Good 2 1901841 := by decide +kernel

-- Key 285877320518829
def recipe103 : Recipe 10 where
  seeds := ![seed002, seed006, seed010, seed012, seed021, seed023, seed050, seed072, seed074, seed075]
  separators := 32925384668536775721894878340751672015015271381384033988288635386353883147449628794370994522226065405580573986194725434839172010471306947538199892393823157707461590136172654396433
  tree := fork 6 [(3, fork 7 [(48, fork 0 [(29, fork 8 [(46, fork 9 [(28, fork 2 [(13, fork 3 [(55, fork 5 [(5, leaf)])]), (55, fork 4 [(13, fork 5 [(53, leaf)])])])])]), (46, fork 1 [(29, fork 9 [(14, fork 2 [(13, fork 3 [(55, fork 5 [(5, leaf)])]), (55, fork 4 [(13, fork 5 [(53, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked103 : recipe103.Good 0 157797 := by decide +kernel

-- Key 285890236900871
def recipe104 : Recipe 8 where
  seeds := ![seed004, seed005, seed006, seed020, seed032, seed033, seed049, seed075]
  separators := 30251770390650585834806346577508516725666388168043797722090832376109006832993373326040567923110479870586713621776
  tree := fork 0 [(39, fork 1 [(43, fork 2 [(31, fork 3 [(5, fork 4 [(49, fork 5 [(54, fork 6 [(11, fork 7 [(8, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked104 : recipe104.Good 1 595493 := by decide +kernel

-- Key 290288787569941
def recipe105 : Recipe 9 where
  seeds := ![seed003, seed004, seed005, seed009, seed017, seed020, seed033, seed075, seed080]
  separators := 1306763433721776377063650407929131961764468421212639330712581659040765052820871433016637841237163441733179217259567626762551070112489783903200400
  tree := fork 3 [(56, fork 6 [(50, fork 0 [(35, fork 1 [(39, fork 2 [(23, fork 4 [(59, fork 5 [(53, fork 7 [(30, leaf)])])])])]), (39, fork 2 [(19, fork 4 [(27, fork 5 [(37, fork 7 [(26, fork 8 [(35, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked105 : recipe105.Good 1 886529 := by decide +kernel

-- Key 299071458497677
def recipe106 : Recipe 10 where
  seeds := ![seed005, seed013, seed017, seed020, seed025, seed033, seed062, seed075, seed078, seed080]
  separators := 19672606970707105995610653443124274077029005727431769242316719287349786186644710304819355731454799638355795471396541936587646124796722678542503847311838345040921735379805122085392
  tree := fork 3 [(37, fork 0 [(19, fork 1 [(15, fork 2 [(27, fork 5 [(50, fork 6 [(51, fork 7 [(26, fork 9 [(53, leaf)])])])])])])]), (53, fork 5 [(34, fork 6 [(35, fork 0 [(23, fork 1 [(42, fork 2 [(27, fork 4 [(37, fork 7 [(26, leaf)])])])]), (42, fork 2 [(11, fork 4 [(15, fork 7 [(10, fork 8 [(23, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked106 : recipe106.Good 1 861457 := by decide +kernel

-- Key 316669012852979
def recipe107 : Recipe 8 where
  seeds := ![seed004, seed005, seed009, seed017, seed020, seed033, seed075, seed098]
  separators := 19624665096294971771182989728437723859731263044671269134068839258158936374158197328258146670441927616234211280144
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(56, fork 3 [(59, fork 4 [(53, fork 5 [(50, fork 6 [(30, fork 7 [(1, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked107 : recipe107.Good 1 886275 := by decide +kernel

-- Key 316673307730151
def recipe108 : Recipe 8 where
  seeds := ![seed005, seed012, seed013, seed020, seed033, seed035, seed049, seed075]
  separators := 30232977391319331439133921855946985330456120966021842891443340081192741839592472708680601413602934264927869764112
  tree := fork 0 [(17, fork 1 [(55, fork 2 [(15, fork 3 [(5, fork 4 [(38, fork 5 [(33, fork 6 [(27, fork 7 [(24, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked108 : recipe108.Good 1 607381 := by decide +kernel

-- Key 352187318881371
def recipe109 : Recipe 8 where
  seeds := ![seed005, seed009, seed013, seed017, seed020, seed033, seed035, seed036]
  separators := 1486543060097927342376441065925313406112236691063838160465052681989378712853565193202958063729229547304304587604496
  tree := fork 0 [(17, fork 1 [(24, fork 2 [(14, fork 3 [(27, fork 4 [(53, fork 5 [(34, fork 6 [(30, fork 7 [(63, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked109 : recipe109.Good 1 2983056 := by decide +kernel

-- Key 370535419168203
def recipe110 : Recipe 8 where
  seeds := ![seed005, seed009, seed015, seed017, seed020, seed060, seed075, seed080]
  separators := 257413036629930104595565420020420177541068330443200067716142137807362636364255969276351987436559468643404527714832
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(62, fork 3 [(27, fork 4 [(37, fork 5 [(48, fork 6 [(26, fork 7 [(34, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked110 : recipe110.Good 2 1903873 := by decide +kernel

-- Key 563001543512411
def recipe111 : Recipe 8 where
  seeds := ![seed005, seed009, seed013, seed017, seed020, seed075, seed080, seed098]
  separators := 19624648092152898504596835312731424084860414955377910860327546218920588369344634362512514206554112267897646645776
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(27, fork 4 [(37, fork 5 [(26, fork 6 [(35, fork 7 [(1, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked111 : recipe111.Good 2 853267 := by decide +kernel

-- Key 563817553675595
def recipe112 : Recipe 9 where
  seeds := ![seed004, seed005, seed011, seed012, seed037, seed039, seed070, seed075, seed098]
  separators := 99103152215252737963219553865876953264268438889049116112717422765250933835099882317719282264413530618779401843422853562859840693340286899750160
  tree := fork 4 [(34, fork 5 [(33, fork 6 [(56, fork 7 [(6, fork 8 [(1, fork 0 [(38, fork 1 [(46, fork 3 [(54, leaf)])]), (46, fork 2 [(38, fork 3 [(43, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked112 : recipe112.Good 0 575107 := by decide +kernel

-- Key 567375383515159
def recipe113 : Recipe 8 where
  seeds := ![seed005, seed006, seed008, seed009, seed012, seed020, seed032, seed057]
  separators := 635515921217202942254048231001290624839555368868546208435233491937269236457001435677628767445673461297329943381520
  tree := fork 0 [(47, fork 1 [(30, fork 2 [(51, fork 3 [(56, fork 4 [(54, fork 5 [(37, fork 6 [(6, fork 7 [(1, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked113 : recipe113.Good 2 644130 := by decide +kernel

-- Key 578373186356245
def recipe114 : Recipe 8 where
  seeds := ![seed005, seed009, seed017, seed020, seed033, seed035, seed075, seed098]
  separators := 19545896230175638104652304016080114281813739146642568222801899239968533434008693246864970633306095774473925968400
  tree := fork 0 [(46, fork 1 [(56, fork 2 [(59, fork 3 [(53, fork 4 [(34, fork 5 [(33, fork 6 [(14, fork 7 [(1, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked114 : recipe114.Good 1 885891 := by decide +kernel

-- Key 580610926974247
def recipe115 : Recipe 8 where
  seeds := ![seed005, seed009, seed017, seed020, seed033, seed075, seed080, seed081]
  separators := 78181116320109031835056563054260416198607091279173324191977810097984521438779369801207042767947179727603178160656
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(27, fork 3 [(37, fork 4 [(50, fork 5 [(26, fork 6 [(35, fork 7 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked115 : recipe115.Good 1 886025 := by decide +kernel

-- Key 637777143337221
def recipe116 : Recipe 9 where
  seeds := ![seed005, seed013, seed017, seed018, seed020, seed033, seed035, seed075, seed080]
  separators := 1283293523846494744315581037697956088888924018326976401110999868863367882562260538146779083488523087444652982087526859268101419282749088192283152
  tree := fork 1 [(15, fork 2 [(27, fork 0 [(17, fork 3 [(35, fork 4 [(60, fork 5 [(34, fork 6 [(19, fork 7 [(24, leaf)])])])])]), (19, fork 3 [(33, fork 4 [(37, fork 5 [(50, fork 7 [(26, fork 8 [(17, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked116 : recipe116.Good 1 853393 := by decide +kernel

-- Key 638326646444293
def recipe117 : Recipe 8 where
  seeds := ![seed005, seed012, seed033, seed037, seed074, seed075, seed089, seed091]
  separators := 78178474209696837384551956984939782407259062358713583754436823295775362852673494532140868328743605510820906672656
  tree := fork 0 [(47, fork 1 [(55, fork 2 [(25, fork 3 [(5, fork 4 [(36, fork 5 [(28, fork 6 [(27, fork 7 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked117 : recipe117.Good 0 607309 := by decide +kernel

-- Key 786447167717445
def recipe118 : Recipe 8 where
  seeds := ![seed006, seed009, seed015, seed017, seed020, seed022, seed033, seed075]
  separators := 87340301099074940421364913690445062402011026987620232635850581847980040456945818279736285459126402262889500000784
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(62, fork 3 [(59, fork 4 [(37, fork 5 [(42, fork 6 [(50, fork 7 [(10, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked118 : recipe118.Good 1 1933601 := by decide +kernel

-- Key 844442650113285
def recipe119 : Recipe 8 where
  seeds := ![seed004, seed005, seed013, seed017, seed020, seed033, seed075, seed098]
  separators := 19624647895055351845646652647281009094079207070433850371960411226242640972236626664622086145302779290291562120464
  tree := fork 0 [(39, fork 1 [(23, fork 2 [(15, fork 3 [(59, fork 4 [(60, fork 5 [(50, fork 6 [(30, fork 7 [(1, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked119 : recipe119.Good 1 853523 := by decide +kernel

def packets06 : List Packet :=
  [⟨283683664812817, 1, 857605, _, recipe100, checked100⟩,
   ⟨283683731125507, 2, 789779, _, recipe101, checked101⟩,
   ⟨284773516905945, 2, 1901841, _, recipe102, checked102⟩,
   ⟨285877320518829, 0, 157797, _, recipe103, checked103⟩,
   ⟨285890236900871, 1, 595493, _, recipe104, checked104⟩,
   ⟨290288787569941, 1, 886529, _, recipe105, checked105⟩,
   ⟨299071458497677, 1, 861457, _, recipe106, checked106⟩,
   ⟨316669012852979, 1, 886275, _, recipe107, checked107⟩,
   ⟨316673307730151, 1, 607381, _, recipe108, checked108⟩,
   ⟨352187318881371, 1, 2983056, _, recipe109, checked109⟩,
   ⟨370535419168203, 2, 1903873, _, recipe110, checked110⟩,
   ⟨563001543512411, 2, 853267, _, recipe111, checked111⟩,
   ⟨563817553675595, 0, 575107, _, recipe112, checked112⟩,
   ⟨567375383515159, 2, 644130, _, recipe113, checked113⟩,
   ⟨578373186356245, 1, 885891, _, recipe114, checked114⟩,
   ⟨580610926974247, 1, 886025, _, recipe115, checked115⟩,
   ⟨637777143337221, 1, 853393, _, recipe116, checked116⟩,
   ⟨638326646444293, 0, 607309, _, recipe117, checked117⟩,
   ⟨786447167717445, 1, 1933601, _, recipe118, checked118⟩,
   ⟨844442650113285, 1, 853523, _, recipe119, checked119⟩]

end QubitSettings.Seven.Census.Fourteen
