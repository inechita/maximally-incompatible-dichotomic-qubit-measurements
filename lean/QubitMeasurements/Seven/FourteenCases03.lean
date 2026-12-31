import QubitMeasurements.Seven.FourteenCases02

/-!
# Fourteen contacts, records 41 through 60
-/

namespace QubitSettings.Seven.Census.Fourteen

-- Key 625001663409
def recipe040 : Recipe 9 where
  seeds := ![seed004, seed005, seed011, seed012, seed037, seed042, seed070, seed075, seed098]
  separators := 99103152215252737963219553865876953264268438889049115858592896321474603812030586543388185548112279396007953597100488842439070007534949668783376
  tree := fork 4 [(50, fork 5 [(49, fork 6 [(56, fork 7 [(6, fork 8 [(1, fork 0 [(38, fork 1 [(47, fork 3 [(54, leaf)])]), (47, fork 2 [(38, fork 3 [(41, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked040 : recipe040.Good 0 579075 := by decide +kernel

-- Key 702311075083
def recipe041 : Recipe 9 where
  seeds := ![seed004, seed005, seed011, seed012, seed020, seed026, seed033, seed074, seed075]
  separators := 1567794085506659252961835845407957852758152599353658300785108065892431403421779137994781113907084731247263293542544948377294501706816701406938384
  tree := fork 4 [(60, fork 5 [(7, fork 6 [(57, fork 7 [(32, fork 8 [(30, fork 0 [(27, fork 1 [(47, fork 3 [(11, leaf)])]), (47, fork 2 [(27, fork 3 [(43, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked041 : recipe041.Good 1 607817 := by decide +kernel

-- Key 738751492395
def recipe042 : Recipe 8 where
  seeds := ![seed005, seed012, seed013, seed017, seed020, seed033, seed075, seed080]
  separators := 257713623122957440532615831201202315411072902634625152856598429888053266307296487803904650664735399811834207830544
  tree := fork 0 [(19, fork 1 [(55, fork 2 [(15, fork 3 [(27, fork 4 [(37, fork 5 [(50, fork 6 [(26, fork 7 [(35, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked042 : recipe042.Good 1 869649 := by decide +kernel

-- Key 743314829603
def recipe043 : Recipe 8 where
  seeds := ![seed005, seed009, seed015, seed017, seed020, seed033, seed049, seed054]
  separators := 1488952345991396929453083744996674226681914543542291755504035247603523149104476281759426104004045972148957037478416
  tree := fork 0 [(16, fork 1 [(24, fork 2 [(30, fork 3 [(59, fork 4 [(5, fork 5 [(50, fork 6 [(26, fork 7 [(32, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked043 : recipe043.Good 1 1934404 := by decide +kernel

-- Key 940648829187
def recipe044 : Recipe 8 where
  seeds := ![seed005, seed009, seed015, seed017, seed020, seed032, seed049, seed075]
  separators := 31426199288395519999765677602656240672736318701871469436833442743373305411192443394876643028665281536775196525072
  tree := fork 0 [(47, fork 1 [(56, fork 2 [(62, fork 3 [(59, fork 4 [(5, fork 5 [(49, fork 6 [(3, fork 7 [(0, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked044 : recipe044.Good 2 1905669 := by decide +kernel

-- Key 1113563332775
def recipe045 : Recipe 8 where
  seeds := ![seed005, seed012, seed013, seed033, seed037, seed074, seed075, seed089]
  separators := 39091826797460161016124940352373422399532840259247866977587056339546925231027782563933811120760248357932958777872
  tree := fork 0 [(17, fork 1 [(55, fork 2 [(15, fork 3 [(57, fork 4 [(5, fork 5 [(36, fork 6 [(28, fork 7 [(27, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked045 : recipe045.Good 0 607317 := by decide +kernel

-- Key 1141129744411
def recipe046 : Recipe 9 where
  seeds := ![seed004, seed005, seed017, seed032, seed033, seed073, seed075, seed096, seed098]
  separators := 879540266353703150020119453644317376269719325400554579000964218175655011886088997435240999184373543146182703440575683570199201610658056419951888
  tree := fork 0 [(39, fork 1 [(40, fork 2 [(59, fork 3 [(14, fork 4 [(61, fork 5 [(30, fork 7 [(53, fork 8 [(12, leaf)])])])]), (53, fork 4 [(61, fork 5 [(48, fork 6 [(14, fork 8 [(5, leaf)])])])]), (61, fork 5 [(50, fork 6 [(14, fork 7 [(53, fork 8 [(13, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked046 : recipe046.Good 1 335363 := by decide +kernel

-- Key 1147038335417
def recipe047 : Recipe 10 where
  seeds := ![seed004, seed005, seed011, seed012, seed026, seed037, seed042, seed075, seed098, seed101]
  separators := 9595379421362411538828466104390471198437356915043293879660898321365138319181363759484785889483394693756275587876786243161169700316304874593107396126325207299000768525205592114448
  tree := fork 5 [(50, fork 7 [(30, fork 4 [(7, fork 6 [(49, fork 8 [(1, fork 0 [(27, fork 1 [(47, fork 3 [(54, leaf)])]), (47, fork 2 [(27, fork 3 [(41, leaf)])])])])]), (54, fork 0 [(27, fork 1 [(41, fork 6 [(11, fork 8 [(9, fork 9 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked047 : recipe047.Good 0 546315 := by decide +kernel

-- Key 1155642949691
def recipe048 : Recipe 9 where
  seeds := ![seed005, seed013, seed017, seed020, seed033, seed035, seed074, seed075, seed079]
  separators := 1197168821712767195692409053030034668261882694253769435787495143150350311285499906229667434816220152301519630020044551019178505289258837067448848
  tree := fork 0 [(17, fork 1 [(15, fork 7 [(24, fork 2 [(25, fork 3 [(29, fork 5 [(50, fork 6 [(34, fork 8 [(59, leaf)])])])]), (59, fork 3 [(60, fork 4 [(25, fork 5 [(33, fork 6 [(32, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked048 : recipe048.Good 1 853201 := by decide +kernel

-- Key 1245620470247
def recipe049 : Recipe 9 where
  seeds := ![seed004, seed005, seed011, seed012, seed026, seed033, seed074, seed075, seed098]
  separators := 99103896498106417640394086307864966461323762842121344248623201213855717596172095147691079775865133589685030423746540383880395181870348136121616
  tree := fork 4 [(7, fork 5 [(61, fork 6 [(32, fork 7 [(30, fork 8 [(1, fork 0 [(27, fork 1 [(47, fork 3 [(11, leaf)])]), (47, fork 2 [(27, fork 3 [(43, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked049 : recipe049.Good 1 83531 := by decide +kernel

-- Key 1305746343335
def recipe050 : Recipe 9 where
  seeds := ![seed002, seed006, seed010, seed012, seed033, seed037, seed074, seed075, seed089]
  separators := 198219110815429127158508970010397852514403095518101884260738421582693285719595126238361008435829475854129262600804484922964552599753389768737809
  tree := fork 2 [(51, fork 3 [(52, fork 4 [(57, fork 5 [(5, fork 8 [(3, fork 0 [(31, fork 6 [(46, fork 7 [(28, leaf)])]), (46, fork 1 [(31, fork 7 [(4, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked050 : recipe050.Good 0 614501 := by decide +kernel

-- Key 1378728674277
def recipe051 : Recipe 9 where
  seeds := ![seed004, seed005, seed011, seed012, seed033, seed035, seed075, seed095, seed098]
  separators := 489321721004752286463321469743344855296440857935570719589371501837569909339533264803765193061815918575229019404043304242213115871351848078181648
  tree := fork 4 [(34, fork 5 [(33, fork 6 [(14, fork 7 [(56, fork 8 [(5, fork 0 [(36, fork 1 [(46, fork 3 [(53, leaf)])]), (46, fork 2 [(36, fork 3 [(42, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked051 : recipe051.Good 1 116355 := by decide +kernel

-- Key 1391613445095
def recipe052 : Recipe 9 where
  seeds := ![seed002, seed006, seed011, seed012, seed020, seed033, seed049, seed074, seed075]
  separators := 1563268845756292747858625731186272956386112378964424985381893162432277040278682603678878348724088332280802495106021492503409879225545996856493073
  tree := fork 2 [(39, fork 3 [(43, fork 4 [(5, fork 5 [(57, fork 6 [(3, fork 0 [(31, fork 7 [(46, fork 8 [(30, leaf)])]), (46, fork 1 [(31, fork 8 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked052 : recipe052.Good 1 606821 := by decide +kernel

-- Key 1663319146631
def recipe053 : Recipe 8 where
  seeds := ![seed004, seed005, seed017, seed020, seed033, seed073, seed075, seed098]
  separators := 19545896033078105064979859967080142151018997254933196394793005084812268260287928005022883142185697407894832563472
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(59, fork 3 [(60, fork 4 [(34, fork 5 [(48, fork 6 [(14, fork 7 [(1, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked053 : recipe053.Good 1 855555 := by decide +kernel

-- Key 2219965428311
def recipe054 : Recipe 11 where
  seeds := ![seed004, seed005, seed011, seed012, seed037, seed042, seed073, seed075, seed082, seed096, seed098]
  separators := 1554013137630199011135857402017206386819908056725443533420048875083978428018565362223622263084723679022018793866468493898773162814247317978701209951722622232100200745950766628528455613191634279417396288149910640952592
  tree := fork 4 [(13, fork 7 [(12, fork 9 [(1, fork 5 [(40, fork 0 [(44, fork 2 [(9, fork 6 [(41, fork 8 [(61, leaf)])])])]), (61, fork 6 [(50, fork 0 [(39, fork 1 [(44, fork 3 [(9, leaf)])]), (44, fork 2 [(39, fork 3 [(40, leaf)])])])])])])]), (50, fork 5 [(61, fork 7 [(30, fork 9 [(48, fork 10 [(13, fork 0 [(39, fork 1 [(44, fork 3 [(54, leaf)])]), (44, fork 2 [(39, fork 3 [(41, leaf)])])])])])])]), (61, fork 6 [(50, fork 7 [(14, fork 9 [(49, fork 10 [(13, fork 0 [(39, fork 1 [(44, fork 3 [(55, leaf)])]), (44, fork 2 [(39, fork 3 [(40, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked054 : recipe054.Good 0 548355 := by decide +kernel

-- Key 2222650073803
def recipe055 : Recipe 10 where
  seeds := ![seed002, seed006, seed014, seed020, seed022, seed033, seed040, seed045, seed048, seed049]
  separators := 149998244683646613419341931532997848524133551219915839452447007406258805846874042058420903722793731443574951539467509325904232518851693767871794707162490823682320146531833193989137
  tree := fork 6 [(63, fork 0 [(19, fork 2 [(26, fork 3 [(37, fork 4 [(16, fork 5 [(18, fork 7 [(46, fork 8 [(3, leaf)])])])])])]), (46, fork 2 [(14, fork 5 [(54, fork 1 [(16, fork 3 [(4, fork 8 [(43, fork 9 [(19, leaf)])])]), (19, fork 3 [(37, fork 4 [(16, fork 8 [(3, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked055 : recipe055.Good 1 2687348 := by decide +kernel

-- Key 2259979076437
def recipe056 : Recipe 8 where
  seeds := ![seed005, seed006, seed020, seed032, seed033, seed047, seed049, seed075]
  separators := 29331575169441668537206214684186032593108034737535940997287682741748320359700301745376451731234165864735676319248
  tree := fork 0 [(43, fork 1 [(31, fork 2 [(5, fork 3 [(49, fork 4 [(54, fork 5 [(51, fork 6 [(11, fork 7 [(8, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked056 : recipe056.Good 1 603173 := by decide +kernel

-- Key 2413960691795
def recipe057 : Recipe 8 where
  seeds := ![seed004, seed005, seed017, seed020, seed032, seed049, seed075, seed077]
  separators := 77488296547953339989155725920806765813205586131001209952823895996847323902999117247765018941113174312879574238480
  tree := fork 0 [(39, fork 1 [(40, fork 2 [(9, fork 3 [(13, fork 4 [(34, fork 5 [(3, fork 6 [(8, fork 7 [(48, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked057 : recipe057.Good 2 794117 := by decide +kernel

-- Key 2517140308813
def recipe058 : Recipe 9 where
  seeds := ![seed005, seed006, seed009, seed017, seed020, seed022, seed033, seed075, seed080]
  separators := 1306693760642258136545142282783576287164639512966458063747526331831370399062322520831131806872289990153430964562250618591119603453661134732690960
  tree := fork 2 [(56, fork 4 [(37, fork 6 [(50, fork 0 [(19, fork 3 [(27, fork 5 [(31, fork 7 [(26, fork 8 [(47, leaf)])])])]), (47, fork 1 [(19, fork 3 [(59, fork 5 [(35, fork 7 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked058 : recipe058.Good 1 886049 := by decide +kernel

-- Key 2705880056327
def recipe059 : Recipe 9 where
  seeds := ![seed003, seed004, seed005, seed011, seed012, seed037, seed073, seed075, seed098]
  separators := 99104641144556908712860568499194877332645092810067809550198473627061460728829215933210217043986095960685610468931203096144503040878185816335504
  tree := fork 0 [(35, fork 5 [(61, fork 6 [(48, fork 7 [(14, fork 8 [(1, fork 1 [(36, fork 2 [(44, fork 4 [(55, leaf)])]), (44, fork 3 [(36, fork 4 [(40, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked059 : recipe059.Good 0 544515 := by decide +kernel

def packets03 : List Packet :=
  [⟨625001663409, 0, 579075, _, recipe040, checked040⟩,
   ⟨702311075083, 1, 607817, _, recipe041, checked041⟩,
   ⟨738751492395, 1, 869649, _, recipe042, checked042⟩,
   ⟨743314829603, 1, 1934404, _, recipe043, checked043⟩,
   ⟨940648829187, 2, 1905669, _, recipe044, checked044⟩,
   ⟨1113563332775, 0, 607317, _, recipe045, checked045⟩,
   ⟨1141129744411, 1, 335363, _, recipe046, checked046⟩,
   ⟨1147038335417, 0, 546315, _, recipe047, checked047⟩,
   ⟨1155642949691, 1, 853201, _, recipe048, checked048⟩,
   ⟨1245620470247, 1, 83531, _, recipe049, checked049⟩,
   ⟨1305746343335, 0, 614501, _, recipe050, checked050⟩,
   ⟨1378728674277, 1, 116355, _, recipe051, checked051⟩,
   ⟨1391613445095, 1, 606821, _, recipe052, checked052⟩,
   ⟨1663319146631, 1, 855555, _, recipe053, checked053⟩,
   ⟨2219965428311, 0, 548355, _, recipe054, checked054⟩,
   ⟨2222650073803, 1, 2687348, _, recipe055, checked055⟩,
   ⟨2259979076437, 1, 603173, _, recipe056, checked056⟩,
   ⟨2413960691795, 2, 794117, _, recipe057, checked057⟩,
   ⟨2517140308813, 1, 886049, _, recipe058, checked058⟩,
   ⟨2705880056327, 0, 544515, _, recipe059, checked059⟩]

end QubitSettings.Seven.Census.Fourteen
