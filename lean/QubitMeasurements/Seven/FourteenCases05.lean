import QubitMeasurements.Seven.FourteenCases04

/-!
# Fourteen contacts, records 81 through 100
-/

namespace QubitSettings.Seven.Census.Fourteen

-- Key 35200478535783
def recipe080 : Recipe 10 where
  seeds := ![seed002, seed006, seed011, seed012, seed026, seed027, seed033, seed037, seed074, seed075]
  separators := 32499481717200089714092954600594240233075370870892319790762325145917738591982435531617139169985708525652186852426380621236685310060985011184326099079676749384918075220323775579153
  tree := fork 6 [(57, fork 7 [(58, fork 3 [(11, fork 4 [(39, fork 5 [(43, fork 0 [(27, fork 8 [(46, fork 9 [(24, leaf)])]), (46, fork 1 [(27, fork 9 [(14, leaf)])])])])]), (43, fork 2 [(11, fork 4 [(7, fork 0 [(31, fork 8 [(46, fork 9 [(30, leaf)])]), (46, fork 1 [(31, fork 9 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked080 : recipe080.Good 0 606825 := by decide +kernel

-- Key 35259542712477
def recipe081 : Recipe 9 where
  seeds := ![seed004, seed005, seed011, seed012, seed033, seed073, seed075, seed095, seed098]
  separators := 489321721004752286463321469743344855590008680782843251912987614279759109829418843158642274198428802587978065684790439829911547895760442567460112
  tree := fork 4 [(61, fork 5 [(48, fork 6 [(14, fork 7 [(56, fork 8 [(5, fork 0 [(37, fork 1 [(46, fork 3 [(53, leaf)])]), (46, fork 2 [(37, fork 3 [(42, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked081 : recipe081.Good 1 118275 := by decide +kernel

-- Key 35429537812761
def recipe082 : Recipe 8 where
  seeds := ![seed004, seed005, seed017, seed032, seed033, seed071, seed075, seed081]
  separators := 83742355148810345277432077315615860620053199092506849021119294960672512820138866689066695618802021282988973114640
  tree := fork 0 [(39, fork 1 [(40, fork 2 [(11, fork 3 [(53, fork 4 [(50, fork 5 [(63, fork 6 [(8, fork 7 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked082 : recipe082.Good 1 2430473 := by decide +kernel

-- Key 38482910455335
def recipe083 : Recipe 9 where
  seeds := ![seed004, seed005, seed006, seed011, seed012, seed037, seed073, seed075, seed098]
  separators := 99104641144379457852436836348181858824857868501112957631105889351645923883479621424398462918359115245471888466549948238525911159641255392134416
  tree := fork 2 [(31, fork 5 [(61, fork 6 [(48, fork 7 [(14, fork 8 [(1, fork 0 [(39, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(39, fork 4 [(40, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked083 : recipe083.Good 0 544291 := by decide +kernel

-- Key 53137369403923
def recipe084 : Recipe 8 where
  seeds := ![seed006, seed012, seed017, seed020, seed024, seed032, seed033, seed049]
  separators := 1289941859825021699408900568107850394464107118390590677803908350254100504727930610657105640215191865388462567866896
  tree := fork 0 [(31, fork 1 [(40, fork 2 [(59, fork 3 [(12, fork 4 [(48, fork 5 [(46, fork 6 [(50, fork 7 [(3, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked084 : recipe084.Good 1 874532 := by decide +kernel

-- Key 71360965902343
def recipe085 : Recipe 10 where
  seeds := ![seed004, seed005, seed011, seed012, seed013, seed026, seed028, seed037, seed039, seed075]
  separators := 5145728877414214955909491326548608578668896809218177797862937392198793041848197248407490902219978565268984996650329851793164759919328446756423453480520073790559843647048640398608
  tree := fork 7 [(34, fork 8 [(33, fork 9 [(28, fork 0 [(17, fork 2 [(25, fork 3 [(23, fork 4 [(43, fork 6 [(7, leaf)])]), (43, fork 5 [(23, fork 6 [(15, leaf)])])])]), (25, fork 1 [(17, fork 3 [(11, fork 5 [(55, fork 6 [(15, leaf)])]), (55, fork 4 [(11, fork 6 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked085 : recipe085.Good 0 542361 := by decide +kernel

-- Key 71678777230375
def recipe086 : Recipe 8 where
  seeds := ![seed005, seed013, seed017, seed020, seed032, seed075, seed080, seed081]
  separators := 78183464862691805659939448199619048388328655722546509779674577044395970021716884583494745821726824666291118293520
  tree := fork 0 [(19, fork 1 [(15, fork 2 [(27, fork 3 [(37, fork 4 [(49, fork 5 [(26, fork 6 [(35, fork 7 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked086 : recipe086.Good 2 791833 := by decide +kernel

-- Key 74827189915719
def recipe087 : Recipe 8 where
  seeds := ![seed005, seed013, seed017, seed020, seed033, seed075, seed080, seed081]
  separators := 78181116320109031835055258078088076918458075556154186934093386501044829198368806023731675117427018840025779421712
  tree := fork 0 [(19, fork 1 [(15, fork 2 [(27, fork 3 [(37, fork 4 [(50, fork 5 [(26, fork 6 [(35, fork 7 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked087 : recipe087.Good 1 853273 := by decide +kernel

-- Key 89219423666215
def recipe088 : Recipe 8 where
  seeds := ![seed002, seed006, seed012, seed015, seed020, seed024, seed032, seed049]
  separators := 1289641248739737077337905924078670652303896973611329865145986174866768665176377473122313395233387784504466010571793
  tree := fork 0 [(32, fork 1 [(24, fork 2 [(41, fork 3 [(62, fork 4 [(13, fork 5 [(48, fork 6 [(57, fork 7 [(3, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked088 : recipe088.Good 2 1611876 := by decide +kernel

-- Key 141307125182933
def recipe089 : Recipe 9 where
  seeds := ![seed005, seed006, seed020, seed022, seed033, seed048, seed049, seed073, seed075]
  separators := 831538310593751935847866535304229534206839545073520004789132114357946668661994418118768655646237207766012540728156631226317000509688806407947792
  tree := fork 0 [(46, fork 4 [(57, fork 7 [(48, fork 8 [(14, fork 1 [(27, fork 2 [(37, fork 3 [(31, fork 5 [(11, leaf)])])]), (31, fork 2 [(5, fork 5 [(35, fork 6 [(27, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked089 : recipe089.Good 1 593189 := by decide +kernel

-- Key 141637367925829
def recipe090 : Recipe 9 where
  seeds := ![seed004, seed005, seed013, seed017, seed020, seed033, seed035, seed046, seed075]
  separators := 250854049944732700598230117999998399080968662645439263798001528431673243058553041051996961552586636736435874236319600842740835802990508621464848
  tree := fork 3 [(59, fork 5 [(34, fork 8 [(0, fork 0 [(17, fork 2 [(42, fork 4 [(21, fork 6 [(23, fork 7 [(39, leaf)])])])]), (39, fork 1 [(17, fork 2 [(15, fork 4 [(60, fork 6 [(33, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked090 : recipe090.Good 1 853649 := by decide +kernel

-- Key 141837009146189
def recipe091 : Recipe 10 where
  seeds := ![seed002, seed006, seed012, seed027, seed037, seed042, seed074, seed075, seed089, seed093]
  separators := 24506675673439935670186853686866670542651240300143865792749691572317514493829314771308308073109640241726874765170289292273437716844785592585693766561923302357852765781438848074769
  tree := fork 2 [(9, fork 4 [(13, fork 5 [(49, fork 3 [(7, fork 8 [(3, fork 0 [(25, fork 6 [(44, fork 7 [(28, leaf)])]), (44, fork 1 [(25, fork 7 [(12, leaf)])])])]), (28, fork 0 [(25, fork 6 [(12, fork 8 [(24, fork 9 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked091 : recipe091.Good 0 544877 := by decide +kernel

-- Key 143568089975299
def recipe092 : Recipe 9 where
  seeds := ![seed004, seed005, seed010, seed011, seed012, seed033, seed075, seed095, seed098]
  separators := 489323209933879006014225218883154519954334310924000111520713149013467031731595227505349482823375981421870396461772972297793624663781827923707152
  tree := fork 2 [(51, fork 5 [(61, fork 6 [(30, fork 7 [(56, fork 8 [(5, fork 0 [(37, fork 1 [(47, fork 4 [(53, leaf)])]), (47, fork 3 [(37, fork 4 [(43, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked092 : recipe092.Good 1 124419 := by decide +kernel

-- Key 143701166852881
def recipe093 : Recipe 9 where
  seeds := ![seed005, seed017, seed020, seed033, seed049, seed074, seed075, seed081, seed091]
  separators := 250081112013799774336995343537654066968015768633101723689531279246722787395987486826581466050183381256089562079508735739692667656370690042904848
  tree := fork 0 [(47, fork 5 [(32, fork 6 [(24, fork 1 [(25, fork 2 [(29, fork 4 [(27, fork 7 [(59, fork 8 [(50, leaf)])])])]), (27, fork 2 [(60, fork 3 [(25, fork 7 [(59, fork 8 [(3, leaf)])])])]), (59, fork 2 [(5, fork 3 [(25, fork 4 [(27, fork 8 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked093 : recipe093.Good 1 853069 := by decide +kernel

-- Key 175992861924629
def recipe094 : Recipe 9 where
  seeds := ![seed005, seed006, seed020, seed022, seed032, seed033, seed048, seed049, seed075]
  separators := 148728754931787767777526893621917613730906919657885835862126402918916753142112845626592121065107616112523812503925925470572508298388608591611408
  tree := fork 0 [(47, fork 4 [(49, fork 5 [(54, fork 8 [(8, fork 1 [(27, fork 2 [(37, fork 3 [(31, fork 6 [(11, leaf)])])]), (31, fork 2 [(5, fork 6 [(35, fork 7 [(27, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked094 : recipe094.Good 1 595237 := by decide +kernel

-- Key 195210567286795
def recipe095 : Recipe 9 where
  seeds := ![seed004, seed005, seed011, seed012, seed026, seed033, seed073, seed075, seed098]
  separators := 99103896498106417005780356269225109013673640766632897234580996623259497939892614418510994948749758991628409682891765409899445389078344981579024
  tree := fork 4 [(7, fork 5 [(61, fork 6 [(48, fork 7 [(14, fork 8 [(1, fork 0 [(27, fork 1 [(46, fork 3 [(11, leaf)])]), (46, fork 2 [(27, fork 3 [(42, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked095 : recipe095.Good 1 85515 := by decide +kernel

-- Key 202426104414235
def recipe096 : Recipe 10 where
  seeds := ![seed004, seed005, seed007, seed011, seed012, seed013, seed033, seed073, seed075, seed098]
  separators := 2058322859869673626260448632486528359045344181769478682156834735606978970330700331920393708002995999112590021715418940308433251196375770181590652541788509756684862702064062469392
  tree := fork 6 [(61, fork 9 [(5, fork 2 [(15, fork 7 [(48, fork 8 [(14, fork 0 [(39, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(39, fork 4 [(42, leaf)])])])])]), (48, fork 5 [(15, fork 8 [(30, fork 0 [(19, fork 3 [(39, fork 4 [(23, leaf)])]), (39, fork 1 [(19, fork 4 [(55, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked096 : recipe096.Good 1 85523 := by decide +kernel

-- Key 222406292668487
def recipe097 : Recipe 9 where
  seeds := ![seed004, seed005, seed010, seed011, seed012, seed033, seed073, seed075, seed098]
  separators := 99104641144379457855081040049515680813473704740951523342945894495035779189249318306683049565917450816018171867964955963490031557444432576939280
  tree := fork 2 [(51, fork 5 [(61, fork 6 [(48, fork 7 [(14, fork 8 [(5, fork 0 [(39, fork 1 [(46, fork 4 [(53, leaf)])]), (46, fork 3 [(39, fork 4 [(42, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked097 : recipe097.Good 1 93699 := by decide +kernel

-- Key 281523027779769
def recipe098 : Recipe 10 where
  seeds := ![seed004, seed005, seed011, seed012, seed037, seed073, seed075, seed089, seed098, seed104]
  separators := 4148241272979257459061306255333667763024879631336599369564338488693719604550115040896859822559534470248783527948417415952482437016705349061465997521306295994043803165380021617936
  tree := fork 5 [(48, fork 4 [(29, fork 6 [(12, fork 7 [(61, fork 9 [(1, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(40, leaf)])])])])])]), (61, fork 6 [(14, fork 8 [(29, fork 9 [(3, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(40, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked098 : recipe098.Good 0 544263 := by decide +kernel

-- Key 281749888541415
def recipe099 : Recipe 9 where
  seeds := ![seed004, seed005, seed011, seed012, seed026, seed037, seed039, seed074, seed075]
  separators := 1564745502937991291629146926352934323079836290894300443070948686786931392403258888948222446183038554985496797291597038552491258671329557541324048
  tree := fork 4 [(7, fork 5 [(29, fork 6 [(33, fork 7 [(32, fork 8 [(28, fork 0 [(17, fork 2 [(25, fork 3 [(43, leaf)])]), (25, fork 1 [(17, fork 3 [(11, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked099 : recipe099.Good 0 542409 := by decide +kernel

def packets05 : List Packet :=
  [⟨35200478535783, 0, 606825, _, recipe080, checked080⟩,
   ⟨35259542712477, 1, 118275, _, recipe081, checked081⟩,
   ⟨35429537812761, 1, 2430473, _, recipe082, checked082⟩,
   ⟨38482910455335, 0, 544291, _, recipe083, checked083⟩,
   ⟨53137369403923, 1, 874532, _, recipe084, checked084⟩,
   ⟨71360965902343, 0, 542361, _, recipe085, checked085⟩,
   ⟨71678777230375, 2, 791833, _, recipe086, checked086⟩,
   ⟨74827189915719, 1, 853273, _, recipe087, checked087⟩,
   ⟨89219423666215, 2, 1611876, _, recipe088, checked088⟩,
   ⟨141307125182933, 1, 593189, _, recipe089, checked089⟩,
   ⟨141637367925829, 1, 853649, _, recipe090, checked090⟩,
   ⟨141837009146189, 0, 544877, _, recipe091, checked091⟩,
   ⟨143568089975299, 1, 124419, _, recipe092, checked092⟩,
   ⟨143701166852881, 1, 853069, _, recipe093, checked093⟩,
   ⟨175992861924629, 1, 595237, _, recipe094, checked094⟩,
   ⟨195210567286795, 1, 85515, _, recipe095, checked095⟩,
   ⟨202426104414235, 1, 85523, _, recipe096, checked096⟩,
   ⟨222406292668487, 1, 93699, _, recipe097, checked097⟩,
   ⟨281523027779769, 0, 544263, _, recipe098, checked098⟩,
   ⟨281749888541415, 0, 542409, _, recipe099, checked099⟩]

end QubitSettings.Seven.Census.Fourteen
