import QubitMeasurements.Seven.FourteenCases10

/-!
# Fourteen contacts, records 201 through 220
-/

namespace QubitSettings.Seven.Census.Fourteen

-- Key 2377901707746803853
def recipe200 : Recipe 8 where
  seeds := ![seed005, seed013, seed017, seed018, seed020, seed060, seed075, seed080]
  separators := 257413236370366212012089917561761727474414777411297146821973337727734201213377697658935526383264064967516477211152
  tree := fork 0 [(19, fork 1 [(15, fork 2 [(27, fork 3 [(33, fork 4 [(37, fork 5 [(48, fork 6 [(26, fork 7 [(34, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked200 : recipe200.Good 2 789905 := by decide +kernel

-- Key 2454886216995245575
def recipe201 : Recipe 9 where
  seeds := ![seed005, seed009, seed017, seed018, seed020, seed033, seed035, seed075, seed080]
  separators := 1283293523875596685425073110464091124165689824878245244654144439636357236240391603393506930027950658811122031099237077418352311172666000952803856
  tree := fork 1 [(56, fork 2 [(27, fork 0 [(19, fork 3 [(33, fork 4 [(37, fork 5 [(50, fork 7 [(26, fork 8 [(46, leaf)])])])])]), (46, fork 3 [(35, fork 4 [(53, fork 5 [(34, fork 6 [(19, fork 7 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked201 : recipe201.Good 1 886145 := by decide +kernel

-- Key 2486551052365595111
def recipe202 : Recipe 8 where
  seeds := ![seed005, seed017, seed020, seed032, seed033, seed075, seed080, seed081]
  separators := 78181008534633059271990625145569565262975922391093553877442828283806023752559285495173069580856261336059678834960
  tree := fork 0 [(19, fork 1 [(27, fork 2 [(37, fork 3 [(49, fork 4 [(50, fork 5 [(26, fork 6 [(35, fork 7 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked202 : recipe202.Good 1 857353 := by decide +kernel

-- Key 2882303761685819927
def recipe203 : Recipe 9 where
  seeds := ![seed005, seed017, seed020, seed032, seed033, seed048, seed049, seed075, seed080]
  separators := 1270541958765601170592789910175646509247674962062826231048443342157317059261083415854809715105727486298900398985077472437934217103154181837439248
  tree := fork 3 [(49, fork 4 [(50, fork 0 [(19, fork 1 [(27, fork 2 [(37, fork 5 [(3, fork 7 [(26, fork 8 [(47, leaf)])])])])]), (47, fork 1 [(59, fork 2 [(5, fork 5 [(35, fork 6 [(19, fork 7 [(30, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked203 : recipe203.Good 1 857349 := by decide +kernel

-- Key 2882868987937426967
def recipe204 : Recipe 8 where
  seeds := ![seed006, seed012, seed015, seed020, seed024, seed027, seed032, seed049]
  separators := 1289641246374426645551750160701479618417905030928819463931785821094531813062143241401376972060144652168408767414800
  tree := fork 0 [(24, fork 1 [(9, fork 2 [(62, fork 3 [(13, fork 4 [(48, fork 5 [(7, fork 6 [(57, fork 7 [(3, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked204 : recipe204.Good 2 1611820 := by decide +kernel

-- Key 2882875533636534295
def recipe205 : Recipe 8 where
  seeds := ![seed006, seed012, seed015, seed020, seed022, seed024, seed027, seed032]
  separators := 1270401985536341288121529313550438747803814124845298063201177408501148198648318265417386459309931967400219673379344
  tree := fork 0 [(27, fork 1 [(9, fork 2 [(62, fork 3 [(45, fork 4 [(35, fork 5 [(48, fork 6 [(7, fork 7 [(57, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked205 : recipe205.Good 2 1612072 := by decide +kernel

-- Key 2884557820483613207
def recipe206 : Recipe 8 where
  seeds := ![seed005, seed009, seed017, seed020, seed032, seed033, seed049, seed075]
  separators := 30251765731981522104948889556815517411757592145895208673411577407923860535691798336576931264558084100482856403472
  tree := fork 0 [(47, fork 1 [(56, fork 2 [(59, fork 3 [(5, fork 4 [(49, fork 5 [(50, fork 6 [(3, fork 7 [(30, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked206 : recipe206.Good 1 889861 := by decide +kernel

-- Key 2957496063206101013
def recipe207 : Recipe 9 where
  seeds := ![seed006, seed009, seed020, seed022, seed032, seed033, seed048, seed049, seed055]
  separators := 6788695839152851320021423707604581732615243114376801605703588613947206654858444781059970519727000095324260008632694221850484684852790246564184592
  tree := fork 1 [(40, fork 4 [(46, fork 5 [(54, fork 8 [(63, fork 0 [(27, fork 2 [(36, fork 3 [(30, fork 6 [(11, leaf)])])]), (30, fork 2 [(4, fork 6 [(43, fork 7 [(27, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked207 : recipe207.Good 1 2724132 := by decide +kernel

-- Key 3026468577940078645
def recipe208 : Recipe 10 where
  seeds := ![seed005, seed017, seed020, seed048, seed049, seed060, seed075, seed080, seed098, seed104]
  separators := 4116584853000574390806333437624737359756670810320832201549167994754252207772304243775717050186558902683803002182649503587838809365760051533429694533946147177035557630486902227216
  tree := fork 5 [(48, fork 0 [(19, fork 1 [(27, fork 2 [(37, fork 3 [(3, fork 6 [(26, fork 7 [(46, fork 8 [(1, leaf)])])])])])]), (46, fork 1 [(57, fork 3 [(34, fork 6 [(14, fork 2 [(13, fork 4 [(37, fork 9 [(1, leaf)])]), (37, fork 8 [(13, fork 9 [(19, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked208 : recipe208.Good 2 789767 := by decide +kernel

-- Key 3171097087739823159
def recipe209 : Recipe 8 where
  seeds := ![seed005, seed020, seed032, seed033, seed047, seed049, seed075, seed087]
  separators := 40160416494700614776270719129371096627807930383864204486956954012585434633172041917747004505410099217255778230544
  tree := fork 0 [(43, fork 1 [(5, fork 2 [(49, fork 3 [(54, fork 4 [(51, fork 5 [(11, fork 6 [(30, fork 7 [(63, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked209 : recipe209.Good 1 2700293 := by decide +kernel

-- Key 3242630283350245653
def recipe210 : Recipe 8 where
  seeds := ![seed005, seed009, seed017, seed020, seed033, seed035, seed075, seed081]
  separators := 78331423045402173235945334093525247676237516608382637043344673705505841534476257008146492983415881557020809118224
  tree := fork 0 [(46, fork 1 [(56, fork 2 [(27, fork 3 [(53, fork 4 [(34, fork 5 [(33, fork 6 [(10, fork 7 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked210 : recipe210.Good 1 885897 := by decide +kernel

-- Key 3458940985453654171
def recipe211 : Recipe 8 where
  seeds := ![seed005, seed006, seed009, seed015, seed020, seed032, seed049, seed053]
  separators := 1342252786646747619586010829450670201590342400751813812156810120480621747488778436393936903668204959908280562386448
  tree := fork 0 [(43, fork 1 [(31, fork 2 [(9, fork 3 [(54, fork 4 [(5, fork 5 [(34, fork 6 [(11, fork 7 [(51, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked211 : recipe211.Good 2 1659940 := by decide +kernel

-- Key 3468334779261260821
def recipe212 : Recipe 8 where
  seeds := ![seed005, seed006, seed017, seed020, seed032, seed033, seed049, seed075]
  separators := 30251765803653353854638878924150712201613218298665451747813230796645063354133971889037058260431971922483130418704
  tree := fork 0 [(47, fork 1 [(31, fork 2 [(59, fork 3 [(5, fork 4 [(49, fork 5 [(50, fork 6 [(3, fork 7 [(8, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked212 : recipe212.Good 1 857125 := by decide +kernel

-- Key 4035225266846240789
def recipe213 : Recipe 8 where
  seeds := ![seed004, seed005, seed013, seed020, seed032, seed033, seed075, seed083]
  separators := 296822469031687636953897723698749941693641899005952075996127096670197422062666845260611732069600443902780500903184
  tree := fork 0 [(27, fork 1 [(23, fork 2 [(11, fork 3 [(52, fork 4 [(49, fork 5 [(54, fork 6 [(30, fork 7 [(63, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked213 : recipe213.Good 1 2692625 := by decide +kernel

-- Key 4611835553083575895
def recipe214 : Recipe 10 where
  seeds := ![seed005, seed013, seed017, seed020, seed025, seed033, seed061, seed074, seed075, seed078]
  separators := 10296991624324671971776323692633821075724568187941095749431982380148441639300023353354773700414222297410154026935695911026991462319519638066245800095584844926763037385540852793872
  tree := fork 3 [(53, fork 0 [(23, fork 8 [(30, fork 1 [(11, fork 4 [(15, fork 5 [(57, fork 6 [(59, fork 7 [(42, leaf)])])])]), (15, fork 2 [(11, fork 5 [(50, fork 6 [(51, fork 7 [(42, leaf)])])])]), (42, fork 2 [(11, fork 4 [(15, fork 5 [(34, fork 6 [(32, leaf)])])])])])]), (42, fork 2 [(11, fork 4 [(15, fork 5 [(34, fork 6 [(32, fork 8 [(10, fork 9 [(23, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked214 : recipe214.Good 1 861265 := by decide +kernel

-- Key 4611967496692737799
def recipe215 : Recipe 8 where
  seeds := ![seed005, seed006, seed020, seed032, seed033, seed049, seed075, seed091]
  separators := 78632181067036464278147800881900767245883472090260222438042594809171685429738214496053889118199419162955147134480
  tree := fork 0 [(47, fork 1 [(31, fork 2 [(5, fork 3 [(49, fork 4 [(9, fork 5 [(11, fork 6 [(8, fork 7 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked215 : recipe215.Good 1 594989 := by decide +kernel

-- Key 4630193294498860551
def recipe216 : Recipe 8 where
  seeds := ![seed006, seed012, seed020, seed031, seed032, seed033, seed049, seed075]
  separators := 30252790925862869667175320198726534442672630954173494529196318870156499020140069424662555439200374397302771040784
  tree := fork 0 [(31, fork 1 [(55, fork 2 [(5, fork 3 [(33, fork 4 [(46, fork 5 [(50, fork 6 [(3, fork 7 [(0, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked216 : recipe216.Good 1 610469 := by decide +kernel

-- Key 4647785941245625683
def recipe217 : Recipe 8 where
  seeds := ![seed004, seed005, seed017, seed020, seed033, seed035, seed073, seed075]
  separators := 164907803329591287090285951912220737089440480438246285680684020549478916903924385094201070292039622106798841939216
  tree := fork 0 [(39, fork 1 [(42, fork 2 [(59, fork 3 [(60, fork 4 [(34, fork 5 [(33, fork 6 [(48, fork 7 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked217 : recipe217.Good 1 855681 := by decide +kernel

-- Key 4655877603999088899
def recipe218 : Recipe 8 where
  seeds := ![seed005, seed020, seed032, seed033, seed048, seed049, seed075, seed087]
  separators := 40158067952117840943042829648774544432979312778803416949656417162236493039771626195622316796215485838993331331344
  tree := fork 0 [(40, fork 1 [(5, fork 2 [(49, fork 3 [(54, fork 4 [(35, fork 5 [(27, fork 6 [(30, fork 7 [(63, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked218 : recipe218.Good 1 2692357 := by decide +kernel

-- Key 4666926599307198471
def recipe219 : Recipe 9 where
  seeds := ![seed005, seed006, seed009, seed012, seed020, seed022, seed032, seed048, seed049]
  separators := 7223664798478019062869841702199477427065480691758715368541374456356437506962647228293114165210834041977798091846915756263299756976756099735651856
  tree := fork 0 [(47, fork 2 [(56, fork 3 [(55, fork 6 [(49, fork 1 [(27, fork 4 [(37, fork 5 [(31, fork 7 [(3, leaf)])])]), (31, fork 4 [(5, fork 7 [(35, fork 8 [(27, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked219 : recipe219.Good 2 628004 := by decide +kernel

def packets11 : List Packet :=
  [⟨2377901707746803853, 2, 789905, _, recipe200, checked200⟩,
   ⟨2454886216995245575, 1, 886145, _, recipe201, checked201⟩,
   ⟨2486551052365595111, 1, 857353, _, recipe202, checked202⟩,
   ⟨2882303761685819927, 1, 857349, _, recipe203, checked203⟩,
   ⟨2882868987937426967, 2, 1611820, _, recipe204, checked204⟩,
   ⟨2882875533636534295, 2, 1612072, _, recipe205, checked205⟩,
   ⟨2884557820483613207, 1, 889861, _, recipe206, checked206⟩,
   ⟨2957496063206101013, 1, 2724132, _, recipe207, checked207⟩,
   ⟨3026468577940078645, 2, 789767, _, recipe208, checked208⟩,
   ⟨3171097087739823159, 1, 2700293, _, recipe209, checked209⟩,
   ⟨3242630283350245653, 1, 885897, _, recipe210, checked210⟩,
   ⟨3458940985453654171, 2, 1659940, _, recipe211, checked211⟩,
   ⟨3468334779261260821, 1, 857125, _, recipe212, checked212⟩,
   ⟨4035225266846240789, 1, 2692625, _, recipe213, checked213⟩,
   ⟨4611835553083575895, 1, 861265, _, recipe214, checked214⟩,
   ⟨4611967496692737799, 1, 594989, _, recipe215, checked215⟩,
   ⟨4630193294498860551, 1, 610469, _, recipe216, checked216⟩,
   ⟨4647785941245625683, 1, 855681, _, recipe217, checked217⟩,
   ⟨4655877603999088899, 1, 2692357, _, recipe218, checked218⟩,
   ⟨4666926599307198471, 2, 628004, _, recipe219, checked219⟩]

end QubitSettings.Seven.Census.Fourteen
