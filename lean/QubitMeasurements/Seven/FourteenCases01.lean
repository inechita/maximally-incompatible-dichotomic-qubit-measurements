import QubitMeasurements.Seven.FourteenSeeds7
import QubitMeasurements.Seven.FourteenCheck

/-!
# Fourteen contacts, records 1 through 20
-/

namespace QubitSettings.Seven.Census.Fourteen

-- Key 16110624999
def recipe000 : Recipe 10 where
  seeds := ![seed002, seed006, seed012, seed020, seed033, seed049, seed074, seed075, seed098, seed104]
  separators := 4116706691843059090310207579207668903459447760433920938327903143848301599754441539118478311684982567038826503894562228881901777925265473298306359494824243112637386350379437949969
  tree := fork 2 [(55, fork 4 [(57, fork 0 [(31, fork 6 [(46, fork 7 [(30, fork 3 [(5, fork 5 [(60, fork 9 [(1, leaf)])]), (60, fork 8 [(5, fork 9 [(3, leaf)])])])])]), (46, fork 1 [(31, fork 7 [(14, fork 3 [(5, fork 5 [(60, fork 9 [(1, leaf)])]), (60, fork 8 [(5, fork 9 [(3, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked000 : recipe000.Good 1 606311 := by decide +kernel

-- Key 16375646427
def recipe001 : Recipe 10 where
  seeds := ![seed004, seed005, seed007, seed011, seed012, seed013, seed037, seed073, seed075, seed098]
  separators := 2058322859869673626259590532779012032830227161315914806548753548595944479673264653431781076362444797213852135688651182634740941882729084849462919102309106415236326301222360356112
  tree := fork 6 [(61, fork 9 [(1, fork 2 [(15, fork 7 [(48, fork 8 [(14, fork 0 [(39, fork 1 [(46, fork 4 [(55, leaf)])]), (46, fork 3 [(39, fork 4 [(40, leaf)])])])])]), (48, fork 5 [(15, fork 8 [(30, fork 0 [(19, fork 3 [(39, fork 4 [(23, leaf)])]), (39, fork 1 [(19, fork 4 [(55, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked001 : recipe001.Good 0 544275 := by decide +kernel

-- Key 25237156435
def recipe002 : Recipe 10 where
  seeds := ![seed001, seed002, seed006, seed012, seed014, seed027, seed029, seed037, seed074, seed075]
  separators := 32498492637245736008572245680220608172310700716960215272696385179621490233505518765254831919152498285981330946056439358972638983180514963636396663357786555137888167436597000733778
  tree := fork 0 [(33, fork 7 [(61, fork 3 [(11, fork 5 [(55, fork 6 [(15, fork 1 [(25, fork 8 [(46, fork 9 [(24, leaf)])]), (46, fork 2 [(25, fork 9 [(0, leaf)])])])])]), (55, fork 4 [(11, fork 6 [(7, fork 1 [(17, fork 8 [(46, fork 9 [(16, leaf)])]), (46, fork 2 [(17, fork 9 [(0, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked002 : recipe002.Good 0 540921 := by decide +kernel

-- Key 27682427479
def recipe003 : Recipe 9 where
  seeds := ![seed004, seed005, seed011, seed012, seed026, seed033, seed037, seed074, seed075]
  separators := 1564793137040626728524970190713169065190367682307600417088990073218953846463508846986197621422994034560924934026750673719013017483730095565735184
  tree := fork 4 [(7, fork 5 [(57, fork 6 [(58, fork 7 [(32, fork 8 [(30, fork 0 [(27, fork 1 [(47, fork 3 [(11, leaf)])]), (47, fork 2 [(27, fork 3 [(43, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked003 : recipe003.Good 0 607817 := by decide +kernel

-- Key 27682427719
def recipe004 : Recipe 9 where
  seeds := ![seed002, seed006, seed012, seed014, seed020, seed033, seed049, seed074, seed075]
  separators := 1563268845756292747858625731186272956386112378964424985381893162432277040278682603678878348628307360976683760893890961429588628500159938183595025
  tree := fork 2 [(55, fork 3 [(15, fork 4 [(5, fork 5 [(57, fork 6 [(3, fork 0 [(17, fork 7 [(46, fork 8 [(16, leaf)])]), (46, fork 1 [(17, fork 8 [(0, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked004 : recipe004.Good 1 606325 := by decide +kernel

-- Key 29527929431
def recipe005 : Recipe 11 where
  seeds := ![seed001, seed002, seed006, seed012, seed027, seed037, seed074, seed075, seed097, seed098, seed102]
  separators := 2113106532969237649863653929536288638967740256992620734110315035910788780586240106310930111972116653379055843716852412456013327274052205896604965488631650191706268707078464828987104697288649605263348907371702870148178
  tree := fork 3 [(11, fork 4 [(7, fork 5 [(61, fork 6 [(14, fork 1 [(46, fork 0 [(30, fork 8 [(33, fork 9 [(24, leaf)])]), (33, fork 2 [(30, fork 9 [(1, leaf)])])])]), (46, fork 7 [(14, fork 0 [(27, fork 8 [(33, fork 9 [(25, leaf)])]), (33, fork 2 [(27, fork 9 [(1, leaf)])])])])])]), (30, fork 1 [(27, fork 5 [(26, fork 6 [(14, fork 8 [(33, fork 9 [(24, fork 10 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked005 : recipe005.Good 0 540907 := by decide +kernel

-- Key 29530018871
def recipe006 : Recipe 10 where
  seeds := ![seed002, seed006, seed010, seed012, seed027, seed037, seed074, seed075, seed098, seed102]
  separators := 24538740752366021904724100378867798930449201700492783092220732561800759139600070880763138619711836620331865570515052980256034843238932786512028925894315932474189458179700692124689
  tree := fork 2 [(51, fork 3 [(11, fork 4 [(7, fork 5 [(61, fork 8 [(1, fork 0 [(27, fork 6 [(46, fork 7 [(30, leaf)])]), (46, fork 1 [(27, fork 7 [(14, leaf)])])])])]), (30, fork 0 [(27, fork 5 [(26, fork 6 [(14, fork 8 [(24, fork 9 [(7, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked006 : recipe006.Good 0 548971 := by decide +kernel

-- Key 58535719339
def recipe007 : Recipe 9 where
  seeds := ![seed001, seed002, seed006, seed012, seed037, seed072, seed074, seed075, seed089]
  separators := 198206458370402495472027847547187731299131911197066728830835275419875519288913566734404107199684202913774666944853573223457318043380414714807378
  tree := fork 0 [(33, fork 3 [(55, fork 4 [(13, fork 5 [(48, fork 8 [(3, fork 1 [(25, fork 6 [(46, fork 7 [(28, leaf)])]), (46, fork 2 [(25, fork 7 [(12, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked007 : recipe007.Good 0 542949 := by decide +kernel

-- Key 75229343271
def recipe008 : Recipe 10 where
  seeds := ![seed000, seed001, seed002, seed006, seed012, seed027, seed037, seed038, seed074, seed075]
  separators := 32498492644794128745249960882868955911579306268797228779199083498654776494577469060776318766582926975553612777056935250719018927527965624556930764245809247662665037751589011526804
  tree := fork 4 [(11, fork 5 [(7, fork 0 [(33, fork 6 [(45, fork 7 [(35, fork 2 [(27, fork 8 [(44, fork 9 [(24, leaf)])]), (44, fork 3 [(27, fork 9 [(14, leaf)])])])])]), (35, fork 1 [(33, fork 6 [(61, fork 2 [(25, fork 8 [(46, fork 9 [(24, leaf)])]), (46, fork 3 [(25, fork 9 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked008 : recipe008.Good 0 541161 := by decide +kernel

-- Key 82779717703
def recipe009 : Recipe 8 where
  seeds := ![seed003, seed004, seed005, seed013, seed020, seed033, seed075, seed083]
  separators := 296828017041795505083231464937652943339759647521788904741063673172689508960511308148302713605565250524604241355920
  tree := fork 0 [(35, fork 1 [(27, fork 2 [(23, fork 3 [(11, fork 4 [(52, fork 5 [(54, fork 6 [(30, fork 7 [(63, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked009 : recipe009.Good 1 2688785 := by decide +kernel

-- Key 86604918807
def recipe010 : Recipe 9 where
  seeds := ![seed006, seed012, seed014, seed020, seed032, seed033, seed049, seed075, seed090]
  separators := 795516510226769933280652863486409326716669576212019957246222133508137132547297822869392745434014980384169494034892051555052197994637417906209296
  tree := fork 3 [(5, fork 5 [(50, fork 1 [(23, fork 2 [(31, fork 4 [(17, fork 6 [(19, fork 7 [(16, fork 8 [(55, leaf)])])])])]), (55, fork 0 [(23, fork 2 [(15, fork 4 [(49, fork 6 [(3, fork 7 [(0, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked010 : recipe010.Good 1 610357 := by decide +kernel

-- Key 110328062491
def recipe011 : Recipe 8 where
  seeds := ![seed005, seed006, seed020, seed032, seed033, seed049, seed075, seed087]
  separators := 40153548729561759151456115561996071063665395774685582306810119192926472343231698488952655350268181168915548227088
  tree := fork 0 [(43, fork 1 [(31, fork 2 [(5, fork 3 [(49, fork 4 [(54, fork 5 [(11, fork 6 [(8, fork 7 [(63, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked011 : recipe011.Good 1 2692133 := by decide +kernel

-- Key 110461203211
def recipe012 : Recipe 9 where
  seeds := ![seed002, seed006, seed011, seed012, seed033, seed072, seed074, seed075, seed098]
  separators := 99103152215263829632960250339949111373911047481343187077375127236164792502361173094672922104994113218136879574571375654174863566307584928416785
  tree := fork 2 [(39, fork 3 [(43, fork 4 [(61, fork 5 [(48, fork 8 [(5, fork 0 [(31, fork 6 [(46, fork 7 [(30, leaf)])]), (46, fork 1 [(31, fork 7 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked012 : recipe012.Good 1 84579 := by decide +kernel

-- Key 112877133083
def recipe013 : Recipe 10 where
  seeds := ![seed001, seed002, seed006, seed011, seed012, seed026, seed027, seed037, seed074, seed075]
  separators := 32498492637245736008572245680220608172310700716960215272696435614267599903934845779033880730556509228597990381307052848258733527349881760481527038493360963091268395928929607681106
  tree := fork 0 [(33, fork 7 [(61, fork 4 [(11, fork 5 [(39, fork 6 [(43, fork 1 [(25, fork 8 [(46, fork 9 [(24, leaf)])]), (46, fork 2 [(25, fork 9 [(14, leaf)])])])])]), (43, fork 3 [(11, fork 5 [(7, fork 1 [(17, fork 8 [(46, fork 9 [(28, leaf)])]), (46, fork 2 [(17, fork 9 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked013 : recipe013.Good 0 541417 := by decide +kernel

-- Key 113162325275
def recipe014 : Recipe 9 where
  seeds := ![seed002, seed006, seed011, seed012, seed020, seed059, seed072, seed074, seed075]
  separators := 1585323435276500029947875817933822397852899511843292645101571529823847553941672022151588358743287649629509917912724821233944580976925750434235409
  tree := fork 2 [(39, fork 3 [(41, fork 4 [(61, fork 5 [(59, fork 6 [(50, fork 0 [(31, fork 7 [(46, fork 8 [(30, leaf)])]), (46, fork 1 [(31, fork 8 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked014 : recipe014.Good 1 805473 := by decide +kernel

-- Key 117239468301
def recipe015 : Recipe 8 where
  seeds := ![seed005, seed009, seed013, seed017, seed020, seed060, seed075, seed080]
  separators := 257413009681321366712170158621913626573795494585980869916668841153130269777621552687830969742163027740303945662992
  tree := fork 0 [(19, fork 1 [(56, fork 2 [(15, fork 3 [(27, fork 4 [(37, fork 5 [(48, fork 6 [(26, fork 7 [(34, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked015 : recipe015.Good 2 855313 := by decide +kernel

-- Key 161833484323
def recipe016 : Recipe 9 where
  seeds := ![seed002, seed006, seed011, seed012, seed037, seed072, seed074, seed075, seed098]
  separators := 99103152215263829632918934341899720834183054158601067248460282527272057593581462030213855553587480315514866708071630556153039327237351145505809
  tree := fork 2 [(39, fork 3 [(43, fork 4 [(61, fork 5 [(48, fork 8 [(1, fork 0 [(31, fork 6 [(46, fork 7 [(30, leaf)])]), (46, fork 1 [(31, fork 7 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked016 : recipe016.Good 0 543331 := by decide +kernel

-- Key 162213920821
def recipe017 : Recipe 9 where
  seeds := ![seed002, seed006, seed011, seed012, seed033, seed074, seed075, seed095, seed098]
  separators := 489321721004763377142097953003398826144003584692967063412372924372680828360534806906975517970019328249172497377885836601235650116383133067674641
  tree := fork 2 [(37, fork 3 [(43, fork 4 [(61, fork 7 [(56, fork 8 [(5, fork 0 [(31, fork 5 [(46, fork 6 [(30, leaf)])]), (46, fork 1 [(31, fork 6 [(14, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked017 : recipe017.Good 1 115299 := by decide +kernel

-- Key 164886492469
def recipe018 : Recipe 10 where
  seeds := ![seed004, seed005, seed011, seed012, seed033, seed072, seed073, seed074, seed075, seed098]
  separators := 2058291460487557070522176060959769083976202314747810320318740491386690908955837240967440412519145454381540621908138128655339913783584626324955730154663532758374863131996745401616
  tree := fork 4 [(61, fork 9 [(5, fork 5 [(32, fork 6 [(48, fork 8 [(14, fork 0 [(39, fork 1 [(46, fork 3 [(55, leaf)])]), (46, fork 2 [(39, fork 3 [(42, leaf)])])])])]), (48, fork 7 [(32, fork 8 [(30, fork 0 [(39, fork 1 [(47, fork 3 [(55, leaf)])]), (47, fork 2 [(39, fork 3 [(43, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked018 : recipe018.Good 1 85571 := by decide +kernel

-- Key 169384875313
def recipe019 : Recipe 8 where
  seeds := ![seed004, seed005, seed013, seed017, seed020, seed032, seed049, seed075]
  separators := 31426183878951693816481111740855730146798190569910773415891879316439925009678041490065492610580155406742866396432
  tree := fork 0 [(39, fork 1 [(23, fork 2 [(15, fork 3 [(59, fork 4 [(5, fork 5 [(49, fork 6 [(3, fork 7 [(30, leaf)])])])])])])])]

set_option maxHeartbeats 6000000 in
theorem checked019 : recipe019.Good 2 792085 := by decide +kernel

def packets01 : List Packet :=
  [⟨16110624999, 1, 606311, _, recipe000, checked000⟩,
   ⟨16375646427, 0, 544275, _, recipe001, checked001⟩,
   ⟨25237156435, 0, 540921, _, recipe002, checked002⟩,
   ⟨27682427479, 0, 607817, _, recipe003, checked003⟩,
   ⟨27682427719, 1, 606325, _, recipe004, checked004⟩,
   ⟨29527929431, 0, 540907, _, recipe005, checked005⟩,
   ⟨29530018871, 0, 548971, _, recipe006, checked006⟩,
   ⟨58535719339, 0, 542949, _, recipe007, checked007⟩,
   ⟨75229343271, 0, 541161, _, recipe008, checked008⟩,
   ⟨82779717703, 1, 2688785, _, recipe009, checked009⟩,
   ⟨86604918807, 1, 610357, _, recipe010, checked010⟩,
   ⟨110328062491, 1, 2692133, _, recipe011, checked011⟩,
   ⟨110461203211, 1, 84579, _, recipe012, checked012⟩,
   ⟨112877133083, 0, 541417, _, recipe013, checked013⟩,
   ⟨113162325275, 1, 805473, _, recipe014, checked014⟩,
   ⟨117239468301, 2, 855313, _, recipe015, checked015⟩,
   ⟨161833484323, 0, 543331, _, recipe016, checked016⟩,
   ⟨162213920821, 1, 115299, _, recipe017, checked017⟩,
   ⟨164886492469, 1, 85571, _, recipe018, checked018⟩,
   ⟨169384875313, 2, 792085, _, recipe019, checked019⟩]

end QubitSettings.Seven.Census.Fourteen
