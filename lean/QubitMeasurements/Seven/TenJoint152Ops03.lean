import QubitMeasurements.Seven.TenJoint152Ops02

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint152
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector309 : Fin 14 → Fin 166 := ![72,0,1,2,3,4,5,6,7,15,9,11,12,13]

def test309 : PaidTree.Plan ledger 14 :=
  (.fork r52 7 0 (.fork r45 6 1 (.fork r26 12 1 (.fork r18 13 1 (.proved selector114 node114) (.fork r17 13 9 (.proved selector120 node120) (.fork r6 11 2 (.endCut face100) (.endCut face100)))) (.proved selector126 node126)) (.proved selector137 node137)) (.fork r45 6 1 (.fork r19 13 0 (.fork r26 12 1 (.fork r9 12 1 (.fork r2 13 9 (.fork r86 13 1 (.fork r11 10 9 (.endCut face155) (.fork r85 12 9 (.endCut face156) (.endCut face4))) (.proved selector143 node143)) (.endCut face4)) (.fork r8 12 0 (.proved selector147 node147) (.fork r11 10 9 (.fork r67 12 10 (.fork r3 13 6 (.fork r87 12 6 (.endCut face155) (.endCut face174)) (.fork r6 11 2 (.endCut face174) (.endCut face19))) (.proved selector153 node153)) (.endCut face17)))) (.fork r24 12 0 (.fork r11 10 9 (.fork r8 1 0 (.fork r3 13 0 (.fork r6 11 2 (.endCut face162) (.endCut face200)) (.fork r6 11 2 (.fork r3 13 6 (.endCut face162) (.endCut face174)) (.endCut face200))) (.fork r3 13 6 (.fork r75 6 1 (.fork r88 10 1 (.endCut face174) (.endCut face174)) (.proved selector160 node160)) (.fork r88 10 1 (.endCut face174) (.fork r2 13 9 (.fork r6 11 2 (.endCut face174) (.endCut face19)) (.endCut face174))))) (.endCut face17)) (.fork r24 12 6 (.fork r75 6 1 (.fork r25 9 1 (.endCut face132) (.fork r6 11 2 (.endCut face173) (.endCut face19))) (.fork r89 11 6 (.fork r3 13 6 (.proved selector168 node168) (.endCut face173)) (.fork r11 10 9 (.fork r6 11 2 (.endCut face174) (.endCut face19)) (.endCut face17)))) (.proved selector174 node174)))) (.proved selector203 node203)) (.fork r11 10 9 (.fork r19 13 0 (.proved selector253 node253) (.fork r19 13 1 (.fork r24 12 1 (.proved selector259 node259) (.fork r34 12 10 (.proved selector272 node272) (.fork r21 12 9 (.proved selector277 node277) (.endCut face132)))) (.fork r17 13 9 (.fork r34 12 10 (.fork r15 13 9 (.proved selector282 node282) (.proved selector289 node289)) (.fork r15 13 9 (.proved selector296 node296) (.endCut face132))) (.proved selector302 node302)))) (.proved selector308 node308))))

theorem node309 : Proves ledger selector309 :=
  PaidTree.accepted (P := test309) (by decide +kernel)

def selector310 : Fin 14 → Fin 166 := ![72,15,1,2,3,78,5,14,7,8,9,11,12,13]

def test310 : PaidTree.Plan ledger 14 :=
  (.endCut face97)

theorem node310 : Proves ledger selector310 :=
  PaidTree.accepted (P := test310) (by decide +kernel)

def selector311 : Fin 14 → Fin 166 := ![72,15,1,78,3,4,5,14,7,8,9,11,12,13]

def test311 : PaidTree.Plan ledger 14 :=
  (.fork r51 12 11 (.fork r17 13 1 (.endCut face209) (.endCut face210)) (.endCut face143))

theorem node311 : Proves ledger selector311 :=
  PaidTree.accepted (P := test311) (by decide +kernel)

def selector312 : Fin 14 → Fin 166 := ![72,15,1,2,78,4,5,14,7,8,9,11,12,13]

def test312 : PaidTree.Plan ledger 14 :=
  (.endCut face85)

theorem node312 : Proves ledger selector312 :=
  PaidTree.accepted (P := test312) (by decide +kernel)

def selector313 : Fin 14 → Fin 166 := ![72,78,1,2,3,4,5,14,7,8,9,11,12,13]

def test313 : PaidTree.Plan ledger 14 :=
  (.fork r6 11 2 (.endCut face211) (.endCut face212))

theorem node313 : Proves ledger selector313 :=
  PaidTree.accepted (P := test313) (by decide +kernel)

def selector314 : Fin 14 → Fin 166 := ![72,76,78,2,3,4,5,14,7,8,9,11,67,13]

def test314 : PaidTree.Plan ledger 14 :=
  (.endCut face213)

theorem node314 : Proves ledger selector314 :=
  PaidTree.accepted (P := test314) (by decide +kernel)

def selector315 : Fin 14 → Fin 166 := ![72,15,78,2,76,4,5,14,7,8,9,11,67,13]

def test315 : PaidTree.Plan ledger 14 :=
  (.endCut face214)

theorem node315 : Proves ledger selector315 :=
  PaidTree.accepted (P := test315) (by decide +kernel)

def selector316 : Fin 14 → Fin 166 := ![76,15,78,2,3,4,5,14,7,8,9,11,67,13]

def test316 : PaidTree.Plan ledger 14 :=
  (.fork r106 12 1 (.endCut face261) (.endCut face261))

theorem node316 : Proves ledger selector316 :=
  PaidTree.accepted (P := test316) (by decide +kernel)

def selector317 : Fin 14 → Fin 166 := ![72,15,78,2,3,4,5,14,7,8,9,11,67,13]

theorem node317 : Proves ledger selector317 := by
  refine divide (g := {1,4,0}) (t := 76) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 76) node314 (by decide +kernel)
  · exact take_child (i := 4) (t := 76) node315 (by decide +kernel)
  · exact take_child (i := 0) (t := 76) node316 (by decide +kernel)

def selector318 : Fin 14 → Fin 166 := ![72,15,78,2,3,4,5,14,7,8,9,11,12,13]

def test318 : PaidTree.Plan ledger 14 :=
  (.fork r21 12 1 (.fork r47 12 1 (.proved selector317 node317) (.endCut face212)) (.endCut face212))

theorem node318 : Proves ledger selector318 :=
  PaidTree.accepted (P := test318) (by decide +kernel)

def selector319 : Fin 14 → Fin 166 := ![78,15,1,2,17,4,5,14,7,133,18,11,43,23]

def test319 : PaidTree.Plan ledger 14 :=
  (.endCut face85)

theorem node319 : Proves ledger selector319 :=
  PaidTree.accepted (P := test319) (by decide +kernel)

def selector320 : Fin 14 → Fin 166 := ![78,15,1,2,3,17,5,14,7,133,18,11,43,23]

def test320 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node320 : Proves ledger selector320 :=
  PaidTree.accepted (P := test320) (by decide +kernel)

def selector321 : Fin 14 → Fin 166 := ![78,17,1,2,49,4,5,14,7,133,18,11,43,23]

def test321 : PaidTree.Plan ledger 14 :=
  (.endCut face85)

theorem node321 : Proves ledger selector321 :=
  PaidTree.accepted (P := test321) (by decide +kernel)

def selector322 : Fin 14 → Fin 166 := ![78,17,1,2,3,49,5,14,7,133,18,11,43,23]

def test322 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node322 : Proves ledger selector322 :=
  PaidTree.accepted (P := test322) (by decide +kernel)

def selector323 : Fin 14 → Fin 166 := ![78,17,1,2,3,4,5,14,7,133,49,11,43,23]

def test323 : PaidTree.Plan ledger 14 :=
  (.endCut face216)

theorem node323 : Proves ledger selector323 :=
  PaidTree.accepted (P := test323) (by decide +kernel)

def selector324 : Fin 14 → Fin 166 := ![78,17,49,2,3,4,5,14,7,133,18,11,43,23]

def test324 : PaidTree.Plan ledger 14 :=
  (.endCut face261)

theorem node324 : Proves ledger selector324 :=
  PaidTree.accepted (P := test324) (by decide +kernel)

def selector325 : Fin 14 → Fin 166 := ![78,17,1,2,134,4,49,14,7,133,18,36,43,23]

def test325 : PaidTree.Plan ledger 14 :=
  (.endCut face85)

theorem node325 : Proves ledger selector325 :=
  PaidTree.accepted (P := test325) (by decide +kernel)

def selector326 : Fin 14 → Fin 166 := ![78,17,1,2,3,134,49,14,7,133,18,36,43,23]

def test326 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node326 : Proves ledger selector326 :=
  PaidTree.accepted (P := test326) (by decide +kernel)

def selector327 : Fin 14 → Fin 166 := ![78,17,134,2,3,4,49,14,7,133,18,36,43,23]

def test327 : PaidTree.Plan ledger 14 :=
  (.endCut face261)

theorem node327 : Proves ledger selector327 :=
  PaidTree.accepted (P := test327) (by decide +kernel)

def selector328 : Fin 14 → Fin 166 := ![78,17,1,134,3,4,49,14,7,133,18,36,43,23]

def test328 : PaidTree.Plan ledger 14 :=
  (.endCut face209)

theorem node328 : Proves ledger selector328 :=
  PaidTree.accepted (P := test328) (by decide +kernel)

def selector329 : Fin 14 → Fin 166 := ![78,17,1,2,3,4,49,134,7,133,18,36,43,23]

def test329 : PaidTree.Plan ledger 14 :=
  (.fork r107 13 10 (.endCut face217) (.endCut face216))

theorem node329 : Proves ledger selector329 :=
  PaidTree.accepted (P := test329) (by decide +kernel)

def selector330 : Fin 14 → Fin 166 := ![78,17,1,2,3,4,49,14,7,134,18,36,43,23]

def test330 : PaidTree.Plan ledger 14 :=
  (.fork r107 13 10 (.endCut face17) (.endCut face132))

theorem node330 : Proves ledger selector330 :=
  PaidTree.accepted (P := test330) (by decide +kernel)

def selector331 : Fin 14 → Fin 166 := ![78,17,1,2,3,4,49,14,7,133,18,36,43,23]

theorem node331 : Proves ledger selector331 := by
  refine divide (g := {4,5,2,3,7,9}) (t := 134) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 134) node325 (by decide +kernel)
  · exact take_child (i := 5) (t := 134) node326 (by decide +kernel)
  · exact take_child (i := 2) (t := 134) node327 (by decide +kernel)
  · exact take_child (i := 3) (t := 134) node328 (by decide +kernel)
  · exact take_child (i := 7) (t := 134) node329 (by decide +kernel)
  · exact take_child (i := 9) (t := 134) node330 (by decide +kernel)

def selector332 : Fin 14 → Fin 166 := ![78,17,1,2,3,4,49,14,7,133,18,11,43,23]

def test332 : PaidTree.Plan ledger 14 :=
  (.fork r6 11 2 (.proved selector331 node331) (.endCut face261))

theorem node332 : Proves ledger selector332 :=
  PaidTree.accepted (P := test332) (by decide +kernel)

def selector333 : Fin 14 → Fin 166 := ![78,17,1,2,3,4,5,14,7,133,18,11,43,23]

theorem node333 : Proves ledger selector333 := by
  refine divide (g := {4,5,10,2,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 49) node321 (by decide +kernel)
  · exact take_child (i := 5) (t := 49) node322 (by decide +kernel)
  · exact take_child (i := 10) (t := 49) node323 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node324 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node332 (by decide +kernel)

def selector334 : Fin 14 → Fin 166 := ![78,15,1,17,3,4,5,14,7,133,18,11,43,23]

def test334 : PaidTree.Plan ledger 14 :=
  (.endCut face209)

theorem node334 : Proves ledger selector334 :=
  PaidTree.accepted (P := test334) (by decide +kernel)

def selector335 : Fin 14 → Fin 166 := ![78,15,17,2,3,4,5,14,7,133,18,11,43,23]

def test335 : PaidTree.Plan ledger 14 :=
  (.endCut face261)

theorem node335 : Proves ledger selector335 :=
  PaidTree.accepted (P := test335) (by decide +kernel)

def selector336 : Fin 14 → Fin 166 := ![78,15,1,2,3,123,17,86,7,133,18,11,43,141]

def test336 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node336 : Proves ledger selector336 :=
  PaidTree.accepted (P := test336) (by decide +kernel)

def selector337 : Fin 14 → Fin 166 := ![78,15,123,2,3,4,17,86,7,133,18,11,43,141]

def test337 : PaidTree.Plan ledger 14 :=
  (.endCut face259)

theorem node337 : Proves ledger selector337 :=
  PaidTree.accepted (P := test337) (by decide +kernel)

def selector338 : Fin 14 → Fin 166 := ![78,15,1,123,3,4,17,86,7,133,18,11,43,141]

def test338 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node338 : Proves ledger selector338 :=
  PaidTree.accepted (P := test338) (by decide +kernel)

def selector339 : Fin 14 → Fin 166 := ![78,15,1,2,3,4,17,86,7,133,123,11,43,141]

def test339 : PaidTree.Plan ledger 14 :=
  (.fork r6 11 2 (.fork r108 13 1 (.endCut face220) (.endCut face221)) (.endCut face259))

theorem node339 : Proves ledger selector339 :=
  PaidTree.accepted (P := test339) (by decide +kernel)

def selector340 : Fin 14 → Fin 166 := ![78,15,1,2,3,4,17,86,7,133,18,11,43,141]

theorem node340 : Proves ledger selector340 := by
  refine divide (g := {5,2,3,10}) (t := 123) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 123) node336 (by decide +kernel)
  · exact take_child (i := 2) (t := 123) node337 (by decide +kernel)
  · exact take_child (i := 3) (t := 123) node338 (by decide +kernel)
  · exact take_child (i := 10) (t := 123) node339 (by decide +kernel)

def selector341 : Fin 14 → Fin 166 := ![86,15,1,2,3,137,17,14,7,133,18,11,43,23]

def test341 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node341 : Proves ledger selector341 :=
  PaidTree.accepted (P := test341) (by decide +kernel)

def selector342 : Fin 14 → Fin 166 := ![86,15,1,2,137,4,17,14,7,133,18,11,43,23]

def test342 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node342 : Proves ledger selector342 :=
  PaidTree.accepted (P := test342) (by decide +kernel)

def selector343 : Fin 14 → Fin 166 := ![86,15,1,137,3,4,17,14,7,133,18,11,43,23]

def test343 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node343 : Proves ledger selector343 :=
  PaidTree.accepted (P := test343) (by decide +kernel)

def selector344 : Fin 14 → Fin 166 := ![86,15,137,2,3,4,17,14,7,133,18,11,43,23]

def test344 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node344 : Proves ledger selector344 :=
  PaidTree.accepted (P := test344) (by decide +kernel)

def selector345 : Fin 14 → Fin 166 := ![86,15,32,2,3,4,17,14,7,137,18,11,43,23]

def test345 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node345 : Proves ledger selector345 :=
  PaidTree.accepted (P := test345) (by decide +kernel)

def selector346 : Fin 14 → Fin 166 := ![86,15,1,2,3,32,17,14,7,137,18,11,43,23]

def test346 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node346 : Proves ledger selector346 :=
  PaidTree.accepted (P := test346) (by decide +kernel)

def selector347 : Fin 14 → Fin 166 := ![86,32,1,2,3,4,17,14,7,137,18,11,43,23]

def test347 : PaidTree.Plan ledger 14 :=
  (.fork r112 11 9 (.fork r111 10 9 (.endCut face223) (.endCut face224)) (.endCut face17))

theorem node347 : Proves ledger selector347 :=
  PaidTree.accepted (P := test347) (by decide +kernel)

def selector348 : Fin 14 → Fin 166 := ![86,15,1,2,32,4,17,14,7,137,18,11,43,23]

def test348 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node348 : Proves ledger selector348 :=
  PaidTree.accepted (P := test348) (by decide +kernel)

def selector349 : Fin 14 → Fin 166 := ![86,15,1,32,3,4,17,14,7,137,18,11,43,23]

def test349 : PaidTree.Plan ledger 14 :=
  (.endCut face152)

theorem node349 : Proves ledger selector349 :=
  PaidTree.accepted (P := test349) (by decide +kernel)

def selector350 : Fin 14 → Fin 166 := ![86,15,1,2,3,4,17,14,7,137,18,11,43,23]

theorem node350 : Proves ledger selector350 := by
  refine divide (g := {2,5,1,4,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 32) node345 (by decide +kernel)
  · exact take_child (i := 5) (t := 32) node346 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node347 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node348 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node349 (by decide +kernel)

def selector351 : Fin 14 → Fin 166 := ![86,15,1,2,3,4,17,14,7,133,18,11,43,23]

theorem node351 : Proves ledger selector351 := by
  refine divide (g := {5,4,3,2,9}) (t := 137) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 137) node341 (by decide +kernel)
  · exact take_child (i := 4) (t := 137) node342 (by decide +kernel)
  · exact take_child (i := 3) (t := 137) node343 (by decide +kernel)
  · exact take_child (i := 2) (t := 137) node344 (by decide +kernel)
  · exact take_child (i := 9) (t := 137) node350 (by decide +kernel)

def selector352 : Fin 14 → Fin 166 := ![78,15,1,2,3,4,17,14,7,133,18,11,43,23]

def test352 : PaidTree.Plan ledger 14 :=
  (.fork r113 7 0 (.fork r110 13 0 (.proved selector340 node340) (.fork r6 11 2 (.fork r109 13 7 (.endCut face222) (.endCut face174)) (.endCut face200))) (.proved selector351 node351))

theorem node352 : Proves ledger selector352 :=
  PaidTree.accepted (P := test352) (by decide +kernel)

def selector353 : Fin 14 → Fin 166 := ![78,15,1,2,3,4,5,14,7,133,18,11,43,23]

theorem node353 : Proves ledger selector353 := by
  refine divide (g := {4,5,1,3,2,6}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 17) node319 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node320 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node333 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node334 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node335 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node352 (by decide +kernel)

def selector354 : Fin 14 → Fin 166 := ![91,18,1,2,140,4,5,14,7,133,138,109,43,143]

def test354 : PaidTree.Plan ledger 14 :=
  (.endCut face85)

theorem node354 : Proves ledger selector354 :=
  PaidTree.accepted (P := test354) (by decide +kernel)

def selector355 : Fin 14 → Fin 166 := ![91,18,1,2,3,140,5,14,7,133,138,109,43,143]

def test355 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node355 : Proves ledger selector355 :=
  PaidTree.accepted (P := test355) (by decide +kernel)

def selector356 : Fin 14 → Fin 166 := ![91,18,1,140,3,4,5,14,7,133,138,109,43,143]

def test356 : PaidTree.Plan ledger 14 :=
  (.endCut face209)

theorem node356 : Proves ledger selector356 :=
  PaidTree.accepted (P := test356) (by decide +kernel)

def selector357 : Fin 14 → Fin 166 := ![91,18,140,2,3,4,5,14,7,133,138,109,43,143]

def test357 : PaidTree.Plan ledger 14 :=
  (.endCut face225)

theorem node357 : Proves ledger selector357 :=
  PaidTree.accepted (P := test357) (by decide +kernel)

def selector358 : Fin 14 → Fin 166 := ![91,18,1,2,3,112,5,14,7,140,138,109,43,143]

def test358 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node358 : Proves ledger selector358 :=
  PaidTree.accepted (P := test358) (by decide +kernel)

def selector359 : Fin 14 → Fin 166 := ![91,18,112,2,3,4,5,14,7,140,138,109,43,143]

def test359 : PaidTree.Plan ledger 14 :=
  (.endCut face225)

theorem node359 : Proves ledger selector359 :=
  PaidTree.accepted (P := test359) (by decide +kernel)

def selector360 : Fin 14 → Fin 166 := ![91,18,1,2,112,4,5,14,7,140,138,109,43,143]

def test360 : PaidTree.Plan ledger 14 :=
  (.endCut face85)

theorem node360 : Proves ledger selector360 :=
  PaidTree.accepted (P := test360) (by decide +kernel)

def selector361 : Fin 14 → Fin 166 := ![91,18,1,112,3,4,5,14,7,140,138,109,43,143]

def test361 : PaidTree.Plan ledger 14 :=
  (.endCut face209)

theorem node361 : Proves ledger selector361 :=
  PaidTree.accepted (P := test361) (by decide +kernel)

def selector362 : Fin 14 → Fin 166 := ![91,18,1,2,3,83,5,112,7,140,138,109,43,143]

def test362 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node362 : Proves ledger selector362 :=
  PaidTree.accepted (P := test362) (by decide +kernel)

def selector363 : Fin 14 → Fin 166 := ![91,18,1,2,83,4,5,112,7,140,138,109,43,143]

def test363 : PaidTree.Plan ledger 14 :=
  (.endCut face253)

theorem node363 : Proves ledger selector363 :=
  PaidTree.accepted (P := test363) (by decide +kernel)

def selector364 : Fin 14 → Fin 166 := ![91,18,83,2,3,4,5,112,7,140,138,109,43,143]

def test364 : PaidTree.Plan ledger 14 :=
  (.endCut face226)

theorem node364 : Proves ledger selector364 :=
  PaidTree.accepted (P := test364) (by decide +kernel)

def selector365 : Fin 14 → Fin 166 := ![91,83,1,2,3,4,5,112,7,140,138,109,43,143]

def test365 : PaidTree.Plan ledger 14 :=
  (.endCut face237)

theorem node365 : Proves ledger selector365 :=
  PaidTree.accepted (P := test365) (by decide +kernel)

def selector366 : Fin 14 → Fin 166 := ![91,18,1,83,3,4,5,112,7,140,138,109,43,143]

def test366 : PaidTree.Plan ledger 14 :=
  (.endCut face154)

theorem node366 : Proves ledger selector366 :=
  PaidTree.accepted (P := test366) (by decide +kernel)

def selector367 : Fin 14 → Fin 166 := ![91,18,1,2,3,4,5,112,7,140,138,109,43,143]

theorem node367 : Proves ledger selector367 := by
  refine divide (g := {5,4,2,1,3}) (t := 83) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 83) node362 (by decide +kernel)
  · exact take_child (i := 4) (t := 83) node363 (by decide +kernel)
  · exact take_child (i := 2) (t := 83) node364 (by decide +kernel)
  · exact take_child (i := 1) (t := 83) node365 (by decide +kernel)
  · exact take_child (i := 3) (t := 83) node366 (by decide +kernel)

def selector368 : Fin 14 → Fin 166 := ![91,18,1,2,3,4,5,14,7,140,138,109,43,143]

theorem node368 : Proves ledger selector368 := by
  refine divide (g := {5,2,4,3,7}) (t := 112) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 112) node358 (by decide +kernel)
  · exact take_child (i := 2) (t := 112) node359 (by decide +kernel)
  · exact take_child (i := 4) (t := 112) node360 (by decide +kernel)
  · exact take_child (i := 3) (t := 112) node361 (by decide +kernel)
  · exact take_child (i := 7) (t := 112) node367 (by decide +kernel)

def selector369 : Fin 14 → Fin 166 := ![91,140,1,2,3,4,5,14,7,133,138,109,43,143]

def test369 : PaidTree.Plan ledger 14 :=
  (.endCut face228)

theorem node369 : Proves ledger selector369 :=
  PaidTree.accepted (P := test369) (by decide +kernel)

def selector370 : Fin 14 → Fin 166 := ![148,18,1,149,3,4,5,140,7,133,138,109,43,143]

def test370 : PaidTree.Plan ledger 14 :=
  (.endCut face229)

theorem node370 : Proves ledger selector370 :=
  PaidTree.accepted (P := test370) (by decide +kernel)

def selector371 : Fin 14 → Fin 166 := ![148,18,1,2,149,4,5,140,7,133,138,109,43,143]

def test371 : PaidTree.Plan ledger 14 :=
  (.endCut face40)

theorem node371 : Proves ledger selector371 :=
  PaidTree.accepted (P := test371) (by decide +kernel)

def selector372 : Fin 14 → Fin 166 := ![148,18,1,2,3,4,5,140,7,149,138,109,43,143]

def test372 : PaidTree.Plan ledger 14 :=
  (.endCut face231)

theorem node372 : Proves ledger selector372 :=
  PaidTree.accepted (P := test372) (by decide +kernel)

def selector373 : Fin 14 → Fin 166 := ![148,18,1,2,3,149,5,140,7,133,138,109,43,143]

def test373 : PaidTree.Plan ledger 14 :=
  (.fork r114 5 1 (.endCut face146) (.endCut face32))

theorem node373 : Proves ledger selector373 :=
  PaidTree.accepted (P := test373) (by decide +kernel)

def selector374 : Fin 14 → Fin 166 := ![148,18,1,2,3,4,5,140,7,133,138,109,43,143]

theorem node374 : Proves ledger selector374 := by
  refine divide (g := {3,4,9,5}) (t := 149) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 149) node370 (by decide +kernel)
  · exact take_child (i := 4) (t := 149) node371 (by decide +kernel)
  · exact take_child (i := 9) (t := 149) node372 (by decide +kernel)
  · exact take_child (i := 5) (t := 149) node373 (by decide +kernel)

def selector375 : Fin 14 → Fin 166 := ![91,18,1,2,3,4,5,140,7,133,138,109,43,143]

def test375 : PaidTree.Plan ledger 14 :=
  (.fork r115 6 0 (.endCut face217) (.proved selector374 node374))

theorem node375 : Proves ledger selector375 :=
  PaidTree.accepted (P := test375) (by decide +kernel)

def selector376 : Fin 14 → Fin 166 := ![91,18,1,2,3,4,5,14,7,133,138,109,43,143]

theorem node376 : Proves ledger selector376 := by
  refine divide (g := {4,5,3,2,9,1,7}) (t := 140) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 140) node354 (by decide +kernel)
  · exact take_child (i := 5) (t := 140) node355 (by decide +kernel)
  · exact take_child (i := 3) (t := 140) node356 (by decide +kernel)
  · exact take_child (i := 2) (t := 140) node357 (by decide +kernel)
  · exact take_child (i := 9) (t := 140) node368 (by decide +kernel)
  · exact take_child (i := 1) (t := 140) node369 (by decide +kernel)
  · exact take_child (i := 7) (t := 140) node375 (by decide +kernel)

def selector377 : Fin 14 → Fin 166 := ![143,18,1,2,3,110,5,14,7,133,138,109,43,23]

def test377 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node377 : Proves ledger selector377 :=
  PaidTree.accepted (P := test377) (by decide +kernel)

def selector378 : Fin 14 → Fin 166 := ![143,18,1,2,110,4,5,14,7,133,138,109,43,23]

def test378 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node378 : Proves ledger selector378 :=
  PaidTree.accepted (P := test378) (by decide +kernel)

def selector379 : Fin 14 → Fin 166 := ![143,18,110,2,3,4,5,14,7,133,138,109,43,23]

def test379 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node379 : Proves ledger selector379 :=
  PaidTree.accepted (P := test379) (by decide +kernel)

def selector380 : Fin 14 → Fin 166 := ![143,110,1,2,3,4,5,14,7,133,138,109,43,23]

def test380 : PaidTree.Plan ledger 14 :=
  (.endCut face228)

theorem node380 : Proves ledger selector380 :=
  PaidTree.accepted (P := test380) (by decide +kernel)

def selector381 : Fin 14 → Fin 166 := ![143,18,1,110,3,4,5,14,7,133,138,109,43,23]

def test381 : PaidTree.Plan ledger 14 :=
  (.endCut face209)

theorem node381 : Proves ledger selector381 :=
  PaidTree.accepted (P := test381) (by decide +kernel)

def selector382 : Fin 14 → Fin 166 := ![143,18,1,2,134,4,110,14,7,133,138,109,43,23]

def test382 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node382 : Proves ledger selector382 :=
  PaidTree.accepted (P := test382) (by decide +kernel)

def selector383 : Fin 14 → Fin 166 := ![143,18,1,2,3,134,110,14,7,133,138,109,43,23]

def test383 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node383 : Proves ledger selector383 :=
  PaidTree.accepted (P := test383) (by decide +kernel)

def selector384 : Fin 14 → Fin 166 := ![143,18,1,134,3,4,110,14,7,133,138,109,43,23]

def test384 : PaidTree.Plan ledger 14 :=
  (.endCut face209)

theorem node384 : Proves ledger selector384 :=
  PaidTree.accepted (P := test384) (by decide +kernel)

def selector385 : Fin 14 → Fin 166 := ![143,18,134,2,3,4,110,14,7,133,138,109,43,23]

def test385 : PaidTree.Plan ledger 14 :=
  (.endCut face200)

theorem node385 : Proves ledger selector385 :=
  PaidTree.accepted (P := test385) (by decide +kernel)

def selector386 : Fin 14 → Fin 166 := ![143,18,1,2,3,4,110,14,7,134,138,109,43,23]

def test386 : PaidTree.Plan ledger 14 :=
  (.endCut face233)

theorem node386 : Proves ledger selector386 :=
  PaidTree.accepted (P := test386) (by decide +kernel)

def selector387 : Fin 14 → Fin 166 := ![143,18,1,2,3,4,110,134,7,133,138,109,43,23]

def test387 : PaidTree.Plan ledger 14 :=
  (.endCut face174)

theorem node387 : Proves ledger selector387 :=
  PaidTree.accepted (P := test387) (by decide +kernel)

def selector388 : Fin 14 → Fin 166 := ![143,18,1,2,3,4,110,14,7,133,138,109,43,23]

theorem node388 : Proves ledger selector388 := by
  refine divide (g := {4,5,3,2,9,7}) (t := 134) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 134) node382 (by decide +kernel)
  · exact take_child (i := 5) (t := 134) node383 (by decide +kernel)
  · exact take_child (i := 3) (t := 134) node384 (by decide +kernel)
  · exact take_child (i := 2) (t := 134) node385 (by decide +kernel)
  · exact take_child (i := 9) (t := 134) node386 (by decide +kernel)
  · exact take_child (i := 7) (t := 134) node387 (by decide +kernel)

def selector389 : Fin 14 → Fin 166 := ![143,18,1,2,3,4,5,14,7,133,138,109,43,23]

theorem node389 : Proves ledger selector389 := by
  refine divide (g := {5,4,2,1,3,6}) (t := 110) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 110) node377 (by decide +kernel)
  · exact take_child (i := 4) (t := 110) node378 (by decide +kernel)
  · exact take_child (i := 2) (t := 110) node379 (by decide +kernel)
  · exact take_child (i := 1) (t := 110) node380 (by decide +kernel)
  · exact take_child (i := 3) (t := 110) node381 (by decide +kernel)
  · exact take_child (i := 6) (t := 110) node388 (by decide +kernel)

def selector390 : Fin 14 → Fin 166 := ![147,18,1,2,83,4,5,14,7,138,9,109,43,23]

def test390 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node390 : Proves ledger selector390 :=
  PaidTree.accepted (P := test390) (by decide +kernel)

def selector391 : Fin 14 → Fin 166 := ![147,18,1,2,3,83,5,14,7,138,9,109,43,23]

def test391 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node391 : Proves ledger selector391 :=
  PaidTree.accepted (P := test391) (by decide +kernel)

def selector392 : Fin 14 → Fin 166 := ![147,18,83,2,3,4,5,14,7,138,9,109,43,23]

def test392 : PaidTree.Plan ledger 14 :=
  (.fork r118 12 9 (.fork r117 7 0 (.endCut face243) (.endCut face233)) (.endCut face193))

theorem node392 : Proves ledger selector392 :=
  PaidTree.accepted (P := test392) (by decide +kernel)

def selector393 : Fin 14 → Fin 166 := ![147,83,1,2,3,4,5,14,7,138,9,109,43,23]

def test393 : PaidTree.Plan ledger 14 :=
  (.endCut face234)

theorem node393 : Proves ledger selector393 :=
  PaidTree.accepted (P := test393) (by decide +kernel)

def selector394 : Fin 14 → Fin 166 := ![147,18,1,83,3,4,5,14,7,138,9,109,43,23]

def test394 : PaidTree.Plan ledger 14 :=
  (.endCut face154)

theorem node394 : Proves ledger selector394 :=
  PaidTree.accepted (P := test394) (by decide +kernel)

def selector395 : Fin 14 → Fin 166 := ![147,18,1,2,3,4,5,14,7,138,9,109,43,23]

theorem node395 : Proves ledger selector395 := by
  refine divide (g := {4,5,2,1,3}) (t := 83) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 83) node390 (by decide +kernel)
  · exact take_child (i := 5) (t := 83) node391 (by decide +kernel)
  · exact take_child (i := 2) (t := 83) node392 (by decide +kernel)
  · exact take_child (i := 1) (t := 83) node393 (by decide +kernel)
  · exact take_child (i := 3) (t := 83) node394 (by decide +kernel)

def selector396 : Fin 14 → Fin 166 := ![78,18,1,2,137,4,5,109,7,133,138,36,43,23]

def test396 : PaidTree.Plan ledger 14 :=
  (.endCut face253)

theorem node396 : Proves ledger selector396 :=
  PaidTree.accepted (P := test396) (by decide +kernel)

def selector397 : Fin 14 → Fin 166 := ![78,18,1,2,3,137,5,109,7,133,138,36,43,23]

def test397 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node397 : Proves ledger selector397 :=
  PaidTree.accepted (P := test397) (by decide +kernel)

def selector398 : Fin 14 → Fin 166 := ![78,18,1,137,3,4,5,109,7,133,138,36,43,23]

def test398 : PaidTree.Plan ledger 14 :=
  (.endCut face235)

theorem node398 : Proves ledger selector398 :=
  PaidTree.accepted (P := test398) (by decide +kernel)

def selector399 : Fin 14 → Fin 166 := ![78,18,137,2,3,4,5,109,7,133,138,36,43,23]

def test399 : PaidTree.Plan ledger 14 :=
  (.endCut face243)

theorem node399 : Proves ledger selector399 :=
  PaidTree.accepted (P := test399) (by decide +kernel)

def selector400 : Fin 14 → Fin 166 := ![78,18,1,2,83,4,5,109,7,154,138,70,43,23]

def test400 : PaidTree.Plan ledger 14 :=
  (.endCut face253)

theorem node400 : Proves ledger selector400 :=
  PaidTree.accepted (P := test400) (by decide +kernel)

def selector401 : Fin 14 → Fin 166 := ![78,18,1,2,3,83,5,109,7,154,138,70,43,23]

def test401 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node401 : Proves ledger selector401 :=
  PaidTree.accepted (P := test401) (by decide +kernel)

def selector402 : Fin 14 → Fin 166 := ![78,18,83,2,3,4,5,109,7,154,138,70,43,23]

def test402 : PaidTree.Plan ledger 14 :=
  (.endCut face243)

theorem node402 : Proves ledger selector402 :=
  PaidTree.accepted (P := test402) (by decide +kernel)

def selector403 : Fin 14 → Fin 166 := ![78,83,1,2,3,4,5,109,7,154,138,70,43,23]

def test403 : PaidTree.Plan ledger 14 :=
  (.endCut face237)

theorem node403 : Proves ledger selector403 :=
  PaidTree.accepted (P := test403) (by decide +kernel)

def selector404 : Fin 14 → Fin 166 := ![78,18,1,83,3,4,5,109,7,154,138,70,43,23]

def test404 : PaidTree.Plan ledger 14 :=
  (.endCut face154)

theorem node404 : Proves ledger selector404 :=
  PaidTree.accepted (P := test404) (by decide +kernel)

def selector405 : Fin 14 → Fin 166 := ![78,18,1,2,3,4,5,109,7,154,138,70,43,23]

theorem node405 : Proves ledger selector405 := by
  refine divide (g := {4,5,2,1,3}) (t := 83) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 83) node400 (by decide +kernel)
  · exact take_child (i := 5) (t := 83) node401 (by decide +kernel)
  · exact take_child (i := 2) (t := 83) node402 (by decide +kernel)
  · exact take_child (i := 1) (t := 83) node403 (by decide +kernel)
  · exact take_child (i := 3) (t := 83) node404 (by decide +kernel)

def selector406 : Fin 14 → Fin 166 := ![78,18,1,2,3,4,5,109,7,137,138,36,43,23]

def test406 : PaidTree.Plan ledger 14 :=
  (.fork r122 9 6 (.fork r46 11 2 (.proved selector405 node405) (.endCut face261)) (.endCut face247))

theorem node406 : Proves ledger selector406 :=
  PaidTree.accepted (P := test406) (by decide +kernel)

def selector407 : Fin 14 → Fin 166 := ![78,18,1,2,3,4,5,109,7,133,138,36,43,23]

theorem node407 : Proves ledger selector407 := by
  refine divide (g := {4,5,3,2,9}) (t := 137) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 137) node396 (by decide +kernel)
  · exact take_child (i := 5) (t := 137) node397 (by decide +kernel)
  · exact take_child (i := 3) (t := 137) node398 (by decide +kernel)
  · exact take_child (i := 2) (t := 137) node399 (by decide +kernel)
  · exact take_child (i := 9) (t := 137) node406 (by decide +kernel)

def selector408 : Fin 14 → Fin 166 := ![78,18,1,2,3,83,5,109,7,138,9,70,43,23]

def test408 : PaidTree.Plan ledger 14 :=
  (.endCut face146)

theorem node408 : Proves ledger selector408 :=
  PaidTree.accepted (P := test408) (by decide +kernel)

def selector409 : Fin 14 → Fin 166 := ![78,18,1,2,83,4,5,109,7,138,9,70,43,23]

def test409 : PaidTree.Plan ledger 14 :=
  (.endCut face253)

theorem node409 : Proves ledger selector409 :=
  PaidTree.accepted (P := test409) (by decide +kernel)

def selector410 : Fin 14 → Fin 166 := ![78,18,83,2,3,4,5,109,7,138,9,70,43,23]

def test410 : PaidTree.Plan ledger 14 :=
  (.endCut face243)

theorem node410 : Proves ledger selector410 :=
  PaidTree.accepted (P := test410) (by decide +kernel)

def selector411 : Fin 14 → Fin 166 := ![78,83,1,2,3,4,5,109,7,138,9,70,43,23]

def test411 : PaidTree.Plan ledger 14 :=
  (.endCut face237)

theorem node411 : Proves ledger selector411 :=
  PaidTree.accepted (P := test411) (by decide +kernel)

def selector412 : Fin 14 → Fin 166 := ![78,18,1,83,3,4,5,109,7,138,9,70,43,23]

def test412 : PaidTree.Plan ledger 14 :=
  (.endCut face154)

theorem node412 : Proves ledger selector412 :=
  PaidTree.accepted (P := test412) (by decide +kernel)

def selector413 : Fin 14 → Fin 166 := ![78,18,1,2,3,4,5,109,7,138,9,70,43,23]

theorem node413 : Proves ledger selector413 := by
  refine divide (g := {5,4,2,1,3}) (t := 83) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 83) node408 (by decide +kernel)
  · exact take_child (i := 4) (t := 83) node409 (by decide +kernel)
  · exact take_child (i := 2) (t := 83) node410 (by decide +kernel)
  · exact take_child (i := 1) (t := 83) node411 (by decide +kernel)
  · exact take_child (i := 3) (t := 83) node412 (by decide +kernel)

def selector414 : Fin 14 → Fin 166 := ![78,133,1,155,3,4,5,86,7,8,9,36,43,23]

def test414 : PaidTree.Plan ledger 14 :=
  (.fork r124 10 3 (.fork r123 11 10 (.endCut face239) (.endCut face216)) (.endCut face240))

theorem node414 : Proves ledger selector414 :=
  PaidTree.accepted (P := test414) (by decide +kernel)

def selector415 : Fin 14 → Fin 166 := ![78,133,1,2,155,4,5,86,7,8,9,36,43,23]

def test415 : PaidTree.Plan ledger 14 :=
  (.endCut face253)

theorem node415 : Proves ledger selector415 :=
  PaidTree.accepted (P := test415) (by decide +kernel)

def selector416 : Fin 14 → Fin 166 := ![78,155,1,2,3,4,5,86,7,8,9,36,43,23]

def test416 : PaidTree.Plan ledger 14 :=
  (.fork r126 5 1 (.endCut face257) (.fork r125 11 1 (.endCut face242) (.endCut face211)))

theorem node416 : Proves ledger selector416 :=
  PaidTree.accepted (P := test416) (by decide +kernel)

def selector417 : Fin 14 → Fin 166 := ![78,133,155,2,3,4,5,86,7,8,9,36,43,23]

def test417 : PaidTree.Plan ledger 14 :=
  (.endCut face243)

theorem node417 : Proves ledger selector417 :=
  PaidTree.accepted (P := test417) (by decide +kernel)

def selector418 : Fin 14 → Fin 166 := ![78,133,1,2,3,4,5,86,7,8,9,36,43,23]

theorem node418 : Proves ledger selector418 := by
  refine divide (g := {3,4,1,2}) (t := 155) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 155) node414 (by decide +kernel)
  · exact take_child (i := 4) (t := 155) node415 (by decide +kernel)
  · exact take_child (i := 1) (t := 155) node416 (by decide +kernel)
  · exact take_child (i := 2) (t := 155) node417 (by decide +kernel)

def selector419 : Fin 14 → Fin 166 := ![86,133,1,2,134,4,5,14,7,8,9,153,43,23]

def test419 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node419 : Proves ledger selector419 :=
  PaidTree.accepted (P := test419) (by decide +kernel)

def selector420 : Fin 14 → Fin 166 := ![86,133,1,2,3,134,5,14,7,8,9,153,43,23]

def test420 : PaidTree.Plan ledger 14 :=
  (.endCut face57)

theorem node420 : Proves ledger selector420 :=
  PaidTree.accepted (P := test420) (by decide +kernel)

def selector421 : Fin 14 → Fin 166 := ![86,133,134,2,3,4,5,14,7,8,9,153,43,23]

def test421 : PaidTree.Plan ledger 14 :=
  (.endCut face261)

theorem node421 : Proves ledger selector421 :=
  PaidTree.accepted (P := test421) (by decide +kernel)

def selector422 : Fin 14 → Fin 166 := ![86,133,1,134,3,4,5,14,7,8,9,153,43,23]

def test422 : PaidTree.Plan ledger 14 :=
  (.endCut face209)

theorem node422 : Proves ledger selector422 :=
  PaidTree.accepted (P := test422) (by decide +kernel)

def selector423 : Fin 14 → Fin 166 := ![86,133,1,2,3,4,5,134,7,8,9,153,43,23]

def test423 : PaidTree.Plan ledger 14 :=
  (.fork r127 11 2 (.endCut face244) (.endCut face261))

theorem node423 : Proves ledger selector423 :=
  PaidTree.accepted (P := test423) (by decide +kernel)

def selector424 : Fin 14 → Fin 166 := ![86,134,1,2,3,4,5,14,7,8,9,153,43,23]

def test424 : PaidTree.Plan ledger 14 :=
  (.endCut face211)

theorem node424 : Proves ledger selector424 :=
  PaidTree.accepted (P := test424) (by decide +kernel)

def selector425 : Fin 14 → Fin 166 := ![86,133,1,2,3,4,5,14,7,8,9,153,43,23]

theorem node425 : Proves ledger selector425 := by
  refine divide (g := {4,5,2,3,7,1}) (t := 134) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 134) node419 (by decide +kernel)
  · exact take_child (i := 5) (t := 134) node420 (by decide +kernel)
  · exact take_child (i := 2) (t := 134) node421 (by decide +kernel)
  · exact take_child (i := 3) (t := 134) node422 (by decide +kernel)
  · exact take_child (i := 7) (t := 134) node423 (by decide +kernel)
  · exact take_child (i := 1) (t := 134) node424 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint152
