import QubitMeasurements.Seven.TenJoint3602Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3602
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector272 : Fin 15 → Fin 81 := ![15,30,2,3,4,5,6,35,43,49,16,11,12,13,14]

def test272 : PaidTree.Plan ledger 15 :=
  (.fork r20 5 9 (.endCut face75) (.endCut face113))

theorem node272 : Proves ledger selector272 :=
  PaidTree.accepted (P := test272) (by decide +kernel)

def selector273 : Fin 15 → Fin 81 := ![15,30,2,3,4,5,6,35,8,49,16,11,12,13,14]

theorem node273 : Proves ledger selector273 := by
  refine divide (g := {5,2,4,9,8}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 43) node268 (by decide +kernel)
  · exact take_child (i := 2) (t := 43) node269 (by decide +kernel)
  · exact take_child (i := 4) (t := 43) node270 (by decide +kernel)
  · exact take_child (i := 9) (t := 43) node271 (by decide +kernel)
  · exact take_child (i := 8) (t := 43) node272 (by decide +kernel)

def selector274 : Fin 15 → Fin 81 := ![15,41,45,3,4,5,6,42,35,44,16,11,12,13,14]

def test274 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 15 → Fin 81 := ![15,41,2,3,45,5,6,42,35,44,16,11,12,13,14]

def test275 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node275 : Proves ledger selector275 :=
  PaidTree.accepted (P := test275) (by decide +kernel)

def selector276 : Fin 15 → Fin 81 := ![45,41,39,3,4,5,6,42,35,44,16,11,12,13,14]

def test276 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 15 → Fin 81 := ![45,41,2,3,39,5,6,42,35,44,16,11,12,13,14]

def test277 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node277 : Proves ledger selector277 :=
  PaidTree.accepted (P := test277) (by decide +kernel)

def selector278 : Fin 15 → Fin 81 := ![45,41,2,3,4,5,6,39,35,44,16,11,12,13,14]

def test278 : PaidTree.Plan ledger 15 :=
  (.endCut face113)

theorem node278 : Proves ledger selector278 :=
  PaidTree.accepted (P := test278) (by decide +kernel)

def selector279 : Fin 15 → Fin 81 := ![45,41,2,39,4,5,6,42,35,44,16,11,12,13,14]

def test279 : PaidTree.Plan ledger 15 :=
  (.endCut face115)

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 15 → Fin 81 := ![45,41,2,3,4,39,6,42,35,44,16,11,12,13,14]

def test280 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 15 → Fin 81 := ![45,41,2,3,4,5,39,42,35,44,16,11,12,13,14]

def test281 : PaidTree.Plan ledger 15 :=
  (.endCut face120)

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 15 → Fin 81 := ![45,41,2,3,4,5,6,42,35,44,16,11,12,13,14]

theorem node282 : Proves ledger selector282 := by
  refine divide (g := {2,4,7,3,5,6}) (t := 39) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 39) node276 (by decide +kernel)
  · exact take_child (i := 4) (t := 39) node277 (by decide +kernel)
  · exact take_child (i := 7) (t := 39) node278 (by decide +kernel)
  · exact take_child (i := 3) (t := 39) node279 (by decide +kernel)
  · exact take_child (i := 5) (t := 39) node280 (by decide +kernel)
  · exact take_child (i := 6) (t := 39) node281 (by decide +kernel)

def selector283 : Fin 15 → Fin 81 := ![15,41,2,3,4,5,6,45,35,44,16,11,12,13,14]

def test283 : PaidTree.Plan ledger 15 :=
  (.endCut face113)

theorem node283 : Proves ledger selector283 :=
  PaidTree.accepted (P := test283) (by decide +kernel)

def selector284 : Fin 15 → Fin 81 := ![15,41,2,3,4,5,6,42,35,44,16,11,12,13,14]

theorem node284 : Proves ledger selector284 := by
  refine divide (g := {2,4,0,7}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 45) node274 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node275 (by decide +kernel)
  · exact take_child (i := 0) (t := 45) node282 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node283 (by decide +kernel)

def selector285 : Fin 15 → Fin 81 := ![15,30,2,3,4,21,6,49,8,9,16,11,12,13,14]

def test285 : PaidTree.Plan ledger 15 :=
  (.endCut face75)

theorem node285 : Proves ledger selector285 :=
  PaidTree.accepted (P := test285) (by decide +kernel)

def selector286 : Fin 15 → Fin 81 := ![15,30,2,3,4,5,6,49,8,21,16,11,12,13,14]

def test286 : PaidTree.Plan ledger 15 :=
  (.fork r20 5 7 (.endCut face75) (.endCut face113))

theorem node286 : Proves ledger selector286 :=
  PaidTree.accepted (P := test286) (by decide +kernel)

def selector287 : Fin 15 → Fin 81 := ![15,30,21,3,4,5,6,49,8,9,16,11,12,13,14]

def test287 : PaidTree.Plan ledger 15 :=
  (.endCut face116)

theorem node287 : Proves ledger selector287 :=
  PaidTree.accepted (P := test287) (by decide +kernel)

def selector288 : Fin 15 → Fin 81 := ![15,30,2,3,4,5,6,49,8,9,16,11,12,13,14]

theorem node288 : Proves ledger selector288 := by
  refine divide (g := {5,9,2}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 21) node285 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node286 (by decide +kernel)
  · exact take_child (i := 2) (t := 21) node287 (by decide +kernel)

def selector289 : Fin 15 → Fin 81 := ![0,30,2,3,4,21,6,42,15,9,16,11,12,13,14]

def test289 : PaidTree.Plan ledger 15 :=
  (.endCut face79)

theorem node289 : Proves ledger selector289 :=
  PaidTree.accepted (P := test289) (by decide +kernel)

def selector290 : Fin 15 → Fin 81 := ![0,41,40,3,4,5,6,42,15,21,16,11,12,13,14]

def test290 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node290 : Proves ledger selector290 :=
  PaidTree.accepted (P := test290) (by decide +kernel)

def selector291 : Fin 15 → Fin 81 := ![0,41,2,3,40,5,6,42,15,21,16,11,12,13,14]

def test291 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node291 : Proves ledger selector291 :=
  PaidTree.accepted (P := test291) (by decide +kernel)

def selector292 : Fin 15 → Fin 81 := ![0,41,2,3,4,40,6,42,15,21,16,11,12,13,14]

def test292 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node292 : Proves ledger selector292 :=
  PaidTree.accepted (P := test292) (by decide +kernel)

def selector293 : Fin 15 → Fin 81 := ![0,41,2,3,4,5,6,40,15,21,16,11,12,13,14]

def test293 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node293 : Proves ledger selector293 :=
  PaidTree.accepted (P := test293) (by decide +kernel)

def selector294 : Fin 15 → Fin 81 := ![0,41,2,3,4,5,6,42,40,21,16,11,12,13,14]

def test294 : PaidTree.Plan ledger 15 :=
  (.endCut face122)

theorem node294 : Proves ledger selector294 :=
  PaidTree.accepted (P := test294) (by decide +kernel)

def selector295 : Fin 15 → Fin 81 := ![0,41,2,3,4,5,6,42,15,21,16,11,12,13,14]

theorem node295 : Proves ledger selector295 := by
  refine divide (g := {2,4,5,7,8}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 40) node290 (by decide +kernel)
  · exact take_child (i := 4) (t := 40) node291 (by decide +kernel)
  · exact take_child (i := 5) (t := 40) node292 (by decide +kernel)
  · exact take_child (i := 7) (t := 40) node293 (by decide +kernel)
  · exact take_child (i := 8) (t := 40) node294 (by decide +kernel)

def selector296 : Fin 15 → Fin 81 := ![0,30,2,3,4,5,6,42,15,21,16,11,12,13,14]

def test296 : PaidTree.Plan ledger 15 :=
  (.fork r17 7 1 (.endCut face158) (.proved selector295 node295))

theorem node296 : Proves ledger selector296 :=
  PaidTree.accepted (P := test296) (by decide +kernel)

def selector297 : Fin 15 → Fin 81 := ![0,30,21,3,4,18,6,42,15,9,16,11,12,13,14]

def test297 : PaidTree.Plan ledger 15 :=
  (.endCut face79)

theorem node297 : Proves ledger selector297 :=
  PaidTree.accepted (P := test297) (by decide +kernel)

def selector298 : Fin 15 → Fin 81 := ![0,30,21,3,4,5,6,42,15,18,16,11,12,13,14]

def test298 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node298 : Proves ledger selector298 :=
  PaidTree.accepted (P := test298) (by decide +kernel)

def selector299 : Fin 15 → Fin 81 := ![0,30,21,3,18,5,6,42,15,9,16,11,12,13,14]

def test299 : PaidTree.Plan ledger 15 :=
  (.endCut face123)

theorem node299 : Proves ledger selector299 :=
  PaidTree.accepted (P := test299) (by decide +kernel)

def selector300 : Fin 15 → Fin 81 := ![0,30,21,3,4,5,6,42,15,9,16,11,12,13,14]

theorem node300 : Proves ledger selector300 := by
  refine divide (g := {5,9,4}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 18) node297 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node298 (by decide +kernel)
  · exact take_child (i := 4) (t := 18) node299 (by decide +kernel)

def selector301 : Fin 15 → Fin 81 := ![0,30,2,3,4,5,6,42,15,9,16,11,12,13,14]

theorem node301 : Proves ledger selector301 := by
  refine divide (g := {5,9,2}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 21) node289 (by decide +kernel)
  · exact take_child (i := 9) (t := 21) node296 (by decide +kernel)
  · exact take_child (i := 2) (t := 21) node300 (by decide +kernel)

def selector302 : Fin 15 → Fin 81 := ![0,30,2,3,4,5,6,42,8,9,16,11,12,13,14]

def test302 : PaidTree.Plan ledger 15 :=
  (.fork r8 0 8 (.fork r21 9 7 (.fork r14 7 8 (.proved selector273 node273) (.fork r17 7 1 (.fork r20 5 9 (.endCut face75) (.endCut face113)) (.fork r20 5 9 (.endCut face263) (.proved selector284 node284)))) (.proved selector288 node288)) (.proved selector301 node301))

theorem node302 : Proves ledger selector302 :=
  PaidTree.accepted (P := test302) (by decide +kernel)

def selector303 : Fin 15 → Fin 81 := ![0,30,2,3,4,5,6,7,8,9,16,11,12,13,14]

theorem node303 : Proves ledger selector303 := by
  refine divide (g := {5,9,0,7}) (t := 42) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 42) node175 (by decide +kernel)
  · exact take_child (i := 9) (t := 42) node245 (by decide +kernel)
  · exact take_child (i := 0) (t := 42) node267 (by decide +kernel)
  · exact take_child (i := 7) (t := 42) node302 (by decide +kernel)

def selector304 : Fin 15 → Fin 81 := ![0,30,2,3,4,5,6,7,8,9,10,11,12,13,14]

def test304 : PaidTree.Plan ledger 15 :=
  (.fork r7 3 10 (.proved selector165 node165) (.proved selector303 node303))

theorem node304 : Proves ledger selector304 :=
  PaidTree.accepted (P := test304) (by decide +kernel)

def selector305 : Fin 15 → Fin 81 := ![26,30,1,2,16,4,6,15,8,9,10,11,12,13,14]

def test305 : PaidTree.Plan ledger 15 :=
  (.endCut face124)

theorem node305 : Proves ledger selector305 :=
  PaidTree.accepted (P := test305) (by decide +kernel)

def selector306 : Fin 15 → Fin 81 := ![0,30,1,2,16,4,6,15,26,9,10,11,12,13,14]

def test306 : PaidTree.Plan ledger 15 :=
  (.endCut face125)

theorem node306 : Proves ledger selector306 :=
  PaidTree.accepted (P := test306) (by decide +kernel)

def selector307 : Fin 15 → Fin 81 := ![0,30,1,26,16,4,6,15,8,9,10,11,12,13,14]

def test307 : PaidTree.Plan ledger 15 :=
  (.endCut face129)

theorem node307 : Proves ledger selector307 :=
  PaidTree.accepted (P := test307) (by decide +kernel)

def selector308 : Fin 15 → Fin 81 := ![0,30,1,2,26,4,6,15,8,9,10,11,12,13,14]

def test308 : PaidTree.Plan ledger 15 :=
  (.endCut face127)

theorem node308 : Proves ledger selector308 :=
  PaidTree.accepted (P := test308) (by decide +kernel)

def selector309 : Fin 15 → Fin 81 := ![0,30,1,2,16,4,6,15,8,9,10,11,12,13,14]

theorem node309 : Proves ledger selector309 := by
  refine divide (g := {0,8,3,4}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 26) node305 (by decide +kernel)
  · exact take_child (i := 8) (t := 26) node306 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node307 (by decide +kernel)
  · exact take_child (i := 4) (t := 26) node308 (by decide +kernel)

def selector310 : Fin 15 → Fin 81 := ![26,15,1,2,16,4,6,7,8,9,10,11,12,13,14]

def test310 : PaidTree.Plan ledger 15 :=
  (.endCut face0)

theorem node310 : Proves ledger selector310 :=
  PaidTree.accepted (P := test310) (by decide +kernel)

def selector311 : Fin 15 → Fin 81 := ![0,15,1,2,16,4,6,7,26,9,10,11,12,13,14]

def test311 : PaidTree.Plan ledger 15 :=
  (.endCut face13)

theorem node311 : Proves ledger selector311 :=
  PaidTree.accepted (P := test311) (by decide +kernel)

def selector312 : Fin 15 → Fin 81 := ![0,15,1,2,26,4,6,7,8,9,10,11,12,13,14]

def test312 : PaidTree.Plan ledger 15 :=
  (.endCut face127)

theorem node312 : Proves ledger selector312 :=
  PaidTree.accepted (P := test312) (by decide +kernel)

def selector313 : Fin 15 → Fin 81 := ![0,15,1,26,16,4,6,7,8,9,10,11,12,13,14]

def test313 : PaidTree.Plan ledger 15 :=
  (.endCut face129)

theorem node313 : Proves ledger selector313 :=
  PaidTree.accepted (P := test313) (by decide +kernel)

def selector314 : Fin 15 → Fin 81 := ![0,15,1,2,16,4,6,7,8,9,10,11,12,13,14]

theorem node314 : Proves ledger selector314 := by
  refine divide (g := {0,8,4,3}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 26) node310 (by decide +kernel)
  · exact take_child (i := 8) (t := 26) node311 (by decide +kernel)
  · exact take_child (i := 4) (t := 26) node312 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node313 (by decide +kernel)

def selector315 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,6,50,15,9,16,11,12,13,14]

def test315 : PaidTree.Plan ledger 15 :=
  (.endCut face130)

theorem node315 : Proves ledger selector315 :=
  PaidTree.accepted (P := test315) (by decide +kernel)

def selector316 : Fin 15 → Fin 81 := ![0,50,1,2,3,4,6,7,15,9,16,11,12,13,14]

def test316 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node316 : Proves ledger selector316 :=
  PaidTree.accepted (P := test316) (by decide +kernel)

def selector317 : Fin 15 → Fin 81 := ![0,30,1,2,3,50,6,32,15,9,16,11,12,13,14]

def test317 : PaidTree.Plan ledger 15 :=
  (.endCut face130)

theorem node317 : Proves ledger selector317 :=
  PaidTree.accepted (P := test317) (by decide +kernel)

def selector318 : Fin 15 → Fin 81 := ![0,32,1,2,3,50,6,7,15,9,16,11,12,13,14]

def test318 : PaidTree.Plan ledger 15 :=
  (.endCut face263)

theorem node318 : Proves ledger selector318 :=
  PaidTree.accepted (P := test318) (by decide +kernel)

def selector319 : Fin 15 → Fin 81 := ![0,30,1,32,3,50,6,7,15,9,16,11,12,13,14]

def test319 : PaidTree.Plan ledger 15 :=
  (.endCut face133)

theorem node319 : Proves ledger selector319 :=
  PaidTree.accepted (P := test319) (by decide +kernel)

def selector320 : Fin 15 → Fin 81 := ![0,30,1,2,3,50,6,7,15,9,16,11,12,13,14]

theorem node320 : Proves ledger selector320 := by
  refine divide (g := {7,1,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 32) node317 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node318 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node319 (by decide +kernel)

def selector321 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,6,7,15,9,16,11,12,13,14]

theorem node321 : Proves ledger selector321 := by
  refine divide (g := {7,1,5}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 50) node315 (by decide +kernel)
  · exact take_child (i := 1) (t := 50) node316 (by decide +kernel)
  · exact take_child (i := 5) (t := 50) node320 (by decide +kernel)

def selector322 : Fin 15 → Fin 81 := ![15,30,1,2,3,4,6,50,8,9,16,11,12,13,14]

def test322 : PaidTree.Plan ledger 15 :=
  (.endCut face132)

theorem node322 : Proves ledger selector322 :=
  PaidTree.accepted (P := test322) (by decide +kernel)

def selector323 : Fin 15 → Fin 81 := ![15,50,1,2,3,4,6,7,8,9,16,11,12,13,14]

def test323 : PaidTree.Plan ledger 15 :=
  (.endCut face1)

theorem node323 : Proves ledger selector323 :=
  PaidTree.accepted (P := test323) (by decide +kernel)

def selector324 : Fin 15 → Fin 81 := ![15,30,1,2,3,50,6,32,8,9,16,11,12,13,14]

def test324 : PaidTree.Plan ledger 15 :=
  (.endCut face132)

theorem node324 : Proves ledger selector324 :=
  PaidTree.accepted (P := test324) (by decide +kernel)

def selector325 : Fin 15 → Fin 81 := ![15,32,1,2,3,50,6,7,8,9,16,11,12,13,14]

def test325 : PaidTree.Plan ledger 15 :=
  (.endCut face1)

theorem node325 : Proves ledger selector325 :=
  PaidTree.accepted (P := test325) (by decide +kernel)

def selector326 : Fin 15 → Fin 81 := ![15,30,1,32,3,50,6,7,8,9,16,11,12,13,14]

def test326 : PaidTree.Plan ledger 15 :=
  (.endCut face133)

theorem node326 : Proves ledger selector326 :=
  PaidTree.accepted (P := test326) (by decide +kernel)

def selector327 : Fin 15 → Fin 81 := ![15,30,1,2,3,50,6,7,8,9,16,11,12,13,14]

theorem node327 : Proves ledger selector327 := by
  refine divide (g := {7,1,3}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 32) node324 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node325 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node326 (by decide +kernel)

def selector328 : Fin 15 → Fin 81 := ![15,30,1,2,3,4,6,7,8,9,16,11,12,13,14]

theorem node328 : Proves ledger selector328 := by
  refine divide (g := {7,1,5}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 50) node322 (by decide +kernel)
  · exact take_child (i := 1) (t := 50) node323 (by decide +kernel)
  · exact take_child (i := 5) (t := 50) node327 (by decide +kernel)

def selector329 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,6,7,8,9,10,11,12,13,14]

def test329 : PaidTree.Plan ledger 15 :=
  (.fork r7 4 10 (.fork r12 7 1 (.proved selector309 node309) (.proved selector314 node314)) (.fork r22 8 0 (.proved selector321 node321) (.proved selector328 node328)))

theorem node329 : Proves ledger selector329 :=
  PaidTree.accepted (P := test329) (by decide +kernel)

def selector330 : Fin 15 → Fin 81 := ![15,30,1,2,16,4,18,31,8,9,10,11,12,13,14]

def test330 : PaidTree.Plan ledger 15 :=
  (.endCut face134)

theorem node330 : Proves ledger selector330 :=
  PaidTree.accepted (P := test330) (by decide +kernel)

def selector331 : Fin 15 → Fin 81 := ![15,30,1,2,16,4,5,31,8,18,10,11,12,13,14]

def test331 : PaidTree.Plan ledger 15 :=
  (.fork r23 7 10 (.endCut face222) (.endCut face136))

theorem node331 : Proves ledger selector331 :=
  PaidTree.accepted (P := test331) (by decide +kernel)

def selector332 : Fin 15 → Fin 81 := ![15,30,1,2,16,18,5,31,8,9,10,11,12,13,14]

def test332 : PaidTree.Plan ledger 15 :=
  (.endCut face137)

theorem node332 : Proves ledger selector332 :=
  PaidTree.accepted (P := test332) (by decide +kernel)

def selector333 : Fin 15 → Fin 81 := ![15,30,1,2,16,4,5,31,8,9,10,11,12,13,14]

theorem node333 : Proves ledger selector333 := by
  refine divide (g := {6,9,5}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 18) node330 (by decide +kernel)
  · exact take_child (i := 9) (t := 18) node331 (by decide +kernel)
  · exact take_child (i := 5) (t := 18) node332 (by decide +kernel)

def selector334 : Fin 15 → Fin 81 := ![15,30,1,2,3,4,19,31,8,9,16,11,12,13,14]

def test334 : PaidTree.Plan ledger 15 :=
  (.endCut face132)

theorem node334 : Proves ledger selector334 :=
  PaidTree.accepted (P := test334) (by decide +kernel)

def selector335 : Fin 15 → Fin 81 := ![15,30,1,2,3,4,5,31,8,19,16,11,12,13,14]

def test335 : PaidTree.Plan ledger 15 :=
  (.endCut face136)

theorem node335 : Proves ledger selector335 :=
  PaidTree.accepted (P := test335) (by decide +kernel)

def selector336 : Fin 15 → Fin 81 := ![15,30,1,2,3,19,5,31,8,9,16,11,12,13,14]

def test336 : PaidTree.Plan ledger 15 :=
  (.endCut face223)

theorem node336 : Proves ledger selector336 :=
  PaidTree.accepted (P := test336) (by decide +kernel)

def selector337 : Fin 15 → Fin 81 := ![19,30,1,2,3,4,62,31,8,9,16,11,12,13,14]

def test337 : PaidTree.Plan ledger 15 :=
  (.endCut face132)

theorem node337 : Proves ledger selector337 :=
  PaidTree.accepted (P := test337) (by decide +kernel)

def selector338 : Fin 15 → Fin 81 := ![19,30,1,2,3,62,5,31,8,9,16,11,12,13,14]

def test338 : PaidTree.Plan ledger 15 :=
  (.endCut face223)

theorem node338 : Proves ledger selector338 :=
  PaidTree.accepted (P := test338) (by decide +kernel)

def selector339 : Fin 15 → Fin 81 := ![19,30,1,2,3,4,5,62,8,9,16,11,12,13,14]

def test339 : PaidTree.Plan ledger 15 :=
  (.endCut face221)

theorem node339 : Proves ledger selector339 :=
  PaidTree.accepted (P := test339) (by decide +kernel)

def selector340 : Fin 15 → Fin 81 := ![19,30,1,2,3,4,5,31,8,62,16,11,12,13,14]

def test340 : PaidTree.Plan ledger 15 :=
  (.endCut face136)

theorem node340 : Proves ledger selector340 :=
  PaidTree.accepted (P := test340) (by decide +kernel)

def selector341 : Fin 15 → Fin 81 := ![19,30,1,2,3,4,5,31,8,9,16,11,12,13,14]

theorem node341 : Proves ledger selector341 := by
  refine divide (g := {6,5,7,9}) (t := 62) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 62) node337 (by decide +kernel)
  · exact take_child (i := 5) (t := 62) node338 (by decide +kernel)
  · exact take_child (i := 7) (t := 62) node339 (by decide +kernel)
  · exact take_child (i := 9) (t := 62) node340 (by decide +kernel)

def selector342 : Fin 15 → Fin 81 := ![15,30,1,2,3,4,5,31,8,9,16,11,12,13,14]

theorem node342 : Proves ledger selector342 := by
  refine divide (g := {6,9,5,0}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 19) node334 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node335 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node336 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node341 (by decide +kernel)

def selector343 : Fin 15 → Fin 81 := ![15,30,1,2,3,4,5,31,8,9,10,11,12,13,14]

def test343 : PaidTree.Plan ledger 15 :=
  (.fork r7 4 10 (.proved selector333 node333) (.proved selector342 node342))

theorem node343 : Proves ledger selector343 :=
  PaidTree.accepted (P := test343) (by decide +kernel)

def selector344 : Fin 15 → Fin 81 := ![15,33,1,2,19,4,16,7,8,9,10,11,12,13,14]

def test344 : PaidTree.Plan ledger 15 :=
  (.endCut face0)

theorem node344 : Proves ledger selector344 :=
  PaidTree.accepted (P := test344) (by decide +kernel)

def selector345 : Fin 15 → Fin 81 := ![15,33,1,2,3,4,16,7,8,9,19,11,12,13,14]

def test345 : PaidTree.Plan ledger 15 :=
  (.endCut face1)

theorem node345 : Proves ledger selector345 :=
  PaidTree.accepted (P := test345) (by decide +kernel)

def selector346 : Fin 15 → Fin 81 := ![19,33,1,2,3,4,16,7,8,9,10,11,12,13,14]

def test346 : PaidTree.Plan ledger 15 :=
  (.endCut face144)

theorem node346 : Proves ledger selector346 :=
  PaidTree.accepted (P := test346) (by decide +kernel)

def selector347 : Fin 15 → Fin 81 := ![15,33,1,2,3,19,16,7,8,9,10,11,12,13,14]

def test347 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node347 : Proves ledger selector347 :=
  PaidTree.accepted (P := test347) (by decide +kernel)

def selector348 : Fin 15 → Fin 81 := ![15,33,1,2,3,4,16,7,8,9,10,11,12,13,14]

theorem node348 : Proves ledger selector348 := by
  refine divide (g := {4,10,0,5}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 19) node344 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node345 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node346 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node347 (by decide +kernel)

def selector349 : Fin 15 → Fin 81 := ![15,33,1,2,19,4,5,7,8,16,10,11,12,13,14]

def test349 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node349 : Proves ledger selector349 :=
  PaidTree.accepted (P := test349) (by decide +kernel)

def selector350 : Fin 15 → Fin 81 := ![19,33,1,2,3,4,5,7,8,16,10,11,12,13,14]

def test350 : PaidTree.Plan ledger 15 :=
  (.endCut face144)

theorem node350 : Proves ledger selector350 :=
  PaidTree.accepted (P := test350) (by decide +kernel)

def selector351 : Fin 15 → Fin 81 := ![15,33,1,2,3,19,5,7,8,16,10,11,12,13,14]

def test351 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node351 : Proves ledger selector351 :=
  PaidTree.accepted (P := test351) (by decide +kernel)

def selector352 : Fin 15 → Fin 81 := ![15,33,1,2,3,23,5,17,8,16,19,11,12,13,14]

def test352 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node352 : Proves ledger selector352 :=
  PaidTree.accepted (P := test352) (by decide +kernel)

def selector353 : Fin 15 → Fin 81 := ![15,33,1,2,23,4,5,17,8,16,19,11,12,13,14]

def test353 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node353 : Proves ledger selector353 :=
  PaidTree.accepted (P := test353) (by decide +kernel)

def selector354 : Fin 15 → Fin 81 := ![15,33,1,23,3,4,5,17,8,16,19,11,12,13,14]

def test354 : PaidTree.Plan ledger 15 :=
  (.endCut face148)

theorem node354 : Proves ledger selector354 :=
  PaidTree.accepted (P := test354) (by decide +kernel)

def selector355 : Fin 15 → Fin 81 := ![23,33,1,2,3,4,5,17,8,16,19,11,12,13,14]

def test355 : PaidTree.Plan ledger 15 :=
  (.endCut face145)

theorem node355 : Proves ledger selector355 :=
  PaidTree.accepted (P := test355) (by decide +kernel)

def selector356 : Fin 15 → Fin 81 := ![15,33,1,2,3,4,23,17,8,16,19,11,12,13,14]

def test356 : PaidTree.Plan ledger 15 :=
  (.endCut face146)

theorem node356 : Proves ledger selector356 :=
  PaidTree.accepted (P := test356) (by decide +kernel)

def selector357 : Fin 15 → Fin 81 := ![15,33,23,2,3,4,5,17,8,16,19,11,12,13,14]

def test357 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node357 : Proves ledger selector357 :=
  PaidTree.accepted (P := test357) (by decide +kernel)

def selector358 : Fin 15 → Fin 81 := ![15,33,1,2,3,4,5,17,8,16,19,11,12,13,14]

theorem node358 : Proves ledger selector358 := by
  refine divide (g := {5,4,3,0,6,2}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 23) node352 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node353 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node354 (by decide +kernel)
  · exact take_child (i := 0) (t := 23) node355 (by decide +kernel)
  · exact take_child (i := 6) (t := 23) node356 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node357 (by decide +kernel)

def selector359 : Fin 15 → Fin 81 := ![15,33,1,2,3,4,5,7,8,16,19,11,12,13,14]

def test359 : PaidTree.Plan ledger 15 :=
  (.fork r0 0 7 (.endCut face145) (.proved selector358 node358))

theorem node359 : Proves ledger selector359 :=
  PaidTree.accepted (P := test359) (by decide +kernel)

def selector360 : Fin 15 → Fin 81 := ![15,33,1,2,3,4,5,7,8,16,10,11,12,13,14]

theorem node360 : Proves ledger selector360 := by
  refine divide (g := {4,0,5,10}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 19) node349 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node350 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node351 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node359 (by decide +kernel)

def selector361 : Fin 15 → Fin 81 := ![15,51,1,2,3,53,5,7,8,16,33,11,12,13,14]

def test361 : PaidTree.Plan ledger 15 :=
  (.endCut face12)

theorem node361 : Proves ledger selector361 :=
  PaidTree.accepted (P := test361) (by decide +kernel)

def selector362 : Fin 15 → Fin 81 := ![53,51,1,2,3,4,5,7,8,16,33,11,12,13,14]

def test362 : PaidTree.Plan ledger 15 :=
  (.endCut face145)

theorem node362 : Proves ledger selector362 :=
  PaidTree.accepted (P := test362) (by decide +kernel)

def selector363 : Fin 15 → Fin 81 := ![15,51,1,2,53,4,5,7,8,16,33,11,12,13,14]

def test363 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node363 : Proves ledger selector363 :=
  PaidTree.accepted (P := test363) (by decide +kernel)

def selector364 : Fin 15 → Fin 81 := ![15,51,1,53,3,4,5,7,8,16,33,11,12,13,14]

def test364 : PaidTree.Plan ledger 15 :=
  (.endCut face148)

theorem node364 : Proves ledger selector364 :=
  PaidTree.accepted (P := test364) (by decide +kernel)

def selector365 : Fin 15 → Fin 81 := ![15,51,1,2,3,4,5,53,8,16,33,11,12,13,14]

def test365 : PaidTree.Plan ledger 15 :=
  (.endCut face136)

theorem node365 : Proves ledger selector365 :=
  PaidTree.accepted (P := test365) (by decide +kernel)

def selector366 : Fin 15 → Fin 81 := ![15,51,1,2,3,4,53,7,8,16,33,11,12,13,14]

def test366 : PaidTree.Plan ledger 15 :=
  (.endCut face146)

theorem node366 : Proves ledger selector366 :=
  PaidTree.accepted (P := test366) (by decide +kernel)

def selector367 : Fin 15 → Fin 81 := ![15,51,53,2,3,4,5,7,8,16,33,11,12,13,14]

def test367 : PaidTree.Plan ledger 15 :=
  (.endCut face82)

theorem node367 : Proves ledger selector367 :=
  PaidTree.accepted (P := test367) (by decide +kernel)

def selector368 : Fin 15 → Fin 81 := ![15,51,1,2,3,4,5,7,8,16,33,11,12,13,14]

theorem node368 : Proves ledger selector368 := by
  refine divide (g := {5,0,4,3,7,6,2}) (t := 53) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 53) node361 (by decide +kernel)
  · exact take_child (i := 0) (t := 53) node362 (by decide +kernel)
  · exact take_child (i := 4) (t := 53) node363 (by decide +kernel)
  · exact take_child (i := 3) (t := 53) node364 (by decide +kernel)
  · exact take_child (i := 7) (t := 53) node365 (by decide +kernel)
  · exact take_child (i := 6) (t := 53) node366 (by decide +kernel)
  · exact take_child (i := 2) (t := 53) node367 (by decide +kernel)

def selector369 : Fin 15 → Fin 81 := ![15,31,1,2,3,4,5,7,8,9,10,11,12,13,14]

def test369 : PaidTree.Plan ledger 15 :=
  (.fork r23 1 10 (.fork r1 6 9 (.proved selector348 node348) (.proved selector360 node360)) (.fork r1 6 9 (.endCut face1) (.fork r24 6 1 (.endCut face146) (.proved selector368 node368))))

theorem node369 : Proves ledger selector369 :=
  PaidTree.accepted (P := test369) (by decide +kernel)

def selector370 : Fin 15 → Fin 81 := ![15,30,1,2,31,4,16,50,8,9,10,11,12,13,14]

def test370 : PaidTree.Plan ledger 15 :=
  (.endCut face134)

theorem node370 : Proves ledger selector370 :=
  PaidTree.accepted (P := test370) (by decide +kernel)

def selector371 : Fin 15 → Fin 81 := ![15,50,1,2,31,4,16,7,8,9,10,11,12,13,14]

def test371 : PaidTree.Plan ledger 15 :=
  (.fork r23 4 10 (.endCut face0) (.endCut face1))

theorem node371 : Proves ledger selector371 :=
  PaidTree.accepted (P := test371) (by decide +kernel)

def selector372 : Fin 15 → Fin 81 := ![15,30,1,2,31,50,16,7,8,9,10,11,12,13,14]

def test372 : PaidTree.Plan ledger 15 :=
  (.endCut face149)

theorem node372 : Proves ledger selector372 :=
  PaidTree.accepted (P := test372) (by decide +kernel)

def selector373 : Fin 15 → Fin 81 := ![15,30,1,2,31,4,16,7,8,9,10,11,12,13,14]

theorem node373 : Proves ledger selector373 := by
  refine divide (g := {7,1,5}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 50) node370 (by decide +kernel)
  · exact take_child (i := 1) (t := 50) node371 (by decide +kernel)
  · exact take_child (i := 5) (t := 50) node372 (by decide +kernel)

def selector374 : Fin 15 → Fin 81 := ![15,30,1,2,31,4,5,50,8,16,10,11,12,13,14]

def test374 : PaidTree.Plan ledger 15 :=
  (.fork r23 4 10 (.endCut face222) (.endCut face136))

theorem node374 : Proves ledger selector374 :=
  PaidTree.accepted (P := test374) (by decide +kernel)

def selector375 : Fin 15 → Fin 81 := ![15,50,1,2,31,4,5,7,8,16,10,11,12,13,14]

def test375 : PaidTree.Plan ledger 15 :=
  (.fork r23 4 10 (.endCut face212) (.fork r25 4 6 (.endCut face212) (.endCut face146)))

theorem node375 : Proves ledger selector375 :=
  PaidTree.accepted (P := test375) (by decide +kernel)

def selector376 : Fin 15 → Fin 81 := ![15,30,1,2,31,50,5,63,8,16,10,11,12,13,14]

def test376 : PaidTree.Plan ledger 15 :=
  (.endCut face150)

theorem node376 : Proves ledger selector376 :=
  PaidTree.accepted (P := test376) (by decide +kernel)

def selector377 : Fin 15 → Fin 81 := ![15,63,1,2,31,50,5,7,8,16,10,11,12,13,14]

def test377 : PaidTree.Plan ledger 15 :=
  (.endCut face151)

theorem node377 : Proves ledger selector377 :=
  PaidTree.accepted (P := test377) (by decide +kernel)

def selector378 : Fin 15 → Fin 81 := ![15,30,1,2,31,63,5,7,8,16,10,11,12,13,14]

def test378 : PaidTree.Plan ledger 15 :=
  (.endCut face152)

theorem node378 : Proves ledger selector378 :=
  PaidTree.accepted (P := test378) (by decide +kernel)

def selector379 : Fin 15 → Fin 81 := ![15,30,1,2,31,50,5,7,8,16,10,11,12,13,14]

theorem node379 : Proves ledger selector379 := by
  refine divide (g := {7,1,5}) (t := 63) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 63) node376 (by decide +kernel)
  · exact take_child (i := 1) (t := 63) node377 (by decide +kernel)
  · exact take_child (i := 5) (t := 63) node378 (by decide +kernel)

def selector380 : Fin 15 → Fin 81 := ![15,30,1,2,31,4,5,7,8,16,10,11,12,13,14]

theorem node380 : Proves ledger selector380 := by
  refine divide (g := {7,1,5}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 50) node374 (by decide +kernel)
  · exact take_child (i := 1) (t := 50) node375 (by decide +kernel)
  · exact take_child (i := 5) (t := 50) node379 (by decide +kernel)

def selector381 : Fin 15 → Fin 81 := ![15,30,1,2,31,4,5,7,8,9,10,11,12,13,14]

def test381 : PaidTree.Plan ledger 15 :=
  (.fork r1 6 9 (.proved selector373 node373) (.proved selector380 node380))

theorem node381 : Proves ledger selector381 :=
  PaidTree.accepted (P := test381) (by decide +kernel)

def selector382 : Fin 15 → Fin 81 := ![15,30,1,2,3,4,5,7,8,9,10,11,12,13,14]

theorem node382 : Proves ledger selector382 := by
  refine divide (g := {7,1,4}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 31) node343 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node369 (by decide +kernel)
  · exact take_child (i := 4) (t := 31) node381 (by decide +kernel)

def selector383 : Fin 15 → Fin 81 := ![0,30,1,2,16,4,26,51,15,9,10,11,12,13,14]

def test383 : PaidTree.Plan ledger 15 :=
  (.endCut face153)

theorem node383 : Proves ledger selector383 :=
  PaidTree.accepted (P := test383) (by decide +kernel)

def selector384 : Fin 15 → Fin 81 := ![0,30,1,2,16,4,5,51,15,26,10,11,12,13,14]

def test384 : PaidTree.Plan ledger 15 :=
  (.endCut face154)

theorem node384 : Proves ledger selector384 :=
  PaidTree.accepted (P := test384) (by decide +kernel)

def selector385 : Fin 15 → Fin 81 := ![0,30,1,26,16,4,5,51,15,9,10,11,12,13,14]

def test385 : PaidTree.Plan ledger 15 :=
  (.endCut face155)

theorem node385 : Proves ledger selector385 :=
  PaidTree.accepted (P := test385) (by decide +kernel)

def selector386 : Fin 15 → Fin 81 := ![0,30,1,2,16,4,5,51,26,9,10,11,12,13,14]

def test386 : PaidTree.Plan ledger 15 :=
  (.endCut face156)

theorem node386 : Proves ledger selector386 :=
  PaidTree.accepted (P := test386) (by decide +kernel)

def selector387 : Fin 15 → Fin 81 := ![0,30,1,2,16,4,5,51,15,9,10,11,12,13,14]

theorem node387 : Proves ledger selector387 := by
  refine divide (g := {6,9,3,8}) (t := 26) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 26) node383 (by decide +kernel)
  · exact take_child (i := 9) (t := 26) node384 (by decide +kernel)
  · exact take_child (i := 3) (t := 26) node385 (by decide +kernel)
  · exact take_child (i := 8) (t := 26) node386 (by decide +kernel)

def selector388 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,33,51,15,9,16,11,12,13,14]

def test388 : PaidTree.Plan ledger 15 :=
  (.endCut face215)

theorem node388 : Proves ledger selector388 :=
  PaidTree.accepted (P := test388) (by decide +kernel)

def selector389 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,5,51,33,9,16,11,12,13,14]

def test389 : PaidTree.Plan ledger 15 :=
  (.endCut face156)

theorem node389 : Proves ledger selector389 :=
  PaidTree.accepted (P := test389) (by decide +kernel)

def selector390 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,5,51,15,33,16,11,12,13,14]

def test390 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node390 : Proves ledger selector390 :=
  PaidTree.accepted (P := test390) (by decide +kernel)

def selector391 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,5,51,15,9,16,11,12,13,14]

theorem node391 : Proves ledger selector391 := by
  refine divide (g := {6,8,9}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 33) node388 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node389 (by decide +kernel)
  · exact take_child (i := 9) (t := 33) node390 (by decide +kernel)

def selector392 : Fin 15 → Fin 81 := ![0,30,1,2,3,4,5,51,15,9,10,11,12,13,14]

def test392 : PaidTree.Plan ledger 15 :=
  (.fork r7 4 10 (.proved selector387 node387) (.proved selector391 node391))

theorem node392 : Proves ledger selector392 :=
  PaidTree.accepted (P := test392) (by decide +kernel)

def selector393 : Fin 15 → Fin 81 := ![0,51,1,2,16,37,66,7,15,58,54,11,12,13,14]

def test393 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node393 : Proves ledger selector393 :=
  PaidTree.accepted (P := test393) (by decide +kernel)

def selector394 : Fin 15 → Fin 81 := ![0,51,1,37,16,4,66,7,15,58,54,11,12,13,14]

def test394 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node394 : Proves ledger selector394 :=
  PaidTree.accepted (P := test394) (by decide +kernel)

def selector395 : Fin 15 → Fin 81 := ![0,37,1,2,16,4,66,7,15,58,54,11,12,13,14]

def test395 : PaidTree.Plan ledger 15 :=
  (.endCut face189)

theorem node395 : Proves ledger selector395 :=
  PaidTree.accepted (P := test395) (by decide +kernel)

def selector396 : Fin 15 → Fin 81 := ![0,51,1,2,16,4,66,37,15,58,54,11,12,13,14]

def test396 : PaidTree.Plan ledger 15 :=
  (.endCut face158)

theorem node396 : Proves ledger selector396 :=
  PaidTree.accepted (P := test396) (by decide +kernel)

def selector397 : Fin 15 → Fin 81 := ![37,51,1,2,16,4,66,7,15,58,54,11,12,13,14]

def test397 : PaidTree.Plan ledger 15 :=
  (.endCut face211)

theorem node397 : Proves ledger selector397 :=
  PaidTree.accepted (P := test397) (by decide +kernel)

def selector398 : Fin 15 → Fin 81 := ![0,51,1,2,37,4,66,7,15,58,54,11,12,13,14]

def test398 : PaidTree.Plan ledger 15 :=
  (.fork r26 5 9 (.endCut face41) (.endCut face166))

theorem node398 : Proves ledger selector398 :=
  PaidTree.accepted (P := test398) (by decide +kernel)

def selector399 : Fin 15 → Fin 81 := ![0,51,1,2,16,4,66,7,15,58,54,11,12,13,14]

theorem node399 : Proves ledger selector399 := by
  refine divide (g := {5,3,1,7,0,4}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 37) node393 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node394 (by decide +kernel)
  · exact take_child (i := 1) (t := 37) node395 (by decide +kernel)
  · exact take_child (i := 7) (t := 37) node396 (by decide +kernel)
  · exact take_child (i := 0) (t := 37) node397 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node398 (by decide +kernel)

def selector400 : Fin 15 → Fin 81 := ![0,51,1,2,16,4,18,7,15,9,10,11,12,13,14]

def test400 : PaidTree.Plan ledger 15 :=
  (.fork r29 1 10 (.endCut face189) (.fork r28 1 9 (.endCut face189) (.fork r27 1 6 (.endCut face189) (.proved selector399 node399))))

theorem node400 : Proves ledger selector400 :=
  PaidTree.accepted (P := test400) (by decide +kernel)

def selector401 : Fin 15 → Fin 81 := ![0,51,1,2,16,18,61,7,15,9,10,11,12,13,14]

def test401 : PaidTree.Plan ledger 15 :=
  (.endCut face167)

theorem node401 : Proves ledger selector401 :=
  PaidTree.accepted (P := test401) (by decide +kernel)

def selector402 : Fin 15 → Fin 81 := ![0,51,1,2,16,18,5,7,15,61,10,11,12,13,14]

def test402 : PaidTree.Plan ledger 15 :=
  (.endCut face168)

theorem node402 : Proves ledger selector402 :=
  PaidTree.accepted (P := test402) (by decide +kernel)

def selector403 : Fin 15 → Fin 81 := ![0,51,1,2,16,61,5,7,15,9,10,11,12,13,14]

def test403 : PaidTree.Plan ledger 15 :=
  (.endCut face177)

theorem node403 : Proves ledger selector403 :=
  PaidTree.accepted (P := test403) (by decide +kernel)

def selector404 : Fin 15 → Fin 81 := ![0,51,1,2,16,18,5,7,15,9,10,11,12,13,14]

theorem node404 : Proves ledger selector404 := by
  refine divide (g := {6,9,5}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 61) node401 (by decide +kernel)
  · exact take_child (i := 9) (t := 61) node402 (by decide +kernel)
  · exact take_child (i := 5) (t := 61) node403 (by decide +kernel)

def selector405 : Fin 15 → Fin 81 := ![0,51,1,59,16,4,5,7,15,66,54,11,12,13,14]

def test405 : PaidTree.Plan ledger 15 :=
  (.endCut face42)

theorem node405 : Proves ledger selector405 :=
  PaidTree.accepted (P := test405) (by decide +kernel)

def selector406 : Fin 15 → Fin 81 := ![0,51,1,2,16,59,5,7,15,66,54,11,12,13,14]

def test406 : PaidTree.Plan ledger 15 :=
  (.endCut face41)

theorem node406 : Proves ledger selector406 :=
  PaidTree.accepted (P := test406) (by decide +kernel)

def selector407 : Fin 15 → Fin 81 := ![59,51,1,2,16,4,5,7,15,66,54,11,12,13,14]

def test407 : PaidTree.Plan ledger 15 :=
  (.endCut face211)

theorem node407 : Proves ledger selector407 :=
  PaidTree.accepted (P := test407) (by decide +kernel)

def selector408 : Fin 15 → Fin 81 := ![0,59,1,2,16,4,5,7,15,66,54,11,12,13,14]

def test408 : PaidTree.Plan ledger 15 :=
  (.endCut face171)

theorem node408 : Proves ledger selector408 :=
  PaidTree.accepted (P := test408) (by decide +kernel)

def selector409 : Fin 15 → Fin 81 := ![0,51,1,2,59,4,5,7,15,66,54,11,12,13,14]

def test409 : PaidTree.Plan ledger 15 :=
  (.endCut face166)

theorem node409 : Proves ledger selector409 :=
  PaidTree.accepted (P := test409) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3602
