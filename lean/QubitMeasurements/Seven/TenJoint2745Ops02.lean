import QubitMeasurements.Seven.TenJoint2745Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2745
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector266 : Fin 15 → Fin 81 := ![0,1,2,68,3,4,15,69,7,9,10,11,12,13,14]

theorem node266 : Proves ledger selector266 := by
  refine divide (g := {8,2,0,6,1}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 46) node261 (by decide +kernel)
  · exact take_child (i := 2) (t := 46) node262 (by decide +kernel)
  · exact take_child (i := 0) (t := 46) node263 (by decide +kernel)
  · exact take_child (i := 6) (t := 46) node264 (by decide +kernel)
  · exact take_child (i := 1) (t := 46) node265 (by decide +kernel)

def selector267 : Fin 15 → Fin 81 := ![0,69,2,68,3,4,15,18,7,17,10,11,12,13,14]

def test267 : PaidTree.Plan ledger 15 :=
  (.endCut face60)

theorem node267 : Proves ledger selector267 :=
  PaidTree.accepted (P := test267) (by decide +kernel)

def selector268 : Fin 15 → Fin 81 := ![0,69,2,68,3,4,15,18,17,9,10,11,12,13,14]

def test268 : PaidTree.Plan ledger 15 :=
  (.endCut face0)

theorem node268 : Proves ledger selector268 :=
  PaidTree.accepted (P := test268) (by decide +kernel)

def selector269 : Fin 15 → Fin 81 := ![0,69,17,68,3,4,15,18,7,9,10,11,12,13,14]

def test269 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node269 : Proves ledger selector269 :=
  PaidTree.accepted (P := test269) (by decide +kernel)

def selector270 : Fin 15 → Fin 81 := ![0,69,2,17,3,4,15,18,7,9,10,11,12,13,14]

def test270 : PaidTree.Plan ledger 15 :=
  (.endCut face113)

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 15 → Fin 81 := ![0,69,2,68,3,4,15,18,7,9,10,11,12,13,14]

theorem node271 : Proves ledger selector271 := by
  refine divide (g := {9,8,2,3}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 17) node267 (by decide +kernel)
  · exact take_child (i := 8) (t := 17) node268 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node269 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node270 (by decide +kernel)

def selector272 : Fin 15 → Fin 81 := ![0,1,2,68,3,4,15,18,7,9,10,11,12,13,14]

theorem node272 : Proves ledger selector272 := by
  refine divide (g := {0,9,2,8,6,7,1}) (t := 69) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 69) node246 (by decide +kernel)
  · exact take_child (i := 9) (t := 69) node247 (by decide +kernel)
  · exact take_child (i := 2) (t := 69) node248 (by decide +kernel)
  · exact take_child (i := 8) (t := 69) node249 (by decide +kernel)
  · exact take_child (i := 6) (t := 69) node260 (by decide +kernel)
  · exact take_child (i := 7) (t := 69) node266 (by decide +kernel)
  · exact take_child (i := 1) (t := 69) node271 (by decide +kernel)

def selector273 : Fin 15 → Fin 81 := ![0,1,2,68,3,21,18,6,79,9,10,11,12,75,14]

def test273 : PaidTree.Plan ledger 15 :=
  (.endCut face108)

theorem node273 : Proves ledger selector273 :=
  PaidTree.accepted (P := test273) (by decide +kernel)

def selector274 : Fin 15 → Fin 81 := ![0,1,2,68,3,21,18,6,7,79,10,11,12,75,14]

def test274 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 15 → Fin 81 := ![0,1,79,68,3,21,18,6,7,9,10,11,12,75,14]

def test275 : PaidTree.Plan ledger 15 :=
  (.endCut face16)

theorem node275 : Proves ledger selector275 :=
  PaidTree.accepted (P := test275) (by decide +kernel)

def selector276 : Fin 15 → Fin 81 := ![0,1,2,68,3,21,79,6,7,9,10,11,12,75,14]

def test276 : PaidTree.Plan ledger 15 :=
  (.endCut face114)

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 15 → Fin 81 := ![0,1,2,68,3,21,18,6,7,9,10,11,12,75,14]

theorem node277 : Proves ledger selector277 := by
  refine divide (g := {8,9,2,6}) (t := 79) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 79) node273 (by decide +kernel)
  · exact take_child (i := 9) (t := 79) node274 (by decide +kernel)
  · exact take_child (i := 2) (t := 79) node275 (by decide +kernel)
  · exact take_child (i := 6) (t := 79) node276 (by decide +kernel)

def selector278 : Fin 15 → Fin 81 := ![19,1,2,75,3,4,18,6,7,9,10,11,12,20,14]

def test278 : PaidTree.Plan ledger 15 :=
  (.fork r44 1 0 (.endCut face115) (.endCut face8))

theorem node278 : Proves ledger selector278 :=
  PaidTree.accepted (P := test278) (by decide +kernel)

def selector279 : Fin 15 → Fin 81 := ![0,1,2,75,3,4,18,6,7,19,10,11,12,20,14]

def test279 : PaidTree.Plan ledger 15 :=
  (.fork r45 13 9 (.endCut face117) (.endCut face60))

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 15 → Fin 81 := ![0,1,2,75,3,4,18,6,19,9,10,11,12,20,14]

def test280 : PaidTree.Plan ledger 15 :=
  (.endCut face108)

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 15 → Fin 81 := ![0,1,2,75,3,4,19,6,7,9,10,11,12,20,14]

def test281 : PaidTree.Plan ledger 15 :=
  (.endCut face118)

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 15 → Fin 81 := ![0,1,19,75,3,4,18,6,7,9,10,11,12,20,14]

def test282 : PaidTree.Plan ledger 15 :=
  (.fork r45 13 2 (.endCut face119) (.endCut face52))

theorem node282 : Proves ledger selector282 :=
  PaidTree.accepted (P := test282) (by decide +kernel)

def selector283 : Fin 15 → Fin 81 := ![0,1,2,75,3,4,18,6,7,9,10,11,12,20,14]

theorem node283 : Proves ledger selector283 := by
  refine divide (g := {0,9,8,6,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 19) node278 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node279 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node280 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node281 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node282 (by decide +kernel)

def selector284 : Fin 15 → Fin 81 := ![0,20,2,68,3,73,18,6,79,9,10,11,12,13,14]

def test284 : PaidTree.Plan ledger 15 :=
  (.endCut face138)

theorem node284 : Proves ledger selector284 :=
  PaidTree.accepted (P := test284) (by decide +kernel)

def selector285 : Fin 15 → Fin 81 := ![0,20,2,68,3,73,18,6,7,79,10,11,12,13,14]

def test285 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node285 : Proves ledger selector285 :=
  PaidTree.accepted (P := test285) (by decide +kernel)

def selector286 : Fin 15 → Fin 81 := ![0,20,79,68,3,73,18,6,7,9,10,11,12,13,14]

def test286 : PaidTree.Plan ledger 15 :=
  (.endCut face122)

theorem node286 : Proves ledger selector286 :=
  PaidTree.accepted (P := test286) (by decide +kernel)

def selector287 : Fin 15 → Fin 81 := ![0,20,2,68,3,73,79,6,7,9,10,11,12,13,14]

def test287 : PaidTree.Plan ledger 15 :=
  (.endCut face123)

theorem node287 : Proves ledger selector287 :=
  PaidTree.accepted (P := test287) (by decide +kernel)

def selector288 : Fin 15 → Fin 81 := ![0,20,2,68,3,73,18,6,7,9,10,11,12,13,14]

theorem node288 : Proves ledger selector288 := by
  refine divide (g := {8,9,2,6}) (t := 79) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 79) node284 (by decide +kernel)
  · exact take_child (i := 9) (t := 79) node285 (by decide +kernel)
  · exact take_child (i := 2) (t := 79) node286 (by decide +kernel)
  · exact take_child (i := 6) (t := 79) node287 (by decide +kernel)

def selector289 : Fin 15 → Fin 81 := ![0,68,2,36,3,4,15,18,7,17,10,11,12,74,14]

def test289 : PaidTree.Plan ledger 15 :=
  (.endCut face60)

theorem node289 : Proves ledger selector289 :=
  PaidTree.accepted (P := test289) (by decide +kernel)

def selector290 : Fin 15 → Fin 81 := ![0,68,2,36,3,4,15,18,17,9,10,11,12,74,14]

def test290 : PaidTree.Plan ledger 15 :=
  (.endCut face0)

theorem node290 : Proves ledger selector290 :=
  PaidTree.accepted (P := test290) (by decide +kernel)

def selector291 : Fin 15 → Fin 81 := ![0,68,17,36,3,4,15,18,7,9,10,11,12,74,14]

def test291 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node291 : Proves ledger selector291 :=
  PaidTree.accepted (P := test291) (by decide +kernel)

def selector292 : Fin 15 → Fin 81 := ![0,17,2,36,3,4,15,18,7,9,10,11,12,74,14]

def test292 : PaidTree.Plan ledger 15 :=
  (.endCut face113)

theorem node292 : Proves ledger selector292 :=
  PaidTree.accepted (P := test292) (by decide +kernel)

def selector293 : Fin 15 → Fin 81 := ![0,68,2,36,3,4,15,18,7,9,10,11,12,74,14]

theorem node293 : Proves ledger selector293 := by
  refine divide (g := {9,8,2,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 17) node289 (by decide +kernel)
  · exact take_child (i := 8) (t := 17) node290 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node291 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node292 (by decide +kernel)

def selector294 : Fin 15 → Fin 81 := ![0,68,2,36,3,4,18,70,7,17,10,11,12,74,14]

def test294 : PaidTree.Plan ledger 15 :=
  (.endCut face60)

theorem node294 : Proves ledger selector294 :=
  PaidTree.accepted (P := test294) (by decide +kernel)

def selector295 : Fin 15 → Fin 81 := ![0,68,2,36,3,4,18,70,17,9,10,11,12,74,14]

def test295 : PaidTree.Plan ledger 15 :=
  (.endCut face0)

theorem node295 : Proves ledger selector295 :=
  PaidTree.accepted (P := test295) (by decide +kernel)

def selector296 : Fin 15 → Fin 81 := ![0,68,17,36,3,4,18,70,7,9,10,11,12,74,14]

def test296 : PaidTree.Plan ledger 15 :=
  (.endCut face11)

theorem node296 : Proves ledger selector296 :=
  PaidTree.accepted (P := test296) (by decide +kernel)

def selector297 : Fin 15 → Fin 81 := ![0,17,2,36,3,4,18,70,7,9,10,11,12,74,14]

def test297 : PaidTree.Plan ledger 15 :=
  (.endCut face113)

theorem node297 : Proves ledger selector297 :=
  PaidTree.accepted (P := test297) (by decide +kernel)

def selector298 : Fin 15 → Fin 81 := ![0,68,2,36,3,4,18,70,7,9,10,11,12,74,14]

theorem node298 : Proves ledger selector298 := by
  refine divide (g := {9,8,2,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 17) node294 (by decide +kernel)
  · exact take_child (i := 8) (t := 17) node295 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node296 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node297 (by decide +kernel)

def selector299 : Fin 15 → Fin 81 := ![0,68,67,70,3,73,18,6,7,9,10,11,12,74,14]

def test299 : PaidTree.Plan ledger 15 :=
  (.endCut face16)

theorem node299 : Proves ledger selector299 :=
  PaidTree.accepted (P := test299) (by decide +kernel)

def selector300 : Fin 15 → Fin 81 := ![0,68,2,70,3,73,18,6,7,67,10,11,12,74,14]

def test300 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node300 : Proves ledger selector300 :=
  PaidTree.accepted (P := test300) (by decide +kernel)

def selector301 : Fin 15 → Fin 81 := ![0,67,2,70,3,73,18,6,7,9,10,11,12,74,14]

def test301 : PaidTree.Plan ledger 15 :=
  (.endCut face125)

theorem node301 : Proves ledger selector301 :=
  PaidTree.accepted (P := test301) (by decide +kernel)

def selector302 : Fin 15 → Fin 81 := ![0,68,2,70,3,73,18,6,7,9,10,11,12,74,14]

theorem node302 : Proves ledger selector302 := by
  refine divide (g := {2,9,1}) (t := 67) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 67) node299 (by decide +kernel)
  · exact take_child (i := 9) (t := 67) node300 (by decide +kernel)
  · exact take_child (i := 1) (t := 67) node301 (by decide +kernel)

def selector303 : Fin 15 → Fin 81 := ![0,1,2,36,3,4,15,6,7,9,10,11,12,13,14]

def test303 : PaidTree.Plan ledger 15 :=
  (.fork r40 3 1 (.fork r11 7 6 (.proved selector272 node272) (.fork r4 13 1 (.fork r46 13 3 (.fork r10 6 5 (.endCut face114) (.proved selector277 node277)) (.proved selector283 node283)) (.fork r41 5 3 (.proved selector288 node288) (.fork r48 13 3 (.fork r47 3 1 (.endCut face124) (.endCut face125)) (.endCut face124))))) (.fork r50 13 1 (.fork r11 7 6 (.proved selector293 node293) (.fork r49 7 3 (.proved selector298 node298) (.fork r41 5 1 (.proved selector302 node302) (.endCut face125)))) (.fork r49 7 3 (.endCut face113) (.fork r11 7 6 (.endCut face113) (.endCut face124)))))

theorem node303 : Proves ledger selector303 :=
  PaidTree.accepted (P := test303) (by decide +kernel)

def selector304 : Fin 15 → Fin 81 := ![36,1,2,38,3,4,15,35,7,9,10,11,12,13,14]

def test304 : PaidTree.Plan ledger 15 :=
  (.fork r40 0 1 (.endCut face101) (.endCut face112))

theorem node304 : Proves ledger selector304 :=
  PaidTree.accepted (P := test304) (by decide +kernel)

def selector305 : Fin 15 → Fin 81 := ![36,68,2,35,3,4,15,6,40,9,72,11,12,74,14]

def test305 : PaidTree.Plan ledger 15 :=
  (.endCut face126)

theorem node305 : Proves ledger selector305 :=
  PaidTree.accepted (P := test305) (by decide +kernel)

def selector306 : Fin 15 → Fin 81 := ![36,68,40,35,3,4,15,6,7,9,72,11,12,74,14]

def test306 : PaidTree.Plan ledger 15 :=
  (.fork r18 8 3 (.endCut face126) (.endCut face127))

theorem node306 : Proves ledger selector306 :=
  PaidTree.accepted (P := test306) (by decide +kernel)

def selector307 : Fin 15 → Fin 81 := ![40,68,2,35,3,4,15,6,7,9,72,11,12,74,14]

def test307 : PaidTree.Plan ledger 15 :=
  (.fork r51 12 1 (.endCut face128) (.fork r11 7 6 (.endCut face113) (.endCut face129)))

theorem node307 : Proves ledger selector307 :=
  PaidTree.accepted (P := test307) (by decide +kernel)

def selector308 : Fin 15 → Fin 81 := ![36,68,2,35,3,4,15,6,7,9,72,11,12,74,14]

theorem node308 : Proves ledger selector308 := by
  refine divide (g := {8,2,0}) (t := 40) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 40) node305 (by decide +kernel)
  · exact take_child (i := 2) (t := 40) node306 (by decide +kernel)
  · exact take_child (i := 0) (t := 40) node307 (by decide +kernel)

def selector309 : Fin 15 → Fin 81 := ![36,1,2,35,3,4,15,6,7,9,10,11,12,13,14]

def test309 : PaidTree.Plan ledger 15 :=
  (.fork r53 1 0 (.fork r50 13 1 (.fork r52 10 1 (.proved selector308 node308) (.fork r49 7 0 (.endCut face113) (.endCut face130))) (.fork r49 7 0 (.endCut face113) (.endCut face130))) (.fork r41 5 0 (.endCut face104) (.endCut face8)))

theorem node309 : Proves ledger selector309 :=
  PaidTree.accepted (P := test309) (by decide +kernel)

def selector310 : Fin 15 → Fin 81 := ![36,1,35,38,3,4,15,34,7,9,10,11,12,13,14]

def test310 : PaidTree.Plan ledger 15 :=
  (.endCut face131)

theorem node310 : Proves ledger selector310 :=
  PaidTree.accepted (P := test310) (by decide +kernel)

def selector311 : Fin 15 → Fin 81 := ![36,1,35,38,3,4,15,64,7,34,10,11,12,13,14]

def test311 : PaidTree.Plan ledger 15 :=
  (.endCut face131)

theorem node311 : Proves ledger selector311 :=
  PaidTree.accepted (P := test311) (by decide +kernel)

def selector312 : Fin 15 → Fin 81 := ![36,1,35,64,3,4,15,6,7,34,10,11,12,13,14]

def test312 : PaidTree.Plan ledger 15 :=
  (.endCut face85)

theorem node312 : Proves ledger selector312 :=
  PaidTree.accepted (P := test312) (by decide +kernel)

def selector313 : Fin 15 → Fin 81 := ![36,1,64,38,3,4,15,6,7,34,10,11,12,13,14]

def test313 : PaidTree.Plan ledger 15 :=
  (.endCut face133)

theorem node313 : Proves ledger selector313 :=
  PaidTree.accepted (P := test313) (by decide +kernel)

def selector314 : Fin 15 → Fin 81 := ![36,1,35,38,3,4,15,6,7,34,10,11,12,13,14]

theorem node314 : Proves ledger selector314 := by
  refine divide (g := {7,3,2}) (t := 64) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 64) node311 (by decide +kernel)
  · exact take_child (i := 3) (t := 64) node312 (by decide +kernel)
  · exact take_child (i := 2) (t := 64) node313 (by decide +kernel)

def selector315 : Fin 15 → Fin 81 := ![36,1,35,34,3,4,15,6,7,9,10,11,12,13,14]

def test315 : PaidTree.Plan ledger 15 :=
  (.fork r18 8 2 (.endCut face134) (.endCut face135))

theorem node315 : Proves ledger selector315 :=
  PaidTree.accepted (P := test315) (by decide +kernel)

def selector316 : Fin 15 → Fin 81 := ![36,1,35,38,3,4,15,6,7,9,10,11,12,13,14]

theorem node316 : Proves ledger selector316 := by
  refine divide (g := {7,9,3}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 34) node310 (by decide +kernel)
  · exact take_child (i := 9) (t := 34) node314 (by decide +kernel)
  · exact take_child (i := 3) (t := 34) node315 (by decide +kernel)

def selector317 : Fin 15 → Fin 81 := ![36,1,2,38,3,4,15,6,7,9,10,11,12,13,14]

theorem node317 : Proves ledger selector317 := by
  refine divide (g := {7,3,2}) (t := 35) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 35) node304 (by decide +kernel)
  · exact take_child (i := 3) (t := 35) node309 (by decide +kernel)
  · exact take_child (i := 2) (t := 35) node316 (by decide +kernel)

def selector318 : Fin 15 → Fin 81 := ![0,1,2,38,3,4,15,6,7,9,10,11,12,13,14]

theorem node318 : Proves ledger selector318 := by
  refine divide (g := {7,3,0}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 36) node245 (by decide +kernel)
  · exact take_child (i := 3) (t := 36) node303 (by decide +kernel)
  · exact take_child (i := 0) (t := 36) node317 (by decide +kernel)

def selector319 : Fin 15 → Fin 81 := ![0,1,2,38,3,15,5,34,46,9,10,11,12,13,14]

def test319 : PaidTree.Plan ledger 15 :=
  (.endCut face28)

theorem node319 : Proves ledger selector319 :=
  PaidTree.accepted (P := test319) (by decide +kernel)

def selector320 : Fin 15 → Fin 81 := ![0,1,46,38,3,15,5,34,7,9,10,11,12,13,14]

def test320 : PaidTree.Plan ledger 15 :=
  (.endCut face30)

theorem node320 : Proves ledger selector320 :=
  PaidTree.accepted (P := test320) (by decide +kernel)

def selector321 : Fin 15 → Fin 81 := ![46,1,2,38,3,15,5,34,7,9,10,11,12,13,14]

def test321 : PaidTree.Plan ledger 15 :=
  (.endCut face136)

theorem node321 : Proves ledger selector321 :=
  PaidTree.accepted (P := test321) (by decide +kernel)

def selector322 : Fin 15 → Fin 81 := ![0,1,2,38,3,46,5,17,7,9,10,11,12,13,14]

def test322 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node322 : Proves ledger selector322 :=
  PaidTree.accepted (P := test322) (by decide +kernel)

def selector323 : Fin 15 → Fin 81 := ![0,1,2,38,3,46,5,34,17,9,10,11,12,13,14]

def test323 : PaidTree.Plan ledger 15 :=
  (.endCut face28)

theorem node323 : Proves ledger selector323 :=
  PaidTree.accepted (P := test323) (by decide +kernel)

def selector324 : Fin 15 → Fin 81 := ![17,1,2,38,3,46,5,34,7,9,10,11,12,13,14]

def test324 : PaidTree.Plan ledger 15 :=
  (.endCut face136)

theorem node324 : Proves ledger selector324 :=
  PaidTree.accepted (P := test324) (by decide +kernel)

def selector325 : Fin 15 → Fin 81 := ![0,1,17,38,3,46,5,34,7,9,10,11,12,13,14]

def test325 : PaidTree.Plan ledger 15 :=
  (.endCut face30)

theorem node325 : Proves ledger selector325 :=
  PaidTree.accepted (P := test325) (by decide +kernel)

def selector326 : Fin 15 → Fin 81 := ![0,17,2,38,3,46,5,34,7,9,10,11,12,13,14]

def test326 : PaidTree.Plan ledger 15 :=
  (.fork r54 14 0 (.endCut face137) (.endCut face136))

theorem node326 : Proves ledger selector326 :=
  PaidTree.accepted (P := test326) (by decide +kernel)

def selector327 : Fin 15 → Fin 81 := ![0,1,2,38,3,46,5,34,7,9,10,11,12,13,14]

theorem node327 : Proves ledger selector327 := by
  refine divide (g := {7,8,0,2,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 17) node322 (by decide +kernel)
  · exact take_child (i := 8) (t := 17) node323 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node324 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node325 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node326 (by decide +kernel)

def selector328 : Fin 15 → Fin 81 := ![0,46,2,38,3,15,5,34,7,9,10,11,12,13,14]

def test328 : PaidTree.Plan ledger 15 :=
  (.fork r54 14 0 (.endCut face137) (.endCut face136))

theorem node328 : Proves ledger selector328 :=
  PaidTree.accepted (P := test328) (by decide +kernel)

def selector329 : Fin 15 → Fin 81 := ![0,1,2,38,3,15,5,34,7,9,10,11,12,13,14]

theorem node329 : Proves ledger selector329 := by
  refine divide (g := {8,2,0,5,1}) (t := 46) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 46) node319 (by decide +kernel)
  · exact take_child (i := 2) (t := 46) node320 (by decide +kernel)
  · exact take_child (i := 0) (t := 46) node321 (by decide +kernel)
  · exact take_child (i := 5) (t := 46) node327 (by decide +kernel)
  · exact take_child (i := 1) (t := 46) node328 (by decide +kernel)

def selector330 : Fin 15 → Fin 81 := ![0,1,2,34,3,15,5,6,16,9,10,11,12,13,14]

def test330 : PaidTree.Plan ledger 15 :=
  (.endCut face138)

theorem node330 : Proves ledger selector330 :=
  PaidTree.accepted (P := test330) (by decide +kernel)

def selector331 : Fin 15 → Fin 81 := ![16,1,2,34,3,15,5,6,7,9,10,11,12,13,14]

def test331 : PaidTree.Plan ledger 15 :=
  (.fork r33 6 0 (.endCut face104) (.endCut face83))

theorem node331 : Proves ledger selector331 :=
  PaidTree.accepted (P := test331) (by decide +kernel)

def selector332 : Fin 15 → Fin 81 := ![17,1,2,34,3,16,5,48,7,9,10,11,12,13,14]

def test332 : PaidTree.Plan ledger 15 :=
  (.endCut face72)

theorem node332 : Proves ledger selector332 :=
  PaidTree.accepted (P := test332) (by decide +kernel)

def selector333 : Fin 15 → Fin 81 := ![0,1,2,34,3,16,5,48,17,9,10,11,12,13,14]

def test333 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node333 : Proves ledger selector333 :=
  PaidTree.accepted (P := test333) (by decide +kernel)

def selector334 : Fin 15 → Fin 81 := ![19,1,2,17,3,16,5,48,7,9,10,11,12,13,14]

def test334 : PaidTree.Plan ledger 15 :=
  (.endCut face68)

theorem node334 : Proves ledger selector334 :=
  PaidTree.accepted (P := test334) (by decide +kernel)

def selector335 : Fin 15 → Fin 81 := ![0,1,2,17,3,16,5,48,19,9,10,11,12,13,14]

def test335 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node335 : Proves ledger selector335 :=
  PaidTree.accepted (P := test335) (by decide +kernel)

def selector336 : Fin 15 → Fin 81 := ![0,1,2,17,3,16,5,19,7,9,10,11,12,13,14]

def test336 : PaidTree.Plan ledger 15 :=
  (.endCut face19)

theorem node336 : Proves ledger selector336 :=
  PaidTree.accepted (P := test336) (by decide +kernel)

def selector337 : Fin 15 → Fin 81 := ![0,1,19,17,3,16,5,48,7,9,10,11,12,13,14]

def test337 : PaidTree.Plan ledger 15 :=
  (.endCut face69)

theorem node337 : Proves ledger selector337 :=
  PaidTree.accepted (P := test337) (by decide +kernel)

def selector338 : Fin 15 → Fin 81 := ![0,1,2,17,3,16,5,48,7,9,10,11,12,13,14]

theorem node338 : Proves ledger selector338 := by
  refine divide (g := {0,8,7,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 19) node334 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node335 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node336 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node337 (by decide +kernel)

def selector339 : Fin 15 → Fin 81 := ![0,1,17,34,3,16,5,48,7,9,10,11,12,13,14]

def test339 : PaidTree.Plan ledger 15 :=
  (.endCut face70)

theorem node339 : Proves ledger selector339 :=
  PaidTree.accepted (P := test339) (by decide +kernel)

def selector340 : Fin 15 → Fin 81 := ![0,17,2,34,3,16,5,48,7,9,10,11,12,13,14]

def test340 : PaidTree.Plan ledger 15 :=
  (.endCut face71)

theorem node340 : Proves ledger selector340 :=
  PaidTree.accepted (P := test340) (by decide +kernel)

def selector341 : Fin 15 → Fin 81 := ![0,1,2,34,3,16,5,48,7,9,10,11,12,13,14]

theorem node341 : Proves ledger selector341 := by
  refine divide (g := {0,8,3,2,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 17) node332 (by decide +kernel)
  · exact take_child (i := 8) (t := 17) node333 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node338 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node339 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node340 (by decide +kernel)

def selector342 : Fin 15 → Fin 81 := ![19,1,2,48,3,16,5,6,7,9,10,11,12,13,14]

def test342 : PaidTree.Plan ledger 15 :=
  (.fork r3 5 1 (.endCut face74) (.endCut face24))

theorem node342 : Proves ledger selector342 :=
  PaidTree.accepted (P := test342) (by decide +kernel)

def selector343 : Fin 15 → Fin 81 := ![0,1,2,48,3,16,5,6,19,9,10,11,12,13,14]

def test343 : PaidTree.Plan ledger 15 :=
  (.endCut face138)

theorem node343 : Proves ledger selector343 :=
  PaidTree.accepted (P := test343) (by decide +kernel)

def selector344 : Fin 15 → Fin 81 := ![0,1,2,19,3,16,5,6,7,9,10,11,12,13,14]

def test344 : PaidTree.Plan ledger 15 :=
  (.endCut face19)

theorem node344 : Proves ledger selector344 :=
  PaidTree.accepted (P := test344) (by decide +kernel)

def selector345 : Fin 15 → Fin 81 := ![0,1,19,48,3,16,5,6,7,9,10,11,12,13,14]

def test345 : PaidTree.Plan ledger 15 :=
  (.fork r3 5 1 (.endCut face140) (.endCut face97))

theorem node345 : Proves ledger selector345 :=
  PaidTree.accepted (P := test345) (by decide +kernel)

def selector346 : Fin 15 → Fin 81 := ![0,1,2,48,3,16,5,6,7,9,10,11,12,13,14]

theorem node346 : Proves ledger selector346 := by
  refine divide (g := {0,8,3,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 19) node342 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node343 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node344 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node345 (by decide +kernel)

def selector347 : Fin 15 → Fin 81 := ![0,1,2,34,3,16,5,6,7,9,10,11,12,13,14]

def test347 : PaidTree.Plan ledger 15 :=
  (.fork r27 7 3 (.proved selector341 node341) (.proved selector346 node346))

theorem node347 : Proves ledger selector347 :=
  PaidTree.accepted (P := test347) (by decide +kernel)

def selector348 : Fin 15 → Fin 81 := ![0,1,2,34,3,15,5,48,17,16,10,11,12,13,14]

def test348 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node348 : Proves ledger selector348 :=
  PaidTree.accepted (P := test348) (by decide +kernel)

def selector349 : Fin 15 → Fin 81 := ![17,1,2,34,3,15,5,48,7,16,10,11,12,13,14]

def test349 : PaidTree.Plan ledger 15 :=
  (.endCut face141)

theorem node349 : Proves ledger selector349 :=
  PaidTree.accepted (P := test349) (by decide +kernel)

def selector350 : Fin 15 → Fin 81 := ![0,1,17,34,3,15,5,48,7,16,10,11,12,13,14]

def test350 : PaidTree.Plan ledger 15 :=
  (.endCut face70)

theorem node350 : Proves ledger selector350 :=
  PaidTree.accepted (P := test350) (by decide +kernel)

def selector351 : Fin 15 → Fin 81 := ![19,1,2,17,3,15,5,48,7,16,10,11,12,13,14]

def test351 : PaidTree.Plan ledger 15 :=
  (.endCut face142)

theorem node351 : Proves ledger selector351 :=
  PaidTree.accepted (P := test351) (by decide +kernel)

def selector352 : Fin 15 → Fin 81 := ![0,1,2,17,3,15,5,48,19,16,10,11,12,13,14]

def test352 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node352 : Proves ledger selector352 :=
  PaidTree.accepted (P := test352) (by decide +kernel)

def selector353 : Fin 15 → Fin 81 := ![0,1,2,17,3,15,5,19,7,16,10,11,12,13,14]

def test353 : PaidTree.Plan ledger 15 :=
  (.endCut face66)

theorem node353 : Proves ledger selector353 :=
  PaidTree.accepted (P := test353) (by decide +kernel)

def selector354 : Fin 15 → Fin 81 := ![0,1,19,17,3,15,5,48,7,16,10,11,12,13,14]

def test354 : PaidTree.Plan ledger 15 :=
  (.endCut face143)

theorem node354 : Proves ledger selector354 :=
  PaidTree.accepted (P := test354) (by decide +kernel)

def selector355 : Fin 15 → Fin 81 := ![0,1,2,17,3,15,5,48,7,16,10,11,12,13,14]

theorem node355 : Proves ledger selector355 := by
  refine divide (g := {0,8,7,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 19) node351 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node352 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node353 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node354 (by decide +kernel)

def selector356 : Fin 15 → Fin 81 := ![0,17,2,34,3,15,5,48,7,16,10,11,12,13,14]

def test356 : PaidTree.Plan ledger 15 :=
  (.endCut face71)

theorem node356 : Proves ledger selector356 :=
  PaidTree.accepted (P := test356) (by decide +kernel)

def selector357 : Fin 15 → Fin 81 := ![0,1,2,34,3,15,5,48,7,16,10,11,12,13,14]

theorem node357 : Proves ledger selector357 := by
  refine divide (g := {8,0,2,3,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 17) node348 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node349 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node350 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node355 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node356 (by decide +kernel)

def selector358 : Fin 15 → Fin 81 := ![0,1,2,48,3,15,5,6,54,17,10,11,12,13,14]

def test358 : PaidTree.Plan ledger 15 :=
  (.endCut face22)

theorem node358 : Proves ledger selector358 :=
  PaidTree.accepted (P := test358) (by decide +kernel)

def selector359 : Fin 15 → Fin 81 := ![54,1,2,48,3,15,5,6,7,17,10,11,12,13,14]

def test359 : PaidTree.Plan ledger 15 :=
  (.endCut face83)

theorem node359 : Proves ledger selector359 :=
  PaidTree.accepted (P := test359) (by decide +kernel)

def selector360 : Fin 15 → Fin 81 := ![0,1,2,54,3,15,5,6,7,17,10,11,12,13,14]

def test360 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node360 : Proves ledger selector360 :=
  PaidTree.accepted (P := test360) (by decide +kernel)

def selector361 : Fin 15 → Fin 81 := ![0,1,54,48,3,15,5,6,7,17,10,11,12,13,14]

def test361 : PaidTree.Plan ledger 15 :=
  (.endCut face25)

theorem node361 : Proves ledger selector361 :=
  PaidTree.accepted (P := test361) (by decide +kernel)

def selector362 : Fin 15 → Fin 81 := ![0,54,2,48,3,15,5,6,7,17,10,11,12,13,14]

def test362 : PaidTree.Plan ledger 15 :=
  (.endCut face145)

theorem node362 : Proves ledger selector362 :=
  PaidTree.accepted (P := test362) (by decide +kernel)

def selector363 : Fin 15 → Fin 81 := ![0,1,2,48,3,15,5,6,7,17,10,11,12,13,14]

theorem node363 : Proves ledger selector363 := by
  refine divide (g := {8,0,3,2,1}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 54) node358 (by decide +kernel)
  · exact take_child (i := 0) (t := 54) node359 (by decide +kernel)
  · exact take_child (i := 3) (t := 54) node360 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node361 (by decide +kernel)
  · exact take_child (i := 1) (t := 54) node362 (by decide +kernel)

def selector364 : Fin 15 → Fin 81 := ![0,1,2,34,3,15,5,6,7,16,10,11,12,13,14]

def test364 : PaidTree.Plan ledger 15 :=
  (.fork r27 7 3 (.proved selector357 node357) (.fork r3 9 1 (.proved selector363 node363) (.endCut face145)))

theorem node364 : Proves ledger selector364 :=
  PaidTree.accepted (P := test364) (by decide +kernel)

def selector365 : Fin 15 → Fin 81 := ![0,1,16,34,3,15,5,6,7,9,10,11,12,13,14]

def test365 : PaidTree.Plan ledger 15 :=
  (.fork r3 2 1 (.endCut face25) (.endCut face97))

theorem node365 : Proves ledger selector365 :=
  PaidTree.accepted (P := test365) (by decide +kernel)

def selector366 : Fin 15 → Fin 81 := ![0,1,2,34,3,15,5,6,7,9,10,11,12,13,14]

theorem node366 : Proves ledger selector366 := by
  refine divide (g := {8,0,5,9,2}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 16) node330 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node331 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node347 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node364 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node365 (by decide +kernel)

def selector367 : Fin 15 → Fin 81 := ![0,1,2,35,3,15,5,6,19,48,10,11,12,13,14]

def test367 : PaidTree.Plan ledger 15 :=
  (.endCut face138)

theorem node367 : Proves ledger selector367 :=
  PaidTree.accepted (P := test367) (by decide +kernel)

def selector368 : Fin 15 → Fin 81 := ![0,1,2,35,3,15,5,6,7,19,10,11,12,13,14]

def test368 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node368 : Proves ledger selector368 :=
  PaidTree.accepted (P := test368) (by decide +kernel)

def selector369 : Fin 15 → Fin 81 := ![19,1,2,35,3,15,5,6,7,48,10,11,12,13,14]

def test369 : PaidTree.Plan ledger 15 :=
  (.fork r6 10 0 (.endCut face146) (.endCut face83))

theorem node369 : Proves ledger selector369 :=
  PaidTree.accepted (P := test369) (by decide +kernel)

def selector370 : Fin 15 → Fin 81 := ![0,1,19,35,3,15,5,6,7,48,10,11,12,13,14]

def test370 : PaidTree.Plan ledger 15 :=
  (.fork r18 8 3 (.endCut face147) (.fork r44 1 2 (.endCut face97) (.fork r29 12 9 (.endCut face148) (.endCut face121))))

theorem node370 : Proves ledger selector370 :=
  PaidTree.accepted (P := test370) (by decide +kernel)

def selector371 : Fin 15 → Fin 81 := ![0,1,2,35,3,15,5,6,7,48,10,11,12,13,14]

theorem node371 : Proves ledger selector371 := by
  refine divide (g := {8,9,0,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 19) node367 (by decide +kernel)
  · exact take_child (i := 9) (t := 19) node368 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node369 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node370 (by decide +kernel)

def selector372 : Fin 15 → Fin 81 := ![0,1,2,39,3,15,5,48,17,34,10,11,12,13,14]

def test372 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node372 : Proves ledger selector372 :=
  PaidTree.accepted (P := test372) (by decide +kernel)

def selector373 : Fin 15 → Fin 81 := ![17,1,2,39,3,15,5,48,7,34,10,11,12,13,14]

def test373 : PaidTree.Plan ledger 15 :=
  (.endCut face83)

theorem node373 : Proves ledger selector373 :=
  PaidTree.accepted (P := test373) (by decide +kernel)

def selector374 : Fin 15 → Fin 81 := ![0,1,17,39,3,15,5,48,7,34,10,11,12,13,14]

def test374 : PaidTree.Plan ledger 15 :=
  (.endCut face70)

theorem node374 : Proves ledger selector374 :=
  PaidTree.accepted (P := test374) (by decide +kernel)

def selector375 : Fin 15 → Fin 81 := ![19,1,2,39,3,15,5,48,7,17,10,11,12,13,14]

def test375 : PaidTree.Plan ledger 15 :=
  (.endCut face142)

theorem node375 : Proves ledger selector375 :=
  PaidTree.accepted (P := test375) (by decide +kernel)

def selector376 : Fin 15 → Fin 81 := ![0,1,2,39,3,15,5,48,19,17,10,11,12,13,14]

def test376 : PaidTree.Plan ledger 15 :=
  (.endCut face65)

theorem node376 : Proves ledger selector376 :=
  PaidTree.accepted (P := test376) (by decide +kernel)

def selector377 : Fin 15 → Fin 81 := ![0,1,2,39,3,15,5,19,7,17,10,11,12,13,14]

def test377 : PaidTree.Plan ledger 15 :=
  (.endCut face121)

theorem node377 : Proves ledger selector377 :=
  PaidTree.accepted (P := test377) (by decide +kernel)

def selector378 : Fin 15 → Fin 81 := ![0,1,19,39,3,15,5,48,7,17,10,11,12,13,14]

def test378 : PaidTree.Plan ledger 15 :=
  (.endCut face143)

theorem node378 : Proves ledger selector378 :=
  PaidTree.accepted (P := test378) (by decide +kernel)

def selector379 : Fin 15 → Fin 81 := ![0,1,2,39,3,15,5,48,7,17,10,11,12,13,14]

theorem node379 : Proves ledger selector379 := by
  refine divide (g := {0,8,7,2}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 19) node375 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node376 (by decide +kernel)
  · exact take_child (i := 7) (t := 19) node377 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node378 (by decide +kernel)

def selector380 : Fin 15 → Fin 81 := ![0,17,2,39,3,15,5,48,7,34,10,11,12,13,14]

def test380 : PaidTree.Plan ledger 15 :=
  (.endCut face71)

theorem node380 : Proves ledger selector380 :=
  PaidTree.accepted (P := test380) (by decide +kernel)

def selector381 : Fin 15 → Fin 81 := ![0,1,2,39,3,15,5,48,7,34,10,11,12,13,14]

theorem node381 : Proves ledger selector381 := by
  refine divide (g := {8,0,2,9,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 17) node372 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node373 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node374 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node379 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node380 (by decide +kernel)

def selector382 : Fin 15 → Fin 81 := ![0,1,2,35,3,15,5,6,7,34,10,11,12,13,14]

def test382 : PaidTree.Plan ledger 15 :=
  (.fork r37 9 7 (.proved selector371 node371) (.fork r18 8 3 (.endCut face65) (.proved selector381 node381)))

theorem node382 : Proves ledger selector382 :=
  PaidTree.accepted (P := test382) (by decide +kernel)

def selector383 : Fin 15 → Fin 81 := ![0,1,35,38,3,15,5,33,7,34,10,11,12,13,14]

def test383 : PaidTree.Plan ledger 15 :=
  (.fork r18 8 2 (.fork r55 7 2 (.endCut face28) (.endCut face30)) (.endCut face30))

theorem node383 : Proves ledger selector383 :=
  PaidTree.accepted (P := test383) (by decide +kernel)

def selector384 : Fin 15 → Fin 81 := ![0,1,35,33,3,15,5,6,7,34,10,11,12,13,14]

def test384 : PaidTree.Plan ledger 15 :=
  (.fork r18 8 2 (.endCut face149) (.fork r37 9 7 (.fork r29 12 9 (.endCut face148) (.endCut face121)) (.endCut face70)))

theorem node384 : Proves ledger selector384 :=
  PaidTree.accepted (P := test384) (by decide +kernel)

def selector385 : Fin 15 → Fin 81 := ![0,1,35,38,3,15,5,6,33,34,10,11,12,13,14]

def test385 : PaidTree.Plan ledger 15 :=
  (.endCut face150)

theorem node385 : Proves ledger selector385 :=
  PaidTree.accepted (P := test385) (by decide +kernel)

def selector386 : Fin 15 → Fin 81 := ![0,1,35,38,3,15,5,6,7,34,10,11,12,13,14]

theorem node386 : Proves ledger selector386 := by
  refine divide (g := {7,3,8}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 33) node383 (by decide +kernel)
  · exact take_child (i := 3) (t := 33) node384 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node385 (by decide +kernel)

def selector387 : Fin 15 → Fin 81 := ![0,1,2,38,3,15,5,35,17,34,10,11,12,13,14]

def test387 : PaidTree.Plan ledger 15 :=
  (.endCut face28)

theorem node387 : Proves ledger selector387 :=
  PaidTree.accepted (P := test387) (by decide +kernel)

def selector388 : Fin 15 → Fin 81 := ![0,1,2,38,3,15,5,35,7,17,10,11,12,13,14]

def test388 : PaidTree.Plan ledger 15 :=
  (.endCut face31)

theorem node388 : Proves ledger selector388 :=
  PaidTree.accepted (P := test388) (by decide +kernel)

def selector389 : Fin 15 → Fin 81 := ![17,1,2,38,3,15,5,35,7,34,10,11,12,13,14]

def test389 : PaidTree.Plan ledger 15 :=
  (.endCut face136)

theorem node389 : Proves ledger selector389 :=
  PaidTree.accepted (P := test389) (by decide +kernel)

def selector390 : Fin 15 → Fin 81 := ![0,1,17,38,3,15,5,35,7,34,10,11,12,13,14]

def test390 : PaidTree.Plan ledger 15 :=
  (.fork r18 8 7 (.endCut face28) (.endCut face30))

theorem node390 : Proves ledger selector390 :=
  PaidTree.accepted (P := test390) (by decide +kernel)

def selector391 : Fin 15 → Fin 81 := ![0,17,2,38,3,15,5,35,7,34,10,11,12,13,14]

def test391 : PaidTree.Plan ledger 15 :=
  (.fork r54 14 0 (.endCut face137) (.endCut face136))

theorem node391 : Proves ledger selector391 :=
  PaidTree.accepted (P := test391) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2745
