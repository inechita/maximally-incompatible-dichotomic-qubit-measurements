import QubitMeasurements.Seven.TenJoint2926Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint2926
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector264 : Fin 16 → Fin 121 := ![0,1,30,16,54,62,5,7,8,9,10,11,12,13,14,15]

theorem node264 : Proves ledger selector264 := by
  refine divide (g := {9,0,2,4,3,7,1}) (t := 65) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 65) node246 (by decide +kernel)
  · exact take_child (i := 0) (t := 65) node247 (by decide +kernel)
  · exact take_child (i := 2) (t := 65) node248 (by decide +kernel)
  · exact take_child (i := 4) (t := 65) node254 (by decide +kernel)
  · exact take_child (i := 3) (t := 65) node255 (by decide +kernel)
  · exact take_child (i := 7) (t := 65) node256 (by decide +kernel)
  · exact take_child (i := 1) (t := 65) node263 (by decide +kernel)

def selector265 : Fin 16 → Fin 121 := ![0,1,30,16,3,17,5,7,8,9,10,11,12,13,14,15]

def test265 : PaidTree.Plan ledger 16 :=
  (.fork r34 7 5 (.endCut face105) (.fork r35 4 3 (.proved selector264 node264) (.endCut face107)))

theorem node265 : Proves ledger selector265 :=
  PaidTree.accepted (P := test265) (by decide +kernel)

def selector266 : Fin 16 → Fin 121 := ![0,1,30,16,3,4,5,7,8,17,10,11,12,13,14,15]

def test266 : PaidTree.Plan ledger 16 :=
  (.endCut face106)

theorem node266 : Proves ledger selector266 :=
  PaidTree.accepted (P := test266) (by decide +kernel)

def selector267 : Fin 16 → Fin 121 := ![0,1,30,16,3,4,5,7,8,9,10,11,12,13,14,15]

theorem node267 : Proves ledger selector267 := by
  refine divide (g := {4,5,9}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 17) node245 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node265 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node266 (by decide +kernel)

def selector268 : Fin 16 → Fin 121 := ![0,1,30,2,3,4,5,7,8,9,10,11,12,13,14,15]

def test268 : PaidTree.Plan ledger 16 :=
  (.fork r8 6 3 (.proved selector233 node233) (.proved selector267 node267))

theorem node268 : Proves ledger selector268 :=
  PaidTree.accepted (P := test268) (by decide +kernel)

def selector269 : Fin 16 → Fin 121 := ![0,1,30,69,3,32,5,6,8,9,10,11,12,13,14,15]

def test269 : PaidTree.Plan ledger 16 :=
  (.endCut face115)

theorem node269 : Proves ledger selector269 :=
  PaidTree.accepted (P := test269) (by decide +kernel)

def selector270 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,6,8,32,10,11,12,13,14,15]

def test270 : PaidTree.Plan ledger 16 :=
  (.fork r28 5 4 (.endCut face227) (.endCut face227))

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,32,8,9,10,11,12,13,14,15]

def test271 : PaidTree.Plan ledger 16 :=
  (.endCut face105)

theorem node271 : Proves ledger selector271 :=
  PaidTree.accepted (P := test271) (by decide +kernel)

def selector272 : Fin 16 → Fin 121 := ![32,1,30,69,3,16,5,6,8,9,10,11,12,13,14,15]

def test272 : PaidTree.Plan ledger 16 :=
  (.endCut face113)

theorem node272 : Proves ledger selector272 :=
  PaidTree.accepted (P := test272) (by decide +kernel)

def selector273 : Fin 16 → Fin 121 := ![0,32,30,69,3,16,5,6,8,90,10,11,12,13,14,15]

def test273 : PaidTree.Plan ledger 16 :=
  (.endCut face114)

theorem node273 : Proves ledger selector273 :=
  PaidTree.accepted (P := test273) (by decide +kernel)

def selector274 : Fin 16 → Fin 121 := ![0,32,30,69,3,90,5,6,8,9,10,11,12,13,14,15]

def test274 : PaidTree.Plan ledger 16 :=
  (.endCut face115)

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 16 → Fin 121 := ![90,32,30,69,3,16,5,6,8,9,10,11,12,13,14,15]

def test275 : PaidTree.Plan ledger 16 :=
  (.endCut face113)

theorem node275 : Proves ledger selector275 :=
  PaidTree.accepted (P := test275) (by decide +kernel)

def selector276 : Fin 16 → Fin 121 := ![0,32,30,69,3,16,5,90,8,9,10,11,12,13,14,15]

def test276 : PaidTree.Plan ledger 16 :=
  (.endCut face116)

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 16 → Fin 121 := ![0,32,30,69,3,16,5,6,8,9,90,11,12,13,14,15]

def test277 : PaidTree.Plan ledger 16 :=
  (.fork r13 6 5 (.endCut face117) (.endCut face115))

theorem node277 : Proves ledger selector277 :=
  PaidTree.accepted (P := test277) (by decide +kernel)

def selector278 : Fin 16 → Fin 121 := ![0,32,30,69,3,16,5,6,8,9,10,11,12,13,14,15]

theorem node278 : Proves ledger selector278 := by
  refine divide (g := {9,5,0,7,10}) (t := 90) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 90) node273 (by decide +kernel)
  · exact take_child (i := 5) (t := 90) node274 (by decide +kernel)
  · exact take_child (i := 0) (t := 90) node275 (by decide +kernel)
  · exact take_child (i := 7) (t := 90) node276 (by decide +kernel)
  · exact take_child (i := 10) (t := 90) node277 (by decide +kernel)

def selector279 : Fin 16 → Fin 121 := ![0,1,30,69,3,31,5,6,8,9,32,11,12,13,14,15]

def test279 : PaidTree.Plan ledger 16 :=
  (.endCut face115)

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,6,8,31,32,11,12,13,14,15]

def test280 : PaidTree.Plan ledger 16 :=
  (.endCut face227)

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 16 → Fin 121 := ![31,1,30,69,3,16,5,6,8,9,32,11,12,13,14,15]

def test281 : PaidTree.Plan ledger 16 :=
  (.endCut face113)

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,31,8,9,32,11,12,13,14,15]

def test282 : PaidTree.Plan ledger 16 :=
  (.fork r28 5 4 (.endCut face237) (.endCut face237))

theorem node282 : Proves ledger selector282 :=
  PaidTree.accepted (P := test282) (by decide +kernel)

def selector283 : Fin 16 → Fin 121 := ![0,1,31,69,3,16,5,6,8,9,32,11,12,13,14,15]

def test283 : PaidTree.Plan ledger 16 :=
  (.endCut face122)

theorem node283 : Proves ledger selector283 :=
  PaidTree.accepted (P := test283) (by decide +kernel)

def selector284 : Fin 16 → Fin 121 := ![0,31,30,69,3,16,5,6,8,9,32,11,12,13,14,15]

def test284 : PaidTree.Plan ledger 16 :=
  (.fork r13 6 5 (.endCut face117) (.endCut face115))

theorem node284 : Proves ledger selector284 :=
  PaidTree.accepted (P := test284) (by decide +kernel)

def selector285 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,6,8,9,32,11,12,13,14,15]

theorem node285 : Proves ledger selector285 := by
  refine divide (g := {5,9,0,7,2,1}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 31) node279 (by decide +kernel)
  · exact take_child (i := 9) (t := 31) node280 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node281 (by decide +kernel)
  · exact take_child (i := 7) (t := 31) node282 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node283 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node284 (by decide +kernel)

def selector286 : Fin 16 → Fin 121 := ![0,1,32,69,3,16,5,6,8,9,10,11,12,13,14,15]

def test286 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node286 : Proves ledger selector286 :=
  PaidTree.accepted (P := test286) (by decide +kernel)

def selector287 : Fin 16 → Fin 121 := ![0,1,30,69,3,16,5,6,8,9,10,11,12,13,14,15]

theorem node287 : Proves ledger selector287 := by
  refine divide (g := {5,9,7,0,1,10,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 32) node269 (by decide +kernel)
  · exact take_child (i := 9) (t := 32) node270 (by decide +kernel)
  · exact take_child (i := 7) (t := 32) node271 (by decide +kernel)
  · exact take_child (i := 0) (t := 32) node272 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node278 (by decide +kernel)
  · exact take_child (i := 10) (t := 32) node285 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node286 (by decide +kernel)

def selector288 : Fin 16 → Fin 121 := ![0,69,30,66,3,16,40,6,8,32,10,11,12,13,14,15]

def test288 : PaidTree.Plan ledger 16 :=
  (.endCut face227)

theorem node288 : Proves ledger selector288 :=
  PaidTree.accepted (P := test288) (by decide +kernel)

def selector289 : Fin 16 → Fin 121 := ![0,69,30,66,3,16,40,32,8,9,10,11,12,13,14,15]

def test289 : PaidTree.Plan ledger 16 :=
  (.endCut face105)

theorem node289 : Proves ledger selector289 :=
  PaidTree.accepted (P := test289) (by decide +kernel)

def selector290 : Fin 16 → Fin 121 := ![0,32,30,66,3,16,40,6,8,9,10,11,12,13,14,15]

def test290 : PaidTree.Plan ledger 16 :=
  (.endCut face124)

theorem node290 : Proves ledger selector290 :=
  PaidTree.accepted (P := test290) (by decide +kernel)

def selector291 : Fin 16 → Fin 121 := ![0,69,32,66,3,16,40,6,8,9,10,11,12,13,14,15]

def test291 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node291 : Proves ledger selector291 :=
  PaidTree.accepted (P := test291) (by decide +kernel)

def selector292 : Fin 16 → Fin 121 := ![0,69,30,66,3,16,40,6,8,9,32,11,12,13,14,15]

def test292 : PaidTree.Plan ledger 16 :=
  (.endCut face117)

theorem node292 : Proves ledger selector292 :=
  PaidTree.accepted (P := test292) (by decide +kernel)

def selector293 : Fin 16 → Fin 121 := ![0,69,30,66,3,16,40,6,8,9,10,11,12,13,14,15]

theorem node293 : Proves ledger selector293 := by
  refine divide (g := {9,7,1,2,10}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 32) node288 (by decide +kernel)
  · exact take_child (i := 7) (t := 32) node289 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node290 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node291 (by decide +kernel)
  · exact take_child (i := 10) (t := 32) node292 (by decide +kernel)

def selector294 : Fin 16 → Fin 121 := ![0,69,30,79,3,40,5,6,8,76,10,11,12,13,14,15]

def test294 : PaidTree.Plan ledger 16 :=
  (.endCut face227)

theorem node294 : Proves ledger selector294 :=
  PaidTree.accepted (P := test294) (by decide +kernel)

def selector295 : Fin 16 → Fin 121 := ![0,69,76,79,3,40,5,6,8,9,10,11,12,13,14,15]

def test295 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node295 : Proves ledger selector295 :=
  PaidTree.accepted (P := test295) (by decide +kernel)

def selector296 : Fin 16 → Fin 121 := ![0,69,30,79,3,40,5,76,8,9,10,11,12,13,14,15]

def test296 : PaidTree.Plan ledger 16 :=
  (.endCut face105)

theorem node296 : Proves ledger selector296 :=
  PaidTree.accepted (P := test296) (by decide +kernel)

def selector297 : Fin 16 → Fin 121 := ![0,69,30,76,3,40,5,6,8,9,10,11,12,13,14,15]

def test297 : PaidTree.Plan ledger 16 :=
  (.endCut face115)

theorem node297 : Proves ledger selector297 :=
  PaidTree.accepted (P := test297) (by decide +kernel)

def selector298 : Fin 16 → Fin 121 := ![0,69,30,79,3,40,5,6,8,9,76,11,12,13,14,15]

def test298 : PaidTree.Plan ledger 16 :=
  (.fork r36 4 1 (.endCut face125) (.endCut face126))

theorem node298 : Proves ledger selector298 :=
  PaidTree.accepted (P := test298) (by decide +kernel)

def selector299 : Fin 16 → Fin 121 := ![0,69,30,79,3,40,5,6,8,9,10,11,12,13,14,15]

theorem node299 : Proves ledger selector299 := by
  refine divide (g := {9,2,7,3,10}) (t := 76) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 76) node294 (by decide +kernel)
  · exact take_child (i := 2) (t := 76) node295 (by decide +kernel)
  · exact take_child (i := 7) (t := 76) node296 (by decide +kernel)
  · exact take_child (i := 3) (t := 76) node297 (by decide +kernel)
  · exact take_child (i := 10) (t := 76) node298 (by decide +kernel)

def selector300 : Fin 16 → Fin 121 := ![0,79,30,66,3,40,5,6,8,76,10,11,12,13,14,15]

def test300 : PaidTree.Plan ledger 16 :=
  (.endCut face227)

theorem node300 : Proves ledger selector300 :=
  PaidTree.accepted (P := test300) (by decide +kernel)

def selector301 : Fin 16 → Fin 121 := ![0,79,30,66,3,40,5,76,8,9,10,11,12,13,14,15]

def test301 : PaidTree.Plan ledger 16 :=
  (.endCut face105)

theorem node301 : Proves ledger selector301 :=
  PaidTree.accepted (P := test301) (by decide +kernel)

def selector302 : Fin 16 → Fin 121 := ![0,79,76,66,3,40,5,6,8,9,10,11,12,13,14,15]

def test302 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node302 : Proves ledger selector302 :=
  PaidTree.accepted (P := test302) (by decide +kernel)

def selector303 : Fin 16 → Fin 121 := ![0,79,30,66,3,40,5,6,8,71,76,11,12,13,14,15]

def test303 : PaidTree.Plan ledger 16 :=
  (.endCut face243)

theorem node303 : Proves ledger selector303 :=
  PaidTree.accepted (P := test303) (by decide +kernel)

def selector304 : Fin 16 → Fin 121 := ![0,79,30,66,3,40,5,71,8,9,76,11,12,13,14,15]

def test304 : PaidTree.Plan ledger 16 :=
  (.endCut face128)

theorem node304 : Proves ledger selector304 :=
  PaidTree.accepted (P := test304) (by decide +kernel)

def selector305 : Fin 16 → Fin 121 := ![0,79,71,66,3,40,5,6,8,9,76,11,12,13,14,15]

def test305 : PaidTree.Plan ledger 16 :=
  (.fork r37 6 1 (.endCut face117) (.endCut face233))

theorem node305 : Proves ledger selector305 :=
  PaidTree.accepted (P := test305) (by decide +kernel)

def selector306 : Fin 16 → Fin 121 := ![0,79,30,71,3,40,5,6,8,9,76,11,12,13,14,15]

def test306 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node306 : Proves ledger selector306 :=
  PaidTree.accepted (P := test306) (by decide +kernel)

def selector307 : Fin 16 → Fin 121 := ![0,79,30,66,3,40,5,6,8,9,76,11,12,13,14,15]

theorem node307 : Proves ledger selector307 := by
  refine divide (g := {9,7,2,3}) (t := 71) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 71) node303 (by decide +kernel)
  · exact take_child (i := 7) (t := 71) node304 (by decide +kernel)
  · exact take_child (i := 2) (t := 71) node305 (by decide +kernel)
  · exact take_child (i := 3) (t := 71) node306 (by decide +kernel)

def selector308 : Fin 16 → Fin 121 := ![0,76,30,66,3,40,5,6,8,71,10,11,12,13,14,15]

def test308 : PaidTree.Plan ledger 16 :=
  (.fork r38 10 9 (.endCut face233) (.endCut face227))

theorem node308 : Proves ledger selector308 :=
  PaidTree.accepted (P := test308) (by decide +kernel)

def selector309 : Fin 16 → Fin 121 := ![0,76,30,66,3,40,5,71,8,9,10,11,12,13,14,15]

def test309 : PaidTree.Plan ledger 16 :=
  (.fork r39 4 3 (.endCut face131) (.endCut face132))

theorem node309 : Proves ledger selector309 :=
  PaidTree.accepted (P := test309) (by decide +kernel)

def selector310 : Fin 16 → Fin 121 := ![0,76,30,71,3,40,5,6,8,9,10,11,12,13,14,15]

def test310 : PaidTree.Plan ledger 16 :=
  (.endCut face132)

theorem node310 : Proves ledger selector310 :=
  PaidTree.accepted (P := test310) (by decide +kernel)

def selector311 : Fin 16 → Fin 121 := ![0,76,71,66,3,40,5,6,8,9,10,11,12,13,14,15]

def test311 : PaidTree.Plan ledger 16 :=
  (.endCut face133)

theorem node311 : Proves ledger selector311 :=
  PaidTree.accepted (P := test311) (by decide +kernel)

def selector312 : Fin 16 → Fin 121 := ![0,76,30,66,3,40,5,6,8,9,10,11,12,13,14,15]

theorem node312 : Proves ledger selector312 := by
  refine divide (g := {9,7,3,2}) (t := 71) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 71) node308 (by decide +kernel)
  · exact take_child (i := 7) (t := 71) node309 (by decide +kernel)
  · exact take_child (i := 3) (t := 71) node310 (by decide +kernel)
  · exact take_child (i := 2) (t := 71) node311 (by decide +kernel)

def selector313 : Fin 16 → Fin 121 := ![0,79,30,66,3,40,5,6,8,9,10,11,12,13,14,15]

theorem node313 : Proves ledger selector313 := by
  refine divide (g := {9,7,2,10,1}) (t := 76) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 76) node300 (by decide +kernel)
  · exact take_child (i := 7) (t := 76) node301 (by decide +kernel)
  · exact take_child (i := 2) (t := 76) node302 (by decide +kernel)
  · exact take_child (i := 10) (t := 76) node307 (by decide +kernel)
  · exact take_child (i := 1) (t := 76) node312 (by decide +kernel)

def selector314 : Fin 16 → Fin 121 := ![0,1,30,66,3,16,5,6,8,9,10,11,12,13,14,15]

def test314 : PaidTree.Plan ledger 16 :=
  (.fork r41 3 1 (.proved selector287 node287) (.fork r13 6 5 (.proved selector293 node293) (.fork r40 3 1 (.proved selector299 node299) (.proved selector313 node313))))

theorem node314 : Proves ledger selector314 :=
  PaidTree.accepted (P := test314) (by decide +kernel)

def selector315 : Fin 16 → Fin 121 := ![66,69,30,77,3,16,5,6,8,32,10,11,12,13,14,15]

def test315 : PaidTree.Plan ledger 16 :=
  (.endCut face227)

theorem node315 : Proves ledger selector315 :=
  PaidTree.accepted (P := test315) (by decide +kernel)

def selector316 : Fin 16 → Fin 121 := ![66,69,30,77,3,16,5,32,8,9,10,11,12,13,14,15]

def test316 : PaidTree.Plan ledger 16 :=
  (.endCut face105)

theorem node316 : Proves ledger selector316 :=
  PaidTree.accepted (P := test316) (by decide +kernel)

def selector317 : Fin 16 → Fin 121 := ![66,32,81,77,3,16,5,6,8,9,10,11,12,13,14,15]

def test317 : PaidTree.Plan ledger 16 :=
  (.endCut face135)

theorem node317 : Proves ledger selector317 :=
  PaidTree.accepted (P := test317) (by decide +kernel)

def selector318 : Fin 16 → Fin 121 := ![66,32,30,77,3,16,5,6,8,81,10,11,12,13,14,15]

def test318 : PaidTree.Plan ledger 16 :=
  (.endCut face114)

theorem node318 : Proves ledger selector318 :=
  PaidTree.accepted (P := test318) (by decide +kernel)

def selector319 : Fin 16 → Fin 121 := ![81,32,30,77,3,16,5,6,8,9,10,11,12,13,14,15]

def test319 : PaidTree.Plan ledger 16 :=
  (.endCut face113)

theorem node319 : Proves ledger selector319 :=
  PaidTree.accepted (P := test319) (by decide +kernel)

def selector320 : Fin 16 → Fin 121 := ![66,32,30,77,3,16,5,6,8,9,81,11,12,13,14,15]

def test320 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node320 : Proves ledger selector320 :=
  PaidTree.accepted (P := test320) (by decide +kernel)

def selector321 : Fin 16 → Fin 121 := ![66,32,30,77,3,16,5,6,8,9,10,11,12,13,14,15]

theorem node321 : Proves ledger selector321 := by
  refine divide (g := {2,9,0,10}) (t := 81) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 81) node317 (by decide +kernel)
  · exact take_child (i := 9) (t := 81) node318 (by decide +kernel)
  · exact take_child (i := 0) (t := 81) node319 (by decide +kernel)
  · exact take_child (i := 10) (t := 81) node320 (by decide +kernel)

def selector322 : Fin 16 → Fin 121 := ![66,69,32,77,3,16,5,6,8,9,10,11,12,13,14,15]

def test322 : PaidTree.Plan ledger 16 :=
  (.endCut face24)

theorem node322 : Proves ledger selector322 :=
  PaidTree.accepted (P := test322) (by decide +kernel)

def selector323 : Fin 16 → Fin 121 := ![66,69,30,77,3,16,5,6,8,9,32,11,12,13,14,15]

def test323 : PaidTree.Plan ledger 16 :=
  (.fork r36 4 1 (.endCut face125) (.endCut face137))

theorem node323 : Proves ledger selector323 :=
  PaidTree.accepted (P := test323) (by decide +kernel)

def selector324 : Fin 16 → Fin 121 := ![66,69,30,77,3,16,5,6,8,9,10,11,12,13,14,15]

theorem node324 : Proves ledger selector324 := by
  refine divide (g := {9,7,1,2,10}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 32) node315 (by decide +kernel)
  · exact take_child (i := 7) (t := 32) node316 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node321 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node322 (by decide +kernel)
  · exact take_child (i := 10) (t := 32) node323 (by decide +kernel)

def selector325 : Fin 16 → Fin 121 := ![66,1,30,67,3,16,5,6,8,9,10,11,12,13,14,15]

def test325 : PaidTree.Plan ledger 16 :=
  (.fork r43 1 0 (.fork r42 3 0 (.proved selector324 node324) (.endCut face113)) (.endCut face113))

theorem node325 : Proves ledger selector325 :=
  PaidTree.accepted (P := test325) (by decide +kernel)

def selector326 : Fin 16 → Fin 121 := ![66,69,30,2,3,16,77,6,8,37,10,11,12,13,14,15]

def test326 : PaidTree.Plan ledger 16 :=
  (.endCut face138)

theorem node326 : Proves ledger selector326 :=
  PaidTree.accepted (P := test326) (by decide +kernel)

def selector327 : Fin 16 → Fin 121 := ![66,37,30,2,3,16,77,6,8,9,10,11,12,13,14,15]

def test327 : PaidTree.Plan ledger 16 :=
  (.endCut face139)

theorem node327 : Proves ledger selector327 :=
  PaidTree.accepted (P := test327) (by decide +kernel)

def selector328 : Fin 16 → Fin 121 := ![66,69,37,2,3,16,77,6,8,9,10,11,12,13,14,15]

def test328 : PaidTree.Plan ledger 16 :=
  (.endCut face140)

theorem node328 : Proves ledger selector328 :=
  PaidTree.accepted (P := test328) (by decide +kernel)

def selector329 : Fin 16 → Fin 121 := ![66,69,30,2,3,16,77,6,8,9,10,11,12,13,14,15]

theorem node329 : Proves ledger selector329 := by
  refine divide (g := {9,1,2}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 37) node326 (by decide +kernel)
  · exact take_child (i := 1) (t := 37) node327 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node328 (by decide +kernel)

def selector330 : Fin 16 → Fin 121 := ![66,1,30,2,3,16,67,6,8,9,10,11,12,13,14,15]

def test330 : PaidTree.Plan ledger 16 :=
  (.fork r43 1 0 (.fork r42 6 0 (.proved selector329 node329) (.endCut face141)) (.endCut face141))

theorem node330 : Proves ledger selector330 :=
  PaidTree.accepted (P := test330) (by decide +kernel)

def selector331 : Fin 16 → Fin 121 := ![66,77,30,2,3,16,22,6,8,9,10,11,12,13,14,15]

def test331 : PaidTree.Plan ledger 16 :=
  (.endCut face139)

theorem node331 : Proves ledger selector331 :=
  PaidTree.accepted (P := test331) (by decide +kernel)

def selector332 : Fin 16 → Fin 121 := ![66,77,81,22,3,16,5,6,8,9,10,11,12,13,14,15]

def test332 : PaidTree.Plan ledger 16 :=
  (.endCut face135)

theorem node332 : Proves ledger selector332 :=
  PaidTree.accepted (P := test332) (by decide +kernel)

def selector333 : Fin 16 → Fin 121 := ![66,77,30,22,3,16,5,6,8,81,10,11,12,13,14,15]

def test333 : PaidTree.Plan ledger 16 :=
  (.endCut face114)

theorem node333 : Proves ledger selector333 :=
  PaidTree.accepted (P := test333) (by decide +kernel)

def selector334 : Fin 16 → Fin 121 := ![81,77,30,22,3,16,5,6,8,9,10,11,12,13,14,15]

def test334 : PaidTree.Plan ledger 16 :=
  (.endCut face113)

theorem node334 : Proves ledger selector334 :=
  PaidTree.accepted (P := test334) (by decide +kernel)

def selector335 : Fin 16 → Fin 121 := ![66,77,30,22,3,16,5,6,8,9,81,11,12,13,14,15]

def test335 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node335 : Proves ledger selector335 :=
  PaidTree.accepted (P := test335) (by decide +kernel)

def selector336 : Fin 16 → Fin 121 := ![66,77,30,22,3,16,5,6,8,9,10,11,12,13,14,15]

theorem node336 : Proves ledger selector336 := by
  refine divide (g := {2,9,0,10}) (t := 81) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 81) node332 (by decide +kernel)
  · exact take_child (i := 9) (t := 81) node333 (by decide +kernel)
  · exact take_child (i := 0) (t := 81) node334 (by decide +kernel)
  · exact take_child (i := 10) (t := 81) node335 (by decide +kernel)

def selector337 : Fin 16 → Fin 121 := ![66,77,30,17,3,16,5,22,8,9,10,11,12,13,14,15]

def test337 : PaidTree.Plan ledger 16 :=
  (.endCut face142)

theorem node337 : Proves ledger selector337 :=
  PaidTree.accepted (P := test337) (by decide +kernel)

def selector338 : Fin 16 → Fin 121 := ![66,77,30,2,3,16,17,22,8,9,10,11,12,13,14,15]

def test338 : PaidTree.Plan ledger 16 :=
  (.endCut face139)

theorem node338 : Proves ledger selector338 :=
  PaidTree.accepted (P := test338) (by decide +kernel)

def selector339 : Fin 16 → Fin 121 := ![66,77,30,2,3,16,5,22,8,17,10,11,12,13,14,15]

def test339 : PaidTree.Plan ledger 16 :=
  (.endCut face143)

theorem node339 : Proves ledger selector339 :=
  PaidTree.accepted (P := test339) (by decide +kernel)

def selector340 : Fin 16 → Fin 121 := ![66,77,30,2,3,16,5,22,8,9,10,11,12,13,14,15]

theorem node340 : Proves ledger selector340 := by
  refine divide (g := {3,6,9}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 17) node337 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node338 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node339 (by decide +kernel)

def selector341 : Fin 16 → Fin 121 := ![66,77,30,2,3,16,5,6,8,9,10,11,12,13,14,15]

theorem node341 : Proves ledger selector341 := by
  refine divide (g := {6,3,7}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 22) node331 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node336 (by decide +kernel)
  · exact take_child (i := 7) (t := 22) node340 (by decide +kernel)

def selector342 : Fin 16 → Fin 121 := ![77,67,30,17,3,16,5,6,8,9,10,11,12,13,14,15]

def test342 : PaidTree.Plan ledger 16 :=
  (.endCut face113)

theorem node342 : Proves ledger selector342 :=
  PaidTree.accepted (P := test342) (by decide +kernel)

def selector343 : Fin 16 → Fin 121 := ![77,67,30,2,3,16,17,6,8,9,10,11,12,13,14,15]

def test343 : PaidTree.Plan ledger 16 :=
  (.endCut face141)

theorem node343 : Proves ledger selector343 :=
  PaidTree.accepted (P := test343) (by decide +kernel)

def selector344 : Fin 16 → Fin 121 := ![77,67,30,22,3,16,5,6,8,17,10,11,12,13,14,15]

def test344 : PaidTree.Plan ledger 16 :=
  (.endCut face113)

theorem node344 : Proves ledger selector344 :=
  PaidTree.accepted (P := test344) (by decide +kernel)

def selector345 : Fin 16 → Fin 121 := ![77,67,30,2,3,16,22,6,8,17,10,11,12,13,14,15]

def test345 : PaidTree.Plan ledger 16 :=
  (.endCut face141)

theorem node345 : Proves ledger selector345 :=
  PaidTree.accepted (P := test345) (by decide +kernel)

def selector346 : Fin 16 → Fin 121 := ![77,67,30,87,3,16,5,22,8,17,10,11,12,13,14,15]

def test346 : PaidTree.Plan ledger 16 :=
  (.endCut face113)

theorem node346 : Proves ledger selector346 :=
  PaidTree.accepted (P := test346) (by decide +kernel)

def selector347 : Fin 16 → Fin 121 := ![77,67,30,2,3,16,87,22,8,17,10,11,12,13,14,15]

def test347 : PaidTree.Plan ledger 16 :=
  (.endCut face141)

theorem node347 : Proves ledger selector347 :=
  PaidTree.accepted (P := test347) (by decide +kernel)

def selector348 : Fin 16 → Fin 121 := ![77,67,30,2,3,16,5,87,8,17,10,11,12,13,14,15]

def test348 : PaidTree.Plan ledger 16 :=
  (.endCut face145)

theorem node348 : Proves ledger selector348 :=
  PaidTree.accepted (P := test348) (by decide +kernel)

def selector349 : Fin 16 → Fin 121 := ![77,67,30,2,3,16,5,22,8,17,10,11,12,13,14,15]

theorem node349 : Proves ledger selector349 := by
  refine divide (g := {3,6,7}) (t := 87) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 87) node346 (by decide +kernel)
  · exact take_child (i := 6) (t := 87) node347 (by decide +kernel)
  · exact take_child (i := 7) (t := 87) node348 (by decide +kernel)

def selector350 : Fin 16 → Fin 121 := ![77,67,30,2,3,16,5,6,8,17,10,11,12,13,14,15]

theorem node350 : Proves ledger selector350 := by
  refine divide (g := {3,6,7}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 22) node344 (by decide +kernel)
  · exact take_child (i := 6) (t := 22) node345 (by decide +kernel)
  · exact take_child (i := 7) (t := 22) node349 (by decide +kernel)

def selector351 : Fin 16 → Fin 121 := ![77,67,30,2,3,16,5,6,8,9,10,11,12,13,14,15]

theorem node351 : Proves ledger selector351 := by
  refine divide (g := {3,6,9}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 17) node342 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node343 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node350 (by decide +kernel)

def selector352 : Fin 16 → Fin 121 := ![66,67,30,2,3,16,5,6,8,9,10,11,12,13,14,15]

def test352 : PaidTree.Plan ledger 16 :=
  (.fork r42 1 0 (.proved selector341 node341) (.proved selector351 node351))

theorem node352 : Proves ledger selector352 :=
  PaidTree.accepted (P := test352) (by decide +kernel)

def selector353 : Fin 16 → Fin 121 := ![66,1,30,2,3,16,5,6,8,9,10,11,12,13,14,15]

theorem node353 : Proves ledger selector353 := by
  refine divide (g := {3,6,1}) (t := 67) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 67) node325 (by decide +kernel)
  · exact take_child (i := 6) (t := 67) node330 (by decide +kernel)
  · exact take_child (i := 1) (t := 67) node352 (by decide +kernel)

def selector354 : Fin 16 → Fin 121 := ![0,1,30,2,3,82,69,6,8,9,10,11,12,13,14,15]

def test354 : PaidTree.Plan ledger 16 :=
  (.endCut face146)

theorem node354 : Proves ledger selector354 :=
  PaidTree.accepted (P := test354) (by decide +kernel)

def selector355 : Fin 16 → Fin 121 := ![0,37,30,2,3,16,69,6,8,31,10,11,12,13,14,15]

def test355 : PaidTree.Plan ledger 16 :=
  (.endCut face138)

theorem node355 : Proves ledger selector355 :=
  PaidTree.accepted (P := test355) (by decide +kernel)

def selector356 : Fin 16 → Fin 121 := ![0,37,30,2,3,16,31,6,8,9,10,11,12,13,14,15]

def test356 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node356 : Proves ledger selector356 :=
  PaidTree.accepted (P := test356) (by decide +kernel)

def selector357 : Fin 16 → Fin 121 := ![0,37,30,2,3,16,69,31,8,9,10,11,12,13,14,15]

def test357 : PaidTree.Plan ledger 16 :=
  (.endCut face75)

theorem node357 : Proves ledger selector357 :=
  PaidTree.accepted (P := test357) (by decide +kernel)

def selector358 : Fin 16 → Fin 121 := ![0,37,31,2,3,16,69,6,8,9,10,11,12,13,14,15]

def test358 : PaidTree.Plan ledger 16 :=
  (.endCut face140)

theorem node358 : Proves ledger selector358 :=
  PaidTree.accepted (P := test358) (by decide +kernel)

def selector359 : Fin 16 → Fin 121 := ![0,37,30,2,3,16,69,6,8,9,10,11,12,13,14,15]

theorem node359 : Proves ledger selector359 := by
  refine divide (g := {9,6,7,2}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 31) node355 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node356 (by decide +kernel)
  · exact take_child (i := 7) (t := 31) node357 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node358 (by decide +kernel)

def selector360 : Fin 16 → Fin 121 := ![0,82,30,2,3,16,69,6,8,9,10,11,12,13,14,15]

def test360 : PaidTree.Plan ledger 16 :=
  (.fork r44 2 1 (.endCut face140) (.proved selector359 node359))

theorem node360 : Proves ledger selector360 :=
  PaidTree.accepted (P := test360) (by decide +kernel)

def selector361 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,69,6,8,82,10,11,12,13,14,15]

def test361 : PaidTree.Plan ledger 16 :=
  (.fork r45 10 9 (.endCut face148) (.endCut face138))

theorem node361 : Proves ledger selector361 :=
  PaidTree.accepted (P := test361) (by decide +kernel)

def selector362 : Fin 16 → Fin 121 := ![82,1,30,2,3,16,69,6,8,9,10,11,12,13,14,15]

def test362 : PaidTree.Plan ledger 16 :=
  (.endCut face141)

theorem node362 : Proves ledger selector362 :=
  PaidTree.accepted (P := test362) (by decide +kernel)

def selector363 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,69,6,8,9,10,11,12,13,14,15]

theorem node363 : Proves ledger selector363 := by
  refine divide (g := {5,1,9,0}) (t := 82) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 82) node354 (by decide +kernel)
  · exact take_child (i := 1) (t := 82) node360 (by decide +kernel)
  · exact take_child (i := 9) (t := 82) node361 (by decide +kernel)
  · exact take_child (i := 0) (t := 82) node362 (by decide +kernel)

def selector364 : Fin 16 → Fin 121 := ![0,69,30,2,3,16,66,6,8,37,10,11,12,13,14,15]

def test364 : PaidTree.Plan ledger 16 :=
  (.endCut face138)

theorem node364 : Proves ledger selector364 :=
  PaidTree.accepted (P := test364) (by decide +kernel)

def selector365 : Fin 16 → Fin 121 := ![0,37,30,2,3,16,66,6,8,9,10,11,12,13,14,15]

def test365 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node365 : Proves ledger selector365 :=
  PaidTree.accepted (P := test365) (by decide +kernel)

def selector366 : Fin 16 → Fin 121 := ![0,69,37,2,3,16,66,6,8,9,10,11,12,13,14,15]

def test366 : PaidTree.Plan ledger 16 :=
  (.endCut face140)

theorem node366 : Proves ledger selector366 :=
  PaidTree.accepted (P := test366) (by decide +kernel)

def selector367 : Fin 16 → Fin 121 := ![0,69,30,2,3,16,66,6,8,9,10,11,12,13,14,15]

theorem node367 : Proves ledger selector367 := by
  refine divide (g := {9,1,2}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 9) (t := 37) node364 (by decide +kernel)
  · exact take_child (i := 1) (t := 37) node365 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node366 (by decide +kernel)

def selector368 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,66,6,8,9,10,11,12,13,14,15]

def test368 : PaidTree.Plan ledger 16 :=
  (.fork r41 6 1 (.proved selector363 node363) (.proved selector367 node367))

theorem node368 : Proves ledger selector368 :=
  PaidTree.accepted (P := test368) (by decide +kernel)

def selector369 : Fin 16 → Fin 121 := ![0,1,30,2,3,16,5,6,8,9,10,11,12,13,14,15]

theorem node369 : Proves ledger selector369 := by
  refine divide (g := {3,0,6}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 66) node314 (by decide +kernel)
  · exact take_child (i := 0) (t := 66) node353 (by decide +kernel)
  · exact take_child (i := 6) (t := 66) node368 (by decide +kernel)

def selector370 : Fin 16 → Fin 121 := ![0,1,30,17,16,4,5,73,8,9,10,11,12,13,14,15]

def test370 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node370 : Proves ledger selector370 :=
  PaidTree.accepted (P := test370) (by decide +kernel)

def selector371 : Fin 16 → Fin 121 := ![0,1,30,17,73,4,5,31,8,9,24,11,12,13,14,15]

def test371 : PaidTree.Plan ledger 16 :=
  (.endCut face275)

theorem node371 : Proves ledger selector371 :=
  PaidTree.accepted (P := test371) (by decide +kernel)

def selector372 : Fin 16 → Fin 121 := ![0,1,30,31,73,4,5,6,8,9,24,11,12,13,14,15]

def test372 : PaidTree.Plan ledger 16 :=
  (.fork r46 10 4 (.endCut face278) (.endCut face151))

theorem node372 : Proves ledger selector372 :=
  PaidTree.accepted (P := test372) (by decide +kernel)

def selector373 : Fin 16 → Fin 121 := ![0,31,30,17,73,4,5,6,8,9,24,11,12,13,14,15]

def test373 : PaidTree.Plan ledger 16 :=
  (.endCut face153)

theorem node373 : Proves ledger selector373 :=
  PaidTree.accepted (P := test373) (by decide +kernel)

def selector374 : Fin 16 → Fin 121 := ![31,1,30,17,73,4,5,6,8,9,24,11,12,13,14,15]

def test374 : PaidTree.Plan ledger 16 :=
  (.endCut face156)

theorem node374 : Proves ledger selector374 :=
  PaidTree.accepted (P := test374) (by decide +kernel)

def selector375 : Fin 16 → Fin 121 := ![0,1,31,17,73,4,5,18,8,9,24,11,12,13,14,15]

def test375 : PaidTree.Plan ledger 16 :=
  (.endCut face149)

theorem node375 : Proves ledger selector375 :=
  PaidTree.accepted (P := test375) (by decide +kernel)

def selector376 : Fin 16 → Fin 121 := ![0,18,31,17,73,4,5,6,8,9,24,11,12,13,14,15]

def test376 : PaidTree.Plan ledger 16 :=
  (.endCut face153)

theorem node376 : Proves ledger selector376 :=
  PaidTree.accepted (P := test376) (by decide +kernel)

def selector377 : Fin 16 → Fin 121 := ![0,1,31,17,73,4,5,6,8,9,18,11,12,13,14,15]

def test377 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node377 : Proves ledger selector377 :=
  PaidTree.accepted (P := test377) (by decide +kernel)

def selector378 : Fin 16 → Fin 121 := ![18,1,31,17,73,4,5,6,8,9,24,11,12,13,14,15]

def test378 : PaidTree.Plan ledger 16 :=
  (.endCut face155)

theorem node378 : Proves ledger selector378 :=
  PaidTree.accepted (P := test378) (by decide +kernel)

def selector379 : Fin 16 → Fin 121 := ![0,1,31,17,73,4,5,6,8,9,24,11,12,13,14,15]

theorem node379 : Proves ledger selector379 := by
  refine divide (g := {7,1,10,0}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 18) node375 (by decide +kernel)
  · exact take_child (i := 1) (t := 18) node376 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node377 (by decide +kernel)
  · exact take_child (i := 0) (t := 18) node378 (by decide +kernel)

def selector380 : Fin 16 → Fin 121 := ![0,1,30,17,73,4,5,6,8,9,24,11,12,13,14,15]

theorem node380 : Proves ledger selector380 := by
  refine divide (g := {7,3,1,0,2}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 31) node371 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node372 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node373 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node374 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node379 (by decide +kernel)

def selector381 : Fin 16 → Fin 121 := ![0,1,30,17,73,4,5,6,8,9,10,11,12,13,14,15]

def test381 : PaidTree.Plan ledger 16 :=
  (.fork r2 10 3 (.proved selector380 node380) (.fork r46 3 4 (.endCut face150) (.endCut face151)))

theorem node381 : Proves ledger selector381 :=
  PaidTree.accepted (P := test381) (by decide +kernel)

def selector382 : Fin 16 → Fin 121 := ![73,1,30,17,16,4,5,6,8,9,10,11,12,13,14,15]

def test382 : PaidTree.Plan ledger 16 :=
  (.endCut face156)

theorem node382 : Proves ledger selector382 :=
  PaidTree.accepted (P := test382) (by decide +kernel)

def selector383 : Fin 16 → Fin 121 := ![0,1,30,31,16,4,5,6,8,73,10,11,12,13,14,15]

def test383 : PaidTree.Plan ledger 16 :=
  (.endCut face161)

theorem node383 : Proves ledger selector383 :=
  PaidTree.accepted (P := test383) (by decide +kernel)

def selector384 : Fin 16 → Fin 121 := ![0,1,30,17,16,4,5,31,8,73,10,11,12,13,14,15]

def test384 : PaidTree.Plan ledger 16 :=
  (.endCut face158)

theorem node384 : Proves ledger selector384 :=
  PaidTree.accepted (P := test384) (by decide +kernel)

def selector385 : Fin 16 → Fin 121 := ![31,1,30,17,16,4,5,6,8,73,10,11,12,13,14,15]

def test385 : PaidTree.Plan ledger 16 :=
  (.endCut face156)

theorem node385 : Proves ledger selector385 :=
  PaidTree.accepted (P := test385) (by decide +kernel)

def selector386 : Fin 16 → Fin 121 := ![0,31,30,17,16,4,5,6,8,73,10,11,12,13,14,15]

def test386 : PaidTree.Plan ledger 16 :=
  (.endCut face153)

theorem node386 : Proves ledger selector386 :=
  PaidTree.accepted (P := test386) (by decide +kernel)

def selector387 : Fin 16 → Fin 121 := ![0,1,31,17,16,4,5,6,8,73,10,11,12,13,14,15]

def test387 : PaidTree.Plan ledger 16 :=
  (.fork r2 10 3 (.fork r47 10 2 (.endCut face154) (.fork r46 10 9 (.endCut face154) (.endCut face160))) (.endCut face161))

theorem node387 : Proves ledger selector387 :=
  PaidTree.accepted (P := test387) (by decide +kernel)

def selector388 : Fin 16 → Fin 121 := ![0,1,30,17,16,4,5,6,8,73,10,11,12,13,14,15]

theorem node388 : Proves ledger selector388 := by
  refine divide (g := {3,7,0,1,2}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 31) node383 (by decide +kernel)
  · exact take_child (i := 7) (t := 31) node384 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node385 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node386 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node387 (by decide +kernel)

def selector389 : Fin 16 → Fin 121 := ![0,73,30,17,16,4,5,6,8,9,10,11,12,13,14,15]

def test389 : PaidTree.Plan ledger 16 :=
  (.endCut face153)

theorem node389 : Proves ledger selector389 :=
  PaidTree.accepted (P := test389) (by decide +kernel)

def selector390 : Fin 16 → Fin 121 := ![0,1,30,73,16,4,5,6,8,32,10,11,12,13,14,15]

def test390 : PaidTree.Plan ledger 16 :=
  (.endCut face161)

theorem node390 : Proves ledger selector390 :=
  PaidTree.accepted (P := test390) (by decide +kernel)

def selector391 : Fin 16 → Fin 121 := ![0,1,30,73,16,4,5,32,8,9,10,11,12,13,14,15]

def test391 : PaidTree.Plan ledger 16 :=
  (.endCut face248)

theorem node391 : Proves ledger selector391 :=
  PaidTree.accepted (P := test391) (by decide +kernel)

def selector392 : Fin 16 → Fin 121 := ![0,1,30,73,32,4,5,6,8,9,10,11,12,13,14,15]

def test392 : PaidTree.Plan ledger 16 :=
  (.endCut face150)

theorem node392 : Proves ledger selector392 :=
  PaidTree.accepted (P := test392) (by decide +kernel)

def selector393 : Fin 16 → Fin 121 := ![0,1,30,73,16,4,5,6,8,31,32,11,12,13,14,15]

def test393 : PaidTree.Plan ledger 16 :=
  (.endCut face161)

theorem node393 : Proves ledger selector393 :=
  PaidTree.accepted (P := test393) (by decide +kernel)

def selector394 : Fin 16 → Fin 121 := ![0,1,30,73,31,4,5,6,8,9,32,11,12,13,14,15]

def test394 : PaidTree.Plan ledger 16 :=
  (.endCut face278)

theorem node394 : Proves ledger selector394 :=
  PaidTree.accepted (P := test394) (by decide +kernel)

def selector395 : Fin 16 → Fin 121 := ![31,1,30,73,16,4,5,6,8,9,32,11,12,13,14,15]

def test395 : PaidTree.Plan ledger 16 :=
  (.endCut face156)

theorem node395 : Proves ledger selector395 :=
  PaidTree.accepted (P := test395) (by decide +kernel)

def selector396 : Fin 16 → Fin 121 := ![0,1,30,73,16,4,5,31,8,9,32,11,12,13,14,15]

def test396 : PaidTree.Plan ledger 16 :=
  (.fork r48 7 4 (.endCut face248) (.endCut face278))

theorem node396 : Proves ledger selector396 :=
  PaidTree.accepted (P := test396) (by decide +kernel)

def selector397 : Fin 16 → Fin 121 := ![0,1,31,73,16,4,5,6,8,9,32,11,12,13,14,15]

def test397 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node397 : Proves ledger selector397 :=
  PaidTree.accepted (P := test397) (by decide +kernel)

def selector398 : Fin 16 → Fin 121 := ![0,31,30,73,16,4,5,6,8,9,32,11,12,13,14,15]

def test398 : PaidTree.Plan ledger 16 :=
  (.endCut face153)

theorem node398 : Proves ledger selector398 :=
  PaidTree.accepted (P := test398) (by decide +kernel)

def selector399 : Fin 16 → Fin 121 := ![0,1,30,73,16,4,5,6,8,9,32,11,12,13,14,15]

theorem node399 : Proves ledger selector399 := by
  refine divide (g := {9,4,0,7,2,1}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 31) node393 (by decide +kernel)
  · exact take_child (i := 4) (t := 31) node394 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node395 (by decide +kernel)
  · exact take_child (i := 7) (t := 31) node396 (by decide +kernel)
  · exact take_child (i := 2) (t := 31) node397 (by decide +kernel)
  · exact take_child (i := 1) (t := 31) node398 (by decide +kernel)

def selector400 : Fin 16 → Fin 121 := ![32,1,30,73,16,4,5,6,8,9,10,11,12,13,14,15]

def test400 : PaidTree.Plan ledger 16 :=
  (.endCut face156)

theorem node400 : Proves ledger selector400 :=
  PaidTree.accepted (P := test400) (by decide +kernel)

def selector401 : Fin 16 → Fin 121 := ![0,32,30,73,16,4,5,6,8,9,10,11,12,13,14,15]

def test401 : PaidTree.Plan ledger 16 :=
  (.endCut face153)

theorem node401 : Proves ledger selector401 :=
  PaidTree.accepted (P := test401) (by decide +kernel)

def selector402 : Fin 16 → Fin 121 := ![0,1,75,83,24,4,5,6,8,9,10,11,12,13,14,15]

def test402 : PaidTree.Plan ledger 16 :=
  (.endCut face151)

theorem node402 : Proves ledger selector402 :=
  PaidTree.accepted (P := test402) (by decide +kernel)

def selector403 : Fin 16 → Fin 121 := ![0,1,75,83,16,4,5,6,8,24,10,11,12,13,14,15]

def test403 : PaidTree.Plan ledger 16 :=
  (.endCut face161)

theorem node403 : Proves ledger selector403 :=
  PaidTree.accepted (P := test403) (by decide +kernel)

def selector404 : Fin 16 → Fin 121 := ![0,1,75,83,16,4,5,6,8,9,24,11,12,13,14,15]

def test404 : PaidTree.Plan ledger 16 :=
  (.endCut face160)

theorem node404 : Proves ledger selector404 :=
  PaidTree.accepted (P := test404) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint2926
