import QubitMeasurements.Seven.TenJoint903Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector263 : Fin 16 → Fin 99 := ![24,1,17,19,4,5,16,7,8,9,10,11,12,13,14,15]

def test263 : PaidTree.Plan ledger 16 :=
  (.fork r10 0 15 (.endCut face322) (.proved selector262 node262))

theorem node263 : Proves ledger selector263 :=
  PaidTree.accepted (P := test263) (by decide +kernel)

def selector264 : Fin 16 → Fin 99 := ![24,1,17,20,4,5,16,7,19,9,10,11,12,13,14,15]

def test264 : PaidTree.Plan ledger 16 :=
  (.endCut face105)

theorem node264 : Proves ledger selector264 :=
  PaidTree.accepted (P := test264) (by decide +kernel)

def selector265 : Fin 16 → Fin 99 := ![24,1,17,3,20,5,16,7,19,9,10,11,12,13,14,15]

def test265 : PaidTree.Plan ledger 16 :=
  (.endCut face106)

theorem node265 : Proves ledger selector265 :=
  PaidTree.accepted (P := test265) (by decide +kernel)

def selector266 : Fin 16 → Fin 99 := ![24,20,17,3,4,5,16,7,19,9,10,11,12,13,14,15]

def test266 : PaidTree.Plan ledger 16 :=
  (.endCut face107)

theorem node266 : Proves ledger selector266 :=
  PaidTree.accepted (P := test266) (by decide +kernel)

def selector267 : Fin 16 → Fin 99 := ![24,1,17,3,4,5,16,7,19,9,10,11,12,13,14,15]

theorem node267 : Proves ledger selector267 := by
  refine divide (g := {3,4,1}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 20) node264 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node265 (by decide +kernel)
  · exact take_child (i := 1) (t := 20) node266 (by decide +kernel)

def selector268 : Fin 16 → Fin 99 := ![24,19,17,3,4,5,16,7,8,9,10,11,12,13,14,15]

def test268 : PaidTree.Plan ledger 16 :=
  (.endCut face108)

theorem node268 : Proves ledger selector268 :=
  PaidTree.accepted (P := test268) (by decide +kernel)

def selector269 : Fin 16 → Fin 99 := ![19,1,17,3,4,5,16,7,8,9,10,11,12,13,14,15]

def test269 : PaidTree.Plan ledger 16 :=
  (.endCut face109)

theorem node269 : Proves ledger selector269 :=
  PaidTree.accepted (P := test269) (by decide +kernel)

def selector270 : Fin 16 → Fin 99 := ![24,1,17,3,20,5,16,7,8,9,19,11,12,13,14,15]

def test270 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 16 → Fin 99 := ![24,20,17,3,4,5,16,7,8,9,19,11,12,13,14,15]

def test271 : PaidTree.Plan ledger 16 :=
  (.endCut face110)

theorem node271 : Proves ledger selector271 :=
  PaidTree.accepted (P := test271) (by decide +kernel)

def selector272 : Fin 16 → Fin 99 := ![24,1,17,20,4,5,16,7,8,9,19,11,12,13,14,15]

def test272 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node272 : Proves ledger selector272 :=
  PaidTree.accepted (P := test272) (by decide +kernel)

def selector273 : Fin 16 → Fin 99 := ![24,1,17,3,4,5,16,7,8,9,19,11,12,13,14,15]

theorem node273 : Proves ledger selector273 := by
  refine divide (g := {4,1,3}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 20) node270 (by decide +kernel)
  · exact take_child (i := 1) (t := 20) node271 (by decide +kernel)
  · exact take_child (i := 3) (t := 20) node272 (by decide +kernel)

def selector274 : Fin 16 → Fin 99 := ![22,1,17,3,19,5,16,7,8,9,10,11,12,13,14,15]

def test274 : PaidTree.Plan ledger 16 :=
  (.endCut face111)

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 16 → Fin 99 := ![24,22,17,3,19,5,16,7,8,9,10,11,12,13,14,15]

def test275 : PaidTree.Plan ledger 16 :=
  (.fork r19 1 6 (.endCut face112) (.endCut face82))

theorem node275 : Proves ledger selector275 :=
  PaidTree.accepted (P := test275) (by decide +kernel)

def selector276 : Fin 16 → Fin 99 := ![24,1,17,3,19,5,16,7,8,9,22,11,12,13,14,15]

def test276 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 16 → Fin 99 := ![24,1,17,3,19,5,16,7,22,9,10,11,12,13,14,15]

def test277 : PaidTree.Plan ledger 16 :=
  (.fork r5 8 15 (.endCut face106) (.fork r19 8 6 (.endCut face106) (.endCut face115)))

theorem node277 : Proves ledger selector277 :=
  PaidTree.accepted (P := test277) (by decide +kernel)

def selector278 : Fin 16 → Fin 99 := ![24,1,17,3,19,5,16,7,8,9,10,11,12,13,14,15]

theorem node278 : Proves ledger selector278 := by
  refine divide (g := {0,1,10,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node274 (by decide +kernel)
  · exact take_child (i := 1) (t := 22) node275 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node276 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node277 (by decide +kernel)

def selector279 : Fin 16 → Fin 99 := ![24,1,17,3,4,5,16,7,8,9,10,11,12,13,14,15]

theorem node279 : Proves ledger selector279 := by
  refine divide (g := {3,8,1,0,10,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node263 (by decide +kernel)
  · exact take_child (i := 8) (t := 19) node267 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node268 (by decide +kernel)
  · exact take_child (i := 0) (t := 19) node269 (by decide +kernel)
  · exact take_child (i := 10) (t := 19) node273 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node278 (by decide +kernel)

def selector280 : Fin 16 → Fin 99 := ![0,1,17,3,4,5,16,7,8,9,10,11,12,13,14,15]

theorem node280 : Proves ledger selector280 := by
  refine divide (g := {3,4,0}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 24) node80 (by decide +kernel)
  · exact take_child (i := 4) (t := 24) node257 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node279 (by decide +kernel)

def selector281 : Fin 16 → Fin 99 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def test281 : PaidTree.Plan ledger 16 :=
  (.fork r21 1 6 (.fork r0 3 4 (.proved selector4 node4) (.proved selector9 node9)) (.fork r20 5 2 (.proved selector41 node41) (.proved selector280 node280)))

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 16 → Fin 99 := ![0,51,1,17,4,5,16,7,22,9,10,11,12,13,14,15]

def test282 : PaidTree.Plan ledger 16 :=
  (.fork r5 8 15 (.endCut face175) (.endCut face117))

theorem node282 : Proves ledger selector282 :=
  PaidTree.accepted (P := test282) (by decide +kernel)

def selector283 : Fin 16 → Fin 99 := ![0,51,1,17,4,5,16,7,8,9,22,11,12,13,14,15]

def test283 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node283 : Proves ledger selector283 :=
  PaidTree.accepted (P := test283) (by decide +kernel)

def selector284 : Fin 16 → Fin 99 := ![0,51,1,22,4,5,16,7,8,9,10,11,12,13,14,15]

def test284 : PaidTree.Plan ledger 16 :=
  (.endCut face28)

theorem node284 : Proves ledger selector284 :=
  PaidTree.accepted (P := test284) (by decide +kernel)

def selector285 : Fin 16 → Fin 99 := ![22,51,1,17,4,5,16,7,8,9,10,11,12,13,14,15]

def test285 : PaidTree.Plan ledger 16 :=
  (.fork r22 0 1 (.endCut face119) (.endCut face322))

theorem node285 : Proves ledger selector285 :=
  PaidTree.accepted (P := test285) (by decide +kernel)

def selector286 : Fin 16 → Fin 99 := ![0,51,22,17,4,5,16,7,8,9,10,11,12,13,14,15]

def test286 : PaidTree.Plan ledger 16 :=
  (.fork r22 2 1 (.endCut face179) (.endCut face178))

theorem node286 : Proves ledger selector286 :=
  PaidTree.accepted (P := test286) (by decide +kernel)

def selector287 : Fin 16 → Fin 99 := ![0,51,1,17,4,5,16,7,8,9,10,11,12,13,14,15]

theorem node287 : Proves ledger selector287 := by
  refine divide (g := {8,10,3,0,2}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 22) node282 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node283 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node284 (by decide +kernel)
  · exact take_child (i := 0) (t := 22) node285 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node286 (by decide +kernel)

def selector288 : Fin 16 → Fin 99 := ![0,51,1,3,55,5,16,7,8,9,10,11,12,13,14,15]

def test288 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node288 : Proves ledger selector288 :=
  PaidTree.accepted (P := test288) (by decide +kernel)

def selector289 : Fin 16 → Fin 99 := ![55,51,1,3,17,5,16,7,8,9,10,11,12,13,14,15]

def test289 : PaidTree.Plan ledger 16 :=
  (.endCut face125)

theorem node289 : Proves ledger selector289 :=
  PaidTree.accepted (P := test289) (by decide +kernel)

def selector290 : Fin 16 → Fin 99 := ![0,51,1,3,17,5,16,7,8,9,55,11,12,13,14,15]

def test290 : PaidTree.Plan ledger 16 :=
  (.endCut face249)

theorem node290 : Proves ledger selector290 :=
  PaidTree.accepted (P := test290) (by decide +kernel)

def selector291 : Fin 16 → Fin 99 := ![0,51,1,3,17,5,16,7,55,9,10,11,12,13,14,15]

def test291 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node291 : Proves ledger selector291 :=
  PaidTree.accepted (P := test291) (by decide +kernel)

def selector292 : Fin 16 → Fin 99 := ![0,51,55,3,17,5,16,7,8,9,10,11,12,13,14,15]

def test292 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node292 : Proves ledger selector292 :=
  PaidTree.accepted (P := test292) (by decide +kernel)

def selector293 : Fin 16 → Fin 99 := ![0,55,1,3,32,5,16,7,8,9,53,11,12,13,14,15]

def test293 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node293 : Proves ledger selector293 :=
  PaidTree.accepted (P := test293) (by decide +kernel)

def selector294 : Fin 16 → Fin 99 := ![53,55,1,3,32,5,16,7,8,9,10,11,12,13,14,15]

def test294 : PaidTree.Plan ledger 16 :=
  (.endCut face111)

theorem node294 : Proves ledger selector294 :=
  PaidTree.accepted (P := test294) (by decide +kernel)

def selector295 : Fin 16 → Fin 99 := ![0,55,1,3,32,5,16,7,53,9,10,11,12,13,14,15]

def test295 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node295 : Proves ledger selector295 :=
  PaidTree.accepted (P := test295) (by decide +kernel)

def selector296 : Fin 16 → Fin 99 := ![0,55,1,3,53,5,16,7,8,9,10,11,12,13,14,15]

def test296 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node296 : Proves ledger selector296 :=
  PaidTree.accepted (P := test296) (by decide +kernel)

def selector297 : Fin 16 → Fin 99 := ![0,55,53,3,32,5,16,7,8,9,10,11,12,13,14,15]

def test297 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node297 : Proves ledger selector297 :=
  PaidTree.accepted (P := test297) (by decide +kernel)

def selector298 : Fin 16 → Fin 99 := ![0,55,1,3,32,5,53,7,8,9,33,11,12,13,14,42]

def test298 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node298 : Proves ledger selector298 :=
  PaidTree.accepted (P := test298) (by decide +kernel)

def selector299 : Fin 16 → Fin 99 := ![33,55,1,3,32,5,53,7,8,9,10,11,12,13,14,42]

def test299 : PaidTree.Plan ledger 16 :=
  (.endCut face111)

theorem node299 : Proves ledger selector299 :=
  PaidTree.accepted (P := test299) (by decide +kernel)

def selector300 : Fin 16 → Fin 99 := ![0,55,1,3,32,5,53,7,33,9,10,11,12,13,14,42]

def test300 : PaidTree.Plan ledger 16 :=
  (.endCut face76)

theorem node300 : Proves ledger selector300 :=
  PaidTree.accepted (P := test300) (by decide +kernel)

def selector301 : Fin 16 → Fin 99 := ![0,55,33,3,32,5,53,7,8,9,10,11,12,13,14,42]

def test301 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node301 : Proves ledger selector301 :=
  PaidTree.accepted (P := test301) (by decide +kernel)

def selector302 : Fin 16 → Fin 99 := ![0,55,1,3,33,5,53,7,8,9,10,11,12,13,14,42]

def test302 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node302 : Proves ledger selector302 :=
  PaidTree.accepted (P := test302) (by decide +kernel)

def selector303 : Fin 16 → Fin 99 := ![0,55,1,3,32,5,53,7,8,9,10,11,12,13,14,42]

theorem node303 : Proves ledger selector303 := by
  refine divide (g := {10,0,8,2,4}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 33) node298 (by decide +kernel)
  · exact take_child (i := 0) (t := 33) node299 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node300 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node301 (by decide +kernel)
  · exact take_child (i := 4) (t := 33) node302 (by decide +kernel)

def selector304 : Fin 16 → Fin 99 := ![0,55,1,3,32,5,53,7,8,9,10,11,12,13,14,15]

def test304 : PaidTree.Plan ledger 16 :=
  (.fork r12 4 15 (.endCut face56) (.proved selector303 node303))

theorem node304 : Proves ledger selector304 :=
  PaidTree.accepted (P := test304) (by decide +kernel)

def selector305 : Fin 16 → Fin 99 := ![0,55,1,3,32,5,16,7,8,9,10,11,12,13,14,15]

theorem node305 : Proves ledger selector305 := by
  refine divide (g := {10,0,8,4,2,6}) (t := 53) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 53) node293 (by decide +kernel)
  · exact take_child (i := 0) (t := 53) node294 (by decide +kernel)
  · exact take_child (i := 8) (t := 53) node295 (by decide +kernel)
  · exact take_child (i := 4) (t := 53) node296 (by decide +kernel)
  · exact take_child (i := 2) (t := 53) node297 (by decide +kernel)
  · exact take_child (i := 6) (t := 53) node304 (by decide +kernel)

def selector306 : Fin 16 → Fin 99 := ![23,55,1,3,17,40,16,7,8,9,10,11,12,13,14,15]

def test306 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node306 : Proves ledger selector306 :=
  PaidTree.accepted (P := test306) (by decide +kernel)

def selector307 : Fin 16 → Fin 99 := ![0,55,23,3,17,40,16,7,8,9,10,11,12,13,14,15]

def test307 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node307 : Proves ledger selector307 :=
  PaidTree.accepted (P := test307) (by decide +kernel)

def selector308 : Fin 16 → Fin 99 := ![0,55,1,3,17,40,16,7,8,9,23,11,12,13,14,15]

def test308 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node308 : Proves ledger selector308 :=
  PaidTree.accepted (P := test308) (by decide +kernel)

def selector309 : Fin 16 → Fin 99 := ![0,55,1,3,23,40,16,7,8,9,10,11,12,13,14,15]

def test309 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node309 : Proves ledger selector309 :=
  PaidTree.accepted (P := test309) (by decide +kernel)

def selector310 : Fin 16 → Fin 99 := ![0,55,1,3,17,40,16,7,23,9,10,11,12,13,14,15]

def test310 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node310 : Proves ledger selector310 :=
  PaidTree.accepted (P := test310) (by decide +kernel)

def selector311 : Fin 16 → Fin 99 := ![45,55,1,3,17,40,16,7,8,23,10,11,12,13,14,15]

def test311 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node311 : Proves ledger selector311 :=
  PaidTree.accepted (P := test311) (by decide +kernel)

def selector312 : Fin 16 → Fin 99 := ![0,55,1,3,17,40,16,7,8,23,45,11,12,13,14,15]

def test312 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node312 : Proves ledger selector312 :=
  PaidTree.accepted (P := test312) (by decide +kernel)

def selector313 : Fin 16 → Fin 99 := ![0,55,45,3,17,40,16,7,8,23,10,11,12,13,14,15]

def test313 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node313 : Proves ledger selector313 :=
  PaidTree.accepted (P := test313) (by decide +kernel)

def selector314 : Fin 16 → Fin 99 := ![0,55,1,3,17,40,16,7,45,23,10,11,12,13,14,15]

def test314 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node314 : Proves ledger selector314 :=
  PaidTree.accepted (P := test314) (by decide +kernel)

def selector315 : Fin 16 → Fin 99 := ![0,55,1,3,45,40,16,7,8,23,10,11,12,13,14,15]

def test315 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node315 : Proves ledger selector315 :=
  PaidTree.accepted (P := test315) (by decide +kernel)

def selector316 : Fin 16 → Fin 99 := ![0,55,1,3,17,45,16,7,8,23,10,11,12,13,14,15]

def test316 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node316 : Proves ledger selector316 :=
  PaidTree.accepted (P := test316) (by decide +kernel)

def selector317 : Fin 16 → Fin 99 := ![22,55,1,3,17,40,45,7,8,23,10,11,12,13,14,44]

def test317 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node317 : Proves ledger selector317 :=
  PaidTree.accepted (P := test317) (by decide +kernel)

def selector318 : Fin 16 → Fin 99 := ![0,55,1,3,17,40,45,7,8,23,22,11,12,13,14,44]

def test318 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node318 : Proves ledger selector318 :=
  PaidTree.accepted (P := test318) (by decide +kernel)

def selector319 : Fin 16 → Fin 99 := ![0,55,22,3,17,40,45,7,8,23,10,11,12,13,14,44]

def test319 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node319 : Proves ledger selector319 :=
  PaidTree.accepted (P := test319) (by decide +kernel)

def selector320 : Fin 16 → Fin 99 := ![0,55,1,3,22,40,45,7,8,23,10,11,12,13,14,44]

def test320 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node320 : Proves ledger selector320 :=
  PaidTree.accepted (P := test320) (by decide +kernel)

def selector321 : Fin 16 → Fin 99 := ![0,55,1,3,17,40,45,7,22,23,10,11,12,13,14,44]

def test321 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node321 : Proves ledger selector321 :=
  PaidTree.accepted (P := test321) (by decide +kernel)

def selector322 : Fin 16 → Fin 99 := ![0,55,1,3,17,40,45,7,8,23,10,11,12,13,14,44]

theorem node322 : Proves ledger selector322 := by
  refine divide (g := {0,10,2,4,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node317 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node318 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node319 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node320 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node321 (by decide +kernel)

def selector323 : Fin 16 → Fin 99 := ![0,55,1,3,17,40,45,7,8,23,10,11,12,13,14,15]

def test323 : PaidTree.Plan ledger 16 :=
  (.fork r13 5 15 (.endCut face63) (.proved selector322 node322))

theorem node323 : Proves ledger selector323 :=
  PaidTree.accepted (P := test323) (by decide +kernel)

def selector324 : Fin 16 → Fin 99 := ![0,55,1,3,17,40,16,7,8,23,10,11,12,13,14,15]

theorem node324 : Proves ledger selector324 := by
  refine divide (g := {0,10,2,8,4,5,6}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node311 (by decide +kernel)
  · exact take_child (i := 10) (t := 45) node312 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node313 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node314 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node315 (by decide +kernel)
  · exact take_child (i := 5) (t := 45) node316 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node323 (by decide +kernel)

def selector325 : Fin 16 → Fin 99 := ![0,55,1,3,17,40,16,7,8,9,10,11,12,13,14,15]

theorem node325 : Proves ledger selector325 := by
  refine divide (g := {0,2,10,4,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 23) node306 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node307 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node308 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node309 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node310 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node324 (by decide +kernel)

def selector326 : Fin 16 → Fin 99 := ![23,55,1,40,17,42,16,7,8,9,10,11,12,13,14,15]

def test326 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node326 : Proves ledger selector326 :=
  PaidTree.accepted (P := test326) (by decide +kernel)

def selector327 : Fin 16 → Fin 99 := ![0,55,23,40,17,42,16,7,8,9,10,11,12,13,14,15]

def test327 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node327 : Proves ledger selector327 :=
  PaidTree.accepted (P := test327) (by decide +kernel)

def selector328 : Fin 16 → Fin 99 := ![0,55,1,40,17,42,16,7,8,9,23,11,12,13,14,15]

def test328 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node328 : Proves ledger selector328 :=
  PaidTree.accepted (P := test328) (by decide +kernel)

def selector329 : Fin 16 → Fin 99 := ![0,55,1,40,23,42,16,7,8,9,10,11,12,13,14,15]

def test329 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node329 : Proves ledger selector329 :=
  PaidTree.accepted (P := test329) (by decide +kernel)

def selector330 : Fin 16 → Fin 99 := ![0,55,1,40,17,42,16,7,23,9,10,11,12,13,14,15]

def test330 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node330 : Proves ledger selector330 :=
  PaidTree.accepted (P := test330) (by decide +kernel)

def selector331 : Fin 16 → Fin 99 := ![45,55,1,40,17,42,16,7,8,23,10,11,12,13,14,44]

def test331 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node331 : Proves ledger selector331 :=
  PaidTree.accepted (P := test331) (by decide +kernel)

def selector332 : Fin 16 → Fin 99 := ![0,55,1,40,17,42,16,7,8,23,45,11,12,13,14,44]

def test332 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node332 : Proves ledger selector332 :=
  PaidTree.accepted (P := test332) (by decide +kernel)

def selector333 : Fin 16 → Fin 99 := ![0,55,45,40,17,42,16,7,8,23,10,11,12,13,14,44]

def test333 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node333 : Proves ledger selector333 :=
  PaidTree.accepted (P := test333) (by decide +kernel)

def selector334 : Fin 16 → Fin 99 := ![0,55,1,40,17,42,16,7,45,23,10,11,12,13,14,44]

def test334 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node334 : Proves ledger selector334 :=
  PaidTree.accepted (P := test334) (by decide +kernel)

def selector335 : Fin 16 → Fin 99 := ![0,55,1,45,17,42,16,7,8,23,10,11,12,13,14,44]

def test335 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node335 : Proves ledger selector335 :=
  PaidTree.accepted (P := test335) (by decide +kernel)

def selector336 : Fin 16 → Fin 99 := ![0,55,1,40,45,42,16,7,8,23,10,11,12,13,14,44]

def test336 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node336 : Proves ledger selector336 :=
  PaidTree.accepted (P := test336) (by decide +kernel)

def selector337 : Fin 16 → Fin 99 := ![22,55,1,40,17,42,45,7,8,23,10,11,12,13,14,44]

def test337 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node337 : Proves ledger selector337 :=
  PaidTree.accepted (P := test337) (by decide +kernel)

def selector338 : Fin 16 → Fin 99 := ![0,55,1,40,17,42,45,7,8,23,22,11,12,13,14,44]

def test338 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node338 : Proves ledger selector338 :=
  PaidTree.accepted (P := test338) (by decide +kernel)

def selector339 : Fin 16 → Fin 99 := ![0,55,22,40,17,42,45,7,8,23,10,11,12,13,14,44]

def test339 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node339 : Proves ledger selector339 :=
  PaidTree.accepted (P := test339) (by decide +kernel)

def selector340 : Fin 16 → Fin 99 := ![0,55,1,40,17,42,45,7,22,23,10,11,12,13,14,44]

def test340 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node340 : Proves ledger selector340 :=
  PaidTree.accepted (P := test340) (by decide +kernel)

def selector341 : Fin 16 → Fin 99 := ![0,55,1,40,22,42,45,7,8,23,10,11,12,13,14,44]

def test341 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node341 : Proves ledger selector341 :=
  PaidTree.accepted (P := test341) (by decide +kernel)

def selector342 : Fin 16 → Fin 99 := ![0,55,1,40,17,42,45,7,8,23,10,11,12,13,14,44]

theorem node342 : Proves ledger selector342 := by
  refine divide (g := {0,10,2,8,4}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node337 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node338 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node339 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node340 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node341 (by decide +kernel)

def selector343 : Fin 16 → Fin 99 := ![0,55,1,40,17,42,16,7,8,23,10,11,12,13,14,44]

theorem node343 : Proves ledger selector343 := by
  refine divide (g := {0,10,2,8,3,4,6}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node331 (by decide +kernel)
  · exact take_child (i := 10) (t := 45) node332 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node333 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node334 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node335 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node336 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node342 (by decide +kernel)

def selector344 : Fin 16 → Fin 99 := ![0,55,1,40,17,42,16,7,8,23,10,11,12,13,14,15]

def test344 : PaidTree.Plan ledger 16 :=
  (.fork r13 3 15 (.endCut face63) (.proved selector343 node343))

theorem node344 : Proves ledger selector344 :=
  PaidTree.accepted (P := test344) (by decide +kernel)

def selector345 : Fin 16 → Fin 99 := ![0,55,1,40,17,42,16,7,8,9,10,11,12,13,14,15]

theorem node345 : Proves ledger selector345 := by
  refine divide (g := {0,2,10,4,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 23) node326 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node327 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node328 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node329 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node330 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node344 (by decide +kernel)

def selector346 : Fin 16 → Fin 99 := ![22,55,1,40,17,32,16,7,8,9,10,11,12,13,14,42]

def test346 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node346 : Proves ledger selector346 :=
  PaidTree.accepted (P := test346) (by decide +kernel)

def selector347 : Fin 16 → Fin 99 := ![0,55,1,40,17,32,16,7,8,9,22,11,12,13,14,42]

def test347 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node347 : Proves ledger selector347 :=
  PaidTree.accepted (P := test347) (by decide +kernel)

def selector348 : Fin 16 → Fin 99 := ![0,55,22,40,17,32,16,7,8,9,10,11,12,13,14,42]

def test348 : PaidTree.Plan ledger 16 :=
  (.endCut face70)

theorem node348 : Proves ledger selector348 :=
  PaidTree.accepted (P := test348) (by decide +kernel)

def selector349 : Fin 16 → Fin 99 := ![33,55,1,40,22,32,52,7,8,9,10,11,12,13,14,42]

def test349 : PaidTree.Plan ledger 16 :=
  (.endCut face273)

theorem node349 : Proves ledger selector349 :=
  PaidTree.accepted (P := test349) (by decide +kernel)

def selector350 : Fin 16 → Fin 99 := ![0,55,1,40,22,32,52,7,8,9,33,11,12,13,14,42]

def test350 : PaidTree.Plan ledger 16 :=
  (.endCut face81)

theorem node350 : Proves ledger selector350 :=
  PaidTree.accepted (P := test350) (by decide +kernel)

def selector351 : Fin 16 → Fin 99 := ![0,55,33,40,22,32,52,7,8,9,10,11,12,13,14,42]

def test351 : PaidTree.Plan ledger 16 :=
  (.endCut face82)

theorem node351 : Proves ledger selector351 :=
  PaidTree.accepted (P := test351) (by decide +kernel)

def selector352 : Fin 16 → Fin 99 := ![0,55,1,40,22,32,52,7,33,9,10,11,12,13,14,42]

def test352 : PaidTree.Plan ledger 16 :=
  (.endCut face52)

theorem node352 : Proves ledger selector352 :=
  PaidTree.accepted (P := test352) (by decide +kernel)

def selector353 : Fin 16 → Fin 99 := ![0,55,1,40,22,33,52,7,8,9,10,11,12,13,14,42]

def test353 : PaidTree.Plan ledger 16 :=
  (.endCut face52)

theorem node353 : Proves ledger selector353 :=
  PaidTree.accepted (P := test353) (by decide +kernel)

def selector354 : Fin 16 → Fin 99 := ![0,55,1,40,22,32,52,7,8,9,10,11,12,13,14,42]

theorem node354 : Proves ledger selector354 := by
  refine divide (g := {0,10,2,8,5}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node349 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node350 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node351 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node352 (by decide +kernel)
  · exact take_child (i := 5) (t := 33) node353 (by decide +kernel)

def selector355 : Fin 16 → Fin 99 := ![0,55,1,40,22,32,16,7,8,9,10,11,12,13,14,42]

def test355 : PaidTree.Plan ledger 16 :=
  (.fork r23 8 6 (.endCut face144) (.proved selector354 node354))

theorem node355 : Proves ledger selector355 :=
  PaidTree.accepted (P := test355) (by decide +kernel)

def selector356 : Fin 16 → Fin 99 := ![0,55,1,40,17,32,16,7,22,9,10,11,12,13,14,42]

def test356 : PaidTree.Plan ledger 16 :=
  (.endCut face72)

theorem node356 : Proves ledger selector356 :=
  PaidTree.accepted (P := test356) (by decide +kernel)

def selector357 : Fin 16 → Fin 99 := ![0,55,1,40,17,32,16,7,8,9,10,11,12,13,14,42]

theorem node357 : Proves ledger selector357 := by
  refine divide (g := {0,10,2,4,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node346 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node347 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node348 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node355 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node356 (by decide +kernel)

def selector358 : Fin 16 → Fin 99 := ![0,55,1,3,17,5,16,7,8,9,10,11,12,13,14,15]

def test358 : PaidTree.Plan ledger 16 :=
  (.fork r14 4 5 (.proved selector305 node305) (.fork r11 5 3 (.proved selector325 node325) (.fork r12 5 15 (.proved selector345 node345) (.proved selector357 node357))))

theorem node358 : Proves ledger selector358 :=
  PaidTree.accepted (P := test358) (by decide +kernel)

def selector359 : Fin 16 → Fin 99 := ![0,51,1,3,32,5,16,7,8,55,53,11,12,13,14,15]

def test359 : PaidTree.Plan ledger 16 :=
  (.endCut face249)

theorem node359 : Proves ledger selector359 :=
  PaidTree.accepted (P := test359) (by decide +kernel)

def selector360 : Fin 16 → Fin 99 := ![53,51,1,3,32,5,16,7,8,55,10,11,12,13,14,15]

def test360 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node360 : Proves ledger selector360 :=
  PaidTree.accepted (P := test360) (by decide +kernel)

def selector361 : Fin 16 → Fin 99 := ![0,51,1,3,32,5,16,7,53,55,10,11,12,13,14,15]

def test361 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node361 : Proves ledger selector361 :=
  PaidTree.accepted (P := test361) (by decide +kernel)

def selector362 : Fin 16 → Fin 99 := ![0,51,1,3,53,5,16,7,8,55,10,11,12,13,14,15]

def test362 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node362 : Proves ledger selector362 :=
  PaidTree.accepted (P := test362) (by decide +kernel)

def selector363 : Fin 16 → Fin 99 := ![0,51,53,3,32,5,16,7,8,55,10,11,12,13,14,15]

def test363 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node363 : Proves ledger selector363 :=
  PaidTree.accepted (P := test363) (by decide +kernel)

def selector364 : Fin 16 → Fin 99 := ![33,51,1,3,32,5,53,7,8,55,10,11,12,13,14,42]

def test364 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node364 : Proves ledger selector364 :=
  PaidTree.accepted (P := test364) (by decide +kernel)

def selector365 : Fin 16 → Fin 99 := ![0,51,1,3,32,5,53,7,8,55,33,11,12,13,14,42]

def test365 : PaidTree.Plan ledger 16 :=
  (.endCut face249)

theorem node365 : Proves ledger selector365 :=
  PaidTree.accepted (P := test365) (by decide +kernel)

def selector366 : Fin 16 → Fin 99 := ![0,51,1,3,32,5,53,7,33,55,10,11,12,13,14,42]

def test366 : PaidTree.Plan ledger 16 :=
  (.endCut face76)

theorem node366 : Proves ledger selector366 :=
  PaidTree.accepted (P := test366) (by decide +kernel)

def selector367 : Fin 16 → Fin 99 := ![0,51,1,3,33,5,53,7,8,55,10,11,12,13,14,42]

def test367 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node367 : Proves ledger selector367 :=
  PaidTree.accepted (P := test367) (by decide +kernel)

def selector368 : Fin 16 → Fin 99 := ![0,51,33,3,32,5,53,7,8,55,10,11,12,13,14,42]

def test368 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node368 : Proves ledger selector368 :=
  PaidTree.accepted (P := test368) (by decide +kernel)

def selector369 : Fin 16 → Fin 99 := ![0,51,1,3,32,5,53,7,8,55,10,11,12,13,14,42]

theorem node369 : Proves ledger selector369 := by
  refine divide (g := {0,10,8,4,2}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node364 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node365 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node366 (by decide +kernel)
  · exact take_child (i := 4) (t := 33) node367 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node368 (by decide +kernel)

def selector370 : Fin 16 → Fin 99 := ![0,51,1,3,32,5,53,7,8,55,10,11,12,13,14,15]

def test370 : PaidTree.Plan ledger 16 :=
  (.fork r12 4 15 (.endCut face56) (.proved selector369 node369))

theorem node370 : Proves ledger selector370 :=
  PaidTree.accepted (P := test370) (by decide +kernel)

def selector371 : Fin 16 → Fin 99 := ![0,51,1,3,32,5,16,7,8,55,10,11,12,13,14,15]

theorem node371 : Proves ledger selector371 := by
  refine divide (g := {10,0,8,4,2,6}) (t := 53) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 53) node359 (by decide +kernel)
  · exact take_child (i := 0) (t := 53) node360 (by decide +kernel)
  · exact take_child (i := 8) (t := 53) node361 (by decide +kernel)
  · exact take_child (i := 4) (t := 53) node362 (by decide +kernel)
  · exact take_child (i := 2) (t := 53) node363 (by decide +kernel)
  · exact take_child (i := 6) (t := 53) node370 (by decide +kernel)

def selector372 : Fin 16 → Fin 99 := ![56,51,1,3,17,40,16,7,8,55,10,11,12,13,14,15]

def test372 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node372 : Proves ledger selector372 :=
  PaidTree.accepted (P := test372) (by decide +kernel)

def selector373 : Fin 16 → Fin 99 := ![0,51,1,3,17,40,16,7,8,55,56,11,12,13,14,15]

def test373 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node373 : Proves ledger selector373 :=
  PaidTree.accepted (P := test373) (by decide +kernel)

def selector374 : Fin 16 → Fin 99 := ![0,51,56,3,17,40,16,7,8,55,10,11,12,13,14,15]

def test374 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node374 : Proves ledger selector374 :=
  PaidTree.accepted (P := test374) (by decide +kernel)

def selector375 : Fin 16 → Fin 99 := ![0,51,1,3,17,40,16,7,56,55,10,11,12,13,14,15]

def test375 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node375 : Proves ledger selector375 :=
  PaidTree.accepted (P := test375) (by decide +kernel)

def selector376 : Fin 16 → Fin 99 := ![0,51,1,3,56,40,16,7,8,55,10,11,12,13,14,15]

def test376 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node376 : Proves ledger selector376 :=
  PaidTree.accepted (P := test376) (by decide +kernel)

def selector377 : Fin 16 → Fin 99 := ![0,51,1,3,17,56,16,7,8,55,10,11,12,13,14,15]

def test377 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node377 : Proves ledger selector377 :=
  PaidTree.accepted (P := test377) (by decide +kernel)

def selector378 : Fin 16 → Fin 99 := ![22,51,1,3,17,40,56,7,8,55,10,11,12,13,14,15]

def test378 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node378 : Proves ledger selector378 :=
  PaidTree.accepted (P := test378) (by decide +kernel)

def selector379 : Fin 16 → Fin 99 := ![0,51,22,3,17,40,56,7,8,55,10,11,12,13,14,15]

def test379 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node379 : Proves ledger selector379 :=
  PaidTree.accepted (P := test379) (by decide +kernel)

def selector380 : Fin 16 → Fin 99 := ![0,51,1,3,17,40,56,7,8,55,22,11,12,13,14,15]

def test380 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node380 : Proves ledger selector380 :=
  PaidTree.accepted (P := test380) (by decide +kernel)

def selector381 : Fin 16 → Fin 99 := ![0,51,1,3,22,40,56,7,8,55,10,11,12,13,14,15]

def test381 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node381 : Proves ledger selector381 :=
  PaidTree.accepted (P := test381) (by decide +kernel)

def selector382 : Fin 16 → Fin 99 := ![0,51,1,3,17,40,56,7,22,55,10,11,12,13,14,15]

def test382 : PaidTree.Plan ledger 16 :=
  (.endCut face159)

theorem node382 : Proves ledger selector382 :=
  PaidTree.accepted (P := test382) (by decide +kernel)

def selector383 : Fin 16 → Fin 99 := ![0,51,1,3,17,40,56,7,8,55,10,11,12,13,14,15]

theorem node383 : Proves ledger selector383 := by
  refine divide (g := {0,2,10,4,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node378 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node379 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node380 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node381 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node382 (by decide +kernel)

def selector384 : Fin 16 → Fin 99 := ![45,56,1,3,17,40,16,7,8,55,10,11,12,13,14,15]

def test384 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node384 : Proves ledger selector384 :=
  PaidTree.accepted (P := test384) (by decide +kernel)

def selector385 : Fin 16 → Fin 99 := ![0,56,1,3,17,40,16,7,8,55,45,11,12,13,14,15]

def test385 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node385 : Proves ledger selector385 :=
  PaidTree.accepted (P := test385) (by decide +kernel)

def selector386 : Fin 16 → Fin 99 := ![0,56,45,3,17,40,16,7,8,55,10,11,12,13,14,15]

def test386 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node386 : Proves ledger selector386 :=
  PaidTree.accepted (P := test386) (by decide +kernel)

def selector387 : Fin 16 → Fin 99 := ![0,56,1,3,17,40,16,7,45,55,10,11,12,13,14,15]

def test387 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node387 : Proves ledger selector387 :=
  PaidTree.accepted (P := test387) (by decide +kernel)

def selector388 : Fin 16 → Fin 99 := ![0,56,1,3,17,45,16,7,8,55,10,11,12,13,14,15]

def test388 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node388 : Proves ledger selector388 :=
  PaidTree.accepted (P := test388) (by decide +kernel)

def selector389 : Fin 16 → Fin 99 := ![0,56,1,3,45,40,16,7,8,55,10,11,12,13,14,15]

def test389 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node389 : Proves ledger selector389 :=
  PaidTree.accepted (P := test389) (by decide +kernel)

def selector390 : Fin 16 → Fin 99 := ![22,56,1,3,17,40,45,7,8,55,10,11,12,13,14,44]

def test390 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node390 : Proves ledger selector390 :=
  PaidTree.accepted (P := test390) (by decide +kernel)

def selector391 : Fin 16 → Fin 99 := ![0,56,1,3,17,40,45,7,8,55,22,11,12,13,14,44]

def test391 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node391 : Proves ledger selector391 :=
  PaidTree.accepted (P := test391) (by decide +kernel)

def selector392 : Fin 16 → Fin 99 := ![0,56,22,3,17,40,45,7,8,55,10,11,12,13,14,44]

def test392 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node392 : Proves ledger selector392 :=
  PaidTree.accepted (P := test392) (by decide +kernel)

def selector393 : Fin 16 → Fin 99 := ![0,56,1,3,22,40,45,7,8,55,10,11,12,13,14,44]

def test393 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node393 : Proves ledger selector393 :=
  PaidTree.accepted (P := test393) (by decide +kernel)

def selector394 : Fin 16 → Fin 99 := ![0,56,1,3,17,40,45,7,22,55,10,11,12,13,14,44]

def test394 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node394 : Proves ledger selector394 :=
  PaidTree.accepted (P := test394) (by decide +kernel)

def selector395 : Fin 16 → Fin 99 := ![0,56,1,3,17,40,45,7,8,55,10,11,12,13,14,44]

theorem node395 : Proves ledger selector395 := by
  refine divide (g := {0,10,2,4,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node390 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node391 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node392 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node393 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node394 (by decide +kernel)

def selector396 : Fin 16 → Fin 99 := ![0,56,1,3,17,40,45,7,8,55,10,11,12,13,14,15]

def test396 : PaidTree.Plan ledger 16 :=
  (.fork r13 5 15 (.endCut face63) (.proved selector395 node395))

theorem node396 : Proves ledger selector396 :=
  PaidTree.accepted (P := test396) (by decide +kernel)

def selector397 : Fin 16 → Fin 99 := ![0,56,1,3,17,40,16,7,8,55,10,11,12,13,14,15]

theorem node397 : Proves ledger selector397 := by
  refine divide (g := {0,10,2,8,5,4,6}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node384 (by decide +kernel)
  · exact take_child (i := 10) (t := 45) node385 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node386 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node387 (by decide +kernel)
  · exact take_child (i := 5) (t := 45) node388 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node389 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node396 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
