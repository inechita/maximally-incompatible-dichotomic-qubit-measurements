import QubitMeasurements.Seven.TenJoint1400Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1400
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector268 : Fin 14 → Fin 50 := ![33,14,1,2,3,15,6,7,8,9,10,11,12,13]

theorem node268 : Proves ledger selector268 := by
  refine divide (g := {6,3,8,1}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 24) node235 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node239 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node255 (by decide +kernel)
  · exact take_child (i := 1) (t := 24) node267 (by decide +kernel)

def selector269 : Fin 14 → Fin 50 := ![33,14,1,2,15,5,24,7,8,9,10,11,12,13]

def test269 : PaidTree.Plan ledger 14 :=
  (.fork r0 1 13 (.fork r9 5 13 (.endCut face102) (.endCut face76)) (.endCut face78))

theorem node269 : Proves ledger selector269 :=
  PaidTree.accepted (P := test269) (by decide +kernel)

def selector270 : Fin 14 → Fin 50 := ![33,14,1,24,15,18,16,7,8,9,10,11,12,13]

def test270 : PaidTree.Plan ledger 14 :=
  (.endCut face99)

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 14 → Fin 50 := ![33,16,1,24,15,18,6,7,8,9,10,11,12,13]

def test271 : PaidTree.Plan ledger 14 :=
  (.endCut face103)

theorem node271 : Proves ledger selector271 :=
  PaidTree.accepted (P := test271) (by decide +kernel)

def selector272 : Fin 14 → Fin 50 := ![33,14,1,24,15,18,6,7,16,9,10,11,12,13]

def test272 : PaidTree.Plan ledger 14 :=
  (.endCut face88)

theorem node272 : Proves ledger selector272 :=
  PaidTree.accepted (P := test272) (by decide +kernel)

def selector273 : Fin 14 → Fin 50 := ![33,14,1,24,15,18,6,7,8,9,10,11,12,13]

theorem node273 : Proves ledger selector273 := by
  refine divide (g := {6,1,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 16) node270 (by decide +kernel)
  · exact take_child (i := 1) (t := 16) node271 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node272 (by decide +kernel)

def selector274 : Fin 14 → Fin 50 := ![33,14,1,24,15,5,6,7,8,9,10,11,12,13]

def test274 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.proved selector273 node273) (.endCut face107))

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 14 → Fin 50 := ![33,19,1,38,15,5,6,7,24,9,10,22,12,13]

def test275 : PaidTree.Plan ledger 14 :=
  (.endCut face87)

theorem node275 : Proves ledger selector275 :=
  PaidTree.accepted (P := test275) (by decide +kernel)

def selector276 : Fin 14 → Fin 50 := ![33,19,1,2,15,5,38,7,24,9,10,22,12,13]

def test276 : PaidTree.Plan ledger 14 :=
  (.fork r9 5 13 (.endCut face102) (.endCut face76))

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 14 → Fin 50 := ![38,19,1,2,15,5,6,7,24,9,10,22,12,13]

def test277 : PaidTree.Plan ledger 14 :=
  (.fork r9 5 13 (.fork r25 13 10 (.endCut face106) (.endCut face105)) (.fork r11 5 10 (.endCut face106) (.endCut face109)))

theorem node277 : Proves ledger selector277 :=
  PaidTree.accepted (P := test277) (by decide +kernel)

def selector278 : Fin 14 → Fin 50 := ![33,19,1,2,15,5,6,7,24,9,10,22,12,13]

theorem node278 : Proves ledger selector278 := by
  refine divide (g := {3,6,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 38) node275 (by decide +kernel)
  · exact take_child (i := 6) (t := 38) node276 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node277 (by decide +kernel)

def selector279 : Fin 14 → Fin 50 := ![33,14,1,2,15,5,32,7,24,9,10,22,12,19]

def test279 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 14 → Fin 50 := ![33,14,1,32,15,5,6,7,24,9,10,22,12,19]

def test280 : PaidTree.Plan ledger 14 :=
  (.endCut face85)

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 14 → Fin 50 := ![33,14,32,2,15,5,6,7,24,9,10,22,12,19]

def test281 : PaidTree.Plan ledger 14 :=
  (.fork r20 5 11 (.fork r18 1 11 (.endCut face91) (.endCut face95)) (.endCut face95))

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 14 → Fin 50 := ![33,14,1,2,15,5,6,7,24,9,10,22,12,19]

theorem node282 : Proves ledger selector282 := by
  refine divide (g := {6,3,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 32) node279 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node280 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node281 (by decide +kernel)

def selector283 : Fin 14 → Fin 50 := ![33,14,1,2,15,18,32,7,24,9,10,34,12,22]

def test283 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node283 : Proves ledger selector283 :=
  PaidTree.accepted (P := test283) (by decide +kernel)

def selector284 : Fin 14 → Fin 50 := ![33,14,1,32,15,18,6,7,24,9,10,34,12,22]

def test284 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node284 : Proves ledger selector284 :=
  PaidTree.accepted (P := test284) (by decide +kernel)

def selector285 : Fin 14 → Fin 50 := ![33,14,32,38,15,18,6,7,24,9,10,34,12,22]

def test285 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node285 : Proves ledger selector285 :=
  PaidTree.accepted (P := test285) (by decide +kernel)

def selector286 : Fin 14 → Fin 50 := ![33,14,32,2,15,18,38,7,24,9,10,34,12,22]

def test286 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node286 : Proves ledger selector286 :=
  PaidTree.accepted (P := test286) (by decide +kernel)

def selector287 : Fin 14 → Fin 50 := ![38,14,32,2,15,18,6,7,24,9,10,34,12,22]

def test287 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node287 : Proves ledger selector287 :=
  PaidTree.accepted (P := test287) (by decide +kernel)

def selector288 : Fin 14 → Fin 50 := ![33,14,32,2,15,18,6,7,24,9,10,34,12,22]

theorem node288 : Proves ledger selector288 := by
  refine divide (g := {3,6,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 38) node285 (by decide +kernel)
  · exact take_child (i := 6) (t := 38) node286 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node287 (by decide +kernel)

def selector289 : Fin 14 → Fin 50 := ![33,14,1,2,15,18,6,7,24,9,10,34,12,22]

theorem node289 : Proves ledger selector289 := by
  refine divide (g := {6,3,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 32) node283 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node284 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node288 (by decide +kernel)

def selector290 : Fin 14 → Fin 50 := ![33,14,1,2,15,5,32,7,24,9,10,18,12,22]

def test290 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node290 : Proves ledger selector290 :=
  PaidTree.accepted (P := test290) (by decide +kernel)

def selector291 : Fin 14 → Fin 50 := ![33,14,1,32,15,5,6,7,24,9,10,18,12,22]

def test291 : PaidTree.Plan ledger 14 :=
  (.endCut face85)

theorem node291 : Proves ledger selector291 :=
  PaidTree.accepted (P := test291) (by decide +kernel)

def selector292 : Fin 14 → Fin 50 := ![33,14,32,23,15,40,6,7,24,9,10,18,12,22]

def test292 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node292 : Proves ledger selector292 :=
  PaidTree.accepted (P := test292) (by decide +kernel)

def selector293 : Fin 14 → Fin 50 := ![33,14,32,2,15,40,23,7,24,9,10,18,12,22]

def test293 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node293 : Proves ledger selector293 :=
  PaidTree.accepted (P := test293) (by decide +kernel)

def selector294 : Fin 14 → Fin 50 := ![33,23,32,2,15,40,6,7,24,9,10,18,12,22]

def test294 : PaidTree.Plan ledger 14 :=
  (.endCut face91)

theorem node294 : Proves ledger selector294 :=
  PaidTree.accepted (P := test294) (by decide +kernel)

def selector295 : Fin 14 → Fin 50 := ![33,14,32,2,15,40,6,7,24,9,10,18,12,22]

theorem node295 : Proves ledger selector295 := by
  refine divide (g := {3,6,1}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 23) node292 (by decide +kernel)
  · exact take_child (i := 6) (t := 23) node293 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node294 (by decide +kernel)

def selector296 : Fin 14 → Fin 50 := ![33,14,32,2,15,5,6,7,24,9,10,18,12,22]

def test296 : PaidTree.Plan ledger 14 :=
  (.fork r20 5 13 (.proved selector295 node295) (.endCut face95))

theorem node296 : Proves ledger selector296 :=
  PaidTree.accepted (P := test296) (by decide +kernel)

def selector297 : Fin 14 → Fin 50 := ![33,14,1,2,15,5,6,7,24,9,10,18,12,22]

theorem node297 : Proves ledger selector297 := by
  refine divide (g := {6,3,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 32) node290 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node291 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node296 (by decide +kernel)

def selector298 : Fin 14 → Fin 50 := ![33,14,1,2,15,5,6,7,24,9,10,11,12,13]

def test298 : PaidTree.Plan ledger 14 :=
  (.fork r7 11 13 (.fork r0 1 13 (.proved selector278 node278) (.proved selector282 node282)) (.fork r4 5 11 (.fork r13 6 11 (.endCut face78) (.proved selector289 node289)) (.proved selector297 node297)))

theorem node298 : Proves ledger selector298 :=
  PaidTree.accepted (P := test298) (by decide +kernel)

def selector299 : Fin 14 → Fin 50 := ![33,24,1,2,15,5,31,7,8,9,10,11,12,13]

def test299 : PaidTree.Plan ledger 14 :=
  (.fork r9 5 13 (.endCut face102) (.endCut face76))

theorem node299 : Proves ledger selector299 :=
  PaidTree.accepted (P := test299) (by decide +kernel)

def selector300 : Fin 14 → Fin 50 := ![33,24,1,31,15,5,6,7,8,9,10,11,12,13]

def test300 : PaidTree.Plan ledger 14 :=
  (.fork r4 5 11 (.endCut face103) (.endCut face87))

theorem node300 : Proves ledger selector300 :=
  PaidTree.accepted (P := test300) (by decide +kernel)

def selector301 : Fin 14 → Fin 50 := ![33,24,1,32,15,5,6,7,31,9,10,22,12,35]

def test301 : PaidTree.Plan ledger 14 :=
  (.endCut face87)

theorem node301 : Proves ledger selector301 :=
  PaidTree.accepted (P := test301) (by decide +kernel)

def selector302 : Fin 14 → Fin 50 := ![33,24,1,2,15,5,32,7,31,9,10,22,12,35]

def test302 : PaidTree.Plan ledger 14 :=
  (.endCut face76)

theorem node302 : Proves ledger selector302 :=
  PaidTree.accepted (P := test302) (by decide +kernel)

def selector303 : Fin 14 → Fin 50 := ![33,24,32,2,15,5,6,7,31,9,10,22,12,35]

def test303 : PaidTree.Plan ledger 14 :=
  (.endCut face91)

theorem node303 : Proves ledger selector303 :=
  PaidTree.accepted (P := test303) (by decide +kernel)

def selector304 : Fin 14 → Fin 50 := ![33,24,1,2,15,5,6,7,31,9,10,22,12,35]

theorem node304 : Proves ledger selector304 := by
  refine divide (g := {3,6,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 32) node301 (by decide +kernel)
  · exact take_child (i := 6) (t := 32) node302 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node303 (by decide +kernel)

def selector305 : Fin 14 → Fin 50 := ![33,24,1,2,15,18,32,7,31,9,10,34,12,22]

def test305 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node305 : Proves ledger selector305 :=
  PaidTree.accepted (P := test305) (by decide +kernel)

def selector306 : Fin 14 → Fin 50 := ![33,24,1,32,15,18,6,7,31,9,10,34,12,22]

def test306 : PaidTree.Plan ledger 14 :=
  (.endCut face87)

theorem node306 : Proves ledger selector306 :=
  PaidTree.accepted (P := test306) (by decide +kernel)

def selector307 : Fin 14 → Fin 50 := ![33,24,32,2,15,18,6,7,31,9,10,34,12,22]

def test307 : PaidTree.Plan ledger 14 :=
  (.endCut face91)

theorem node307 : Proves ledger selector307 :=
  PaidTree.accepted (P := test307) (by decide +kernel)

def selector308 : Fin 14 → Fin 50 := ![33,24,1,2,15,18,6,7,31,9,10,34,12,22]

theorem node308 : Proves ledger selector308 := by
  refine divide (g := {6,3,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 32) node305 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node306 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node307 (by decide +kernel)

def selector309 : Fin 14 → Fin 50 := ![33,24,1,2,15,26,32,7,31,9,10,18,12,22]

def test309 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node309 : Proves ledger selector309 :=
  PaidTree.accepted (P := test309) (by decide +kernel)

def selector310 : Fin 14 → Fin 50 := ![33,24,1,32,15,26,6,7,31,9,10,18,12,22]

def test310 : PaidTree.Plan ledger 14 :=
  (.endCut face87)

theorem node310 : Proves ledger selector310 :=
  PaidTree.accepted (P := test310) (by decide +kernel)

def selector311 : Fin 14 → Fin 50 := ![33,24,32,2,15,26,6,7,31,9,10,18,12,22]

def test311 : PaidTree.Plan ledger 14 :=
  (.endCut face91)

theorem node311 : Proves ledger selector311 :=
  PaidTree.accepted (P := test311) (by decide +kernel)

def selector312 : Fin 14 → Fin 50 := ![33,24,1,2,15,26,6,7,31,9,10,18,12,22]

theorem node312 : Proves ledger selector312 := by
  refine divide (g := {6,3,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 32) node309 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node310 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node311 (by decide +kernel)

def selector313 : Fin 14 → Fin 50 := ![33,24,1,2,15,5,6,7,31,9,10,11,12,13]

def test313 : PaidTree.Plan ledger 14 :=
  (.fork r7 11 13 (.fork r14 3 13 (.endCut face87) (.proved selector304 node304)) (.fork r4 5 11 (.fork r13 6 11 (.endCut face78) (.proved selector308 node308)) (.fork r11 5 10 (.proved selector312 node312) (.endCut face109))))

theorem node313 : Proves ledger selector313 :=
  PaidTree.accepted (P := test313) (by decide +kernel)

def selector314 : Fin 14 → Fin 50 := ![33,24,1,2,15,5,6,7,8,9,10,11,12,13]

theorem node314 : Proves ledger selector314 := by
  refine divide (g := {6,3,8}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 31) node299 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node300 (by decide +kernel)
  · exact take_child (i := 8) (t := 31) node313 (by decide +kernel)

def selector315 : Fin 14 → Fin 50 := ![33,14,1,2,15,5,6,7,8,9,10,11,12,13]

theorem node315 : Proves ledger selector315 := by
  refine divide (g := {6,3,8,1}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 24) node269 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node274 (by decide +kernel)
  · exact take_child (i := 8) (t := 24) node298 (by decide +kernel)
  · exact take_child (i := 1) (t := 24) node314 (by decide +kernel)

def selector316 : Fin 14 → Fin 50 := ![33,0,1,2,3,5,6,7,8,9,10,11,12,13]

def test316 : PaidTree.Plan ledger 14 :=
  (.fork r12 2 1 (.fork r23 4 5 (.proved selector202 node202) (.proved selector234 node234)) (.fork r15 5 4 (.proved selector268 node268) (.proved selector315 node315)))

theorem node316 : Proves ledger selector316 :=
  PaidTree.accepted (P := test316) (by decide +kernel)

def selector317 : Fin 14 → Fin 50 := ![33,14,1,2,3,4,15,23,8,9,10,11,12,13]

def test317 : PaidTree.Plan ledger 14 :=
  (.fork r0 1 13 (.endCut face110) (.endCut face111))

theorem node317 : Proves ledger selector317 :=
  PaidTree.accepted (P := test317) (by decide +kernel)

def selector318 : Fin 14 → Fin 50 := ![33,14,1,23,3,4,15,6,8,9,10,11,12,13]

def test318 : PaidTree.Plan ledger 14 :=
  (.fork r13 7 11 (.endCut face112) (.endCut face113))

theorem node318 : Proves ledger selector318 :=
  PaidTree.accepted (P := test318) (by decide +kernel)

def selector319 : Fin 14 → Fin 50 := ![33,23,1,2,3,4,15,32,8,9,10,11,12,13]

def test319 : PaidTree.Plan ledger 14 :=
  (.endCut face110)

theorem node319 : Proves ledger selector319 :=
  PaidTree.accepted (P := test319) (by decide +kernel)

def selector320 : Fin 14 → Fin 50 := ![33,23,1,32,3,4,15,6,8,9,10,11,12,13]

def test320 : PaidTree.Plan ledger 14 :=
  (.fork r26 1 11 (.endCut face114) (.endCut face113))

theorem node320 : Proves ledger selector320 :=
  PaidTree.accepted (P := test320) (by decide +kernel)

def selector321 : Fin 14 → Fin 50 := ![33,23,32,2,3,4,15,38,8,9,10,11,12,13]

def test321 : PaidTree.Plan ledger 14 :=
  (.endCut face110)

theorem node321 : Proves ledger selector321 :=
  PaidTree.accepted (P := test321) (by decide +kernel)

def selector322 : Fin 14 → Fin 50 := ![33,23,32,38,3,4,15,6,8,9,10,11,12,13]

def test322 : PaidTree.Plan ledger 14 :=
  (.endCut face115)

theorem node322 : Proves ledger selector322 :=
  PaidTree.accepted (P := test322) (by decide +kernel)

def selector323 : Fin 14 → Fin 50 := ![38,23,32,2,3,4,15,6,8,9,10,11,12,13]

def test323 : PaidTree.Plan ledger 14 :=
  (.endCut face116)

theorem node323 : Proves ledger selector323 :=
  PaidTree.accepted (P := test323) (by decide +kernel)

def selector324 : Fin 14 → Fin 50 := ![33,23,32,2,3,4,15,6,8,9,10,11,12,13]

theorem node324 : Proves ledger selector324 := by
  refine divide (g := {7,3,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 38) node321 (by decide +kernel)
  · exact take_child (i := 3) (t := 38) node322 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node323 (by decide +kernel)

def selector325 : Fin 14 → Fin 50 := ![33,23,1,2,3,4,15,6,8,9,10,11,12,13]

theorem node325 : Proves ledger selector325 := by
  refine divide (g := {7,3,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 32) node319 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node320 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node324 (by decide +kernel)

def selector326 : Fin 14 → Fin 50 := ![33,14,1,2,3,4,15,6,8,9,10,11,12,13]

theorem node326 : Proves ledger selector326 := by
  refine divide (g := {7,3,1}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 23) node317 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node318 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node325 (by decide +kernel)

def selector327 : Fin 14 → Fin 50 := ![33,14,1,2,15,4,5,23,8,9,10,11,12,13]

def test327 : PaidTree.Plan ledger 14 :=
  (.fork r0 1 13 (.fork r9 6 13 (.endCut face110) (.endCut face117)) (.endCut face78))

theorem node327 : Proves ledger selector327 :=
  PaidTree.accepted (P := test327) (by decide +kernel)

def selector328 : Fin 14 → Fin 50 := ![33,14,1,23,15,4,5,6,8,9,10,11,12,13]

def test328 : PaidTree.Plan ledger 14 :=
  (.fork r4 6 11 (.fork r13 7 11 (.endCut face83) (.endCut face118)) (.endCut face118))

theorem node328 : Proves ledger selector328 :=
  PaidTree.accepted (P := test328) (by decide +kernel)

def selector329 : Fin 14 → Fin 50 := ![33,23,1,2,15,4,5,38,8,9,10,11,12,13]

def test329 : PaidTree.Plan ledger 14 :=
  (.fork r27 13 3 (.endCut face117) (.endCut face83))

theorem node329 : Proves ledger selector329 :=
  PaidTree.accepted (P := test329) (by decide +kernel)

def selector330 : Fin 14 → Fin 50 := ![33,23,1,38,15,4,5,6,8,9,10,11,12,13]

def test330 : PaidTree.Plan ledger 14 :=
  (.fork r4 6 11 (.endCut face119) (.endCut face118))

theorem node330 : Proves ledger selector330 :=
  PaidTree.accepted (P := test330) (by decide +kernel)

def selector331 : Fin 14 → Fin 50 := ![38,23,1,2,15,4,5,32,8,9,10,11,12,13]

def test331 : PaidTree.Plan ledger 14 :=
  (.fork r9 6 13 (.endCut face110) (.endCut face117))

theorem node331 : Proves ledger selector331 :=
  PaidTree.accepted (P := test331) (by decide +kernel)

def selector332 : Fin 14 → Fin 50 := ![38,23,1,32,15,4,5,6,8,9,10,11,12,13]

def test332 : PaidTree.Plan ledger 14 :=
  (.fork r28 11 1 (.endCut face118) (.fork r4 6 11 (.endCut face114) (.endCut face87)))

theorem node332 : Proves ledger selector332 :=
  PaidTree.accepted (P := test332) (by decide +kernel)

def selector333 : Fin 14 → Fin 50 := ![38,23,32,2,15,4,5,36,8,9,10,11,12,13]

def test333 : PaidTree.Plan ledger 14 :=
  (.endCut face126)

theorem node333 : Proves ledger selector333 :=
  PaidTree.accepted (P := test333) (by decide +kernel)

def selector334 : Fin 14 → Fin 50 := ![38,23,32,36,15,4,5,6,8,9,10,11,12,13]

def test334 : PaidTree.Plan ledger 14 :=
  (.fork r28 11 1 (.endCut face56) (.endCut face58))

theorem node334 : Proves ledger selector334 :=
  PaidTree.accepted (P := test334) (by decide +kernel)

def selector335 : Fin 14 → Fin 50 := ![38,23,32,2,15,4,36,6,8,9,10,11,12,13]

def test335 : PaidTree.Plan ledger 14 :=
  (.endCut face116)

theorem node335 : Proves ledger selector335 :=
  PaidTree.accepted (P := test335) (by decide +kernel)

def selector336 : Fin 14 → Fin 50 := ![38,23,32,2,15,4,5,6,8,9,10,11,12,13]

theorem node336 : Proves ledger selector336 := by
  refine divide (g := {7,3,6}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 36) node333 (by decide +kernel)
  · exact take_child (i := 3) (t := 36) node334 (by decide +kernel)
  · exact take_child (i := 6) (t := 36) node335 (by decide +kernel)

def selector337 : Fin 14 → Fin 50 := ![38,23,1,2,15,4,5,6,8,9,10,11,12,13]

theorem node337 : Proves ledger selector337 := by
  refine divide (g := {7,3,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 32) node331 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node332 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node336 (by decide +kernel)

def selector338 : Fin 14 → Fin 50 := ![33,23,1,2,15,4,5,6,8,9,10,11,12,13]

theorem node338 : Proves ledger selector338 := by
  refine divide (g := {7,3,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 38) node329 (by decide +kernel)
  · exact take_child (i := 3) (t := 38) node330 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node337 (by decide +kernel)

def selector339 : Fin 14 → Fin 50 := ![33,14,1,2,15,4,5,6,8,9,10,11,12,13]

theorem node339 : Proves ledger selector339 := by
  refine divide (g := {7,3,1}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 23) node327 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node328 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node338 (by decide +kernel)

def selector340 : Fin 14 → Fin 50 := ![33,0,14,2,3,4,15,23,8,9,10,11,12,13]

def test340 : PaidTree.Plan ledger 14 :=
  (.fork r1 1 13 (.fork r0 2 13 (.endCut face110) (.endCut face111)) (.endCut face121))

theorem node340 : Proves ledger selector340 :=
  PaidTree.accepted (P := test340) (by decide +kernel)

def selector341 : Fin 14 → Fin 50 := ![33,0,14,23,3,4,15,6,8,9,10,11,12,13]

def test341 : PaidTree.Plan ledger 14 :=
  (.fork r5 1 11 (.fork r13 7 11 (.endCut face112) (.endCut face122)) (.endCut face123))

theorem node341 : Proves ledger selector341 :=
  PaidTree.accepted (P := test341) (by decide +kernel)

def selector342 : Fin 14 → Fin 50 := ![33,0,23,2,3,4,15,6,8,9,10,11,12,13]

def test342 : PaidTree.Plan ledger 14 :=
  (.fork r1 1 13 (.fork r2 13 11 (.fork r13 7 11 (.endCut face110) (.endCut face124)) (.fork r14 3 13 (.endCut face113) (.endCut face124))) (.fork r5 1 11 (.fork r13 7 11 (.endCut face110) (.endCut face124)) (.endCut face131)))

theorem node342 : Proves ledger selector342 :=
  PaidTree.accepted (P := test342) (by decide +kernel)

def selector343 : Fin 14 → Fin 50 := ![33,0,14,2,3,4,15,6,8,9,10,11,12,13]

theorem node343 : Proves ledger selector343 := by
  refine divide (g := {7,3,2}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 23) node340 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node341 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node342 (by decide +kernel)

def selector344 : Fin 14 → Fin 50 := ![33,0,14,2,15,4,5,23,8,9,10,11,12,13]

def test344 : PaidTree.Plan ledger 14 :=
  (.fork r1 1 13 (.fork r0 2 13 (.endCut face126) (.endCut face78)) (.endCut face5))

theorem node344 : Proves ledger selector344 :=
  PaidTree.accepted (P := test344) (by decide +kernel)

def selector345 : Fin 14 → Fin 50 := ![33,0,14,23,15,4,5,6,8,9,10,11,12,13]

def test345 : PaidTree.Plan ledger 14 :=
  (.fork r4 6 11 (.fork r5 1 11 (.fork r13 7 11 (.endCut face79) (.endCut face122)) (.endCut face128)) (.endCut face128))

theorem node345 : Proves ledger selector345 :=
  PaidTree.accepted (P := test345) (by decide +kernel)

def selector346 : Fin 14 → Fin 50 := ![33,20,23,38,15,4,5,6,8,9,10,22,12,13]

def test346 : PaidTree.Plan ledger 14 :=
  (.endCut face118)

theorem node346 : Proves ledger selector346 :=
  PaidTree.accepted (P := test346) (by decide +kernel)

def selector347 : Fin 14 → Fin 50 := ![33,20,23,2,15,4,5,38,8,9,10,22,12,13]

def test347 : PaidTree.Plan ledger 14 :=
  (.endCut face126)

theorem node347 : Proves ledger selector347 :=
  PaidTree.accepted (P := test347) (by decide +kernel)

def selector348 : Fin 14 → Fin 50 := ![38,20,23,2,15,4,5,36,8,9,10,22,12,13]

def test348 : PaidTree.Plan ledger 14 :=
  (.endCut face126)

theorem node348 : Proves ledger selector348 :=
  PaidTree.accepted (P := test348) (by decide +kernel)

def selector349 : Fin 14 → Fin 50 := ![38,20,23,36,15,4,5,6,8,9,10,22,12,13]

def test349 : PaidTree.Plan ledger 14 :=
  (.endCut face56)

theorem node349 : Proves ledger selector349 :=
  PaidTree.accepted (P := test349) (by decide +kernel)

def selector350 : Fin 14 → Fin 50 := ![38,20,23,2,15,4,36,6,8,9,10,22,12,13]

def test350 : PaidTree.Plan ledger 14 :=
  (.endCut face116)

theorem node350 : Proves ledger selector350 :=
  PaidTree.accepted (P := test350) (by decide +kernel)

def selector351 : Fin 14 → Fin 50 := ![38,20,23,2,15,4,5,6,8,9,10,22,12,13]

theorem node351 : Proves ledger selector351 := by
  refine divide (g := {7,3,6}) (t := 36) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 36) node348 (by decide +kernel)
  · exact take_child (i := 3) (t := 36) node349 (by decide +kernel)
  · exact take_child (i := 6) (t := 36) node350 (by decide +kernel)

def selector352 : Fin 14 → Fin 50 := ![33,20,23,2,15,4,5,6,8,9,10,22,12,13]

theorem node352 : Proves ledger selector352 := by
  refine divide (g := {3,7,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 38) node346 (by decide +kernel)
  · exact take_child (i := 7) (t := 38) node347 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node351 (by decide +kernel)

def selector353 : Fin 14 → Fin 50 := ![33,0,23,2,15,4,5,6,8,9,10,11,12,13]

def test353 : PaidTree.Plan ledger 14 :=
  (.fork r1 1 13 (.fork r2 13 11 (.fork r4 6 11 (.fork r13 7 11 (.endCut face78) (.endCut face124)) (.endCut face129)) (.proved selector352 node352)) (.fork r5 1 11 (.fork r4 6 11 (.fork r13 7 11 (.endCut face78) (.endCut face124)) (.endCut face131)) (.endCut face131)))

theorem node353 : Proves ledger selector353 :=
  PaidTree.accepted (P := test353) (by decide +kernel)

def selector354 : Fin 14 → Fin 50 := ![33,0,14,2,15,4,5,6,8,9,10,11,12,13]

theorem node354 : Proves ledger selector354 := by
  refine divide (g := {7,3,2}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 7) (t := 23) node344 (by decide +kernel)
  · exact take_child (i := 3) (t := 23) node345 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node353 (by decide +kernel)

def selector355 : Fin 14 → Fin 50 := ![33,0,1,2,3,4,5,6,8,9,10,11,12,13]

def test355 : PaidTree.Plan ledger 14 :=
  (.fork r29 1 2 (.fork r15 6 4 (.proved selector326 node326) (.proved selector339 node339)) (.fork r15 6 4 (.proved selector343 node343) (.proved selector354 node354)))

theorem node355 : Proves ledger selector355 :=
  PaidTree.accepted (P := test355) (by decide +kernel)

def selector356 : Fin 14 → Fin 50 := ![33,14,1,15,38,4,5,6,7,9,10,11,12,13]

def test356 : PaidTree.Plan ledger 14 :=
  (.fork r4 6 11 (.fork r13 7 11 (.endCut face81) (.endCut face133)) (.endCut face85))

theorem node356 : Proves ledger selector356 :=
  PaidTree.accepted (P := test356) (by decide +kernel)

def selector357 : Fin 14 → Fin 50 := ![33,14,1,15,3,4,38,6,7,9,10,11,12,13]

def test357 : PaidTree.Plan ledger 14 :=
  (.fork r13 7 11 (.endCut face132) (.endCut face133))

theorem node357 : Proves ledger selector357 :=
  PaidTree.accepted (P := test357) (by decide +kernel)

def selector358 : Fin 14 → Fin 50 := ![38,14,1,15,3,4,30,6,7,9,10,11,12,22]

def test358 : PaidTree.Plan ledger 14 :=
  (.endCut face135)

theorem node358 : Proves ledger selector358 :=
  PaidTree.accepted (P := test358) (by decide +kernel)

def selector359 : Fin 14 → Fin 50 := ![38,14,1,15,30,4,5,6,7,9,10,11,12,22]

def test359 : PaidTree.Plan ledger 14 :=
  (.fork r4 6 11 (.endCut face135) (.endCut face85))

theorem node359 : Proves ledger selector359 :=
  PaidTree.accepted (P := test359) (by decide +kernel)

def selector360 : Fin 14 → Fin 50 := ![38,14,1,15,3,4,23,30,7,9,26,11,12,22]

def test360 : PaidTree.Plan ledger 14 :=
  (.endCut face135)

theorem node360 : Proves ledger selector360 :=
  PaidTree.accepted (P := test360) (by decide +kernel)

def selector361 : Fin 14 → Fin 50 := ![38,14,1,15,23,4,5,30,7,9,26,11,12,22]

def test361 : PaidTree.Plan ledger 14 :=
  (.endCut face60)

theorem node361 : Proves ledger selector361 :=
  PaidTree.accepted (P := test361) (by decide +kernel)

def selector362 : Fin 14 → Fin 50 := ![38,23,1,15,3,4,5,30,7,9,26,11,12,22]

def test362 : PaidTree.Plan ledger 14 :=
  (.endCut face137)

theorem node362 : Proves ledger selector362 :=
  PaidTree.accepted (P := test362) (by decide +kernel)

def selector363 : Fin 14 → Fin 50 := ![38,14,1,15,3,4,5,30,7,9,26,11,12,22]

theorem node363 : Proves ledger selector363 := by
  refine divide (g := {6,4,1}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 23) node360 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node361 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node362 (by decide +kernel)

def selector364 : Fin 14 → Fin 50 := ![38,14,1,15,3,4,5,30,7,9,10,11,12,22]

def test364 : PaidTree.Plan ledger 14 :=
  (.fork r11 6 10 (.endCut face135) (.proved selector363 node363))

theorem node364 : Proves ledger selector364 :=
  PaidTree.accepted (P := test364) (by decide +kernel)

def selector365 : Fin 14 → Fin 50 := ![38,14,1,15,3,4,5,6,7,9,10,11,12,22]

theorem node365 : Proves ledger selector365 := by
  refine divide (g := {6,4,7}) (t := 30) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 30) node358 (by decide +kernel)
  · exact take_child (i := 4) (t := 30) node359 (by decide +kernel)
  · exact take_child (i := 7) (t := 30) node364 (by decide +kernel)

def selector366 : Fin 14 → Fin 50 := ![38,14,1,15,3,4,5,6,7,9,10,11,12,13]

def test366 : PaidTree.Plan ledger 14 :=
  (.fork r7 11 13 (.fork r11 6 10 (.endCut face133) (.endCut face134)) (.proved selector365 node365))

theorem node366 : Proves ledger selector366 :=
  PaidTree.accepted (P := test366) (by decide +kernel)

def selector367 : Fin 14 → Fin 50 := ![33,14,1,15,3,4,5,6,7,9,10,11,12,13]

theorem node367 : Proves ledger selector367 := by
  refine divide (g := {4,6,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 38) node356 (by decide +kernel)
  · exact take_child (i := 6) (t := 38) node357 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node366 (by decide +kernel)

def selector368 : Fin 14 → Fin 50 := ![33,14,1,2,38,4,5,15,7,9,10,11,12,13]

def test368 : PaidTree.Plan ledger 14 :=
  (.fork r0 1 13 (.fork r9 6 13 (.endCut face139) (.endCut face76)) (.endCut face78))

theorem node368 : Proves ledger selector368 :=
  PaidTree.accepted (P := test368) (by decide +kernel)

def selector369 : Fin 14 → Fin 50 := ![33,14,1,2,3,4,38,15,7,9,10,11,12,13]

def test369 : PaidTree.Plan ledger 14 :=
  (.fork r0 1 13 (.endCut face139) (.endCut face140))

theorem node369 : Proves ledger selector369 :=
  PaidTree.accepted (P := test369) (by decide +kernel)

def selector370 : Fin 14 → Fin 50 := ![38,14,1,2,3,4,32,15,7,9,10,11,12,22]

def test370 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node370 : Proves ledger selector370 :=
  PaidTree.accepted (P := test370) (by decide +kernel)

def selector371 : Fin 14 → Fin 50 := ![38,14,1,2,32,4,5,15,7,9,10,11,12,22]

def test371 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node371 : Proves ledger selector371 :=
  PaidTree.accepted (P := test371) (by decide +kernel)

def selector372 : Fin 14 → Fin 50 := ![38,14,32,2,3,4,23,15,7,9,10,11,12,22]

def test372 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node372 : Proves ledger selector372 :=
  PaidTree.accepted (P := test372) (by decide +kernel)

def selector373 : Fin 14 → Fin 50 := ![38,14,32,2,23,4,5,15,7,9,10,11,12,22]

def test373 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node373 : Proves ledger selector373 :=
  PaidTree.accepted (P := test373) (by decide +kernel)

def selector374 : Fin 14 → Fin 50 := ![38,23,32,2,3,4,5,15,7,9,10,11,12,22]

def test374 : PaidTree.Plan ledger 14 :=
  (.endCut face141)

theorem node374 : Proves ledger selector374 :=
  PaidTree.accepted (P := test374) (by decide +kernel)

def selector375 : Fin 14 → Fin 50 := ![38,14,32,2,3,4,5,15,7,9,10,11,12,22]

theorem node375 : Proves ledger selector375 := by
  refine divide (g := {6,4,1}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 23) node372 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node373 (by decide +kernel)
  · exact take_child (i := 1) (t := 23) node374 (by decide +kernel)

def selector376 : Fin 14 → Fin 50 := ![38,14,1,2,3,4,5,15,7,9,10,11,12,22]

theorem node376 : Proves ledger selector376 := by
  refine divide (g := {6,4,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 32) node370 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node371 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node375 (by decide +kernel)

def selector377 : Fin 14 → Fin 50 := ![38,19,1,2,3,4,28,15,7,9,10,22,12,13]

def test377 : PaidTree.Plan ledger 14 :=
  (.endCut face139)

theorem node377 : Proves ledger selector377 :=
  PaidTree.accepted (P := test377) (by decide +kernel)

def selector378 : Fin 14 → Fin 50 := ![38,19,1,2,28,4,5,15,7,9,10,22,12,13]

def test378 : PaidTree.Plan ledger 14 :=
  (.fork r9 6 13 (.endCut face139) (.endCut face76))

theorem node378 : Proves ledger selector378 :=
  PaidTree.accepted (P := test378) (by decide +kernel)

def selector379 : Fin 14 → Fin 50 := ![38,19,1,28,3,4,5,15,7,9,10,22,12,13]

def test379 : PaidTree.Plan ledger 14 :=
  (.fork r11 6 10 (.endCut face133) (.endCut face134))

theorem node379 : Proves ledger selector379 :=
  PaidTree.accepted (P := test379) (by decide +kernel)

def selector380 : Fin 14 → Fin 50 := ![38,19,1,2,3,4,5,15,7,9,10,22,12,13]

theorem node380 : Proves ledger selector380 := by
  refine divide (g := {6,4,3}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 28) node377 (by decide +kernel)
  · exact take_child (i := 4) (t := 28) node378 (by decide +kernel)
  · exact take_child (i := 3) (t := 28) node379 (by decide +kernel)

def selector381 : Fin 14 → Fin 50 := ![38,14,1,2,3,4,32,15,7,9,10,22,12,19]

def test381 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node381 : Proves ledger selector381 :=
  PaidTree.accepted (P := test381) (by decide +kernel)

def selector382 : Fin 14 → Fin 50 := ![38,14,1,2,32,4,5,15,7,9,10,22,12,19]

def test382 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node382 : Proves ledger selector382 :=
  PaidTree.accepted (P := test382) (by decide +kernel)

def selector383 : Fin 14 → Fin 50 := ![38,14,32,2,3,4,5,15,7,9,10,22,12,19]

def test383 : PaidTree.Plan ledger 14 :=
  (.endCut face142)

theorem node383 : Proves ledger selector383 :=
  PaidTree.accepted (P := test383) (by decide +kernel)

def selector384 : Fin 14 → Fin 50 := ![38,14,1,2,3,4,5,15,7,9,10,22,12,19]

theorem node384 : Proves ledger selector384 := by
  refine divide (g := {6,4,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 32) node381 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node382 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node383 (by decide +kernel)

def selector385 : Fin 14 → Fin 50 := ![38,14,1,2,3,4,5,15,7,9,10,11,12,13]

def test385 : PaidTree.Plan ledger 14 :=
  (.fork r2 13 11 (.proved selector376 node376) (.fork r0 1 13 (.proved selector380 node380) (.proved selector384 node384)))

theorem node385 : Proves ledger selector385 :=
  PaidTree.accepted (P := test385) (by decide +kernel)

def selector386 : Fin 14 → Fin 50 := ![33,14,1,2,3,4,5,15,7,9,10,11,12,13]

theorem node386 : Proves ledger selector386 := by
  refine divide (g := {4,6,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 38) node368 (by decide +kernel)
  · exact take_child (i := 6) (t := 38) node369 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node385 (by decide +kernel)

def selector387 : Fin 14 → Fin 50 := ![33,20,14,2,3,4,23,15,7,9,10,18,12,22]

def test387 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node387 : Proves ledger selector387 :=
  PaidTree.accepted (P := test387) (by decide +kernel)

def selector388 : Fin 14 → Fin 50 := ![33,20,14,2,23,4,5,15,7,9,10,18,12,22]

def test388 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node388 : Proves ledger selector388 :=
  PaidTree.accepted (P := test388) (by decide +kernel)

def selector389 : Fin 14 → Fin 50 := ![33,20,23,2,3,4,38,15,7,9,10,18,12,22]

def test389 : PaidTree.Plan ledger 14 :=
  (.endCut face140)

theorem node389 : Proves ledger selector389 :=
  PaidTree.accepted (P := test389) (by decide +kernel)

def selector390 : Fin 14 → Fin 50 := ![33,20,23,2,38,4,5,15,7,9,10,18,12,22]

def test390 : PaidTree.Plan ledger 14 :=
  (.endCut face78)

theorem node390 : Proves ledger selector390 :=
  PaidTree.accepted (P := test390) (by decide +kernel)

def selector391 : Fin 14 → Fin 50 := ![38,20,23,2,3,4,5,15,7,9,10,18,12,22]

def test391 : PaidTree.Plan ledger 14 :=
  (.endCut face72)

theorem node391 : Proves ledger selector391 :=
  PaidTree.accepted (P := test391) (by decide +kernel)

def selector392 : Fin 14 → Fin 50 := ![33,20,23,2,3,4,5,15,7,9,10,18,12,22]

theorem node392 : Proves ledger selector392 := by
  refine divide (g := {6,4,0}) (t := 38) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 38) node389 (by decide +kernel)
  · exact take_child (i := 4) (t := 38) node390 (by decide +kernel)
  · exact take_child (i := 0) (t := 38) node391 (by decide +kernel)

def selector393 : Fin 14 → Fin 50 := ![33,20,14,2,3,4,5,15,7,9,10,18,12,22]

theorem node393 : Proves ledger selector393 := by
  refine divide (g := {6,4,2}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 23) node387 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node388 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node392 (by decide +kernel)

def selector394 : Fin 14 → Fin 50 := ![33,20,14,2,3,4,28,15,7,9,10,22,12,13]

def test394 : PaidTree.Plan ledger 14 :=
  (.fork r0 2 13 (.endCut face61) (.endCut face140))

theorem node394 : Proves ledger selector394 :=
  PaidTree.accepted (P := test394) (by decide +kernel)

def selector395 : Fin 14 → Fin 50 := ![33,20,14,2,28,4,5,15,7,9,10,22,12,13]

def test395 : PaidTree.Plan ledger 14 :=
  (.fork r0 2 13 (.endCut face143) (.endCut face78))

theorem node395 : Proves ledger selector395 :=
  PaidTree.accepted (P := test395) (by decide +kernel)

def selector396 : Fin 14 → Fin 50 := ![33,20,14,28,3,4,38,15,7,9,10,22,12,13]

def test396 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node396 : Proves ledger selector396 :=
  PaidTree.accepted (P := test396) (by decide +kernel)

def selector397 : Fin 14 → Fin 50 := ![33,20,14,28,38,4,5,15,7,9,10,22,12,13]

def test397 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node397 : Proves ledger selector397 :=
  PaidTree.accepted (P := test397) (by decide +kernel)

def selector398 : Fin 14 → Fin 50 := ![38,20,14,28,3,4,23,15,7,9,10,22,12,13]

def test398 : PaidTree.Plan ledger 14 :=
  (.endCut face133)

theorem node398 : Proves ledger selector398 :=
  PaidTree.accepted (P := test398) (by decide +kernel)

def selector399 : Fin 14 → Fin 50 := ![38,20,14,28,23,4,5,15,7,9,10,22,12,13]

def test399 : PaidTree.Plan ledger 14 :=
  (.endCut face26)

theorem node399 : Proves ledger selector399 :=
  PaidTree.accepted (P := test399) (by decide +kernel)

def selector400 : Fin 14 → Fin 50 := ![38,20,23,28,3,4,5,15,7,9,10,22,12,13]

def test400 : PaidTree.Plan ledger 14 :=
  (.endCut face56)

theorem node400 : Proves ledger selector400 :=
  PaidTree.accepted (P := test400) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1400
