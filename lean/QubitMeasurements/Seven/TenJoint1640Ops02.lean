import QubitMeasurements.Seven.TenJoint1640Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1640
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector256 : Fin 14 → Fin 176 := ![134,73,2,3,124,5,6,7,136,9,121,12,13,135]

theorem node256 : Proves ledger selector256 := by
  refine divide (g := {5,6,7,1}) (t := 123) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 123) node252 (by decide +kernel)
  · exact take_child (i := 6) (t := 123) node253 (by decide +kernel)
  · exact take_child (i := 7) (t := 123) node254 (by decide +kernel)
  · exact take_child (i := 1) (t := 123) node255 (by decide +kernel)

def selector257 : Fin 14 → Fin 176 := ![134,73,2,3,17,5,6,7,112,9,11,12,13,14]

def test257 : PaidTree.Plan ledger 14 :=
  (.fork r101 4 1 (.fork r100 8 1 (.fork r99 10 5 (.fork r98 13 4 (.fork r97 7 4 (.endCut face106) (.fork r96 8 7 (.proved selector256 node256) (.endCut face106))) (.endCut face106)) (.endCut face106)) (.endCut face106)) (.endCut face106))

theorem node257 : Proves ledger selector257 :=
  PaidTree.accepted (P := test257) (by decide +kernel)

def selector258 : Fin 14 → Fin 176 := ![145,73,2,3,17,5,134,7,112,9,11,12,13,14]

def test258 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node258 : Proves ledger selector258 :=
  PaidTree.accepted (P := test258) (by decide +kernel)

def selector259 : Fin 14 → Fin 176 := ![111,73,2,3,145,5,134,7,112,9,11,12,13,14]

def test259 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node259 : Proves ledger selector259 :=
  PaidTree.accepted (P := test259) (by decide +kernel)

def selector260 : Fin 14 → Fin 176 := ![15,73,2,3,145,111,134,7,112,9,11,12,13,14]

def test260 : PaidTree.Plan ledger 14 :=
  (.fork r103 6 4 (.fork r102 6 0 (.endCut face105) (.endCut face106)) (.endCut face105))

theorem node260 : Proves ledger selector260 :=
  PaidTree.accepted (P := test260) (by decide +kernel)

def selector261 : Fin 14 → Fin 176 := ![15,73,2,3,145,5,134,7,111,9,11,12,13,14]

def test261 : PaidTree.Plan ledger 14 :=
  (.endCut face27)

theorem node261 : Proves ledger selector261 :=
  PaidTree.accepted (P := test261) (by decide +kernel)

def selector262 : Fin 14 → Fin 176 := ![15,73,2,3,145,5,134,7,112,9,11,12,13,14]

theorem node262 : Proves ledger selector262 := by
  refine divide (g := {0,5,8}) (t := 111) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 111) node259 (by decide +kernel)
  · exact take_child (i := 5) (t := 111) node260 (by decide +kernel)
  · exact take_child (i := 8) (t := 111) node261 (by decide +kernel)

def selector263 : Fin 14 → Fin 176 := ![15,73,2,3,17,5,134,7,145,9,11,12,13,14]

def test263 : PaidTree.Plan ledger 14 :=
  (.endCut face27)

theorem node263 : Proves ledger selector263 :=
  PaidTree.accepted (P := test263) (by decide +kernel)

def selector264 : Fin 14 → Fin 176 := ![15,73,2,3,17,5,134,7,112,9,11,12,13,14]

theorem node264 : Proves ledger selector264 := by
  refine divide (g := {0,4,8}) (t := 145) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 145) node258 (by decide +kernel)
  · exact take_child (i := 4) (t := 145) node262 (by decide +kernel)
  · exact take_child (i := 8) (t := 145) node263 (by decide +kernel)

def selector265 : Fin 14 → Fin 176 := ![15,73,2,134,17,5,6,7,112,9,11,12,13,14]

def test265 : PaidTree.Plan ledger 14 :=
  (.fork r88 8 0 (.fork r12 4 0 (.fork r106 8 5 (.fork r105 4 1 (.fork r104 10 4 (.endCut face126) (.endCut face126)) (.endCut face33)) (.endCut face126)) (.endCut face106)) (.endCut face106))

theorem node265 : Proves ledger selector265 :=
  PaidTree.accepted (P := test265) (by decide +kernel)

def selector266 : Fin 14 → Fin 176 := ![15,73,2,3,17,134,6,7,112,9,11,12,13,14]

def test266 : PaidTree.Plan ledger 14 :=
  (.endCut face108)

theorem node266 : Proves ledger selector266 :=
  PaidTree.accepted (P := test266) (by decide +kernel)

def selector267 : Fin 14 → Fin 176 := ![15,73,2,3,17,5,6,134,112,9,11,12,13,14]

def test267 : PaidTree.Plan ledger 14 :=
  (.endCut face141)

theorem node267 : Proves ledger selector267 :=
  PaidTree.accepted (P := test267) (by decide +kernel)

def selector268 : Fin 14 → Fin 176 := ![15,73,2,3,17,5,6,7,112,134,11,12,13,14]

def test268 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node268 : Proves ledger selector268 :=
  PaidTree.accepted (P := test268) (by decide +kernel)

def selector269 : Fin 14 → Fin 176 := ![15,73,2,3,17,5,6,7,112,9,11,12,13,14]

theorem node269 : Proves ledger selector269 := by
  refine divide (g := {0,6,3,5,7,9}) (t := 134) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 134) node257 (by decide +kernel)
  · exact take_child (i := 6) (t := 134) node264 (by decide +kernel)
  · exact take_child (i := 3) (t := 134) node265 (by decide +kernel)
  · exact take_child (i := 5) (t := 134) node266 (by decide +kernel)
  · exact take_child (i := 7) (t := 134) node267 (by decide +kernel)
  · exact take_child (i := 9) (t := 134) node268 (by decide +kernel)

def selector270 : Fin 14 → Fin 176 := ![19,77,2,3,17,20,6,7,8,9,11,12,13,14]

def test270 : PaidTree.Plan ledger 14 :=
  (.endCut face32)

theorem node270 : Proves ledger selector270 :=
  PaidTree.accepted (P := test270) (by decide +kernel)

def selector271 : Fin 14 → Fin 176 := ![19,77,2,3,17,5,6,20,8,9,11,12,13,14]

def test271 : PaidTree.Plan ledger 14 :=
  (.endCut face22)

theorem node271 : Proves ledger selector271 :=
  PaidTree.accepted (P := test271) (by decide +kernel)

def selector272 : Fin 14 → Fin 176 := ![19,77,2,3,17,5,6,7,8,20,11,12,13,14]

def test272 : PaidTree.Plan ledger 14 :=
  (.fork r111 9 1 (.fork r109 8 2 (.endCut face107) (.endCut face42)) (.fork r110 9 0 (.fork r109 8 2 (.endCut face107) (.endCut face42)) (.fork r109 8 2 (.endCut face106) (.endCut face42))))

theorem node272 : Proves ledger selector272 :=
  PaidTree.accepted (P := test272) (by decide +kernel)

def selector273 : Fin 14 → Fin 176 := ![19,77,2,3,17,5,6,7,8,9,11,12,13,14]

theorem node273 : Proves ledger selector273 := by
  refine divide (g := {5,7,9}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 20) node270 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node271 (by decide +kernel)
  · exact take_child (i := 9) (t := 20) node272 (by decide +kernel)

def selector274 : Fin 14 → Fin 176 := ![15,73,2,3,17,5,6,7,8,9,11,12,13,14]

def test274 : PaidTree.Plan ledger 14 :=
  (.fork r39 8 1 (.fork r61 8 7 (.fork r107 9 8 (.fork r30 7 4 (.endCut face107) (.proved selector248 node248)) (.proved selector269 node269)) (.endCut face141)) (.fork r18 8 0 (.fork r108 7 1 (.endCut face35) (.endCut face22)) (.proved selector273 node273)))

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 14 → Fin 176 := ![37,73,2,3,4,5,17,7,152,9,11,12,13,14]

def test275 : PaidTree.Plan ledger 14 :=
  (.fork r112 8 0 (.endCut face106) (.endCut face106))

theorem node275 : Proves ledger selector275 :=
  PaidTree.accepted (P := test275) (by decide +kernel)

def selector276 : Fin 14 → Fin 176 := ![15,73,2,3,4,5,17,7,152,37,11,12,13,14]

def test276 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 14 → Fin 176 := ![15,73,2,3,37,5,17,7,152,9,11,12,13,14]

def test277 : PaidTree.Plan ledger 14 :=
  (.endCut face27)

theorem node277 : Proves ledger selector277 :=
  PaidTree.accepted (P := test277) (by decide +kernel)

def selector278 : Fin 14 → Fin 176 := ![15,73,2,3,4,5,17,37,152,9,11,12,13,14]

def test278 : PaidTree.Plan ledger 14 :=
  (.endCut face81)

theorem node278 : Proves ledger selector278 :=
  PaidTree.accepted (P := test278) (by decide +kernel)

def selector279 : Fin 14 → Fin 176 := ![150,73,2,3,4,37,17,7,152,9,11,12,13,14]

def test279 : PaidTree.Plan ledger 14 :=
  (.endCut face106)

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 14 → Fin 176 := ![15,73,2,3,4,37,17,7,152,150,11,12,13,14]

def test280 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 14 → Fin 176 := ![15,73,2,3,4,37,17,150,152,9,11,12,13,14]

def test281 : PaidTree.Plan ledger 14 :=
  (.endCut face81)

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 14 → Fin 176 := ![15,73,2,3,4,37,17,7,150,9,11,12,13,14]

def test282 : PaidTree.Plan ledger 14 :=
  (.fork r12 6 0 (.fork r119 6 4 (.fork r118 7 6 (.endCut face81) (.fork r117 5 3 (.fork r116 8 6 (.fork r115 8 1 (.fork r114 9 6 (.endCut face107) (.fork r113 8 0 (.endCut face105) (.endCut face106))) (.endCut face32)) (.endCut face105)) (.endCut face105))) (.endCut face105)) (.endCut face106))

theorem node282 : Proves ledger selector282 :=
  PaidTree.accepted (P := test282) (by decide +kernel)

def selector283 : Fin 14 → Fin 176 := ![15,73,2,3,4,37,17,7,152,9,11,12,13,14]

theorem node283 : Proves ledger selector283 := by
  refine divide (g := {0,9,7,8}) (t := 150) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 150) node279 (by decide +kernel)
  · exact take_child (i := 9) (t := 150) node280 (by decide +kernel)
  · exact take_child (i := 7) (t := 150) node281 (by decide +kernel)
  · exact take_child (i := 8) (t := 150) node282 (by decide +kernel)

def selector284 : Fin 14 → Fin 176 := ![15,73,2,3,4,5,17,7,152,9,11,12,13,14]

theorem node284 : Proves ledger selector284 := by
  refine divide (g := {0,9,4,7,5}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 37) node275 (by decide +kernel)
  · exact take_child (i := 9) (t := 37) node276 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node277 (by decide +kernel)
  · exact take_child (i := 7) (t := 37) node278 (by decide +kernel)
  · exact take_child (i := 5) (t := 37) node283 (by decide +kernel)

def selector285 : Fin 14 → Fin 176 := ![15,73,2,3,4,5,17,7,8,9,11,12,13,14]

def test285 : PaidTree.Plan ledger 14 :=
  (.fork r109 8 2 (.fork r120 8 5 (.proved selector284 node284) (.endCut face105)) (.endCut face55))

theorem node285 : Proves ledger selector285 :=
  PaidTree.accepted (P := test285) (by decide +kernel)

def selector286 : Fin 14 → Fin 176 := ![17,73,2,3,4,5,6,7,8,9,11,12,13,14]

def test286 : PaidTree.Plan ledger 14 :=
  (.fork r39 8 1 (.endCut face106) (.fork r109 8 2 (.endCut face106) (.endCut face8)))

theorem node286 : Proves ledger selector286 :=
  PaidTree.accepted (P := test286) (by decide +kernel)

def selector287 : Fin 14 → Fin 176 := ![15,73,2,3,4,5,6,7,8,17,11,12,13,14]

def test287 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node287 : Proves ledger selector287 :=
  PaidTree.accepted (P := test287) (by decide +kernel)

def selector288 : Fin 14 → Fin 176 := ![15,74,2,3,4,17,163,7,8,9,11,12,13,14]

def test288 : PaidTree.Plan ledger 14 :=
  (.endCut face105)

theorem node288 : Proves ledger selector288 :=
  PaidTree.accepted (P := test288) (by decide +kernel)

def selector289 : Fin 14 → Fin 176 := ![15,74,2,3,163,17,6,7,8,9,11,12,13,14]

def test289 : PaidTree.Plan ledger 14 :=
  (.fork r121 5 1 (.endCut face108) (.endCut face32))

theorem node289 : Proves ledger selector289 :=
  PaidTree.accepted (P := test289) (by decide +kernel)

def selector290 : Fin 14 → Fin 176 := ![15,74,2,3,4,17,6,7,8,163,11,12,13,14]

def test290 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node290 : Proves ledger selector290 :=
  PaidTree.accepted (P := test290) (by decide +kernel)

def selector291 : Fin 14 → Fin 176 := ![15,163,2,3,4,17,6,7,8,9,11,12,13,14]

def test291 : PaidTree.Plan ledger 14 :=
  (.endCut face32)

theorem node291 : Proves ledger selector291 :=
  PaidTree.accepted (P := test291) (by decide +kernel)

def selector292 : Fin 14 → Fin 176 := ![163,74,2,3,4,17,162,7,8,9,11,12,13,14]

def test292 : PaidTree.Plan ledger 14 :=
  (.endCut face105)

theorem node292 : Proves ledger selector292 :=
  PaidTree.accepted (P := test292) (by decide +kernel)

def selector293 : Fin 14 → Fin 176 := ![163,74,2,3,162,17,6,7,8,9,11,12,13,14]

def test293 : PaidTree.Plan ledger 14 :=
  (.endCut face108)

theorem node293 : Proves ledger selector293 :=
  PaidTree.accepted (P := test293) (by decide +kernel)

def selector294 : Fin 14 → Fin 176 := ![163,74,2,3,4,17,6,7,8,162,11,12,13,14]

def test294 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node294 : Proves ledger selector294 :=
  PaidTree.accepted (P := test294) (by decide +kernel)

def selector295 : Fin 14 → Fin 176 := ![163,162,2,3,4,17,6,7,8,9,11,12,13,14]

def test295 : PaidTree.Plan ledger 14 :=
  (.endCut face32)

theorem node295 : Proves ledger selector295 :=
  PaidTree.accepted (P := test295) (by decide +kernel)

def selector296 : Fin 14 → Fin 176 := ![163,74,2,3,4,17,6,162,8,9,11,12,13,14]

def test296 : PaidTree.Plan ledger 14 :=
  (.endCut face83)

theorem node296 : Proves ledger selector296 :=
  PaidTree.accepted (P := test296) (by decide +kernel)

def selector297 : Fin 14 → Fin 176 := ![163,74,2,162,4,17,6,7,8,9,11,12,13,14]

def test297 : PaidTree.Plan ledger 14 :=
  (.fork r121 5 1 (.endCut face110) (.endCut face32))

theorem node297 : Proves ledger selector297 :=
  PaidTree.accepted (P := test297) (by decide +kernel)

def selector298 : Fin 14 → Fin 176 := ![163,74,2,3,4,17,6,7,8,9,11,12,13,14]

theorem node298 : Proves ledger selector298 := by
  refine divide (g := {6,4,9,1,7,3}) (t := 162) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 162) node292 (by decide +kernel)
  · exact take_child (i := 4) (t := 162) node293 (by decide +kernel)
  · exact take_child (i := 9) (t := 162) node294 (by decide +kernel)
  · exact take_child (i := 1) (t := 162) node295 (by decide +kernel)
  · exact take_child (i := 7) (t := 162) node296 (by decide +kernel)
  · exact take_child (i := 3) (t := 162) node297 (by decide +kernel)

def selector299 : Fin 14 → Fin 176 := ![15,74,2,3,4,17,6,163,8,9,11,12,13,14]

def test299 : PaidTree.Plan ledger 14 :=
  (.endCut face83)

theorem node299 : Proves ledger selector299 :=
  PaidTree.accepted (P := test299) (by decide +kernel)

def selector300 : Fin 14 → Fin 176 := ![15,74,163,3,4,17,6,7,8,9,11,12,13,14]

def test300 : PaidTree.Plan ledger 14 :=
  (.endCut face57)

theorem node300 : Proves ledger selector300 :=
  PaidTree.accepted (P := test300) (by decide +kernel)

def selector301 : Fin 14 → Fin 176 := ![15,74,2,163,4,17,6,7,8,9,11,12,13,14]

def test301 : PaidTree.Plan ledger 14 :=
  (.endCut face110)

theorem node301 : Proves ledger selector301 :=
  PaidTree.accepted (P := test301) (by decide +kernel)

def selector302 : Fin 14 → Fin 176 := ![15,74,2,3,4,17,6,7,8,9,11,12,13,14]

theorem node302 : Proves ledger selector302 := by
  refine divide (g := {6,4,9,1,0,7,2,3}) (t := 163) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 163) node288 (by decide +kernel)
  · exact take_child (i := 4) (t := 163) node289 (by decide +kernel)
  · exact take_child (i := 9) (t := 163) node290 (by decide +kernel)
  · exact take_child (i := 1) (t := 163) node291 (by decide +kernel)
  · exact take_child (i := 0) (t := 163) node298 (by decide +kernel)
  · exact take_child (i := 7) (t := 163) node299 (by decide +kernel)
  · exact take_child (i := 2) (t := 163) node300 (by decide +kernel)
  · exact take_child (i := 3) (t := 163) node301 (by decide +kernel)

def selector303 : Fin 14 → Fin 176 := ![74,73,2,3,4,46,165,7,8,9,11,12,13,14]

def test303 : PaidTree.Plan ledger 14 :=
  (.endCut face105)

theorem node303 : Proves ledger selector303 :=
  PaidTree.accepted (P := test303) (by decide +kernel)

def selector304 : Fin 14 → Fin 176 := ![74,73,2,3,165,46,6,7,8,9,11,12,13,14]

def test304 : PaidTree.Plan ledger 14 :=
  (.endCut face108)

theorem node304 : Proves ledger selector304 :=
  PaidTree.accepted (P := test304) (by decide +kernel)

def selector305 : Fin 14 → Fin 176 := ![74,73,2,3,4,46,6,7,8,165,11,12,13,14]

def test305 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node305 : Proves ledger selector305 :=
  PaidTree.accepted (P := test305) (by decide +kernel)

def selector306 : Fin 14 → Fin 176 := ![165,73,2,3,4,46,6,7,8,9,11,12,13,14]

def test306 : PaidTree.Plan ledger 14 :=
  (.endCut face111)

theorem node306 : Proves ledger selector306 :=
  PaidTree.accepted (P := test306) (by decide +kernel)

def selector307 : Fin 14 → Fin 176 := ![74,165,2,3,4,46,161,7,8,9,11,12,13,14]

def test307 : PaidTree.Plan ledger 14 :=
  (.endCut face105)

theorem node307 : Proves ledger selector307 :=
  PaidTree.accepted (P := test307) (by decide +kernel)

def selector308 : Fin 14 → Fin 176 := ![74,165,2,3,161,46,6,7,8,9,11,12,13,14]

def test308 : PaidTree.Plan ledger 14 :=
  (.endCut face108)

theorem node308 : Proves ledger selector308 :=
  PaidTree.accepted (P := test308) (by decide +kernel)

def selector309 : Fin 14 → Fin 176 := ![74,165,2,3,4,46,6,7,8,161,11,12,13,14]

def test309 : PaidTree.Plan ledger 14 :=
  (.endCut face107)

theorem node309 : Proves ledger selector309 :=
  PaidTree.accepted (P := test309) (by decide +kernel)

def selector310 : Fin 14 → Fin 176 := ![161,165,2,3,4,46,6,7,8,9,11,12,13,14]

def test310 : PaidTree.Plan ledger 14 :=
  (.endCut face32)

theorem node310 : Proves ledger selector310 :=
  PaidTree.accepted (P := test310) (by decide +kernel)

def selector311 : Fin 14 → Fin 176 := ![74,165,2,3,4,46,6,161,8,9,11,12,13,14]

def test311 : PaidTree.Plan ledger 14 :=
  (.endCut face83)

theorem node311 : Proves ledger selector311 :=
  PaidTree.accepted (P := test311) (by decide +kernel)

def selector312 : Fin 14 → Fin 176 := ![74,165,2,3,4,46,6,7,8,9,11,12,13,14]

theorem node312 : Proves ledger selector312 := by
  refine divide (g := {6,4,9,0,7}) (t := 161) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 161) node307 (by decide +kernel)
  · exact take_child (i := 4) (t := 161) node308 (by decide +kernel)
  · exact take_child (i := 9) (t := 161) node309 (by decide +kernel)
  · exact take_child (i := 0) (t := 161) node310 (by decide +kernel)
  · exact take_child (i := 7) (t := 161) node311 (by decide +kernel)

def selector313 : Fin 14 → Fin 176 := ![74,73,2,3,4,46,6,165,8,9,11,12,13,14]

def test313 : PaidTree.Plan ledger 14 :=
  (.endCut face83)

theorem node313 : Proves ledger selector313 :=
  PaidTree.accepted (P := test313) (by decide +kernel)

def selector314 : Fin 14 → Fin 176 := ![74,73,2,3,4,46,6,7,8,9,11,12,13,14]

theorem node314 : Proves ledger selector314 := by
  refine divide (g := {6,4,9,0,1,7}) (t := 165) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 165) node303 (by decide +kernel)
  · exact take_child (i := 4) (t := 165) node304 (by decide +kernel)
  · exact take_child (i := 9) (t := 165) node305 (by decide +kernel)
  · exact take_child (i := 0) (t := 165) node306 (by decide +kernel)
  · exact take_child (i := 1) (t := 165) node312 (by decide +kernel)
  · exact take_child (i := 7) (t := 165) node313 (by decide +kernel)

def selector315 : Fin 14 → Fin 176 := ![15,73,2,3,4,17,6,7,8,9,11,12,13,14]

def test315 : PaidTree.Plan ledger 14 :=
  (.fork r122 1 0 (.proved selector302 node302) (.fork r30 7 5 (.endCut face83) (.proved selector314 node314)))

theorem node315 : Proves ledger selector315 :=
  PaidTree.accepted (P := test315) (by decide +kernel)

def selector316 : Fin 14 → Fin 176 := ![48,77,2,17,4,5,6,112,8,9,11,12,13,14]

def test316 : PaidTree.Plan ledger 14 :=
  (.fork r124 12 0 (.endCut face35) (.endCut face35))

theorem node316 : Proves ledger selector316 :=
  PaidTree.accepted (P := test316) (by decide +kernel)

def selector317 : Fin 14 → Fin 176 := ![15,77,2,17,4,48,6,112,8,9,11,12,13,14]

def test317 : PaidTree.Plan ledger 14 :=
  (.endCut face35)

theorem node317 : Proves ledger selector317 :=
  PaidTree.accepted (P := test317) (by decide +kernel)

def selector318 : Fin 14 → Fin 176 := ![15,77,2,17,48,5,6,112,8,9,11,12,13,14]

def test318 : PaidTree.Plan ledger 14 :=
  (.endCut face35)

theorem node318 : Proves ledger selector318 :=
  PaidTree.accepted (P := test318) (by decide +kernel)

def selector319 : Fin 14 → Fin 176 := ![15,77,2,17,4,5,6,112,8,9,11,12,13,14]

theorem node319 : Proves ledger selector319 := by
  refine divide (g := {0,5,4}) (t := 48) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 48) node316 (by decide +kernel)
  · exact take_child (i := 5) (t := 48) node317 (by decide +kernel)
  · exact take_child (i := 4) (t := 48) node318 (by decide +kernel)

def selector320 : Fin 14 → Fin 176 := ![48,96,2,17,4,5,6,7,110,9,11,12,13,14]

def test320 : PaidTree.Plan ledger 14 :=
  (.endCut face33)

theorem node320 : Proves ledger selector320 :=
  PaidTree.accepted (P := test320) (by decide +kernel)

def selector321 : Fin 14 → Fin 176 := ![15,96,2,17,4,48,6,7,110,9,11,12,13,14]

def test321 : PaidTree.Plan ledger 14 :=
  (.fork r126 11 5 (.fork r125 5 1 (.endCut face33) (.fork r124 12 5 (.endCut face33) (.endCut face33))) (.endCut face33))

theorem node321 : Proves ledger selector321 :=
  PaidTree.accepted (P := test321) (by decide +kernel)

def selector322 : Fin 14 → Fin 176 := ![15,96,2,17,48,5,6,7,110,9,11,12,13,14]

def test322 : PaidTree.Plan ledger 14 :=
  (.endCut face33)

theorem node322 : Proves ledger selector322 :=
  PaidTree.accepted (P := test322) (by decide +kernel)

def selector323 : Fin 14 → Fin 176 := ![15,96,2,17,4,5,6,7,110,9,11,12,13,14]

theorem node323 : Proves ledger selector323 := by
  refine divide (g := {0,5,4}) (t := 48) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 48) node320 (by decide +kernel)
  · exact take_child (i := 5) (t := 48) node321 (by decide +kernel)
  · exact take_child (i := 4) (t := 48) node322 (by decide +kernel)

def selector324 : Fin 14 → Fin 176 := ![15,73,2,17,4,5,6,7,8,9,11,12,13,14]

def test324 : PaidTree.Plan ledger 14 :=
  (.fork r39 8 1 (.fork r61 8 7 (.fork r107 9 8 (.endCut face107) (.fork r122 1 0 (.endCut face126) (.endCut face126))) (.fork r122 1 0 (.fork r123 7 1 (.endCut face114) (.endCut face35)) (.endCut face115))) (.fork r108 7 1 (.fork r107 9 7 (.endCut face35) (.proved selector319 node319)) (.fork r109 8 2 (.proved selector323 node323) (.endCut face33))))

theorem node324 : Proves ledger selector324 :=
  PaidTree.accepted (P := test324) (by decide +kernel)

def selector325 : Fin 14 → Fin 176 := ![15,73,2,3,167,5,6,17,8,9,11,12,13,14]

def test325 : PaidTree.Plan ledger 14 :=
  (.fork r129 8 4 (.fork r128 4 3 (.fork r127 8 1 (.endCut face141) (.endCut face35)) (.endCut face141)) (.endCut face141))

theorem node325 : Proves ledger selector325 :=
  PaidTree.accepted (P := test325) (by decide +kernel)

def selector326 : Fin 14 → Fin 176 := ![171,77,2,3,173,5,6,17,8,9,11,12,13,14]

def test326 : PaidTree.Plan ledger 14 :=
  (.endCut face35)

theorem node326 : Proves ledger selector326 :=
  PaidTree.accepted (P := test326) (by decide +kernel)

def selector327 : Fin 14 → Fin 176 := ![171,77,173,3,4,5,6,17,8,9,11,12,13,14]

def test327 : PaidTree.Plan ledger 14 :=
  (.endCut face35)

theorem node327 : Proves ledger selector327 :=
  PaidTree.accepted (P := test327) (by decide +kernel)

def selector328 : Fin 14 → Fin 176 := ![171,77,2,3,4,5,173,17,8,9,11,12,13,14]

def test328 : PaidTree.Plan ledger 14 :=
  (.endCut face35)

theorem node328 : Proves ledger selector328 :=
  PaidTree.accepted (P := test328) (by decide +kernel)

def selector329 : Fin 14 → Fin 176 := ![171,77,2,3,4,5,6,17,8,173,11,12,13,14]

def test329 : PaidTree.Plan ledger 14 :=
  (.fork r130 8 7 (.endCut face106) (.endCut face35))

theorem node329 : Proves ledger selector329 :=
  PaidTree.accepted (P := test329) (by decide +kernel)

def selector330 : Fin 14 → Fin 176 := ![171,77,2,3,4,173,6,17,8,9,11,12,13,14]

def test330 : PaidTree.Plan ledger 14 :=
  (.endCut face35)

theorem node330 : Proves ledger selector330 :=
  PaidTree.accepted (P := test330) (by decide +kernel)

def selector331 : Fin 14 → Fin 176 := ![171,77,2,3,4,5,6,17,8,9,11,12,13,14]

theorem node331 : Proves ledger selector331 := by
  refine divide (g := {4,2,6,9,5}) (t := 173) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 173) node326 (by decide +kernel)
  · exact take_child (i := 2) (t := 173) node327 (by decide +kernel)
  · exact take_child (i := 6) (t := 173) node328 (by decide +kernel)
  · exact take_child (i := 9) (t := 173) node329 (by decide +kernel)
  · exact take_child (i := 5) (t := 173) node330 (by decide +kernel)

def selector332 : Fin 14 → Fin 176 := ![167,73,2,3,4,5,6,17,8,9,11,12,13,14]

def test332 : PaidTree.Plan ledger 14 :=
  (.fork r129 8 0 (.endCut face121) (.fork r39 8 1 (.endCut face106) (.proved selector331 node331)))

theorem node332 : Proves ledger selector332 :=
  PaidTree.accepted (P := test332) (by decide +kernel)

def selector333 : Fin 14 → Fin 176 := ![15,73,2,3,4,5,167,17,8,9,11,12,13,14]

def test333 : PaidTree.Plan ledger 14 :=
  (.endCut face81)

theorem node333 : Proves ledger selector333 :=
  PaidTree.accepted (P := test333) (by decide +kernel)

def selector334 : Fin 14 → Fin 176 := ![15,73,2,3,4,167,6,17,8,9,11,12,13,14]

def test334 : PaidTree.Plan ledger 14 :=
  (.endCut face83)

theorem node334 : Proves ledger selector334 :=
  PaidTree.accepted (P := test334) (by decide +kernel)

def selector335 : Fin 14 → Fin 176 := ![15,73,2,3,4,5,6,17,8,9,11,12,13,14]

theorem node335 : Proves ledger selector335 := by
  refine divide (g := {4,0,6,5}) (t := 167) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 167) node325 (by decide +kernel)
  · exact take_child (i := 0) (t := 167) node332 (by decide +kernel)
  · exact take_child (i := 6) (t := 167) node333 (by decide +kernel)
  · exact take_child (i := 5) (t := 167) node334 (by decide +kernel)

def selector336 : Fin 14 → Fin 176 := ![15,73,2,3,4,5,6,7,8,9,11,12,13,14]

theorem node336 : Proves ledger selector336 := by
  refine divide (g := {4,6,0,9,5,3,7}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 17) node274 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node285 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node286 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node287 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node315 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node324 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node335 (by decide +kernel)

def selector337 : Fin 14 → Fin 176 := ![0,73,2,3,4,5,6,7,8,9,11,12,13,14]

def test337 : PaidTree.Plan ledger 14 :=
  (.fork r35 2 0 (.fork r17 2 0 (.proved selector164 node164) (.proved selector229 node229)) (.proved selector336 node336))

theorem node337 : Proves ledger selector337 :=
  PaidTree.accepted (P := test337) (by decide +kernel)

def selector338 : Fin 14 → Fin 176 := ![65,73,2,3,4,5,6,7,8,9,11,12,13,14]

def test338 : PaidTree.Plan ledger 14 :=
  (.fork r39 8 1 (.fork r61 8 7 (.endCut face106) (.endCut face106)) (.endCut face17))

theorem node338 : Proves ledger selector338 :=
  PaidTree.accepted (P := test338) (by decide +kernel)

def selector339 : Fin 14 → Fin 176 := ![65,0,73,3,4,5,79,7,8,9,11,12,13,14]

def test339 : PaidTree.Plan ledger 14 :=
  (.endCut face55)

theorem node339 : Proves ledger selector339 :=
  PaidTree.accepted (P := test339) (by decide +kernel)

def selector340 : Fin 14 → Fin 176 := ![65,0,73,3,4,5,6,7,8,79,11,12,13,14]

def test340 : PaidTree.Plan ledger 14 :=
  (.endCut face39)

theorem node340 : Proves ledger selector340 :=
  PaidTree.accepted (P := test340) (by decide +kernel)

def selector341 : Fin 14 → Fin 176 := ![65,0,73,3,4,79,6,7,8,9,11,12,13,14]

def test341 : PaidTree.Plan ledger 14 :=
  (.endCut face40)

theorem node341 : Proves ledger selector341 :=
  PaidTree.accepted (P := test341) (by decide +kernel)

def selector342 : Fin 14 → Fin 176 := ![65,79,73,3,4,5,6,7,8,9,11,12,13,14]

def test342 : PaidTree.Plan ledger 14 :=
  (.endCut face59)

theorem node342 : Proves ledger selector342 :=
  PaidTree.accepted (P := test342) (by decide +kernel)

def selector343 : Fin 14 → Fin 176 := ![65,0,79,3,4,5,6,7,8,9,11,12,13,14]

def test343 : PaidTree.Plan ledger 14 :=
  (.endCut face124)

theorem node343 : Proves ledger selector343 :=
  PaidTree.accepted (P := test343) (by decide +kernel)

def selector344 : Fin 14 → Fin 176 := ![65,0,73,3,79,5,6,7,8,9,11,12,13,14]

def test344 : PaidTree.Plan ledger 14 :=
  (.endCut face46)

theorem node344 : Proves ledger selector344 :=
  PaidTree.accepted (P := test344) (by decide +kernel)

def selector345 : Fin 14 → Fin 176 := ![65,0,73,79,4,5,6,7,8,9,11,12,13,14]

def test345 : PaidTree.Plan ledger 14 :=
  (.endCut face47)

theorem node345 : Proves ledger selector345 :=
  PaidTree.accepted (P := test345) (by decide +kernel)

def selector346 : Fin 14 → Fin 176 := ![65,0,73,3,4,5,6,7,8,9,11,12,13,14]

theorem node346 : Proves ledger selector346 := by
  refine divide (g := {6,9,5,1,2,4,3}) (t := 79) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 79) node339 (by decide +kernel)
  · exact take_child (i := 9) (t := 79) node340 (by decide +kernel)
  · exact take_child (i := 5) (t := 79) node341 (by decide +kernel)
  · exact take_child (i := 1) (t := 79) node342 (by decide +kernel)
  · exact take_child (i := 2) (t := 79) node343 (by decide +kernel)
  · exact take_child (i := 4) (t := 79) node344 (by decide +kernel)
  · exact take_child (i := 3) (t := 79) node345 (by decide +kernel)

def selector347 : Fin 14 → Fin 176 := ![65,0,73,2,4,5,6,7,8,9,11,12,13,14]

def test347 : PaidTree.Plan ledger 14 :=
  (.fork r35 3 1 (.fork r39 8 2 (.endCut face125) (.endCut face15)) (.fork r39 8 2 (.fork r61 8 7 (.endCut face126) (.fork r122 2 1 (.fork r131 8 2 (.endCut face126) (.endCut face35)) (.endCut face115))) (.fork r108 7 2 (.endCut face35) (.endCut face33))))

theorem node347 : Proves ledger selector347 :=
  PaidTree.accepted (P := test347) (by decide +kernel)

def selector348 : Fin 14 → Fin 176 := ![65,0,73,15,3,4,5,66,8,9,11,12,13,14]

def test348 : PaidTree.Plan ledger 14 :=
  (.fork r59 3 2 (.fork r132 7 1 (.fork r43 7 4 (.endCut face55) (.endCut face128)) (.endCut face129)) (.endCut face130))

theorem node348 : Proves ledger selector348 :=
  PaidTree.accepted (P := test348) (by decide +kernel)

def selector349 : Fin 14 → Fin 176 := ![65,0,73,15,3,4,5,6,8,66,11,12,13,14]

def test349 : PaidTree.Plan ledger 14 :=
  (.fork r36 9 4 (.endCut face39) (.endCut face131))

theorem node349 : Proves ledger selector349 :=
  PaidTree.accepted (P := test349) (by decide +kernel)

def selector350 : Fin 14 → Fin 176 := ![65,0,73,66,3,4,5,6,8,9,11,12,13,14]

def test350 : PaidTree.Plan ledger 14 :=
  (.fork r132 3 1 (.endCut face132) (.fork r47 4 1 (.endCut face80) (.endCut face84)))

theorem node350 : Proves ledger selector350 :=
  PaidTree.accepted (P := test350) (by decide +kernel)

def selector351 : Fin 14 → Fin 176 := ![65,0,73,15,3,66,5,6,8,9,11,12,13,14]

def test351 : PaidTree.Plan ledger 14 :=
  (.fork r36 5 4 (.endCut face135) (.endCut face136))

theorem node351 : Proves ledger selector351 :=
  PaidTree.accepted (P := test351) (by decide +kernel)

def selector352 : Fin 14 → Fin 176 := ![65,0,73,15,3,4,66,6,8,9,11,12,13,14]

def test352 : PaidTree.Plan ledger 14 :=
  (.fork r59 3 2 (.fork r36 6 4 (.fork r133 6 2 (.endCut face137) (.endCut face139)) (.endCut face138)) (.endCut face139))

theorem node352 : Proves ledger selector352 :=
  PaidTree.accepted (P := test352) (by decide +kernel)

def selector353 : Fin 14 → Fin 176 := ![65,0,73,15,3,4,5,6,8,9,11,12,13,14]

theorem node353 : Proves ledger selector353 := by
  refine divide (g := {7,9,3,5,6}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 66) node348 (by decide +kernel)
  · exact take_child (i := 9) (t := 66) node349 (by decide +kernel)
  · exact take_child (i := 3) (t := 66) node350 (by decide +kernel)
  · exact take_child (i := 5) (t := 66) node351 (by decide +kernel)
  · exact take_child (i := 6) (t := 66) node352 (by decide +kernel)

def selector354 : Fin 14 → Fin 176 := ![65,66,73,2,3,4,5,6,8,9,11,12,13,14]

def test354 : PaidTree.Plan ledger 14 :=
  (.fork r72 8 1 (.fork r37 4 1 (.endCut face115) (.endCut face106)) (.endCut face140))

theorem node354 : Proves ledger selector354 :=
  PaidTree.accepted (P := test354) (by decide +kernel)

def selector355 : Fin 14 → Fin 176 := ![65,15,73,2,3,66,5,6,8,9,11,12,13,14]

def test355 : PaidTree.Plan ledger 14 :=
  (.endCut face141)

theorem node355 : Proves ledger selector355 :=
  PaidTree.accepted (P := test355) (by decide +kernel)

def selector356 : Fin 14 → Fin 176 := ![65,15,73,2,3,4,5,66,8,9,11,12,13,14]

def test356 : PaidTree.Plan ledger 14 :=
  (.endCut face81)

theorem node356 : Proves ledger selector356 :=
  PaidTree.accepted (P := test356) (by decide +kernel)

def selector357 : Fin 14 → Fin 176 := ![65,15,73,2,3,4,5,6,8,66,11,12,13,14]

def test357 : PaidTree.Plan ledger 14 :=
  (.endCut face143)

theorem node357 : Proves ledger selector357 :=
  PaidTree.accepted (P := test357) (by decide +kernel)

def selector358 : Fin 14 → Fin 176 := ![65,15,73,2,3,4,66,6,8,9,11,12,13,14]

def test358 : PaidTree.Plan ledger 14 :=
  (.endCut face83)

theorem node358 : Proves ledger selector358 :=
  PaidTree.accepted (P := test358) (by decide +kernel)

def selector359 : Fin 14 → Fin 176 := ![65,15,73,2,3,4,5,6,8,9,11,12,13,14]

theorem node359 : Proves ledger selector359 := by
  refine divide (g := {1,5,7,9,6}) (t := 66) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 66) node354 (by decide +kernel)
  · exact take_child (i := 5) (t := 66) node355 (by decide +kernel)
  · exact take_child (i := 7) (t := 66) node356 (by decide +kernel)
  · exact take_child (i := 9) (t := 66) node357 (by decide +kernel)
  · exact take_child (i := 6) (t := 66) node358 (by decide +kernel)

def selector360 : Fin 14 → Fin 176 := ![65,0,73,2,3,4,5,6,8,9,11,12,13,14]

def test360 : PaidTree.Plan ledger 14 :=
  (.fork r35 3 1 (.proved selector353 node353) (.proved selector359 node359))

theorem node360 : Proves ledger selector360 :=
  PaidTree.accepted (P := test360) (by decide +kernel)

def selector361 : Fin 14 → Fin 176 := ![65,0,73,2,3,4,5,6,7,8,11,12,13,14]

def test361 : PaidTree.Plan ledger 14 :=
  (.fork r35 3 1 (.endCut face39) (.fork r42 12 11 (.endCut face107) (.endCut face107)))

theorem node361 : Proves ledger selector361 :=
  PaidTree.accepted (P := test361) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1640
