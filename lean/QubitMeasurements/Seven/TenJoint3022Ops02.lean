import QubitMeasurements.Seven.TenJoint3022Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint3022
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector272 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,7,8,9,64,12,13,14,15,16,17]

theorem node272 : Proves ledger selector272 := by
  refine divide (g := {1,2,12}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 1) (t := 41) node226 (by decide +kernel)
  · exact take_child (i := 2) (t := 41) node227 (by decide +kernel)
  · exact take_child (i := 12) (t := 41) node271 (by decide +kernel)

def selector273 : Fin 18 → Fin 73 := ![31,0,1,2,3,4,5,6,7,8,9,64,12,13,14,15,16,17]

def test273 : PaidTree.Plan ledger 18 :=
  (.fork r15 3 0 (.proved selector225 node225) (.proved selector272 node272))

theorem node273 : Proves ledger selector273 :=
  PaidTree.accepted (P := test273) (by decide +kernel)

def selector274 : Fin 18 → Fin 73 := ![64,0,28,49,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test274 : PaidTree.Plan ledger 18 :=
  (.endCut face114)

theorem node274 : Proves ledger selector274 :=
  PaidTree.accepted (P := test274) (by decide +kernel)

def selector275 : Fin 18 → Fin 73 := ![64,0,28,2,3,4,5,6,7,8,49,11,12,13,14,15,16,17]

def test275 : PaidTree.Plan ledger 18 :=
  (.endCut face117)

theorem node275 : Proves ledger selector275 :=
  PaidTree.accepted (P := test275) (by decide +kernel)

def selector276 : Fin 18 → Fin 73 := ![49,0,28,2,3,4,5,6,7,8,9,11,53,13,14,15,16,17]

def test276 : PaidTree.Plan ledger 18 :=
  (.endCut face118)

theorem node276 : Proves ledger selector276 :=
  PaidTree.accepted (P := test276) (by decide +kernel)

def selector277 : Fin 18 → Fin 73 := ![49,0,28,2,3,4,5,6,7,8,53,11,12,13,14,15,16,17]

def test277 : PaidTree.Plan ledger 18 :=
  (.endCut face117)

theorem node277 : Proves ledger selector277 :=
  PaidTree.accepted (P := test277) (by decide +kernel)

def selector278 : Fin 18 → Fin 73 := ![49,0,28,53,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test278 : PaidTree.Plan ledger 18 :=
  (.endCut face114)

theorem node278 : Proves ledger selector278 :=
  PaidTree.accepted (P := test278) (by decide +kernel)

def selector279 : Fin 18 → Fin 73 := ![49,53,28,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test279 : PaidTree.Plan ledger 18 :=
  (.endCut face11)

theorem node279 : Proves ledger selector279 :=
  PaidTree.accepted (P := test279) (by decide +kernel)

def selector280 : Fin 18 → Fin 73 := ![49,0,28,2,53,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test280 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node280 : Proves ledger selector280 :=
  PaidTree.accepted (P := test280) (by decide +kernel)

def selector281 : Fin 18 → Fin 73 := ![49,0,28,2,3,4,5,6,7,8,9,53,12,13,14,15,16,17]

def test281 : PaidTree.Plan ledger 18 :=
  (.endCut face95)

theorem node281 : Proves ledger selector281 :=
  PaidTree.accepted (P := test281) (by decide +kernel)

def selector282 : Fin 18 → Fin 73 := ![49,0,28,2,3,4,53,6,7,8,9,11,12,13,14,15,16,17]

def test282 : PaidTree.Plan ledger 18 :=
  (.endCut face0)

theorem node282 : Proves ledger selector282 :=
  PaidTree.accepted (P := test282) (by decide +kernel)

def selector283 : Fin 18 → Fin 73 := ![49,0,28,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node283 : Proves ledger selector283 := by
  refine divide (g := {12,10,3,1,4,11,6}) (t := 53) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 12) (t := 53) node276 (by decide +kernel)
  · exact take_child (i := 10) (t := 53) node277 (by decide +kernel)
  · exact take_child (i := 3) (t := 53) node278 (by decide +kernel)
  · exact take_child (i := 1) (t := 53) node279 (by decide +kernel)
  · exact take_child (i := 4) (t := 53) node280 (by decide +kernel)
  · exact take_child (i := 11) (t := 53) node281 (by decide +kernel)
  · exact take_child (i := 6) (t := 53) node282 (by decide +kernel)

def selector284 : Fin 18 → Fin 73 := ![64,0,28,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node284 : Proves ledger selector284 := by
  refine divide (g := {3,10,0}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 49) node274 (by decide +kernel)
  · exact take_child (i := 10) (t := 49) node275 (by decide +kernel)
  · exact take_child (i := 0) (t := 49) node283 (by decide +kernel)

def selector285 : Fin 18 → Fin 73 := ![64,0,18,2,3,4,5,6,7,8,28,11,12,13,14,15,16,17]

def test285 : PaidTree.Plan ledger 18 :=
  (.endCut face117)

theorem node285 : Proves ledger selector285 :=
  PaidTree.accepted (P := test285) (by decide +kernel)

def selector286 : Fin 18 → Fin 73 := ![64,0,18,2,3,4,5,6,7,8,9,11,28,13,14,15,16,17]

def test286 : PaidTree.Plan ledger 18 :=
  (.endCut face118)

theorem node286 : Proves ledger selector286 :=
  PaidTree.accepted (P := test286) (by decide +kernel)

def selector287 : Fin 18 → Fin 73 := ![64,0,18,2,3,4,28,6,7,8,9,11,12,13,14,15,16,17]

def test287 : PaidTree.Plan ledger 18 :=
  (.endCut face0)

theorem node287 : Proves ledger selector287 :=
  PaidTree.accepted (P := test287) (by decide +kernel)

def selector288 : Fin 18 → Fin 73 := ![64,0,18,2,3,4,5,6,28,8,9,11,12,13,14,15,16,17]

def test288 : PaidTree.Plan ledger 18 :=
  (.endCut face62)

theorem node288 : Proves ledger selector288 :=
  PaidTree.accepted (P := test288) (by decide +kernel)

def selector289 : Fin 18 → Fin 73 := ![64,0,18,2,28,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test289 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node289 : Proves ledger selector289 :=
  PaidTree.accepted (P := test289) (by decide +kernel)

def selector290 : Fin 18 → Fin 73 := ![64,0,18,2,3,4,5,6,7,8,9,28,12,13,14,15,16,17]

def test290 : PaidTree.Plan ledger 18 :=
  (.fork r26 0 10 (.endCut face95) (.endCut face117))

theorem node290 : Proves ledger selector290 :=
  PaidTree.accepted (P := test290) (by decide +kernel)

def selector291 : Fin 18 → Fin 73 := ![64,0,18,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node291 : Proves ledger selector291 := by
  refine divide (g := {2,10,12,6,8,4,11}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 28) node284 (by decide +kernel)
  · exact take_child (i := 10) (t := 28) node285 (by decide +kernel)
  · exact take_child (i := 12) (t := 28) node286 (by decide +kernel)
  · exact take_child (i := 6) (t := 28) node287 (by decide +kernel)
  · exact take_child (i := 8) (t := 28) node288 (by decide +kernel)
  · exact take_child (i := 4) (t := 28) node289 (by decide +kernel)
  · exact take_child (i := 11) (t := 28) node290 (by decide +kernel)

def selector292 : Fin 18 → Fin 73 := ![66,52,1,50,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test292 : PaidTree.Plan ledger 18 :=
  (.endCut face28)

theorem node292 : Proves ledger selector292 :=
  PaidTree.accepted (P := test292) (by decide +kernel)

def selector293 : Fin 18 → Fin 73 := ![66,52,1,2,50,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test293 : PaidTree.Plan ledger 18 :=
  (.endCut face119)

theorem node293 : Proves ledger selector293 :=
  PaidTree.accepted (P := test293) (by decide +kernel)

def selector294 : Fin 18 → Fin 73 := ![50,52,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test294 : PaidTree.Plan ledger 18 :=
  (.endCut face11)

theorem node294 : Proves ledger selector294 :=
  PaidTree.accepted (P := test294) (by decide +kernel)

def selector295 : Fin 18 → Fin 73 := ![66,52,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node295 : Proves ledger selector295 := by
  refine divide (g := {3,4,0}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 50) node292 (by decide +kernel)
  · exact take_child (i := 4) (t := 50) node293 (by decide +kernel)
  · exact take_child (i := 0) (t := 50) node294 (by decide +kernel)

def selector296 : Fin 18 → Fin 73 := ![66,18,1,2,3,4,52,6,7,8,9,11,12,13,14,15,16,17]

def test296 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node296 : Proves ledger selector296 :=
  PaidTree.accepted (P := test296) (by decide +kernel)

def selector297 : Fin 18 → Fin 73 := ![66,18,1,2,3,4,5,6,7,8,9,11,52,13,14,15,16,17]

def test297 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node297 : Proves ledger selector297 :=
  PaidTree.accepted (P := test297) (by decide +kernel)

def selector298 : Fin 18 → Fin 73 := ![66,18,1,2,3,4,5,6,52,8,9,11,12,13,14,15,16,17]

def test298 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node298 : Proves ledger selector298 :=
  PaidTree.accepted (P := test298) (by decide +kernel)

def selector299 : Fin 18 → Fin 73 := ![66,18,1,2,3,4,5,6,7,8,52,11,12,13,14,15,16,17]

def test299 : PaidTree.Plan ledger 18 :=
  (.fork r37 0 3 (.endCut face10) (.endCut face25))

theorem node299 : Proves ledger selector299 :=
  PaidTree.accepted (P := test299) (by decide +kernel)

def selector300 : Fin 18 → Fin 73 := ![66,54,1,49,3,4,5,6,7,8,9,52,12,13,14,15,16,17]

def test300 : PaidTree.Plan ledger 18 :=
  (.fork r41 4 3 (.endCut face119) (.endCut face28))

theorem node300 : Proves ledger selector300 :=
  PaidTree.accepted (P := test300) (by decide +kernel)

def selector301 : Fin 18 → Fin 73 := ![66,18,1,49,3,4,5,6,7,8,9,52,54,13,14,15,16,17]

def test301 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node301 : Proves ledger selector301 :=
  PaidTree.accepted (P := test301) (by decide +kernel)

def selector302 : Fin 18 → Fin 73 := ![66,18,1,49,3,4,54,6,7,8,9,52,12,13,14,15,16,17]

def test302 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node302 : Proves ledger selector302 :=
  PaidTree.accepted (P := test302) (by decide +kernel)

def selector303 : Fin 18 → Fin 73 := ![66,18,1,49,3,4,5,6,7,8,54,52,12,13,14,15,16,17]

def test303 : PaidTree.Plan ledger 18 :=
  (.endCut face25)

theorem node303 : Proves ledger selector303 :=
  PaidTree.accepted (P := test303) (by decide +kernel)

def selector304 : Fin 18 → Fin 73 := ![66,18,1,49,3,4,5,6,54,8,9,52,12,13,14,15,16,17]

def test304 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node304 : Proves ledger selector304 :=
  PaidTree.accepted (P := test304) (by decide +kernel)

def selector305 : Fin 18 → Fin 73 := ![66,18,54,49,3,4,5,6,7,8,9,52,12,13,14,15,16,17]

def test305 : PaidTree.Plan ledger 18 :=
  (.endCut face95)

theorem node305 : Proves ledger selector305 :=
  PaidTree.accepted (P := test305) (by decide +kernel)

def selector306 : Fin 18 → Fin 73 := ![66,18,1,49,54,4,5,6,7,8,9,52,12,13,14,15,16,17]

def test306 : PaidTree.Plan ledger 18 :=
  (.endCut face44)

theorem node306 : Proves ledger selector306 :=
  PaidTree.accepted (P := test306) (by decide +kernel)

def selector307 : Fin 18 → Fin 73 := ![66,18,1,49,3,4,5,6,7,8,9,52,12,13,14,15,16,17]

theorem node307 : Proves ledger selector307 := by
  refine divide (g := {1,12,6,10,8,2,4}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 54) node300 (by decide +kernel)
  · exact take_child (i := 12) (t := 54) node301 (by decide +kernel)
  · exact take_child (i := 6) (t := 54) node302 (by decide +kernel)
  · exact take_child (i := 10) (t := 54) node303 (by decide +kernel)
  · exact take_child (i := 8) (t := 54) node304 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node305 (by decide +kernel)
  · exact take_child (i := 4) (t := 54) node306 (by decide +kernel)

def selector308 : Fin 18 → Fin 73 := ![66,18,1,2,3,4,5,6,7,8,9,52,12,13,14,15,16,17]

def test308 : PaidTree.Plan ledger 18 :=
  (.fork r42 3 0 (.proved selector307 node307) (.fork r39 0 4 (.endCut face98) (.endCut face93)))

theorem node308 : Proves ledger selector308 :=
  PaidTree.accepted (P := test308) (by decide +kernel)

def selector309 : Fin 18 → Fin 73 := ![66,28,52,50,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test309 : PaidTree.Plan ledger 18 :=
  (.endCut face28)

theorem node309 : Proves ledger selector309 :=
  PaidTree.accepted (P := test309) (by decide +kernel)

def selector310 : Fin 18 → Fin 73 := ![66,28,52,2,50,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test310 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node310 : Proves ledger selector310 :=
  PaidTree.accepted (P := test310) (by decide +kernel)

def selector311 : Fin 18 → Fin 73 := ![50,28,52,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test311 : PaidTree.Plan ledger 18 :=
  (.endCut face11)

theorem node311 : Proves ledger selector311 :=
  PaidTree.accepted (P := test311) (by decide +kernel)

def selector312 : Fin 18 → Fin 73 := ![66,28,52,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node312 : Proves ledger selector312 := by
  refine divide (g := {3,4,0}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 50) node309 (by decide +kernel)
  · exact take_child (i := 4) (t := 50) node310 (by decide +kernel)
  · exact take_child (i := 0) (t := 50) node311 (by decide +kernel)

def selector313 : Fin 18 → Fin 73 := ![66,18,52,2,3,4,5,6,7,8,9,11,28,13,14,15,16,17]

def test313 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node313 : Proves ledger selector313 :=
  PaidTree.accepted (P := test313) (by decide +kernel)

def selector314 : Fin 18 → Fin 73 := ![66,18,52,2,3,4,5,6,28,8,9,11,12,13,14,15,16,17]

def test314 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node314 : Proves ledger selector314 :=
  PaidTree.accepted (P := test314) (by decide +kernel)

def selector315 : Fin 18 → Fin 73 := ![66,18,52,2,3,4,28,6,7,8,9,11,12,13,14,15,16,17]

def test315 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node315 : Proves ledger selector315 :=
  PaidTree.accepted (P := test315) (by decide +kernel)

def selector316 : Fin 18 → Fin 73 := ![66,18,52,2,3,4,5,6,7,8,28,11,12,13,14,15,16,17]

def test316 : PaidTree.Plan ledger 18 :=
  (.endCut face117)

theorem node316 : Proves ledger selector316 :=
  PaidTree.accepted (P := test316) (by decide +kernel)

def selector317 : Fin 18 → Fin 73 := ![66,18,52,2,3,4,5,6,7,8,9,28,12,13,14,15,16,17]

def test317 : PaidTree.Plan ledger 18 :=
  (.endCut face95)

theorem node317 : Proves ledger selector317 :=
  PaidTree.accepted (P := test317) (by decide +kernel)

def selector318 : Fin 18 → Fin 73 := ![66,18,52,2,28,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test318 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node318 : Proves ledger selector318 :=
  PaidTree.accepted (P := test318) (by decide +kernel)

def selector319 : Fin 18 → Fin 73 := ![66,18,52,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node319 : Proves ledger selector319 := by
  refine divide (g := {1,12,8,6,10,11,4}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 28) node312 (by decide +kernel)
  · exact take_child (i := 12) (t := 28) node313 (by decide +kernel)
  · exact take_child (i := 8) (t := 28) node314 (by decide +kernel)
  · exact take_child (i := 6) (t := 28) node315 (by decide +kernel)
  · exact take_child (i := 10) (t := 28) node316 (by decide +kernel)
  · exact take_child (i := 11) (t := 28) node317 (by decide +kernel)
  · exact take_child (i := 4) (t := 28) node318 (by decide +kernel)

def selector320 : Fin 18 → Fin 73 := ![66,18,1,2,52,4,27,6,7,8,9,11,12,13,14,15,16,17]

def test320 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node320 : Proves ledger selector320 :=
  PaidTree.accepted (P := test320) (by decide +kernel)

def selector321 : Fin 18 → Fin 73 := ![66,27,1,2,52,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test321 : PaidTree.Plan ledger 18 :=
  (.endCut face119)

theorem node321 : Proves ledger selector321 :=
  PaidTree.accepted (P := test321) (by decide +kernel)

def selector322 : Fin 18 → Fin 73 := ![66,18,1,2,52,4,5,6,27,8,9,11,12,13,14,15,16,17]

def test322 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node322 : Proves ledger selector322 :=
  PaidTree.accepted (P := test322) (by decide +kernel)

def selector323 : Fin 18 → Fin 73 := ![66,18,1,2,52,4,5,6,7,8,9,11,27,13,14,15,16,17]

def test323 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node323 : Proves ledger selector323 :=
  PaidTree.accepted (P := test323) (by decide +kernel)

def selector324 : Fin 18 → Fin 73 := ![66,18,1,2,52,4,5,6,7,8,27,11,12,13,14,15,16,17]

def test324 : PaidTree.Plan ledger 18 :=
  (.endCut face107)

theorem node324 : Proves ledger selector324 :=
  PaidTree.accepted (P := test324) (by decide +kernel)

def selector325 : Fin 18 → Fin 73 := ![66,18,1,2,52,4,5,6,7,8,9,27,12,13,14,15,16,17]

def test325 : PaidTree.Plan ledger 18 :=
  (.fork r42 3 0 (.endCut face44) (.endCut face93))

theorem node325 : Proves ledger selector325 :=
  PaidTree.accepted (P := test325) (by decide +kernel)

def selector326 : Fin 18 → Fin 73 := ![66,18,1,2,52,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node326 : Proves ledger selector326 := by
  refine divide (g := {6,1,8,12,10,11}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 27) node320 (by decide +kernel)
  · exact take_child (i := 1) (t := 27) node321 (by decide +kernel)
  · exact take_child (i := 8) (t := 27) node322 (by decide +kernel)
  · exact take_child (i := 12) (t := 27) node323 (by decide +kernel)
  · exact take_child (i := 10) (t := 27) node324 (by decide +kernel)
  · exact take_child (i := 11) (t := 27) node325 (by decide +kernel)

def selector327 : Fin 18 → Fin 73 := ![66,18,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node327 : Proves ledger selector327 := by
  refine divide (g := {1,6,12,8,10,11,2,4}) (t := 52) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 52) node295 (by decide +kernel)
  · exact take_child (i := 6) (t := 52) node296 (by decide +kernel)
  · exact take_child (i := 12) (t := 52) node297 (by decide +kernel)
  · exact take_child (i := 8) (t := 52) node298 (by decide +kernel)
  · exact take_child (i := 10) (t := 52) node299 (by decide +kernel)
  · exact take_child (i := 11) (t := 52) node308 (by decide +kernel)
  · exact take_child (i := 2) (t := 52) node319 (by decide +kernel)
  · exact take_child (i := 4) (t := 52) node326 (by decide +kernel)

def selector328 : Fin 18 → Fin 73 := ![64,0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test328 : PaidTree.Plan ledger 18 :=
  (.fork r0 2 1 (.proved selector291 node291) (.fork r21 10 0 (.fork r23 2 0 (.endCut face117) (.fork r37 10 3 (.endCut face10) (.endCut face25))) (.proved selector327 node327)))

theorem node328 : Proves ledger selector328 :=
  PaidTree.accepted (P := test328) (by decide +kernel)

def selector329 : Fin 18 → Fin 73 := ![31,64,1,18,3,4,27,6,7,8,9,11,12,13,14,15,16,17]

def test329 : PaidTree.Plan ledger 18 :=
  (.fork r21 10 1 (.endCut face25) (.endCut face26))

theorem node329 : Proves ledger selector329 :=
  PaidTree.accepted (P := test329) (by decide +kernel)

def selector330 : Fin 18 → Fin 73 := ![31,64,1,27,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test330 : PaidTree.Plan ledger 18 :=
  (.endCut face23)

theorem node330 : Proves ledger selector330 :=
  PaidTree.accepted (P := test330) (by decide +kernel)

def selector331 : Fin 18 → Fin 73 := ![31,64,1,18,3,4,5,6,7,8,9,11,27,13,14,15,16,17]

def test331 : PaidTree.Plan ledger 18 :=
  (.endCut face24)

theorem node331 : Proves ledger selector331 :=
  PaidTree.accepted (P := test331) (by decide +kernel)

def selector332 : Fin 18 → Fin 73 := ![31,64,1,18,3,4,5,6,27,8,9,11,12,13,14,15,16,17]

def test332 : PaidTree.Plan ledger 18 :=
  (.endCut face60)

theorem node332 : Proves ledger selector332 :=
  PaidTree.accepted (P := test332) (by decide +kernel)

def selector333 : Fin 18 → Fin 73 := ![31,64,1,18,3,4,5,6,7,8,27,11,12,13,14,15,16,17]

def test333 : PaidTree.Plan ledger 18 :=
  (.endCut face25)

theorem node333 : Proves ledger selector333 :=
  PaidTree.accepted (P := test333) (by decide +kernel)

def selector334 : Fin 18 → Fin 73 := ![31,66,1,29,3,4,5,6,7,8,9,27,12,13,14,15,16,17]

def test334 : PaidTree.Plan ledger 18 :=
  (.endCut face28)

theorem node334 : Proves ledger selector334 :=
  PaidTree.accepted (P := test334) (by decide +kernel)

def selector335 : Fin 18 → Fin 73 := ![31,66,1,18,3,4,5,6,7,8,9,27,29,13,14,15,16,17]

def test335 : PaidTree.Plan ledger 18 :=
  (.endCut face24)

theorem node335 : Proves ledger selector335 :=
  PaidTree.accepted (P := test335) (by decide +kernel)

def selector336 : Fin 18 → Fin 73 := ![31,66,1,18,3,4,29,6,7,8,9,27,12,13,14,15,16,17]

def test336 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node336 : Proves ledger selector336 :=
  PaidTree.accepted (P := test336) (by decide +kernel)

def selector337 : Fin 18 → Fin 73 := ![31,66,1,18,3,4,5,6,7,8,29,27,12,13,14,15,16,17]

def test337 : PaidTree.Plan ledger 18 :=
  (.endCut face25)

theorem node337 : Proves ledger selector337 :=
  PaidTree.accepted (P := test337) (by decide +kernel)

def selector338 : Fin 18 → Fin 73 := ![31,66,1,18,29,4,5,6,7,8,9,27,12,13,14,15,16,17]

def test338 : PaidTree.Plan ledger 18 :=
  (.fork r12 3 2 (.endCut face122) (.endCut face82))

theorem node338 : Proves ledger selector338 :=
  PaidTree.accepted (P := test338) (by decide +kernel)

def selector339 : Fin 18 → Fin 73 := ![31,66,1,18,3,4,5,6,29,8,9,27,12,13,14,15,16,17]

def test339 : PaidTree.Plan ledger 18 :=
  (.endCut face74)

theorem node339 : Proves ledger selector339 :=
  PaidTree.accepted (P := test339) (by decide +kernel)

def selector340 : Fin 18 → Fin 73 := ![31,66,1,18,3,4,5,6,7,8,9,27,12,13,14,15,16,17]

theorem node340 : Proves ledger selector340 := by
  refine divide (g := {3,12,6,10,4,8}) (t := 29) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 29) node334 (by decide +kernel)
  · exact take_child (i := 12) (t := 29) node335 (by decide +kernel)
  · exact take_child (i := 6) (t := 29) node336 (by decide +kernel)
  · exact take_child (i := 10) (t := 29) node337 (by decide +kernel)
  · exact take_child (i := 4) (t := 29) node338 (by decide +kernel)
  · exact take_child (i := 8) (t := 29) node339 (by decide +kernel)

def selector341 : Fin 18 → Fin 73 := ![31,64,1,18,3,4,5,6,7,8,9,27,12,13,14,15,16,17]

def test341 : PaidTree.Plan ledger 18 :=
  (.fork r21 10 1 (.endCut face25) (.proved selector340 node340))

theorem node341 : Proves ledger selector341 :=
  PaidTree.accepted (P := test341) (by decide +kernel)

def selector342 : Fin 18 → Fin 73 := ![31,64,1,18,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node342 : Proves ledger selector342 := by
  refine divide (g := {6,3,12,8,10,11}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 27) node329 (by decide +kernel)
  · exact take_child (i := 3) (t := 27) node330 (by decide +kernel)
  · exact take_child (i := 12) (t := 27) node331 (by decide +kernel)
  · exact take_child (i := 8) (t := 27) node332 (by decide +kernel)
  · exact take_child (i := 10) (t := 27) node333 (by decide +kernel)
  · exact take_child (i := 11) (t := 27) node341 (by decide +kernel)

def selector343 : Fin 18 → Fin 73 := ![52,66,1,50,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test343 : PaidTree.Plan ledger 18 :=
  (.endCut face28)

theorem node343 : Proves ledger selector343 :=
  PaidTree.accepted (P := test343) (by decide +kernel)

def selector344 : Fin 18 → Fin 73 := ![52,66,1,2,50,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test344 : PaidTree.Plan ledger 18 :=
  (.endCut face119)

theorem node344 : Proves ledger selector344 :=
  PaidTree.accepted (P := test344) (by decide +kernel)

def selector345 : Fin 18 → Fin 73 := ![52,50,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test345 : PaidTree.Plan ledger 18 :=
  (.endCut face11)

theorem node345 : Proves ledger selector345 :=
  PaidTree.accepted (P := test345) (by decide +kernel)

def selector346 : Fin 18 → Fin 73 := ![52,66,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node346 : Proves ledger selector346 := by
  refine divide (g := {3,4,1}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 50) node343 (by decide +kernel)
  · exact take_child (i := 4) (t := 50) node344 (by decide +kernel)
  · exact take_child (i := 1) (t := 50) node345 (by decide +kernel)

def selector347 : Fin 18 → Fin 73 := ![18,66,1,2,3,4,52,6,7,8,9,11,12,13,14,15,16,17]

def test347 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node347 : Proves ledger selector347 :=
  PaidTree.accepted (P := test347) (by decide +kernel)

def selector348 : Fin 18 → Fin 73 := ![18,66,1,2,3,4,5,6,7,8,9,11,52,13,14,15,16,17]

def test348 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node348 : Proves ledger selector348 :=
  PaidTree.accepted (P := test348) (by decide +kernel)

def selector349 : Fin 18 → Fin 73 := ![18,66,1,2,3,4,5,6,52,8,9,11,12,13,14,15,16,17]

def test349 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node349 : Proves ledger selector349 :=
  PaidTree.accepted (P := test349) (by decide +kernel)

def selector350 : Fin 18 → Fin 73 := ![18,66,1,2,3,4,5,6,7,8,52,11,12,13,14,15,16,17]

def test350 : PaidTree.Plan ledger 18 :=
  (.fork r37 1 3 (.endCut face10) (.endCut face25))

theorem node350 : Proves ledger selector350 :=
  PaidTree.accepted (P := test350) (by decide +kernel)

def selector351 : Fin 18 → Fin 73 := ![54,66,1,49,3,4,5,6,7,8,9,52,12,13,14,15,16,17]

def test351 : PaidTree.Plan ledger 18 :=
  (.fork r41 4 3 (.endCut face119) (.endCut face28))

theorem node351 : Proves ledger selector351 :=
  PaidTree.accepted (P := test351) (by decide +kernel)

def selector352 : Fin 18 → Fin 73 := ![18,66,1,49,3,4,5,6,7,8,9,52,54,13,14,15,16,17]

def test352 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node352 : Proves ledger selector352 :=
  PaidTree.accepted (P := test352) (by decide +kernel)

def selector353 : Fin 18 → Fin 73 := ![18,66,1,49,3,4,54,6,7,8,9,52,12,13,14,15,16,17]

def test353 : PaidTree.Plan ledger 18 :=
  (.endCut face26)

theorem node353 : Proves ledger selector353 :=
  PaidTree.accepted (P := test353) (by decide +kernel)

def selector354 : Fin 18 → Fin 73 := ![18,66,1,49,3,4,5,6,7,8,54,52,12,13,14,15,16,17]

def test354 : PaidTree.Plan ledger 18 :=
  (.endCut face25)

theorem node354 : Proves ledger selector354 :=
  PaidTree.accepted (P := test354) (by decide +kernel)

def selector355 : Fin 18 → Fin 73 := ![18,66,1,49,3,4,5,6,54,8,9,52,12,13,14,15,16,17]

def test355 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node355 : Proves ledger selector355 :=
  PaidTree.accepted (P := test355) (by decide +kernel)

def selector356 : Fin 18 → Fin 73 := ![18,66,54,49,3,4,5,6,7,8,9,52,12,13,14,15,16,17]

def test356 : PaidTree.Plan ledger 18 :=
  (.endCut face95)

theorem node356 : Proves ledger selector356 :=
  PaidTree.accepted (P := test356) (by decide +kernel)

def selector357 : Fin 18 → Fin 73 := ![18,66,1,49,54,4,5,6,7,8,9,52,12,13,14,15,16,17]

def test357 : PaidTree.Plan ledger 18 :=
  (.endCut face44)

theorem node357 : Proves ledger selector357 :=
  PaidTree.accepted (P := test357) (by decide +kernel)

def selector358 : Fin 18 → Fin 73 := ![18,66,1,49,3,4,5,6,7,8,9,52,12,13,14,15,16,17]

theorem node358 : Proves ledger selector358 := by
  refine divide (g := {0,12,6,10,8,2,4}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 54) node351 (by decide +kernel)
  · exact take_child (i := 12) (t := 54) node352 (by decide +kernel)
  · exact take_child (i := 6) (t := 54) node353 (by decide +kernel)
  · exact take_child (i := 10) (t := 54) node354 (by decide +kernel)
  · exact take_child (i := 8) (t := 54) node355 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node356 (by decide +kernel)
  · exact take_child (i := 4) (t := 54) node357 (by decide +kernel)

def selector359 : Fin 18 → Fin 73 := ![18,66,1,2,3,4,5,6,7,8,9,52,12,13,14,15,16,17]

def test359 : PaidTree.Plan ledger 18 :=
  (.fork r42 3 1 (.proved selector358 node358) (.fork r39 1 4 (.endCut face98) (.endCut face93)))

theorem node359 : Proves ledger selector359 :=
  PaidTree.accepted (P := test359) (by decide +kernel)

def selector360 : Fin 18 → Fin 73 := ![28,66,52,50,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test360 : PaidTree.Plan ledger 18 :=
  (.endCut face28)

theorem node360 : Proves ledger selector360 :=
  PaidTree.accepted (P := test360) (by decide +kernel)

def selector361 : Fin 18 → Fin 73 := ![28,66,52,2,50,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test361 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node361 : Proves ledger selector361 :=
  PaidTree.accepted (P := test361) (by decide +kernel)

def selector362 : Fin 18 → Fin 73 := ![28,50,52,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test362 : PaidTree.Plan ledger 18 :=
  (.endCut face11)

theorem node362 : Proves ledger selector362 :=
  PaidTree.accepted (P := test362) (by decide +kernel)

def selector363 : Fin 18 → Fin 73 := ![28,66,52,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node363 : Proves ledger selector363 := by
  refine divide (g := {3,4,1}) (t := 50) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 50) node360 (by decide +kernel)
  · exact take_child (i := 4) (t := 50) node361 (by decide +kernel)
  · exact take_child (i := 1) (t := 50) node362 (by decide +kernel)

def selector364 : Fin 18 → Fin 73 := ![18,66,52,2,3,4,5,6,7,8,9,11,28,13,14,15,16,17]

def test364 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node364 : Proves ledger selector364 :=
  PaidTree.accepted (P := test364) (by decide +kernel)

def selector365 : Fin 18 → Fin 73 := ![18,66,52,2,3,4,5,6,28,8,9,11,12,13,14,15,16,17]

def test365 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node365 : Proves ledger selector365 :=
  PaidTree.accepted (P := test365) (by decide +kernel)

def selector366 : Fin 18 → Fin 73 := ![18,66,52,2,3,4,28,6,7,8,9,11,12,13,14,15,16,17]

def test366 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node366 : Proves ledger selector366 :=
  PaidTree.accepted (P := test366) (by decide +kernel)

def selector367 : Fin 18 → Fin 73 := ![18,66,52,2,3,4,5,6,7,8,28,11,12,13,14,15,16,17]

def test367 : PaidTree.Plan ledger 18 :=
  (.endCut face117)

theorem node367 : Proves ledger selector367 :=
  PaidTree.accepted (P := test367) (by decide +kernel)

def selector368 : Fin 18 → Fin 73 := ![18,66,52,2,3,4,5,6,7,8,9,28,12,13,14,15,16,17]

def test368 : PaidTree.Plan ledger 18 :=
  (.endCut face95)

theorem node368 : Proves ledger selector368 :=
  PaidTree.accepted (P := test368) (by decide +kernel)

def selector369 : Fin 18 → Fin 73 := ![18,66,52,2,28,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test369 : PaidTree.Plan ledger 18 :=
  (.endCut face94)

theorem node369 : Proves ledger selector369 :=
  PaidTree.accepted (P := test369) (by decide +kernel)

def selector370 : Fin 18 → Fin 73 := ![18,66,52,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node370 : Proves ledger selector370 := by
  refine divide (g := {0,12,8,6,10,11,4}) (t := 28) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 28) node363 (by decide +kernel)
  · exact take_child (i := 12) (t := 28) node364 (by decide +kernel)
  · exact take_child (i := 8) (t := 28) node365 (by decide +kernel)
  · exact take_child (i := 6) (t := 28) node366 (by decide +kernel)
  · exact take_child (i := 10) (t := 28) node367 (by decide +kernel)
  · exact take_child (i := 11) (t := 28) node368 (by decide +kernel)
  · exact take_child (i := 4) (t := 28) node369 (by decide +kernel)

def selector371 : Fin 18 → Fin 73 := ![18,66,1,2,52,4,27,6,7,8,9,11,12,13,14,15,16,17]

def test371 : PaidTree.Plan ledger 18 :=
  (.endCut face1)

theorem node371 : Proves ledger selector371 :=
  PaidTree.accepted (P := test371) (by decide +kernel)

def selector372 : Fin 18 → Fin 73 := ![27,66,1,2,52,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test372 : PaidTree.Plan ledger 18 :=
  (.endCut face119)

theorem node372 : Proves ledger selector372 :=
  PaidTree.accepted (P := test372) (by decide +kernel)

def selector373 : Fin 18 → Fin 73 := ![18,66,1,2,52,4,5,6,27,8,9,11,12,13,14,15,16,17]

def test373 : PaidTree.Plan ledger 18 :=
  (.endCut face17)

theorem node373 : Proves ledger selector373 :=
  PaidTree.accepted (P := test373) (by decide +kernel)

def selector374 : Fin 18 → Fin 73 := ![18,66,1,2,52,4,5,6,7,8,9,11,27,13,14,15,16,17]

def test374 : PaidTree.Plan ledger 18 :=
  (.endCut face120)

theorem node374 : Proves ledger selector374 :=
  PaidTree.accepted (P := test374) (by decide +kernel)

def selector375 : Fin 18 → Fin 73 := ![18,66,1,2,52,4,5,6,7,8,27,11,12,13,14,15,16,17]

def test375 : PaidTree.Plan ledger 18 :=
  (.endCut face107)

theorem node375 : Proves ledger selector375 :=
  PaidTree.accepted (P := test375) (by decide +kernel)

def selector376 : Fin 18 → Fin 73 := ![18,66,1,2,52,4,5,6,7,8,9,27,12,13,14,15,16,17]

def test376 : PaidTree.Plan ledger 18 :=
  (.fork r42 3 1 (.endCut face44) (.endCut face93))

theorem node376 : Proves ledger selector376 :=
  PaidTree.accepted (P := test376) (by decide +kernel)

def selector377 : Fin 18 → Fin 73 := ![18,66,1,2,52,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node377 : Proves ledger selector377 := by
  refine divide (g := {6,0,8,12,10,11}) (t := 27) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 27) node371 (by decide +kernel)
  · exact take_child (i := 0) (t := 27) node372 (by decide +kernel)
  · exact take_child (i := 8) (t := 27) node373 (by decide +kernel)
  · exact take_child (i := 12) (t := 27) node374 (by decide +kernel)
  · exact take_child (i := 10) (t := 27) node375 (by decide +kernel)
  · exact take_child (i := 11) (t := 27) node376 (by decide +kernel)

def selector378 : Fin 18 → Fin 73 := ![18,66,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node378 : Proves ledger selector378 := by
  refine divide (g := {0,6,12,8,10,11,2,4}) (t := 52) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 52) node346 (by decide +kernel)
  · exact take_child (i := 6) (t := 52) node347 (by decide +kernel)
  · exact take_child (i := 12) (t := 52) node348 (by decide +kernel)
  · exact take_child (i := 8) (t := 52) node349 (by decide +kernel)
  · exact take_child (i := 10) (t := 52) node350 (by decide +kernel)
  · exact take_child (i := 11) (t := 52) node359 (by decide +kernel)
  · exact take_child (i := 2) (t := 52) node370 (by decide +kernel)
  · exact take_child (i := 4) (t := 52) node377 (by decide +kernel)

def selector379 : Fin 18 → Fin 73 := ![31,64,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

def test379 : PaidTree.Plan ledger 18 :=
  (.fork r15 3 0 (.proved selector342 node342) (.fork r21 10 1 (.fork r23 2 1 (.endCut face117) (.fork r37 10 3 (.endCut face10) (.endCut face25))) (.proved selector378 node378)))

theorem node379 : Proves ledger selector379 :=
  PaidTree.accepted (P := test379) (by decide +kernel)

def selector380 : Fin 18 → Fin 73 := ![18,0,21,2,3,4,5,6,7,8,66,11,64,13,14,15,16,17]

def test380 : PaidTree.Plan ledger 18 :=
  (.endCut face117)

theorem node380 : Proves ledger selector380 :=
  PaidTree.accepted (P := test380) (by decide +kernel)

def selector381 : Fin 18 → Fin 73 := ![18,0,1,21,3,4,5,6,7,8,66,11,64,13,14,15,16,17]

def test381 : PaidTree.Plan ledger 18 :=
  (.fork r36 10 2 (.endCut face124) (.endCut face125))

theorem node381 : Proves ledger selector381 :=
  PaidTree.accepted (P := test381) (by decide +kernel)

def selector382 : Fin 18 → Fin 73 := ![18,21,1,2,3,4,5,6,7,8,66,11,64,13,14,15,16,17]

def test382 : PaidTree.Plan ledger 18 :=
  (.fork r37 10 3 (.endCut face126) (.endCut face127))

theorem node382 : Proves ledger selector382 :=
  PaidTree.accepted (P := test382) (by decide +kernel)

def selector383 : Fin 18 → Fin 73 := ![18,0,1,2,3,4,5,6,7,8,66,11,64,13,14,15,16,17]

theorem node383 : Proves ledger selector383 := by
  refine divide (g := {2,3,1}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 21) node380 (by decide +kernel)
  · exact take_child (i := 3) (t := 21) node381 (by decide +kernel)
  · exact take_child (i := 1) (t := 21) node382 (by decide +kernel)

def selector384 : Fin 18 → Fin 73 := ![31,0,1,2,3,4,5,6,7,8,9,11,64,13,14,15,16,17]

def test384 : PaidTree.Plan ledger 18 :=
  (.fork r26 12 10 (.fork r0 2 1 (.fork r37 12 3 (.endCut face123) (.endCut face70)) (.fork r37 12 3 (.endCut face123) (.endCut face24))) (.fork r15 3 0 (.fork r36 10 2 (.endCut face124) (.endCut face70)) (.proved selector383 node383)))

theorem node384 : Proves ledger selector384 :=
  PaidTree.accepted (P := test384) (by decide +kernel)

def selector385 : Fin 18 → Fin 73 := ![31,0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17]

theorem node385 : Proves ledger selector385 := by
  refine divide (g := {8,6,11,0,1,12}) (t := 64) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 64) node150 (by decide +kernel)
  · exact take_child (i := 6) (t := 64) node162 (by decide +kernel)
  · exact take_child (i := 11) (t := 64) node273 (by decide +kernel)
  · exact take_child (i := 0) (t := 64) node328 (by decide +kernel)
  · exact take_child (i := 1) (t := 64) node379 (by decide +kernel)
  · exact take_child (i := 12) (t := 64) node384 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint3022
