import QubitMeasurements.Seven.TenJoint162Ops01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint162
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector283 : Fin 19 → Fin 89 := ![21,66,58,2,3,4,5,6,65,74,54,11,12,13,14,15,16,17,18]

theorem node283 : Proves ledger selector283 := by
  refine divide (g := {7,3,4,10}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 34) node279 (by decide +kernel)
  · exact take_child (i := 3) (t := 34) node280 (by decide +kernel)
  · exact take_child (i := 4) (t := 34) node281 (by decide +kernel)
  · exact take_child (i := 10) (t := 34) node282 (by decide +kernel)

def selector284 : Fin 19 → Fin 89 := ![21,66,24,2,3,4,5,6,65,58,54,11,12,13,14,15,16,17,18]

def test284 : PaidTree.Plan ledger 19 :=
  (.fork r0 17 3 (.endCut face8) (.endCut face63))

theorem node284 : Proves ledger selector284 :=
  PaidTree.accepted (P := test284) (by decide +kernel)

def selector285 : Fin 19 → Fin 89 := ![21,66,24,2,3,4,5,6,65,74,54,11,12,13,14,15,16,17,18]

theorem node285 : Proves ledger selector285 := by
  refine divide (g := {4,7,3,2,9}) (t := 58) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 58) node276 (by decide +kernel)
  · exact take_child (i := 7) (t := 58) node277 (by decide +kernel)
  · exact take_child (i := 3) (t := 58) node278 (by decide +kernel)
  · exact take_child (i := 2) (t := 58) node283 (by decide +kernel)
  · exact take_child (i := 9) (t := 58) node284 (by decide +kernel)

def selector286 : Fin 19 → Fin 89 := ![39,66,24,2,3,4,5,6,65,74,54,11,12,13,14,15,16,17,18]

theorem node286 : Proves ledger selector286 := by
  refine divide (g := {3,7,4,0}) (t := 21) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 21) node273 (by decide +kernel)
  · exact take_child (i := 7) (t := 21) node274 (by decide +kernel)
  · exact take_child (i := 4) (t := 21) node275 (by decide +kernel)
  · exact take_child (i := 0) (t := 21) node285 (by decide +kernel)

def selector287 : Fin 19 → Fin 89 := ![54,66,24,2,58,4,5,6,65,74,10,11,12,13,14,15,16,17,18]

def test287 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node287 : Proves ledger selector287 :=
  PaidTree.accepted (P := test287) (by decide +kernel)

def selector288 : Fin 19 → Fin 89 := ![54,66,24,2,3,4,5,58,65,74,10,11,12,13,14,15,16,17,18]

def test288 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node288 : Proves ledger selector288 :=
  PaidTree.accepted (P := test288) (by decide +kernel)

def selector289 : Fin 19 → Fin 89 := ![54,66,24,58,3,4,5,6,65,74,10,11,12,13,14,15,16,17,18]

def test289 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node289 : Proves ledger selector289 :=
  PaidTree.accepted (P := test289) (by decide +kernel)

def selector290 : Fin 19 → Fin 89 := ![54,66,58,2,3,4,5,34,65,74,10,11,12,13,14,15,16,17,18]

def test290 : PaidTree.Plan ledger 19 :=
  (.endCut face64)

theorem node290 : Proves ledger selector290 :=
  PaidTree.accepted (P := test290) (by decide +kernel)

def selector291 : Fin 19 → Fin 89 := ![54,66,58,34,3,4,5,6,65,74,10,11,12,13,14,15,16,17,18]

def test291 : PaidTree.Plan ledger 19 :=
  (.endCut face5)

theorem node291 : Proves ledger selector291 :=
  PaidTree.accepted (P := test291) (by decide +kernel)

def selector292 : Fin 19 → Fin 89 := ![54,66,58,2,34,4,5,6,65,74,10,11,12,13,14,15,16,17,18]

def test292 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node292 : Proves ledger selector292 :=
  PaidTree.accepted (P := test292) (by decide +kernel)

def selector293 : Fin 19 → Fin 89 := ![34,66,58,2,3,4,5,6,65,74,10,11,12,13,14,15,16,17,18]

def test293 : PaidTree.Plan ledger 19 :=
  (.endCut face80)

theorem node293 : Proves ledger selector293 :=
  PaidTree.accepted (P := test293) (by decide +kernel)

def selector294 : Fin 19 → Fin 89 := ![54,66,58,2,3,4,5,6,65,74,10,11,12,13,14,15,16,17,18]

theorem node294 : Proves ledger selector294 := by
  refine divide (g := {7,3,4,0}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 34) node290 (by decide +kernel)
  · exact take_child (i := 3) (t := 34) node291 (by decide +kernel)
  · exact take_child (i := 4) (t := 34) node292 (by decide +kernel)
  · exact take_child (i := 0) (t := 34) node293 (by decide +kernel)

def selector295 : Fin 19 → Fin 89 := ![54,66,24,2,3,4,5,6,65,58,10,11,12,13,14,15,16,17,18]

def test295 : PaidTree.Plan ledger 19 :=
  (.fork r0 17 3 (.endCut face8) (.endCut face28))

theorem node295 : Proves ledger selector295 :=
  PaidTree.accepted (P := test295) (by decide +kernel)

def selector296 : Fin 19 → Fin 89 := ![54,66,24,2,3,4,5,6,65,74,10,11,12,13,14,15,16,17,18]

theorem node296 : Proves ledger selector296 := by
  refine divide (g := {4,7,3,2,9}) (t := 58) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 58) node287 (by decide +kernel)
  · exact take_child (i := 7) (t := 58) node288 (by decide +kernel)
  · exact take_child (i := 3) (t := 58) node289 (by decide +kernel)
  · exact take_child (i := 2) (t := 58) node294 (by decide +kernel)
  · exact take_child (i := 9) (t := 58) node295 (by decide +kernel)

def selector297 : Fin 19 → Fin 89 := ![39,74,20,2,3,4,5,59,65,9,24,11,12,13,14,15,16,17,18]

def test297 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node297 : Proves ledger selector297 :=
  PaidTree.accepted (P := test297) (by decide +kernel)

def selector298 : Fin 19 → Fin 89 := ![39,74,20,52,3,4,59,6,65,9,24,11,12,13,14,15,16,17,18]

def test298 : PaidTree.Plan ledger 19 :=
  (.endCut face29)

theorem node298 : Proves ledger selector298 :=
  PaidTree.accepted (P := test298) (by decide +kernel)

def selector299 : Fin 19 → Fin 89 := ![52,74,20,2,3,4,59,6,65,9,24,11,12,13,14,15,16,17,18]

def test299 : PaidTree.Plan ledger 19 :=
  (.endCut face81)

theorem node299 : Proves ledger selector299 :=
  PaidTree.accepted (P := test299) (by decide +kernel)

def selector300 : Fin 19 → Fin 89 := ![39,74,20,2,52,4,59,6,65,9,24,11,12,13,14,15,16,17,18]

def test300 : PaidTree.Plan ledger 19 :=
  (.endCut face25)

theorem node300 : Proves ledger selector300 :=
  PaidTree.accepted (P := test300) (by decide +kernel)

def selector301 : Fin 19 → Fin 89 := ![39,74,20,2,3,4,59,6,65,9,24,11,12,13,14,15,16,17,18]

theorem node301 : Proves ledger selector301 := by
  refine divide (g := {3,0,4}) (t := 52) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 52) node298 (by decide +kernel)
  · exact take_child (i := 0) (t := 52) node299 (by decide +kernel)
  · exact take_child (i := 4) (t := 52) node300 (by decide +kernel)

def selector302 : Fin 19 → Fin 89 := ![39,74,20,2,59,4,5,6,65,9,24,11,12,13,14,15,16,17,18]

def test302 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node302 : Proves ledger selector302 :=
  PaidTree.accepted (P := test302) (by decide +kernel)

def selector303 : Fin 19 → Fin 89 := ![39,74,20,59,3,4,5,6,65,9,24,11,12,13,14,15,16,17,18]

def test303 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node303 : Proves ledger selector303 :=
  PaidTree.accepted (P := test303) (by decide +kernel)

def selector304 : Fin 19 → Fin 89 := ![39,74,20,2,3,4,78,6,65,9,59,11,12,13,14,15,16,17,18]

def test304 : PaidTree.Plan ledger 19 :=
  (.endCut face82)

theorem node304 : Proves ledger selector304 :=
  PaidTree.accepted (P := test304) (by decide +kernel)

def selector305 : Fin 19 → Fin 89 := ![39,74,20,78,3,4,5,6,65,9,59,11,12,13,14,15,16,17,18]

def test305 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node305 : Proves ledger selector305 :=
  PaidTree.accepted (P := test305) (by decide +kernel)

def selector306 : Fin 19 → Fin 89 := ![39,74,20,2,78,4,5,6,65,9,59,11,12,13,14,15,16,17,18]

def test306 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node306 : Proves ledger selector306 :=
  PaidTree.accepted (P := test306) (by decide +kernel)

def selector307 : Fin 19 → Fin 89 := ![39,74,20,2,3,4,5,78,65,9,59,11,12,13,14,15,16,17,18]

def test307 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node307 : Proves ledger selector307 :=
  PaidTree.accepted (P := test307) (by decide +kernel)

def selector308 : Fin 19 → Fin 89 := ![39,78,20,2,3,4,5,6,65,9,59,11,12,13,14,15,16,17,18]

def test308 : PaidTree.Plan ledger 19 :=
  (.endCut face83)

theorem node308 : Proves ledger selector308 :=
  PaidTree.accepted (P := test308) (by decide +kernel)

def selector309 : Fin 19 → Fin 89 := ![39,74,20,2,3,4,5,6,65,9,59,11,12,13,14,15,16,17,18]

theorem node309 : Proves ledger selector309 := by
  refine divide (g := {6,3,4,7,1}) (t := 78) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 78) node304 (by decide +kernel)
  · exact take_child (i := 3) (t := 78) node305 (by decide +kernel)
  · exact take_child (i := 4) (t := 78) node306 (by decide +kernel)
  · exact take_child (i := 7) (t := 78) node307 (by decide +kernel)
  · exact take_child (i := 1) (t := 78) node308 (by decide +kernel)

def selector310 : Fin 19 → Fin 89 := ![39,59,20,2,3,4,5,6,65,9,24,11,12,13,14,15,16,17,18]

def test310 : PaidTree.Plan ledger 19 :=
  (.endCut face84)

theorem node310 : Proves ledger selector310 :=
  PaidTree.accepted (P := test310) (by decide +kernel)

def selector311 : Fin 19 → Fin 89 := ![39,74,20,2,3,4,5,6,65,9,24,11,12,13,14,15,16,17,18]

theorem node311 : Proves ledger selector311 := by
  refine divide (g := {7,6,4,3,10,1}) (t := 59) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 59) node297 (by decide +kernel)
  · exact take_child (i := 6) (t := 59) node301 (by decide +kernel)
  · exact take_child (i := 4) (t := 59) node302 (by decide +kernel)
  · exact take_child (i := 3) (t := 59) node303 (by decide +kernel)
  · exact take_child (i := 10) (t := 59) node309 (by decide +kernel)
  · exact take_child (i := 1) (t := 59) node310 (by decide +kernel)

def selector312 : Fin 19 → Fin 89 := ![39,74,24,2,58,4,5,6,65,79,54,11,12,13,14,15,16,17,18]

def test312 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node312 : Proves ledger selector312 :=
  PaidTree.accepted (P := test312) (by decide +kernel)

def selector313 : Fin 19 → Fin 89 := ![39,74,24,2,3,4,5,58,65,79,54,11,12,13,14,15,16,17,18]

def test313 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node313 : Proves ledger selector313 :=
  PaidTree.accepted (P := test313) (by decide +kernel)

def selector314 : Fin 19 → Fin 89 := ![39,74,24,58,3,4,5,6,65,79,54,11,12,13,14,15,16,17,18]

def test314 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node314 : Proves ledger selector314 :=
  PaidTree.accepted (P := test314) (by decide +kernel)

def selector315 : Fin 19 → Fin 89 := ![39,74,58,2,3,4,78,76,65,79,54,11,12,13,14,15,16,17,18]

def test315 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node315 : Proves ledger selector315 :=
  PaidTree.accepted (P := test315) (by decide +kernel)

def selector316 : Fin 19 → Fin 89 := ![39,74,58,76,3,4,78,6,65,79,54,11,12,13,14,15,16,17,18]

def test316 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node316 : Proves ledger selector316 :=
  PaidTree.accepted (P := test316) (by decide +kernel)

def selector317 : Fin 19 → Fin 89 := ![39,74,58,2,76,4,78,6,65,79,54,11,12,13,14,15,16,17,18]

def test317 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node317 : Proves ledger selector317 :=
  PaidTree.accepted (P := test317) (by decide +kernel)

def selector318 : Fin 19 → Fin 89 := ![39,74,58,2,3,4,78,6,65,79,76,11,12,13,14,15,16,17,18]

def test318 : PaidTree.Plan ledger 19 :=
  (.endCut face82)

theorem node318 : Proves ledger selector318 :=
  PaidTree.accepted (P := test318) (by decide +kernel)

def selector319 : Fin 19 → Fin 89 := ![76,74,58,2,3,4,78,6,65,79,54,11,12,13,14,15,16,17,18]

def test319 : PaidTree.Plan ledger 19 :=
  (.endCut face85)

theorem node319 : Proves ledger selector319 :=
  PaidTree.accepted (P := test319) (by decide +kernel)

def selector320 : Fin 19 → Fin 89 := ![39,76,58,2,3,4,78,6,65,79,54,11,12,13,14,15,16,17,18]

def test320 : PaidTree.Plan ledger 19 :=
  (.endCut face87)

theorem node320 : Proves ledger selector320 :=
  PaidTree.accepted (P := test320) (by decide +kernel)

def selector321 : Fin 19 → Fin 89 := ![39,74,58,2,3,4,78,6,65,79,54,11,12,13,14,15,16,17,18]

theorem node321 : Proves ledger selector321 := by
  refine divide (g := {7,3,4,10,0,1}) (t := 76) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 76) node315 (by decide +kernel)
  · exact take_child (i := 3) (t := 76) node316 (by decide +kernel)
  · exact take_child (i := 4) (t := 76) node317 (by decide +kernel)
  · exact take_child (i := 10) (t := 76) node318 (by decide +kernel)
  · exact take_child (i := 0) (t := 76) node319 (by decide +kernel)
  · exact take_child (i := 1) (t := 76) node320 (by decide +kernel)

def selector322 : Fin 19 → Fin 89 := ![39,74,58,78,3,4,5,6,65,79,54,11,12,13,14,15,16,17,18]

def test322 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node322 : Proves ledger selector322 :=
  PaidTree.accepted (P := test322) (by decide +kernel)

def selector323 : Fin 19 → Fin 89 := ![39,74,58,2,78,4,5,6,65,79,54,11,12,13,14,15,16,17,18]

def test323 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node323 : Proves ledger selector323 :=
  PaidTree.accepted (P := test323) (by decide +kernel)

def selector324 : Fin 19 → Fin 89 := ![39,74,58,2,3,4,5,78,65,79,54,11,12,13,14,15,16,17,18]

def test324 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node324 : Proves ledger selector324 :=
  PaidTree.accepted (P := test324) (by decide +kernel)

def selector325 : Fin 19 → Fin 89 := ![39,78,58,2,3,4,5,6,65,79,54,11,12,13,14,15,16,17,18]

def test325 : PaidTree.Plan ledger 19 :=
  (.endCut face87)

theorem node325 : Proves ledger selector325 :=
  PaidTree.accepted (P := test325) (by decide +kernel)

def selector326 : Fin 19 → Fin 89 := ![39,74,58,2,3,4,5,6,65,79,54,11,12,13,14,15,16,17,18]

theorem node326 : Proves ledger selector326 := by
  refine divide (g := {6,3,4,7,1}) (t := 78) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 78) node321 (by decide +kernel)
  · exact take_child (i := 3) (t := 78) node322 (by decide +kernel)
  · exact take_child (i := 4) (t := 78) node323 (by decide +kernel)
  · exact take_child (i := 7) (t := 78) node324 (by decide +kernel)
  · exact take_child (i := 1) (t := 78) node325 (by decide +kernel)

def selector327 : Fin 19 → Fin 89 := ![39,58,24,2,3,4,5,6,65,79,54,11,12,13,14,15,16,17,18]

def test327 : PaidTree.Plan ledger 19 :=
  (.endCut face87)

theorem node327 : Proves ledger selector327 :=
  PaidTree.accepted (P := test327) (by decide +kernel)

def selector328 : Fin 19 → Fin 89 := ![39,74,24,2,3,4,5,6,65,79,54,11,12,13,14,15,16,17,18]

theorem node328 : Proves ledger selector328 := by
  refine divide (g := {4,7,3,2,1}) (t := 58) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 58) node312 (by decide +kernel)
  · exact take_child (i := 7) (t := 58) node313 (by decide +kernel)
  · exact take_child (i := 3) (t := 58) node314 (by decide +kernel)
  · exact take_child (i := 2) (t := 58) node326 (by decide +kernel)
  · exact take_child (i := 1) (t := 58) node327 (by decide +kernel)

def selector329 : Fin 19 → Fin 89 := ![39,74,79,34,3,4,5,6,65,9,54,11,12,13,14,15,16,17,18]

def test329 : PaidTree.Plan ledger 19 :=
  (.endCut face29)

theorem node329 : Proves ledger selector329 :=
  PaidTree.accepted (P := test329) (by decide +kernel)

def selector330 : Fin 19 → Fin 89 := ![39,74,79,2,34,4,5,6,65,9,54,11,12,13,14,15,16,17,18]

def test330 : PaidTree.Plan ledger 19 :=
  (.endCut face25)

theorem node330 : Proves ledger selector330 :=
  PaidTree.accepted (P := test330) (by decide +kernel)

def selector331 : Fin 19 → Fin 89 := ![39,74,79,2,3,4,5,34,65,9,54,11,12,13,14,15,16,17,18]

def test331 : PaidTree.Plan ledger 19 :=
  (.endCut face107)

theorem node331 : Proves ledger selector331 :=
  PaidTree.accepted (P := test331) (by decide +kernel)

def selector332 : Fin 19 → Fin 89 := ![39,74,79,52,3,4,5,6,65,9,59,11,12,13,14,15,16,17,18]

def test332 : PaidTree.Plan ledger 19 :=
  (.endCut face29)

theorem node332 : Proves ledger selector332 :=
  PaidTree.accepted (P := test332) (by decide +kernel)

def selector333 : Fin 19 → Fin 89 := ![52,74,79,2,3,4,5,6,65,9,59,11,12,13,14,15,16,17,18]

def test333 : PaidTree.Plan ledger 19 :=
  (.endCut face89)

theorem node333 : Proves ledger selector333 :=
  PaidTree.accepted (P := test333) (by decide +kernel)

def selector334 : Fin 19 → Fin 89 := ![39,74,79,2,52,4,5,6,65,9,59,11,12,13,14,15,16,17,18]

def test334 : PaidTree.Plan ledger 19 :=
  (.endCut face25)

theorem node334 : Proves ledger selector334 :=
  PaidTree.accepted (P := test334) (by decide +kernel)

def selector335 : Fin 19 → Fin 89 := ![39,74,79,2,3,4,5,6,65,9,59,11,12,13,14,15,16,17,18]

theorem node335 : Proves ledger selector335 := by
  refine divide (g := {3,0,4}) (t := 52) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 52) node332 (by decide +kernel)
  · exact take_child (i := 0) (t := 52) node333 (by decide +kernel)
  · exact take_child (i := 4) (t := 52) node334 (by decide +kernel)

def selector336 : Fin 19 → Fin 89 := ![39,74,79,2,3,4,5,6,65,9,34,11,12,13,14,15,16,17,18]

def test336 : PaidTree.Plan ledger 19 :=
  (.fork r33 10 1 (.proved selector335 node335) (.endCut face84))

theorem node336 : Proves ledger selector336 :=
  PaidTree.accepted (P := test336) (by decide +kernel)

def selector337 : Fin 19 → Fin 89 := ![39,74,79,2,3,4,5,6,65,9,54,11,12,13,14,15,16,17,18]

theorem node337 : Proves ledger selector337 := by
  refine divide (g := {3,4,7,10}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 34) node329 (by decide +kernel)
  · exact take_child (i := 4) (t := 34) node330 (by decide +kernel)
  · exact take_child (i := 7) (t := 34) node331 (by decide +kernel)
  · exact take_child (i := 10) (t := 34) node336 (by decide +kernel)

def selector338 : Fin 19 → Fin 89 := ![54,74,24,2,3,4,5,77,65,64,10,11,12,13,14,15,16,17,18]

def test338 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node338 : Proves ledger selector338 :=
  PaidTree.accepted (P := test338) (by decide +kernel)

def selector339 : Fin 19 → Fin 89 := ![54,74,24,77,3,4,5,6,65,64,10,11,12,13,14,15,16,17,18]

def test339 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node339 : Proves ledger selector339 :=
  PaidTree.accepted (P := test339) (by decide +kernel)

def selector340 : Fin 19 → Fin 89 := ![54,74,24,2,77,4,5,6,65,64,10,11,12,13,14,15,16,17,18]

def test340 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node340 : Proves ledger selector340 :=
  PaidTree.accepted (P := test340) (by decide +kernel)

def selector341 : Fin 19 → Fin 89 := ![54,74,24,2,3,4,77,34,65,64,10,11,12,13,14,15,16,17,18]

def test341 : PaidTree.Plan ledger 19 :=
  (.endCut face107)

theorem node341 : Proves ledger selector341 :=
  PaidTree.accepted (P := test341) (by decide +kernel)

def selector342 : Fin 19 → Fin 89 := ![54,74,24,34,3,4,77,6,65,64,10,11,12,13,14,15,16,17,18]

def test342 : PaidTree.Plan ledger 19 :=
  (.endCut face29)

theorem node342 : Proves ledger selector342 :=
  PaidTree.accepted (P := test342) (by decide +kernel)

def selector343 : Fin 19 → Fin 89 := ![34,74,24,2,3,4,77,6,65,64,10,11,12,13,14,15,16,17,18]

def test343 : PaidTree.Plan ledger 19 :=
  (.endCut face90)

theorem node343 : Proves ledger selector343 :=
  PaidTree.accepted (P := test343) (by decide +kernel)

def selector344 : Fin 19 → Fin 89 := ![54,74,24,2,34,4,77,6,65,64,10,11,12,13,14,15,16,17,18]

def test344 : PaidTree.Plan ledger 19 :=
  (.endCut face91)

theorem node344 : Proves ledger selector344 :=
  PaidTree.accepted (P := test344) (by decide +kernel)

def selector345 : Fin 19 → Fin 89 := ![54,74,24,2,3,4,77,6,65,64,10,11,12,13,14,15,16,17,18]

theorem node345 : Proves ledger selector345 := by
  refine divide (g := {7,3,0,4}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 34) node341 (by decide +kernel)
  · exact take_child (i := 3) (t := 34) node342 (by decide +kernel)
  · exact take_child (i := 0) (t := 34) node343 (by decide +kernel)
  · exact take_child (i := 4) (t := 34) node344 (by decide +kernel)

def selector346 : Fin 19 → Fin 89 := ![77,74,24,2,3,4,78,6,65,64,10,11,12,13,14,15,16,17,18]

def test346 : PaidTree.Plan ledger 19 :=
  (.endCut face90)

theorem node346 : Proves ledger selector346 :=
  PaidTree.accepted (P := test346) (by decide +kernel)

def selector347 : Fin 19 → Fin 89 := ![77,74,24,78,3,4,5,6,65,64,10,11,12,13,14,15,16,17,18]

def test347 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node347 : Proves ledger selector347 :=
  PaidTree.accepted (P := test347) (by decide +kernel)

def selector348 : Fin 19 → Fin 89 := ![77,74,24,2,78,4,5,6,65,64,10,11,12,13,14,15,16,17,18]

def test348 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node348 : Proves ledger selector348 :=
  PaidTree.accepted (P := test348) (by decide +kernel)

def selector349 : Fin 19 → Fin 89 := ![77,74,24,2,3,4,5,78,65,64,10,11,12,13,14,15,16,17,18]

def test349 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node349 : Proves ledger selector349 :=
  PaidTree.accepted (P := test349) (by decide +kernel)

def selector350 : Fin 19 → Fin 89 := ![77,78,24,2,3,4,5,6,65,64,10,11,12,13,14,15,16,17,18]

def test350 : PaidTree.Plan ledger 19 :=
  (.endCut face92)

theorem node350 : Proves ledger selector350 :=
  PaidTree.accepted (P := test350) (by decide +kernel)

def selector351 : Fin 19 → Fin 89 := ![77,74,24,2,3,4,5,6,65,64,10,11,12,13,14,15,16,17,18]

theorem node351 : Proves ledger selector351 := by
  refine divide (g := {6,3,4,7,1}) (t := 78) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 78) node346 (by decide +kernel)
  · exact take_child (i := 3) (t := 78) node347 (by decide +kernel)
  · exact take_child (i := 4) (t := 78) node348 (by decide +kernel)
  · exact take_child (i := 7) (t := 78) node349 (by decide +kernel)
  · exact take_child (i := 1) (t := 78) node350 (by decide +kernel)

def selector352 : Fin 19 → Fin 89 := ![54,77,24,2,3,4,5,6,65,64,10,11,12,13,14,15,16,17,18]

def test352 : PaidTree.Plan ledger 19 :=
  (.endCut face92)

theorem node352 : Proves ledger selector352 :=
  PaidTree.accepted (P := test352) (by decide +kernel)

def selector353 : Fin 19 → Fin 89 := ![54,74,24,2,3,4,5,6,65,64,10,11,12,13,14,15,16,17,18]

theorem node353 : Proves ledger selector353 := by
  refine divide (g := {7,3,4,6,0,1}) (t := 77) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 77) node338 (by decide +kernel)
  · exact take_child (i := 3) (t := 77) node339 (by decide +kernel)
  · exact take_child (i := 4) (t := 77) node340 (by decide +kernel)
  · exact take_child (i := 6) (t := 77) node345 (by decide +kernel)
  · exact take_child (i := 0) (t := 77) node351 (by decide +kernel)
  · exact take_child (i := 1) (t := 77) node352 (by decide +kernel)

def selector354 : Fin 19 → Fin 89 := ![64,74,24,2,3,4,78,6,65,79,10,11,12,13,14,15,16,17,18]

def test354 : PaidTree.Plan ledger 19 :=
  (.endCut face90)

theorem node354 : Proves ledger selector354 :=
  PaidTree.accepted (P := test354) (by decide +kernel)

def selector355 : Fin 19 → Fin 89 := ![64,74,24,78,3,4,5,6,65,79,10,11,12,13,14,15,16,17,18]

def test355 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node355 : Proves ledger selector355 :=
  PaidTree.accepted (P := test355) (by decide +kernel)

def selector356 : Fin 19 → Fin 89 := ![64,74,24,2,78,4,5,6,65,79,10,11,12,13,14,15,16,17,18]

def test356 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node356 : Proves ledger selector356 :=
  PaidTree.accepted (P := test356) (by decide +kernel)

def selector357 : Fin 19 → Fin 89 := ![64,74,24,2,3,4,5,78,65,79,10,11,12,13,14,15,16,17,18]

def test357 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node357 : Proves ledger selector357 :=
  PaidTree.accepted (P := test357) (by decide +kernel)

def selector358 : Fin 19 → Fin 89 := ![64,78,24,2,3,4,5,6,65,79,10,11,12,13,14,15,16,17,18]

def test358 : PaidTree.Plan ledger 19 :=
  (.endCut face92)

theorem node358 : Proves ledger selector358 :=
  PaidTree.accepted (P := test358) (by decide +kernel)

def selector359 : Fin 19 → Fin 89 := ![64,74,24,2,3,4,5,6,65,79,10,11,12,13,14,15,16,17,18]

theorem node359 : Proves ledger selector359 := by
  refine divide (g := {6,3,4,7,1}) (t := 78) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 78) node354 (by decide +kernel)
  · exact take_child (i := 3) (t := 78) node355 (by decide +kernel)
  · exact take_child (i := 4) (t := 78) node356 (by decide +kernel)
  · exact take_child (i := 7) (t := 78) node357 (by decide +kernel)
  · exact take_child (i := 1) (t := 78) node358 (by decide +kernel)

def selector360 : Fin 19 → Fin 89 := ![66,0,20,2,3,4,58,6,65,56,81,11,12,13,14,15,16,17,18]

def test360 : PaidTree.Plan ledger 19 :=
  (.endCut face98)

theorem node360 : Proves ledger selector360 :=
  PaidTree.accepted (P := test360) (by decide +kernel)

def selector361 : Fin 19 → Fin 89 := ![66,0,20,2,58,4,5,6,65,56,81,11,12,13,14,15,16,17,18]

def test361 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node361 : Proves ledger selector361 :=
  PaidTree.accepted (P := test361) (by decide +kernel)

def selector362 : Fin 19 → Fin 89 := ![66,0,20,2,3,4,5,58,65,56,81,11,12,13,14,15,16,17,18]

def test362 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node362 : Proves ledger selector362 :=
  PaidTree.accepted (P := test362) (by decide +kernel)

def selector363 : Fin 19 → Fin 89 := ![66,0,20,58,3,4,5,6,65,56,81,11,12,13,14,15,16,17,18]

def test363 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node363 : Proves ledger selector363 :=
  PaidTree.accepted (P := test363) (by decide +kernel)

def selector364 : Fin 19 → Fin 89 := ![66,58,20,2,3,4,5,6,65,56,81,11,12,13,14,15,16,17,18]

def test364 : PaidTree.Plan ledger 19 :=
  (.fork r23 7 0 (.endCut face58) (.fork r37 10 0 (.endCut face101) (.endCut face96)))

theorem node364 : Proves ledger selector364 :=
  PaidTree.accepted (P := test364) (by decide +kernel)

def selector365 : Fin 19 → Fin 89 := ![66,0,20,2,61,4,5,6,65,56,58,11,12,13,14,15,16,17,18]

def test365 : PaidTree.Plan ledger 19 :=
  (.endCut face22)

theorem node365 : Proves ledger selector365 :=
  PaidTree.accepted (P := test365) (by decide +kernel)

def selector366 : Fin 19 → Fin 89 := ![66,0,20,2,3,4,5,61,65,56,58,11,12,13,14,15,16,17,18]

def test366 : PaidTree.Plan ledger 19 :=
  (.endCut face72)

theorem node366 : Proves ledger selector366 :=
  PaidTree.accepted (P := test366) (by decide +kernel)

def selector367 : Fin 19 → Fin 89 := ![66,0,20,61,3,4,5,6,65,56,58,11,12,13,14,15,16,17,18]

def test367 : PaidTree.Plan ledger 19 :=
  (.endCut face73)

theorem node367 : Proves ledger selector367 :=
  PaidTree.accepted (P := test367) (by decide +kernel)

def selector368 : Fin 19 → Fin 89 := ![66,0,61,2,3,4,5,6,65,56,58,11,12,13,14,15,16,17,18]

def test368 : PaidTree.Plan ledger 19 :=
  (.endCut face99)

theorem node368 : Proves ledger selector368 :=
  PaidTree.accepted (P := test368) (by decide +kernel)

def selector369 : Fin 19 → Fin 89 := ![66,0,20,2,3,4,5,6,65,56,58,11,12,13,14,15,16,17,18]

theorem node369 : Proves ledger selector369 := by
  refine divide (g := {4,7,3,2}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 61) node365 (by decide +kernel)
  · exact take_child (i := 7) (t := 61) node366 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node367 (by decide +kernel)
  · exact take_child (i := 2) (t := 61) node368 (by decide +kernel)

def selector370 : Fin 19 → Fin 89 := ![66,0,20,2,3,4,5,6,65,56,81,11,12,13,14,15,16,17,18]

theorem node370 : Proves ledger selector370 := by
  refine divide (g := {6,4,7,3,1,10}) (t := 58) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 58) node360 (by decide +kernel)
  · exact take_child (i := 4) (t := 58) node361 (by decide +kernel)
  · exact take_child (i := 7) (t := 58) node362 (by decide +kernel)
  · exact take_child (i := 3) (t := 58) node363 (by decide +kernel)
  · exact take_child (i := 1) (t := 58) node364 (by decide +kernel)
  · exact take_child (i := 10) (t := 58) node369 (by decide +kernel)

def selector371 : Fin 19 → Fin 89 := ![66,0,20,2,3,4,58,6,65,81,24,11,12,13,14,15,16,17,18]

def test371 : PaidTree.Plan ledger 19 :=
  (.endCut face98)

theorem node371 : Proves ledger selector371 :=
  PaidTree.accepted (P := test371) (by decide +kernel)

def selector372 : Fin 19 → Fin 89 := ![66,0,20,2,58,4,5,6,65,81,24,11,12,13,14,15,16,17,18]

def test372 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node372 : Proves ledger selector372 :=
  PaidTree.accepted (P := test372) (by decide +kernel)

def selector373 : Fin 19 → Fin 89 := ![66,0,20,2,3,4,5,58,65,81,24,11,12,13,14,15,16,17,18]

def test373 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node373 : Proves ledger selector373 :=
  PaidTree.accepted (P := test373) (by decide +kernel)

def selector374 : Fin 19 → Fin 89 := ![66,0,20,58,3,4,5,6,65,81,24,11,12,13,14,15,16,17,18]

def test374 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node374 : Proves ledger selector374 :=
  PaidTree.accepted (P := test374) (by decide +kernel)

def selector375 : Fin 19 → Fin 89 := ![70,58,20,2,61,4,5,6,65,82,24,11,12,13,14,15,16,17,18]

def test375 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node375 : Proves ledger selector375 :=
  PaidTree.accepted (P := test375) (by decide +kernel)

def selector376 : Fin 19 → Fin 89 := ![70,58,20,2,3,4,5,61,65,82,24,11,12,13,14,15,16,17,18]

def test376 : PaidTree.Plan ledger 19 :=
  (.endCut face64)

theorem node376 : Proves ledger selector376 :=
  PaidTree.accepted (P := test376) (by decide +kernel)

def selector377 : Fin 19 → Fin 89 := ![70,58,20,61,3,4,5,6,65,82,24,11,12,13,14,15,16,17,18]

def test377 : PaidTree.Plan ledger 19 :=
  (.endCut face63)

theorem node377 : Proves ledger selector377 :=
  PaidTree.accepted (P := test377) (by decide +kernel)

def selector378 : Fin 19 → Fin 89 := ![70,58,61,2,3,4,5,6,65,82,24,11,12,13,14,15,16,17,18]

def test378 : PaidTree.Plan ledger 19 :=
  (.endCut face97)

theorem node378 : Proves ledger selector378 :=
  PaidTree.accepted (P := test378) (by decide +kernel)

def selector379 : Fin 19 → Fin 89 := ![70,58,20,2,3,4,5,6,65,82,24,11,12,13,14,15,16,17,18]

theorem node379 : Proves ledger selector379 := by
  refine divide (g := {4,7,3,2}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 61) node375 (by decide +kernel)
  · exact take_child (i := 7) (t := 61) node376 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node377 (by decide +kernel)
  · exact take_child (i := 2) (t := 61) node378 (by decide +kernel)

def selector380 : Fin 19 → Fin 89 := ![66,58,20,2,3,4,5,6,65,81,24,11,12,13,14,15,16,17,18]

def test380 : PaidTree.Plan ledger 19 :=
  (.fork r23 7 0 (.endCut face64) (.fork r37 9 0 (.proved selector379 node379) (.endCut face87)))

theorem node380 : Proves ledger selector380 :=
  PaidTree.accepted (P := test380) (by decide +kernel)

def selector381 : Fin 19 → Fin 89 := ![66,0,20,2,61,4,5,6,65,58,24,11,12,13,14,15,16,17,18]

def test381 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node381 : Proves ledger selector381 :=
  PaidTree.accepted (P := test381) (by decide +kernel)

def selector382 : Fin 19 → Fin 89 := ![66,0,20,2,3,4,5,61,65,58,24,11,12,13,14,15,16,17,18]

def test382 : PaidTree.Plan ledger 19 :=
  (.endCut face64)

theorem node382 : Proves ledger selector382 :=
  PaidTree.accepted (P := test382) (by decide +kernel)

def selector383 : Fin 19 → Fin 89 := ![66,0,20,61,3,4,5,6,65,58,24,11,12,13,14,15,16,17,18]

def test383 : PaidTree.Plan ledger 19 :=
  (.endCut face63)

theorem node383 : Proves ledger selector383 :=
  PaidTree.accepted (P := test383) (by decide +kernel)

def selector384 : Fin 19 → Fin 89 := ![66,0,61,2,3,4,5,6,65,58,24,11,12,13,14,15,16,17,18]

def test384 : PaidTree.Plan ledger 19 :=
  (.fork r0 17 3 (.endCut face8) (.endCut face63))

theorem node384 : Proves ledger selector384 :=
  PaidTree.accepted (P := test384) (by decide +kernel)

def selector385 : Fin 19 → Fin 89 := ![66,0,20,2,3,4,5,6,65,58,24,11,12,13,14,15,16,17,18]

theorem node385 : Proves ledger selector385 := by
  refine divide (g := {4,7,3,2}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 61) node381 (by decide +kernel)
  · exact take_child (i := 7) (t := 61) node382 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node383 (by decide +kernel)
  · exact take_child (i := 2) (t := 61) node384 (by decide +kernel)

def selector386 : Fin 19 → Fin 89 := ![66,0,20,2,3,4,5,6,65,81,24,11,12,13,14,15,16,17,18]

theorem node386 : Proves ledger selector386 := by
  refine divide (g := {6,4,7,3,1,9}) (t := 58) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 58) node371 (by decide +kernel)
  · exact take_child (i := 4) (t := 58) node372 (by decide +kernel)
  · exact take_child (i := 7) (t := 58) node373 (by decide +kernel)
  · exact take_child (i := 3) (t := 58) node374 (by decide +kernel)
  · exact take_child (i := 1) (t := 58) node380 (by decide +kernel)
  · exact take_child (i := 9) (t := 58) node385 (by decide +kernel)

def selector387 : Fin 19 → Fin 89 := ![66,0,24,2,3,4,5,58,65,81,10,11,12,13,14,15,16,17,18]

def test387 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node387 : Proves ledger selector387 :=
  PaidTree.accepted (P := test387) (by decide +kernel)

def selector388 : Fin 19 → Fin 89 := ![66,0,24,58,3,4,5,6,65,81,10,11,12,13,14,15,16,17,18]

def test388 : PaidTree.Plan ledger 19 :=
  (.endCut face28)

theorem node388 : Proves ledger selector388 :=
  PaidTree.accepted (P := test388) (by decide +kernel)

def selector389 : Fin 19 → Fin 89 := ![66,0,24,2,3,4,58,6,65,81,10,11,12,13,14,15,16,17,18]

def test389 : PaidTree.Plan ledger 19 :=
  (.endCut face98)

theorem node389 : Proves ledger selector389 :=
  PaidTree.accepted (P := test389) (by decide +kernel)

def selector390 : Fin 19 → Fin 89 := ![66,0,24,2,58,4,5,6,65,81,10,11,12,13,14,15,16,17,18]

def test390 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node390 : Proves ledger selector390 :=
  PaidTree.accepted (P := test390) (by decide +kernel)

def selector391 : Fin 19 → Fin 89 := ![66,0,24,2,3,4,5,6,65,58,10,11,12,13,14,15,16,17,18]

def test391 : PaidTree.Plan ledger 19 :=
  (.fork r0 17 3 (.endCut face8) (.endCut face28))

theorem node391 : Proves ledger selector391 :=
  PaidTree.accepted (P := test391) (by decide +kernel)

def selector392 : Fin 19 → Fin 89 := ![70,58,24,2,3,4,34,6,65,82,10,11,12,13,14,15,16,17,18]

def test392 : PaidTree.Plan ledger 19 :=
  (.endCut face62)

theorem node392 : Proves ledger selector392 :=
  PaidTree.accepted (P := test392) (by decide +kernel)

def selector393 : Fin 19 → Fin 89 := ![70,58,24,2,3,4,5,34,65,82,10,11,12,13,14,15,16,17,18]

def test393 : PaidTree.Plan ledger 19 :=
  (.endCut face64)

theorem node393 : Proves ledger selector393 :=
  PaidTree.accepted (P := test393) (by decide +kernel)

def selector394 : Fin 19 → Fin 89 := ![70,58,24,34,3,4,5,6,65,82,10,11,12,13,14,15,16,17,18]

def test394 : PaidTree.Plan ledger 19 :=
  (.endCut face63)

theorem node394 : Proves ledger selector394 :=
  PaidTree.accepted (P := test394) (by decide +kernel)

def selector395 : Fin 19 → Fin 89 := ![70,58,34,2,3,4,5,6,65,82,10,11,12,13,14,15,16,17,18]

def test395 : PaidTree.Plan ledger 19 :=
  (.fork r39 10 9 (.endCut face79) (.endCut face80))

theorem node395 : Proves ledger selector395 :=
  PaidTree.accepted (P := test395) (by decide +kernel)

def selector396 : Fin 19 → Fin 89 := ![70,58,24,2,34,4,5,6,65,82,10,11,12,13,14,15,16,17,18]

def test396 : PaidTree.Plan ledger 19 :=
  (.endCut face61)

theorem node396 : Proves ledger selector396 :=
  PaidTree.accepted (P := test396) (by decide +kernel)

def selector397 : Fin 19 → Fin 89 := ![70,58,24,2,3,4,5,6,65,82,10,11,12,13,14,15,16,17,18]

theorem node397 : Proves ledger selector397 := by
  refine divide (g := {6,7,3,2,4}) (t := 34) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 34) node392 (by decide +kernel)
  · exact take_child (i := 7) (t := 34) node393 (by decide +kernel)
  · exact take_child (i := 3) (t := 34) node394 (by decide +kernel)
  · exact take_child (i := 2) (t := 34) node395 (by decide +kernel)
  · exact take_child (i := 4) (t := 34) node396 (by decide +kernel)

def selector398 : Fin 19 → Fin 89 := ![66,58,24,2,3,4,5,6,65,81,10,11,12,13,14,15,16,17,18]

def test398 : PaidTree.Plan ledger 19 :=
  (.fork r23 7 0 (.endCut face64) (.fork r37 9 0 (.proved selector397 node397) (.fork r40 3 0 (.endCut face28) (.endCut face92))))

theorem node398 : Proves ledger selector398 :=
  PaidTree.accepted (P := test398) (by decide +kernel)

def selector399 : Fin 19 → Fin 89 := ![66,0,24,2,3,4,5,6,65,81,10,11,12,13,14,15,16,17,18]

theorem node399 : Proves ledger selector399 := by
  refine divide (g := {7,3,6,4,9,1}) (t := 58) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 7) (t := 58) node387 (by decide +kernel)
  · exact take_child (i := 3) (t := 58) node388 (by decide +kernel)
  · exact take_child (i := 6) (t := 58) node389 (by decide +kernel)
  · exact take_child (i := 4) (t := 58) node390 (by decide +kernel)
  · exact take_child (i := 9) (t := 58) node391 (by decide +kernel)
  · exact take_child (i := 1) (t := 58) node398 (by decide +kernel)

def selector400 : Fin 19 → Fin 89 := ![66,0,81,2,3,4,5,57,65,56,10,11,12,13,14,15,16,17,18]

def test400 : PaidTree.Plan ledger 19 :=
  (.endCut face20)

theorem node400 : Proves ledger selector400 :=
  PaidTree.accepted (P := test400) (by decide +kernel)

def selector401 : Fin 19 → Fin 89 := ![66,0,81,2,3,4,57,6,65,56,10,11,12,13,14,15,16,17,18]

def test401 : PaidTree.Plan ledger 19 :=
  (.endCut face98)

theorem node401 : Proves ledger selector401 :=
  PaidTree.accepted (P := test401) (by decide +kernel)

def selector402 : Fin 19 → Fin 89 := ![66,0,81,2,57,4,5,6,65,56,10,11,12,13,14,15,16,17,18]

def test402 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node402 : Proves ledger selector402 :=
  PaidTree.accepted (P := test402) (by decide +kernel)

def selector403 : Fin 19 → Fin 89 := ![66,0,81,57,3,4,5,6,65,56,10,11,12,13,14,15,16,17,18]

def test403 : PaidTree.Plan ledger 19 :=
  (.endCut face4)

theorem node403 : Proves ledger selector403 :=
  PaidTree.accepted (P := test403) (by decide +kernel)

def selector404 : Fin 19 → Fin 89 := ![70,58,57,2,80,4,5,6,65,56,87,11,12,13,14,15,16,17,18]

def test404 : PaidTree.Plan ledger 19 :=
  (.endCut face26)

theorem node404 : Proves ledger selector404 :=
  PaidTree.accepted (P := test404) (by decide +kernel)

def selector405 : Fin 19 → Fin 89 := ![70,58,57,2,3,4,80,6,65,56,87,11,12,13,14,15,16,17,18]

def test405 : PaidTree.Plan ledger 19 :=
  (.endCut face98)

theorem node405 : Proves ledger selector405 :=
  PaidTree.accepted (P := test405) (by decide +kernel)

def selector406 : Fin 19 → Fin 89 := ![70,58,57,80,3,4,5,6,65,56,87,11,12,13,14,15,16,17,18]

def test406 : PaidTree.Plan ledger 19 :=
  (.endCut face29)

theorem node406 : Proves ledger selector406 :=
  PaidTree.accepted (P := test406) (by decide +kernel)

def selector407 : Fin 19 → Fin 89 := ![70,58,57,2,3,4,5,80,65,56,87,11,12,13,14,15,16,17,18]

def test407 : PaidTree.Plan ledger 19 :=
  (.endCut face103)

theorem node407 : Proves ledger selector407 :=
  PaidTree.accepted (P := test407) (by decide +kernel)

def selector408 : Fin 19 → Fin 89 := ![70,58,57,2,3,4,5,6,65,56,80,11,12,13,14,15,16,17,18]

def test408 : PaidTree.Plan ledger 19 :=
  (.endCut face101)

theorem node408 : Proves ledger selector408 :=
  PaidTree.accepted (P := test408) (by decide +kernel)

def selector409 : Fin 19 → Fin 89 := ![70,58,57,2,3,4,5,6,65,56,87,11,12,13,14,15,16,17,18]

theorem node409 : Proves ledger selector409 := by
  refine divide (g := {4,6,3,7,10}) (t := 80) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 80) node404 (by decide +kernel)
  · exact take_child (i := 6) (t := 80) node405 (by decide +kernel)
  · exact take_child (i := 3) (t := 80) node406 (by decide +kernel)
  · exact take_child (i := 7) (t := 80) node407 (by decide +kernel)
  · exact take_child (i := 10) (t := 80) node408 (by decide +kernel)

def selector410 : Fin 19 → Fin 89 := ![66,0,57,2,3,4,5,6,65,56,10,11,12,13,14,15,16,17,18]

def test410 : PaidTree.Plan ledger 19 :=
  (.fork r23 7 0 (.endCut face103) (.fork r47 10 9 (.fork r46 2 1 (.fork r45 10 1 (.fork r42 10 6 (.fork r41 10 7 (.endCut face99) (.endCut face103)) (.endCut face98)) (.fork r44 6 1 (.endCut face98) (.fork r43 10 0 (.endCut face100) (.endCut face89)))) (.fork r43 10 0 (.proved selector409 node409) (.endCut face89))) (.fork r46 2 1 (.fork r0 17 3 (.fork r43 9 0 (.endCut face105) (.fork r45 9 1 (.endCut face105) (.endCut face94))) (.endCut face28)) (.fork r43 9 0 (.endCut face102) (.endCut face92)))))

theorem node410 : Proves ledger selector410 :=
  PaidTree.accepted (P := test410) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint162
