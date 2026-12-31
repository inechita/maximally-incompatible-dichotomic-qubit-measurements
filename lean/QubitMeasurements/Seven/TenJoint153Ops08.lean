import QubitMeasurements.Seven.TenJoint153Ops00

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector327 : Fin 16 → Fin 108 := ![91,33,92,2,3,4,5,6,8,9,10,11,12,13,14,15]

theorem node327 : Proves ledger selector327 := by
  refine divide (g := {6,5,3,4,1,2}) (t := 97) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 97) node321 (by decide +kernel)
  · exact take_child (i := 5) (t := 97) node322 (by decide +kernel)
  · exact take_child (i := 3) (t := 97) node323 (by decide +kernel)
  · exact take_child (i := 4) (t := 97) node324 (by decide +kernel)
  · exact take_child (i := 1) (t := 97) node325 (by decide +kernel)
  · exact take_child (i := 2) (t := 97) node326 (by decide +kernel)

def selector328 : Fin 16 → Fin 108 := ![89,16,86,2,3,4,5,6,8,9,10,11,12,13,14,15]

def test328 : PaidTree.Plan ledger 16 :=
  (.fork r50 9 2 (.fork r47 7 0 (.fork r46 1 0 (.endCut face143) (.fork r7 8 1 (.proved selector282 node282) (.proved selector289 node289))) (.proved selector295 node295)) (.fork r47 7 0 (.proved selector301 node301) (.fork r7 8 1 (.proved selector314 node314) (.fork r6 9 1 (.proved selector320 node320) (.proved selector327 node327)))))

theorem node328 : Proves ledger selector328 :=
  PaidTree.accepted (P := test328) (by decide +kernel)

def selector329 : Fin 16 → Fin 108 := ![39,16,86,2,3,4,5,6,8,9,10,11,12,13,14,15]

theorem node329 : Proves ledger selector329 := by
  refine divide (g := {5,8,9,6,0}) (t := 89) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 89) node259 (by decide +kernel)
  · exact take_child (i := 8) (t := 89) node263 (by decide +kernel)
  · exact take_child (i := 9) (t := 89) node269 (by decide +kernel)
  · exact take_child (i := 6) (t := 89) node270 (by decide +kernel)
  · exact take_child (i := 0) (t := 89) node328 (by decide +kernel)

def selector330 : Fin 16 → Fin 108 := ![57,16,43,2,3,74,98,87,75,92,10,11,12,13,14,15]

def test330 : PaidTree.Plan ledger 16 :=
  (.endCut face155)

theorem node330 : Proves ledger selector330 :=
  PaidTree.accepted (P := test330) (by decide +kernel)

def selector331 : Fin 16 → Fin 108 := ![57,16,43,2,98,74,5,87,75,92,10,11,12,13,14,15]

def test331 : PaidTree.Plan ledger 16 :=
  (.endCut face162)

theorem node331 : Proves ledger selector331 :=
  PaidTree.accepted (P := test331) (by decide +kernel)

def selector332 : Fin 16 → Fin 108 := ![57,16,43,98,3,74,5,87,75,92,10,11,12,13,14,15]

def test332 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node332 : Proves ledger selector332 :=
  PaidTree.accepted (P := test332) (by decide +kernel)

def selector333 : Fin 16 → Fin 108 := ![57,16,43,2,3,74,5,87,98,92,10,11,12,13,14,15]

def test333 : PaidTree.Plan ledger 16 :=
  (.endCut face166)

theorem node333 : Proves ledger selector333 :=
  PaidTree.accepted (P := test333) (by decide +kernel)

def selector334 : Fin 16 → Fin 108 := ![57,16,98,2,3,74,5,87,75,92,10,11,12,13,14,15]

def test334 : PaidTree.Plan ledger 16 :=
  (.fork r51 5 3 (.endCut face158) (.endCut face147))

theorem node334 : Proves ledger selector334 :=
  PaidTree.accepted (P := test334) (by decide +kernel)

def selector335 : Fin 16 → Fin 108 := ![57,16,43,2,3,74,5,87,75,98,10,11,12,13,14,15]

def test335 : PaidTree.Plan ledger 16 :=
  (.endCut face159)

theorem node335 : Proves ledger selector335 :=
  PaidTree.accepted (P := test335) (by decide +kernel)

def selector336 : Fin 16 → Fin 108 := ![57,16,43,2,3,74,5,87,75,92,10,11,12,13,14,15]

theorem node336 : Proves ledger selector336 := by
  refine divide (g := {6,4,3,8,2,9}) (t := 98) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 98) node330 (by decide +kernel)
  · exact take_child (i := 4) (t := 98) node331 (by decide +kernel)
  · exact take_child (i := 3) (t := 98) node332 (by decide +kernel)
  · exact take_child (i := 8) (t := 98) node333 (by decide +kernel)
  · exact take_child (i := 2) (t := 98) node334 (by decide +kernel)
  · exact take_child (i := 9) (t := 98) node335 (by decide +kernel)

def selector337 : Fin 16 → Fin 108 := ![86,16,75,2,37,99,5,87,8,92,10,11,12,13,14,15]

def test337 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node337 : Proves ledger selector337 :=
  PaidTree.accepted (P := test337) (by decide +kernel)

def selector338 : Fin 16 → Fin 108 := ![86,16,75,2,3,99,37,87,8,92,10,11,12,13,14,15]

def test338 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node338 : Proves ledger selector338 :=
  PaidTree.accepted (P := test338) (by decide +kernel)

def selector339 : Fin 16 → Fin 108 := ![86,16,75,37,3,99,5,87,8,92,10,11,12,13,14,15]

def test339 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node339 : Proves ledger selector339 :=
  PaidTree.accepted (P := test339) (by decide +kernel)

def selector340 : Fin 16 → Fin 108 := ![86,16,37,2,3,99,5,87,8,92,10,11,12,13,14,15]

def test340 : PaidTree.Plan ledger 16 :=
  (.endCut face136)

theorem node340 : Proves ledger selector340 :=
  PaidTree.accepted (P := test340) (by decide +kernel)

def selector341 : Fin 16 → Fin 108 := ![86,16,75,2,3,99,5,87,8,92,10,11,12,13,14,15]

theorem node341 : Proves ledger selector341 := by
  refine divide (g := {4,6,3,2}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 37) node337 (by decide +kernel)
  · exact take_child (i := 6) (t := 37) node338 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node339 (by decide +kernel)
  · exact take_child (i := 2) (t := 37) node340 (by decide +kernel)

def selector342 : Fin 16 → Fin 108 := ![86,16,43,2,3,74,5,87,8,92,10,11,12,13,14,15]

def test342 : PaidTree.Plan ledger 16 :=
  (.fork r55 8 2 (.fork r52 6 0 (.endCut face155) (.proved selector336 node336)) (.fork r54 9 5 (.fork r51 5 3 (.fork r53 9 3 (.endCut face160) (.endCut face137)) (.endCut face137)) (.proved selector341 node341)))

theorem node342 : Proves ledger selector342 :=
  PaidTree.accepted (P := test342) (by decide +kernel)

def selector343 : Fin 16 → Fin 108 := ![86,16,43,2,3,4,74,87,8,92,10,11,12,13,14,15]

def test343 : PaidTree.Plan ledger 16 :=
  (.endCut face161)

theorem node343 : Proves ledger selector343 :=
  PaidTree.accepted (P := test343) (by decide +kernel)

def selector344 : Fin 16 → Fin 108 := ![86,16,43,2,74,4,5,87,8,92,10,11,12,13,14,15]

def test344 : PaidTree.Plan ledger 16 :=
  (.endCut face162)

theorem node344 : Proves ledger selector344 :=
  PaidTree.accepted (P := test344) (by decide +kernel)

def selector345 : Fin 16 → Fin 108 := ![86,74,43,2,3,4,98,87,75,92,10,11,12,13,14,15]

def test345 : PaidTree.Plan ledger 16 :=
  (.endCut face155)

theorem node345 : Proves ledger selector345 :=
  PaidTree.accepted (P := test345) (by decide +kernel)

def selector346 : Fin 16 → Fin 108 := ![86,74,43,2,98,4,5,87,75,92,10,11,12,13,14,15]

def test346 : PaidTree.Plan ledger 16 :=
  (.endCut face162)

theorem node346 : Proves ledger selector346 :=
  PaidTree.accepted (P := test346) (by decide +kernel)

def selector347 : Fin 16 → Fin 108 := ![86,74,43,98,3,4,5,87,75,92,10,11,12,13,14,15]

def test347 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node347 : Proves ledger selector347 :=
  PaidTree.accepted (P := test347) (by decide +kernel)

def selector348 : Fin 16 → Fin 108 := ![86,74,43,2,3,4,5,87,98,92,10,11,12,13,14,15]

def test348 : PaidTree.Plan ledger 16 :=
  (.endCut face166)

theorem node348 : Proves ledger selector348 :=
  PaidTree.accepted (P := test348) (by decide +kernel)

def selector349 : Fin 16 → Fin 108 := ![86,19,98,2,3,4,37,87,75,92,10,11,12,13,14,15]

def test349 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node349 : Proves ledger selector349 :=
  PaidTree.accepted (P := test349) (by decide +kernel)

def selector350 : Fin 16 → Fin 108 := ![86,19,98,2,37,4,5,87,75,92,10,11,12,13,14,15]

def test350 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node350 : Proves ledger selector350 :=
  PaidTree.accepted (P := test350) (by decide +kernel)

def selector351 : Fin 16 → Fin 108 := ![86,19,98,2,3,4,5,87,37,92,10,11,12,13,14,15]

def test351 : PaidTree.Plan ledger 16 :=
  (.endCut face143)

theorem node351 : Proves ledger selector351 :=
  PaidTree.accepted (P := test351) (by decide +kernel)

def selector352 : Fin 16 → Fin 108 := ![86,19,98,37,3,4,5,87,75,92,10,11,12,13,14,15]

def test352 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node352 : Proves ledger selector352 :=
  PaidTree.accepted (P := test352) (by decide +kernel)

def selector353 : Fin 16 → Fin 108 := ![86,19,98,2,3,4,5,87,75,92,10,11,12,13,14,15]

theorem node353 : Proves ledger selector353 := by
  refine divide (g := {6,4,8,3}) (t := 37) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 37) node349 (by decide +kernel)
  · exact take_child (i := 4) (t := 37) node350 (by decide +kernel)
  · exact take_child (i := 8) (t := 37) node351 (by decide +kernel)
  · exact take_child (i := 3) (t := 37) node352 (by decide +kernel)

def selector354 : Fin 16 → Fin 108 := ![86,74,98,2,3,4,5,87,75,92,10,11,12,13,14,15]

def test354 : PaidTree.Plan ledger 16 :=
  (.fork r56 3 1 (.endCut face137) (.proved selector353 node353))

theorem node354 : Proves ledger selector354 :=
  PaidTree.accepted (P := test354) (by decide +kernel)

def selector355 : Fin 16 → Fin 108 := ![86,74,43,2,3,4,5,87,75,98,10,11,12,13,14,15]

def test355 : PaidTree.Plan ledger 16 :=
  (.endCut face164)

theorem node355 : Proves ledger selector355 :=
  PaidTree.accepted (P := test355) (by decide +kernel)

def selector356 : Fin 16 → Fin 108 := ![86,74,43,2,3,4,5,87,75,92,10,11,12,13,14,15]

theorem node356 : Proves ledger selector356 := by
  refine divide (g := {6,4,3,8,2,9}) (t := 98) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 98) node345 (by decide +kernel)
  · exact take_child (i := 4) (t := 98) node346 (by decide +kernel)
  · exact take_child (i := 3) (t := 98) node347 (by decide +kernel)
  · exact take_child (i := 8) (t := 98) node348 (by decide +kernel)
  · exact take_child (i := 2) (t := 98) node354 (by decide +kernel)
  · exact take_child (i := 9) (t := 98) node355 (by decide +kernel)

def selector357 : Fin 16 → Fin 108 := ![86,19,75,2,3,4,94,87,8,92,10,11,12,13,14,15]

def test357 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node357 : Proves ledger selector357 :=
  PaidTree.accepted (P := test357) (by decide +kernel)

def selector358 : Fin 16 → Fin 108 := ![86,19,75,2,94,4,5,87,8,92,10,11,12,13,14,15]

def test358 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node358 : Proves ledger selector358 :=
  PaidTree.accepted (P := test358) (by decide +kernel)

def selector359 : Fin 16 → Fin 108 := ![86,19,94,2,3,4,5,87,8,92,10,11,12,13,14,15]

def test359 : PaidTree.Plan ledger 16 :=
  (.endCut face143)

theorem node359 : Proves ledger selector359 :=
  PaidTree.accepted (P := test359) (by decide +kernel)

def selector360 : Fin 16 → Fin 108 := ![86,19,75,94,3,4,5,87,8,92,10,11,12,13,14,15]

def test360 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node360 : Proves ledger selector360 :=
  PaidTree.accepted (P := test360) (by decide +kernel)

def selector361 : Fin 16 → Fin 108 := ![86,19,75,2,3,4,5,87,8,94,10,11,12,13,14,15]

def test361 : PaidTree.Plan ledger 16 :=
  (.endCut face167)

theorem node361 : Proves ledger selector361 :=
  PaidTree.accepted (P := test361) (by decide +kernel)

def selector362 : Fin 16 → Fin 108 := ![86,19,75,2,3,4,5,87,8,92,10,11,12,13,14,15]

theorem node362 : Proves ledger selector362 := by
  refine divide (g := {6,4,2,3,9}) (t := 94) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 94) node357 (by decide +kernel)
  · exact take_child (i := 4) (t := 94) node358 (by decide +kernel)
  · exact take_child (i := 2) (t := 94) node359 (by decide +kernel)
  · exact take_child (i := 3) (t := 94) node360 (by decide +kernel)
  · exact take_child (i := 9) (t := 94) node361 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector363 : Fin 16 → Fin 108 := ![86,74,43,2,3,4,5,87,8,92,10,11,12,13,14,15]

def test363 : PaidTree.Plan ledger 16 :=
  (.fork r55 8 2 (.proved selector356 node356) (.fork r56 3 1 (.endCut face137) (.proved selector362 node362)))

theorem node363 : Proves ledger selector363 :=
  PaidTree.accepted (P := test363) (by decide +kernel)

def selector364 : Fin 16 → Fin 108 := ![86,16,43,2,3,4,5,87,8,92,10,11,12,13,14,15]

theorem node364 : Proves ledger selector364 := by
  refine divide (g := {5,6,4,1}) (t := 74) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 74) node342 (by decide +kernel)
  · exact take_child (i := 6) (t := 74) node343 (by decide +kernel)
  · exact take_child (i := 4) (t := 74) node344 (by decide +kernel)
  · exact take_child (i := 1) (t := 74) node363 (by decide +kernel)

def selector365 : Fin 16 → Fin 108 := ![86,16,87,2,3,4,94,6,24,92,10,11,12,13,14,15]

def test365 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node365 : Proves ledger selector365 :=
  PaidTree.accepted (P := test365) (by decide +kernel)

def selector366 : Fin 16 → Fin 108 := ![86,16,87,2,94,4,5,6,24,92,10,11,12,13,14,15]

def test366 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node366 : Proves ledger selector366 :=
  PaidTree.accepted (P := test366) (by decide +kernel)

def selector367 : Fin 16 → Fin 108 := ![86,16,87,94,3,4,5,6,24,92,10,11,12,13,14,15]

def test367 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node367 : Proves ledger selector367 :=
  PaidTree.accepted (P := test367) (by decide +kernel)

def selector368 : Fin 16 → Fin 108 := ![86,16,87,2,3,94,5,6,24,92,10,11,12,13,14,15]

def test368 : PaidTree.Plan ledger 16 :=
  (.endCut face136)

theorem node368 : Proves ledger selector368 :=
  PaidTree.accepted (P := test368) (by decide +kernel)

def selector369 : Fin 16 → Fin 108 := ![86,16,87,2,3,4,5,6,94,92,10,11,12,13,14,15]

def test369 : PaidTree.Plan ledger 16 :=
  (.endCut face166)

theorem node369 : Proves ledger selector369 :=
  PaidTree.accepted (P := test369) (by decide +kernel)

def selector370 : Fin 16 → Fin 108 := ![86,16,87,2,3,4,19,6,24,94,10,11,12,13,14,15]

def test370 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node370 : Proves ledger selector370 :=
  PaidTree.accepted (P := test370) (by decide +kernel)

def selector371 : Fin 16 → Fin 108 := ![86,16,87,2,19,4,5,6,24,94,10,11,12,13,14,15]

def test371 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node371 : Proves ledger selector371 :=
  PaidTree.accepted (P := test371) (by decide +kernel)

def selector372 : Fin 16 → Fin 108 := ![86,16,87,19,3,4,5,6,24,94,10,11,12,13,14,15]

def test372 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node372 : Proves ledger selector372 :=
  PaidTree.accepted (P := test372) (by decide +kernel)

def selector373 : Fin 16 → Fin 108 := ![86,16,87,2,3,19,5,6,24,94,10,11,12,13,14,15]

def test373 : PaidTree.Plan ledger 16 :=
  (.endCut face136)

theorem node373 : Proves ledger selector373 :=
  PaidTree.accepted (P := test373) (by decide +kernel)

def selector374 : Fin 16 → Fin 108 := ![86,19,87,2,3,4,5,6,24,94,10,11,12,13,14,15]

def test374 : PaidTree.Plan ledger 16 :=
  (.endCut face167)

theorem node374 : Proves ledger selector374 :=
  PaidTree.accepted (P := test374) (by decide +kernel)

def selector375 : Fin 16 → Fin 108 := ![86,16,87,2,3,4,5,6,24,94,10,11,12,13,14,15]

theorem node375 : Proves ledger selector375 := by
  refine divide (g := {6,4,3,5,1}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 19) node370 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node371 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node372 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node373 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node374 (by decide +kernel)

def selector376 : Fin 16 → Fin 108 := ![86,16,87,2,3,4,5,6,24,92,10,11,12,13,14,15]

theorem node376 : Proves ledger selector376 := by
  refine divide (g := {6,4,3,5,8,9}) (t := 94) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 94) node365 (by decide +kernel)
  · exact take_child (i := 4) (t := 94) node366 (by decide +kernel)
  · exact take_child (i := 3) (t := 94) node367 (by decide +kernel)
  · exact take_child (i := 5) (t := 94) node368 (by decide +kernel)
  · exact take_child (i := 8) (t := 94) node369 (by decide +kernel)
  · exact take_child (i := 9) (t := 94) node375 (by decide +kernel)

def selector377 : Fin 16 → Fin 108 := ![86,24,87,2,3,4,94,6,8,92,10,11,12,13,14,15]

def test377 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node377 : Proves ledger selector377 :=
  PaidTree.accepted (P := test377) (by decide +kernel)

def selector378 : Fin 16 → Fin 108 := ![86,24,87,2,94,4,5,6,8,92,10,11,12,13,14,15]

def test378 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node378 : Proves ledger selector378 :=
  PaidTree.accepted (P := test378) (by decide +kernel)

def selector379 : Fin 16 → Fin 108 := ![86,24,87,94,3,4,5,6,8,92,10,11,12,13,14,15]

def test379 : PaidTree.Plan ledger 16 :=
  (.endCut face137)

theorem node379 : Proves ledger selector379 :=
  PaidTree.accepted (P := test379) (by decide +kernel)

def selector380 : Fin 16 → Fin 108 := ![86,24,87,2,3,94,5,6,8,92,10,11,12,13,14,15]

def test380 : PaidTree.Plan ledger 16 :=
  (.endCut face136)

theorem node380 : Proves ledger selector380 :=
  PaidTree.accepted (P := test380) (by decide +kernel)

def selector381 : Fin 16 → Fin 108 := ![86,94,87,2,3,4,5,6,8,92,10,11,12,13,14,15]

def test381 : PaidTree.Plan ledger 16 :=
  (.endCut face143)

theorem node381 : Proves ledger selector381 :=
  PaidTree.accepted (P := test381) (by decide +kernel)

def selector382 : Fin 16 → Fin 108 := ![86,24,87,2,3,4,5,6,8,94,10,11,12,13,14,15]

def test382 : PaidTree.Plan ledger 16 :=
  (.endCut face167)

theorem node382 : Proves ledger selector382 :=
  PaidTree.accepted (P := test382) (by decide +kernel)

def selector383 : Fin 16 → Fin 108 := ![86,24,87,2,3,4,5,6,8,92,10,11,12,13,14,15]

theorem node383 : Proves ledger selector383 := by
  refine divide (g := {6,4,3,5,1,9}) (t := 94) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 94) node377 (by decide +kernel)
  · exact take_child (i := 4) (t := 94) node378 (by decide +kernel)
  · exact take_child (i := 3) (t := 94) node379 (by decide +kernel)
  · exact take_child (i := 5) (t := 94) node380 (by decide +kernel)
  · exact take_child (i := 1) (t := 94) node381 (by decide +kernel)
  · exact take_child (i := 9) (t := 94) node382 (by decide +kernel)

def selector384 : Fin 16 → Fin 108 := ![92,16,43,19,3,4,5,87,90,9,10,11,12,13,14,15]

def test384 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node384 : Proves ledger selector384 :=
  PaidTree.accepted (P := test384) (by decide +kernel)

def selector385 : Fin 16 → Fin 108 := ![92,16,43,2,19,4,5,87,90,9,10,11,12,13,14,15]

def test385 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node385 : Proves ledger selector385 :=
  PaidTree.accepted (P := test385) (by decide +kernel)

def selector386 : Fin 16 → Fin 108 := ![92,16,43,2,3,4,19,87,90,9,10,11,12,13,14,15]

def test386 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node386 : Proves ledger selector386 :=
  PaidTree.accepted (P := test386) (by decide +kernel)

def selector387 : Fin 16 → Fin 108 := ![92,16,43,80,3,19,5,87,90,9,10,11,12,13,14,15]

def test387 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node387 : Proves ledger selector387 :=
  PaidTree.accepted (P := test387) (by decide +kernel)

def selector388 : Fin 16 → Fin 108 := ![92,16,43,2,80,19,5,87,90,9,10,11,12,13,14,15]

def test388 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node388 : Proves ledger selector388 :=
  PaidTree.accepted (P := test388) (by decide +kernel)

def selector389 : Fin 16 → Fin 108 := ![92,16,80,2,3,19,5,87,90,9,10,11,12,13,14,15]

def test389 : PaidTree.Plan ledger 16 :=
  (.endCut face150)

theorem node389 : Proves ledger selector389 :=
  PaidTree.accepted (P := test389) (by decide +kernel)

def selector390 : Fin 16 → Fin 108 := ![92,16,43,2,3,19,5,87,90,9,10,11,12,13,14,15]

theorem node390 : Proves ledger selector390 := by
  refine divide (g := {3,4,2}) (t := 80) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 80) node387 (by decide +kernel)
  · exact take_child (i := 4) (t := 80) node388 (by decide +kernel)
  · exact take_child (i := 2) (t := 80) node389 (by decide +kernel)

def selector391 : Fin 16 → Fin 108 := ![92,19,43,2,3,4,5,87,90,9,10,11,12,13,14,15]

def test391 : PaidTree.Plan ledger 16 :=
  (.fork r58 8 2 (.endCut face168) (.endCut face152))

theorem node391 : Proves ledger selector391 :=
  PaidTree.accepted (P := test391) (by decide +kernel)

def selector392 : Fin 16 → Fin 108 := ![92,16,43,2,3,4,5,87,90,9,10,11,12,13,14,15]

theorem node392 : Proves ledger selector392 := by
  refine divide (g := {3,4,6,5,1}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node384 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node385 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node386 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node390 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node391 (by decide +kernel)

def selector393 : Fin 16 → Fin 108 := ![92,16,87,19,3,4,5,6,70,9,10,11,12,13,14,15]

def test393 : PaidTree.Plan ledger 16 :=
  (.endCut face131)

theorem node393 : Proves ledger selector393 :=
  PaidTree.accepted (P := test393) (by decide +kernel)

def selector394 : Fin 16 → Fin 108 := ![92,16,87,2,3,4,19,6,70,9,10,11,12,13,14,15]

def test394 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node394 : Proves ledger selector394 :=
  PaidTree.accepted (P := test394) (by decide +kernel)

def selector395 : Fin 16 → Fin 108 := ![92,16,87,2,19,4,5,6,70,9,10,11,12,13,14,15]

def test395 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node395 : Proves ledger selector395 :=
  PaidTree.accepted (P := test395) (by decide +kernel)

def selector396 : Fin 16 → Fin 108 := ![92,16,87,2,3,19,5,6,70,9,10,11,12,13,14,15]

def test396 : PaidTree.Plan ledger 16 :=
  (.endCut face150)

theorem node396 : Proves ledger selector396 :=
  PaidTree.accepted (P := test396) (by decide +kernel)

def selector397 : Fin 16 → Fin 108 := ![92,19,87,2,3,4,5,6,70,9,10,11,12,13,14,15]

def test397 : PaidTree.Plan ledger 16 :=
  (.endCut face152)

theorem node397 : Proves ledger selector397 :=
  PaidTree.accepted (P := test397) (by decide +kernel)

def selector398 : Fin 16 → Fin 108 := ![92,16,87,2,3,4,5,6,70,9,10,11,12,13,14,15]

theorem node398 : Proves ledger selector398 := by
  refine divide (g := {3,6,4,5,1}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node393 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node394 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node395 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node396 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node397 (by decide +kernel)

def selector399 : Fin 16 → Fin 108 := ![90,16,43,2,19,4,5,87,8,33,10,11,12,13,14,15]

def test399 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node399 : Proves ledger selector399 :=
  PaidTree.accepted (P := test399) (by decide +kernel)

def selector400 : Fin 16 → Fin 108 := ![90,16,43,2,3,4,19,87,8,33,10,11,12,13,14,15]

def test400 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node400 : Proves ledger selector400 :=
  PaidTree.accepted (P := test400) (by decide +kernel)

def selector401 : Fin 16 → Fin 108 := ![90,16,43,19,3,4,5,87,8,33,10,11,12,13,14,15]

def test401 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node401 : Proves ledger selector401 :=
  PaidTree.accepted (P := test401) (by decide +kernel)

def selector402 : Fin 16 → Fin 108 := ![90,16,43,2,84,19,5,103,8,33,10,32,12,13,14,15]

def test402 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node402 : Proves ledger selector402 :=
  PaidTree.accepted (P := test402) (by decide +kernel)

def selector403 : Fin 16 → Fin 108 := ![90,16,43,2,3,19,84,103,8,33,10,32,12,13,14,15]

def test403 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node403 : Proves ledger selector403 :=
  PaidTree.accepted (P := test403) (by decide +kernel)

def selector404 : Fin 16 → Fin 108 := ![90,16,43,84,3,19,5,103,8,33,10,32,12,13,14,15]

def test404 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node404 : Proves ledger selector404 :=
  PaidTree.accepted (P := test404) (by decide +kernel)

def selector405 : Fin 16 → Fin 108 := ![84,16,43,2,3,19,5,103,8,33,10,32,12,13,14,15]

def test405 : PaidTree.Plan ledger 16 :=
  (.endCut face169)

theorem node405 : Proves ledger selector405 :=
  PaidTree.accepted (P := test405) (by decide +kernel)

def selector406 : Fin 16 → Fin 108 := ![90,16,43,2,3,19,5,103,8,33,10,32,12,13,14,15]

theorem node406 : Proves ledger selector406 := by
  refine divide (g := {4,6,3,0}) (t := 84) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 84) node402 (by decide +kernel)
  · exact take_child (i := 6) (t := 84) node403 (by decide +kernel)
  · exact take_child (i := 3) (t := 84) node404 (by decide +kernel)
  · exact take_child (i := 0) (t := 84) node405 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector407 : Fin 16 → Fin 108 := ![90,16,43,2,3,19,5,87,8,33,10,11,12,13,14,15]

def test407 : PaidTree.Plan ledger 16 :=
  (.fork r60 7 0 (.fork r4 11 3 (.proved selector406 node406) (.endCut face147)) (.endCut face170))

theorem node407 : Proves ledger selector407 :=
  PaidTree.accepted (P := test407) (by decide +kernel)

def selector408 : Fin 16 → Fin 108 := ![90,19,101,2,3,4,5,87,100,33,10,11,12,13,14,15]

def test408 : PaidTree.Plan ledger 16 :=
  (.endCut face171)

theorem node408 : Proves ledger selector408 :=
  PaidTree.accepted (P := test408) (by decide +kernel)

def selector409 : Fin 16 → Fin 108 := ![90,19,101,2,3,100,5,87,75,33,10,11,12,13,14,15]

def test409 : PaidTree.Plan ledger 16 :=
  (.endCut face172)

theorem node409 : Proves ledger selector409 :=
  PaidTree.accepted (P := test409) (by decide +kernel)

def selector410 : Fin 16 → Fin 108 := ![90,19,101,2,3,4,100,87,75,33,10,11,12,13,14,15]

def test410 : PaidTree.Plan ledger 16 :=
  (.endCut face173)

theorem node410 : Proves ledger selector410 :=
  PaidTree.accepted (P := test410) (by decide +kernel)

def selector411 : Fin 16 → Fin 108 := ![90,19,101,2,100,4,5,87,75,33,10,11,12,13,14,15]

def test411 : PaidTree.Plan ledger 16 :=
  (.endCut face174)

theorem node411 : Proves ledger selector411 :=
  PaidTree.accepted (P := test411) (by decide +kernel)

def selector412 : Fin 16 → Fin 108 := ![90,19,101,2,3,4,5,87,75,33,10,11,12,13,14,15]

theorem node412 : Proves ledger selector412 := by
  refine divide (g := {8,5,6,4}) (t := 100) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 100) node408 (by decide +kernel)
  · exact take_child (i := 5) (t := 100) node409 (by decide +kernel)
  · exact take_child (i := 6) (t := 100) node410 (by decide +kernel)
  · exact take_child (i := 4) (t := 100) node411 (by decide +kernel)

def selector413 : Fin 16 → Fin 108 := ![101,19,43,2,105,4,5,87,75,33,10,11,12,13,14,15]

def test413 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node413 : Proves ledger selector413 :=
  PaidTree.accepted (P := test413) (by decide +kernel)

def selector414 : Fin 16 → Fin 108 := ![101,19,43,105,3,4,5,87,75,33,10,11,12,13,14,15]

def test414 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node414 : Proves ledger selector414 :=
  PaidTree.accepted (P := test414) (by decide +kernel)

def selector415 : Fin 16 → Fin 108 := ![101,19,43,2,3,4,105,87,75,33,10,11,12,13,14,15]

def test415 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node415 : Proves ledger selector415 :=
  PaidTree.accepted (P := test415) (by decide +kernel)

def selector416 : Fin 16 → Fin 108 := ![101,19,43,2,3,105,5,87,75,33,10,11,12,13,14,15]

def test416 : PaidTree.Plan ledger 16 :=
  (.endCut face175)

theorem node416 : Proves ledger selector416 :=
  PaidTree.accepted (P := test416) (by decide +kernel)

def selector417 : Fin 16 → Fin 108 := ![105,19,43,2,3,4,5,87,75,33,10,11,12,13,14,15]

def test417 : PaidTree.Plan ledger 16 :=
  (.fork r61 9 7 (.endCut face176) (.fork r4 11 3 (.endCut face185) (.endCut face147)))

theorem node417 : Proves ledger selector417 :=
  PaidTree.accepted (P := test417) (by decide +kernel)

def selector418 : Fin 16 → Fin 108 := ![101,19,43,2,3,4,5,87,75,33,10,11,12,13,14,15]

theorem node418 : Proves ledger selector418 := by
  refine divide (g := {4,3,6,5,0}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 105) node413 (by decide +kernel)
  · exact take_child (i := 3) (t := 105) node414 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node415 (by decide +kernel)
  · exact take_child (i := 5) (t := 105) node416 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node417 (by decide +kernel)

def selector419 : Fin 16 → Fin 108 := ![90,19,43,2,3,4,5,87,8,33,10,11,12,13,14,15]

def test419 : PaidTree.Plan ledger 16 :=
  (.fork r55 8 2 (.fork r62 2 0 (.proved selector412 node412) (.proved selector418 node418)) (.endCut face177))

theorem node419 : Proves ledger selector419 :=
  PaidTree.accepted (P := test419) (by decide +kernel)

def selector420 : Fin 16 → Fin 108 := ![90,16,43,2,3,4,5,87,8,33,10,11,12,13,14,15]

theorem node420 : Proves ledger selector420 := by
  refine divide (g := {4,6,3,5,1}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 19) node399 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node400 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node401 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node407 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node419 (by decide +kernel)

def selector421 : Fin 16 → Fin 108 := ![90,16,101,2,3,4,19,87,33,44,10,32,12,13,14,15]

def test421 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node421 : Proves ledger selector421 :=
  PaidTree.accepted (P := test421) (by decide +kernel)

def selector422 : Fin 16 → Fin 108 := ![90,16,101,2,3,19,5,87,33,44,10,32,12,13,14,15]

def test422 : PaidTree.Plan ledger 16 :=
  (.endCut face158)

theorem node422 : Proves ledger selector422 :=
  PaidTree.accepted (P := test422) (by decide +kernel)

def selector423 : Fin 16 → Fin 108 := ![90,16,101,2,19,4,5,87,33,44,10,32,12,13,14,15]

def test423 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node423 : Proves ledger selector423 :=
  PaidTree.accepted (P := test423) (by decide +kernel)

def selector424 : Fin 16 → Fin 108 := ![90,19,101,2,3,4,5,87,33,44,10,32,12,13,14,15]

def test424 : PaidTree.Plan ledger 16 :=
  (.endCut face186)

theorem node424 : Proves ledger selector424 :=
  PaidTree.accepted (P := test424) (by decide +kernel)

def selector425 : Fin 16 → Fin 108 := ![90,16,101,19,3,4,5,87,33,44,10,32,12,13,14,15]

def test425 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node425 : Proves ledger selector425 :=
  PaidTree.accepted (P := test425) (by decide +kernel)

def selector426 : Fin 16 → Fin 108 := ![90,16,101,2,3,4,5,87,33,44,10,32,12,13,14,15]

theorem node426 : Proves ledger selector426 := by
  refine divide (g := {6,5,4,1,3}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 19) node421 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node422 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node423 (by decide +kernel)
  · exact take_child (i := 1) (t := 19) node424 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node425 (by decide +kernel)

def selector427 : Fin 16 → Fin 108 := ![101,16,43,105,3,4,5,87,33,44,10,32,12,13,14,15]

def test427 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node427 : Proves ledger selector427 :=
  PaidTree.accepted (P := test427) (by decide +kernel)

def selector428 : Fin 16 → Fin 108 := ![101,16,43,2,105,4,5,87,33,44,10,32,12,13,14,15]

def test428 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node428 : Proves ledger selector428 :=
  PaidTree.accepted (P := test428) (by decide +kernel)

def selector429 : Fin 16 → Fin 108 := ![101,16,43,2,3,4,105,87,33,44,10,32,12,13,14,15]

def test429 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node429 : Proves ledger selector429 :=
  PaidTree.accepted (P := test429) (by decide +kernel)

def selector430 : Fin 16 → Fin 108 := ![101,16,43,2,3,105,5,87,33,44,10,32,12,13,14,15]

def test430 : PaidTree.Plan ledger 16 :=
  (.endCut face175)

theorem node430 : Proves ledger selector430 :=
  PaidTree.accepted (P := test430) (by decide +kernel)

def selector431 : Fin 16 → Fin 108 := ![105,16,43,2,3,4,5,87,33,44,10,32,12,13,14,15]

def test431 : PaidTree.Plan ledger 16 :=
  (.endCut face185)

theorem node431 : Proves ledger selector431 :=
  PaidTree.accepted (P := test431) (by decide +kernel)

def selector432 : Fin 16 → Fin 108 := ![101,16,43,2,3,4,5,87,33,44,10,32,12,13,14,15]

theorem node432 : Proves ledger selector432 := by
  refine divide (g := {3,4,6,5,0}) (t := 105) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 105) node427 (by decide +kernel)
  · exact take_child (i := 4) (t := 105) node428 (by decide +kernel)
  · exact take_child (i := 6) (t := 105) node429 (by decide +kernel)
  · exact take_child (i := 5) (t := 105) node430 (by decide +kernel)
  · exact take_child (i := 0) (t := 105) node431 (by decide +kernel)

def selector433 : Fin 16 → Fin 108 := ![90,16,87,2,3,4,20,6,24,44,10,11,12,13,14,15]

def test433 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node433 : Proves ledger selector433 :=
  PaidTree.accepted (P := test433) (by decide +kernel)

def selector434 : Fin 16 → Fin 108 := ![90,16,87,2,20,4,5,6,24,44,10,11,12,13,14,15]

def test434 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node434 : Proves ledger selector434 :=
  PaidTree.accepted (P := test434) (by decide +kernel)

def selector435 : Fin 16 → Fin 108 := ![90,16,87,2,3,20,5,6,24,44,10,11,12,13,14,15]

def test435 : PaidTree.Plan ledger 16 :=
  (.endCut face158)

theorem node435 : Proves ledger selector435 :=
  PaidTree.accepted (P := test435) (by decide +kernel)

def selector436 : Fin 16 → Fin 108 := ![90,16,87,20,3,4,5,6,24,44,10,11,12,13,14,15]

def test436 : PaidTree.Plan ledger 16 :=
  (.endCut face19)

theorem node436 : Proves ledger selector436 :=
  PaidTree.accepted (P := test436) (by decide +kernel)

def selector437 : Fin 16 → Fin 108 := ![90,20,87,77,3,4,5,6,24,44,10,11,12,13,14,15]

def test437 : PaidTree.Plan ledger 16 :=
  (.endCut face19)

theorem node437 : Proves ledger selector437 :=
  PaidTree.accepted (P := test437) (by decide +kernel)

def selector438 : Fin 16 → Fin 108 := ![90,20,87,2,3,4,77,6,24,44,10,11,12,13,14,15]

def test438 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node438 : Proves ledger selector438 :=
  PaidTree.accepted (P := test438) (by decide +kernel)

def selector439 : Fin 16 → Fin 108 := ![90,20,87,2,3,4,5,6,24,77,10,11,12,13,14,15]

def test439 : PaidTree.Plan ledger 16 :=
  (.endCut face180)

theorem node439 : Proves ledger selector439 :=
  PaidTree.accepted (P := test439) (by decide +kernel)

def selector440 : Fin 16 → Fin 108 := ![90,20,87,2,3,77,5,6,24,44,10,11,12,13,14,15]

def test440 : PaidTree.Plan ledger 16 :=
  (.endCut face150)

theorem node440 : Proves ledger selector440 :=
  PaidTree.accepted (P := test440) (by decide +kernel)

def selector441 : Fin 16 → Fin 108 := ![90,20,87,2,77,4,5,6,24,44,10,11,12,13,14,15]

def test441 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node441 : Proves ledger selector441 :=
  PaidTree.accepted (P := test441) (by decide +kernel)

def selector442 : Fin 16 → Fin 108 := ![90,20,87,2,3,4,5,6,24,44,10,11,12,13,14,15]

theorem node442 : Proves ledger selector442 := by
  refine divide (g := {3,6,9,5,4}) (t := 77) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 77) node437 (by decide +kernel)
  · exact take_child (i := 6) (t := 77) node438 (by decide +kernel)
  · exact take_child (i := 9) (t := 77) node439 (by decide +kernel)
  · exact take_child (i := 5) (t := 77) node440 (by decide +kernel)
  · exact take_child (i := 4) (t := 77) node441 (by decide +kernel)

def selector443 : Fin 16 → Fin 108 := ![90,16,87,2,3,4,82,20,64,44,10,11,12,13,14,15]

def test443 : PaidTree.Plan ledger 16 :=
  (.endCut face181)

theorem node443 : Proves ledger selector443 :=
  PaidTree.accepted (P := test443) (by decide +kernel)

def selector444 : Fin 16 → Fin 108 := ![90,16,87,2,3,82,5,20,64,44,10,11,12,13,14,15]

def test444 : PaidTree.Plan ledger 16 :=
  (.endCut face182)

theorem node444 : Proves ledger selector444 :=
  PaidTree.accepted (P := test444) (by decide +kernel)

def selector445 : Fin 16 → Fin 108 := ![90,16,87,82,3,4,5,20,64,44,10,11,12,13,14,15]

def test445 : PaidTree.Plan ledger 16 :=
  (.endCut face183)

theorem node445 : Proves ledger selector445 :=
  PaidTree.accepted (P := test445) (by decide +kernel)

def selector446 : Fin 16 → Fin 108 := ![90,82,87,2,3,4,5,20,64,44,10,11,12,13,14,15]

def test446 : PaidTree.Plan ledger 16 :=
  (.endCut face184)

theorem node446 : Proves ledger selector446 :=
  PaidTree.accepted (P := test446) (by decide +kernel)

def selector447 : Fin 16 → Fin 108 := ![90,16,87,2,3,4,5,20,64,44,10,11,12,13,14,15]

theorem node447 : Proves ledger selector447 := by
  refine divide (g := {6,5,3,1}) (t := 82) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 82) node443 (by decide +kernel)
  · exact take_child (i := 5) (t := 82) node444 (by decide +kernel)
  · exact take_child (i := 3) (t := 82) node445 (by decide +kernel)
  · exact take_child (i := 1) (t := 82) node446 (by decide +kernel)

def selector448 : Fin 16 → Fin 108 := ![64,16,87,2,104,4,5,20,24,44,10,32,12,13,14,15]

def test448 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node448 : Proves ledger selector448 :=
  PaidTree.accepted (P := test448) (by decide +kernel)

def selector449 : Fin 16 → Fin 108 := ![64,16,87,2,3,104,5,20,24,44,10,32,12,13,14,15]

def test449 : PaidTree.Plan ledger 16 :=
  (.endCut face158)

theorem node449 : Proves ledger selector449 :=
  PaidTree.accepted (P := test449) (by decide +kernel)

def selector450 : Fin 16 → Fin 108 := ![64,16,87,104,3,4,5,20,24,44,10,32,12,13,14,15]

def test450 : PaidTree.Plan ledger 16 :=
  (.endCut face147)

theorem node450 : Proves ledger selector450 :=
  PaidTree.accepted (P := test450) (by decide +kernel)

def selector451 : Fin 16 → Fin 108 := ![64,16,87,2,3,4,104,20,24,44,10,32,12,13,14,15]

def test451 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node451 : Proves ledger selector451 :=
  PaidTree.accepted (P := test451) (by decide +kernel)

def selector452 : Fin 16 → Fin 108 := ![104,16,87,2,3,4,5,20,24,44,10,32,12,13,14,15]

def test452 : PaidTree.Plan ledger 16 :=
  (.endCut face185)

theorem node452 : Proves ledger selector452 :=
  PaidTree.accepted (P := test452) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector453 : Fin 16 → Fin 108 := ![64,16,87,2,3,4,5,20,24,44,10,32,12,13,14,15]

theorem node453 : Proves ledger selector453 := by
  refine divide (g := {4,5,3,6,0}) (t := 104) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 104) node448 (by decide +kernel)
  · exact take_child (i := 5) (t := 104) node449 (by decide +kernel)
  · exact take_child (i := 3) (t := 104) node450 (by decide +kernel)
  · exact take_child (i := 6) (t := 104) node451 (by decide +kernel)
  · exact take_child (i := 0) (t := 104) node452 (by decide +kernel)

def selector454 : Fin 16 → Fin 108 := ![90,16,87,2,3,4,5,20,24,44,10,11,12,13,14,15]

def test454 : PaidTree.Plan ledger 16 :=
  (.fork r63 8 0 (.proved selector447 node447) (.fork r4 11 3 (.proved selector453 node453) (.endCut face147)))

theorem node454 : Proves ledger selector454 :=
  PaidTree.accepted (P := test454) (by decide +kernel)

def selector455 : Fin 16 → Fin 108 := ![90,16,87,2,3,4,5,6,24,44,10,11,12,13,14,15]

theorem node455 : Proves ledger selector455 := by
  refine divide (g := {6,4,5,3,1,7}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 20) node433 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node434 (by decide +kernel)
  · exact take_child (i := 5) (t := 20) node435 (by decide +kernel)
  · exact take_child (i := 3) (t := 20) node436 (by decide +kernel)
  · exact take_child (i := 1) (t := 20) node442 (by decide +kernel)
  · exact take_child (i := 7) (t := 20) node454 (by decide +kernel)

def selector456 : Fin 16 → Fin 108 := ![90,24,87,2,3,85,5,6,8,79,10,32,12,13,14,15]

def test456 : PaidTree.Plan ledger 16 :=
  (.endCut face158)

theorem node456 : Proves ledger selector456 :=
  PaidTree.accepted (P := test456) (by decide +kernel)

def selector457 : Fin 16 → Fin 108 := ![90,24,87,85,3,4,5,6,8,79,10,32,12,13,14,15]

def test457 : PaidTree.Plan ledger 16 :=
  (.endCut face19)

theorem node457 : Proves ledger selector457 :=
  PaidTree.accepted (P := test457) (by decide +kernel)

def selector458 : Fin 16 → Fin 108 := ![90,24,87,2,85,4,5,6,8,79,10,32,12,13,14,15]

def test458 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node458 : Proves ledger selector458 :=
  PaidTree.accepted (P := test458) (by decide +kernel)

def selector459 : Fin 16 → Fin 108 := ![85,24,87,2,3,78,5,6,8,79,10,71,12,13,14,15]

def test459 : PaidTree.Plan ledger 16 :=
  (.endCut face158)

theorem node459 : Proves ledger selector459 :=
  PaidTree.accepted (P := test459) (by decide +kernel)

def selector460 : Fin 16 → Fin 108 := ![85,24,87,2,3,4,78,6,8,79,10,71,12,13,14,15]

def test460 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node460 : Proves ledger selector460 :=
  PaidTree.accepted (P := test460) (by decide +kernel)

def selector461 : Fin 16 → Fin 108 := ![85,24,87,2,78,4,5,6,8,79,10,71,12,13,14,15]

def test461 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node461 : Proves ledger selector461 :=
  PaidTree.accepted (P := test461) (by decide +kernel)

def selector462 : Fin 16 → Fin 108 := ![85,24,87,78,3,4,5,6,8,79,10,71,12,13,14,15]

def test462 : PaidTree.Plan ledger 16 :=
  (.endCut face19)

theorem node462 : Proves ledger selector462 :=
  PaidTree.accepted (P := test462) (by decide +kernel)

def selector463 : Fin 16 → Fin 108 := ![85,24,87,2,3,4,5,6,8,78,10,71,12,13,14,15]

def test463 : PaidTree.Plan ledger 16 :=
  (.endCut face177)

theorem node463 : Proves ledger selector463 :=
  PaidTree.accepted (P := test463) (by decide +kernel)

def selector464 : Fin 16 → Fin 108 := ![85,24,87,2,3,4,5,6,8,79,10,71,12,13,14,15]

theorem node464 : Proves ledger selector464 := by
  refine divide (g := {5,6,4,3,9}) (t := 78) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 78) node459 (by decide +kernel)
  · exact take_child (i := 6) (t := 78) node460 (by decide +kernel)
  · exact take_child (i := 4) (t := 78) node461 (by decide +kernel)
  · exact take_child (i := 3) (t := 78) node462 (by decide +kernel)
  · exact take_child (i := 9) (t := 78) node463 (by decide +kernel)

def selector465 : Fin 16 → Fin 108 := ![85,24,87,2,3,4,5,6,8,79,10,32,12,13,14,15]

def test465 : PaidTree.Plan ledger 16 :=
  (.fork r33 11 3 (.proved selector464 node464) (.endCut face19))

theorem node465 : Proves ledger selector465 :=
  PaidTree.accepted (P := test465) (by decide +kernel)

def selector466 : Fin 16 → Fin 108 := ![90,24,87,2,3,4,5,6,8,79,10,32,12,13,14,15]

theorem node466 : Proves ledger selector466 := by
  refine divide (g := {5,3,4,0}) (t := 85) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 85) node456 (by decide +kernel)
  · exact take_child (i := 3) (t := 85) node457 (by decide +kernel)
  · exact take_child (i := 4) (t := 85) node458 (by decide +kernel)
  · exact take_child (i := 0) (t := 85) node465 (by decide +kernel)

def selector467 : Fin 16 → Fin 108 := ![102,79,87,2,3,78,5,6,8,33,10,32,12,13,14,15]

def test467 : PaidTree.Plan ledger 16 :=
  (.endCut face158)

theorem node467 : Proves ledger selector467 :=
  PaidTree.accepted (P := test467) (by decide +kernel)

def selector468 : Fin 16 → Fin 108 := ![102,79,87,2,3,4,78,6,8,33,10,32,12,13,14,15]

def test468 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node468 : Proves ledger selector468 :=
  PaidTree.accepted (P := test468) (by decide +kernel)

def selector469 : Fin 16 → Fin 108 := ![102,79,87,2,78,4,5,6,8,33,10,32,12,13,14,15]

def test469 : PaidTree.Plan ledger 16 :=
  (.endCut face126)

theorem node469 : Proves ledger selector469 :=
  PaidTree.accepted (P := test469) (by decide +kernel)

def selector470 : Fin 16 → Fin 108 := ![102,79,87,78,3,4,5,6,8,33,10,32,12,13,14,15]

def test470 : PaidTree.Plan ledger 16 :=
  (.endCut face19)

theorem node470 : Proves ledger selector470 :=
  PaidTree.accepted (P := test470) (by decide +kernel)

def selector471 : Fin 16 → Fin 108 := ![102,78,87,2,3,4,5,6,8,33,10,32,12,13,14,15]

def test471 : PaidTree.Plan ledger 16 :=
  (.endCut face177)

theorem node471 : Proves ledger selector471 :=
  PaidTree.accepted (P := test471) (by decide +kernel)

def selector472 : Fin 16 → Fin 108 := ![102,79,87,2,3,4,5,6,8,33,10,32,12,13,14,15]

theorem node472 : Proves ledger selector472 := by
  refine divide (g := {5,6,4,3,1}) (t := 78) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 78) node467 (by decide +kernel)
  · exact take_child (i := 6) (t := 78) node468 (by decide +kernel)
  · exact take_child (i := 4) (t := 78) node469 (by decide +kernel)
  · exact take_child (i := 3) (t := 78) node470 (by decide +kernel)
  · exact take_child (i := 1) (t := 78) node471 (by decide +kernel)

def selector473 : Fin 16 → Fin 108 := ![90,44,43,2,3,4,19,6,8,9,10,11,12,13,14,15]

def test473 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node473 : Proves ledger selector473 :=
  PaidTree.accepted (P := test473) (by decide +kernel)

def selector474 : Fin 16 → Fin 108 := ![90,44,43,2,19,4,5,6,8,9,10,11,12,13,14,15]

def test474 : PaidTree.Plan ledger 16 :=
  (.endCut face48)

theorem node474 : Proves ledger selector474 :=
  PaidTree.accepted (P := test474) (by decide +kernel)

def selector475 : Fin 16 → Fin 108 := ![90,44,19,2,3,4,5,6,8,9,10,11,12,13,14,15]

def test475 : PaidTree.Plan ledger 16 :=
  (.fork r35 8 1 (.endCut face188) (.endCut face189))

theorem node475 : Proves ledger selector475 :=
  PaidTree.accepted (P := test475) (by decide +kernel)

def selector476 : Fin 16 → Fin 108 := ![90,44,43,19,3,4,5,6,8,9,10,11,12,13,14,15]

def test476 : PaidTree.Plan ledger 16 :=
  (.endCut face19)

theorem node476 : Proves ledger selector476 :=
  PaidTree.accepted (P := test476) (by decide +kernel)

def selector477 : Fin 16 → Fin 108 := ![90,44,43,2,3,4,5,6,8,9,10,11,12,13,14,15]

theorem node477 : Proves ledger selector477 := by
  refine divide (g := {6,4,2,3}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 19) node473 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node474 (by decide +kernel)
  · exact take_child (i := 2) (t := 19) node475 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node476 (by decide +kernel)

def selector478 : Fin 16 → Fin 108 := ![39,16,43,2,3,4,5,6,8,9,10,11,12,13,14,15]

def test478 : PaidTree.Plan ledger 16 :=
  (.fork r68 2 0 (.proved selector329 node329) (.fork r50 9 0 (.fork r57 7 2 (.proved selector364 node364) (.fork r7 8 1 (.proved selector376 node376) (.proved selector383 node383))) (.fork r67 8 0 (.fork r57 7 2 (.fork r59 8 6 (.proved selector392 node392) (.endCut face40)) (.proved selector398 node398)) (.fork r66 6 0 (.endCut face40) (.fork r39 9 1 (.fork r57 7 2 (.fork r28 9 8 (.proved selector420 node420) (.fork r62 2 0 (.fork r4 11 3 (.proved selector426 node426) (.endCut face147)) (.fork r4 11 3 (.proved selector432 node432) (.endCut face147)))) (.fork r7 8 1 (.proved selector455 node455) (.fork r4 11 3 (.fork r65 9 1 (.proved selector466 node466) (.fork r64 8 0 (.endCut face186) (.fork r28 9 8 (.proved selector472 node472) (.endCut face186)))) (.endCut face19)))) (.proved selector477 node477))))))

theorem node478 : Proves ledger selector478 :=
  PaidTree.accepted (P := test478) (by decide +kernel)

def selector479 : Fin 16 → Fin 108 := ![39,16,1,19,3,43,5,6,23,9,10,11,12,13,14,15]

def test479 : PaidTree.Plan ledger 16 :=
  (.endCut face131)

theorem node479 : Proves ledger selector479 :=
  PaidTree.accepted (P := test479) (by decide +kernel)

def selector480 : Fin 16 → Fin 108 := ![39,16,1,2,3,19,5,6,23,9,10,11,12,13,14,15]

def test480 : PaidTree.Plan ledger 16 :=
  (.endCut face190)

theorem node480 : Proves ledger selector480 :=
  PaidTree.accepted (P := test480) (by decide +kernel)

def selector481 : Fin 16 → Fin 108 := ![39,16,1,2,3,43,19,6,23,9,10,11,12,13,14,15]

def test481 : PaidTree.Plan ledger 16 :=
  (.endCut face58)

theorem node481 : Proves ledger selector481 :=
  PaidTree.accepted (P := test481) (by decide +kernel)

def selector482 : Fin 16 → Fin 108 := ![107,16,1,2,19,43,5,6,23,9,10,11,12,13,14,15]

def test482 : PaidTree.Plan ledger 16 :=
  (.endCut face18)

theorem node482 : Proves ledger selector482 :=
  PaidTree.accepted (P := test482) (by decide +kernel)

def selector483 : Fin 16 → Fin 108 := ![39,16,1,107,19,43,5,6,23,9,10,11,12,13,14,15]

def test483 : PaidTree.Plan ledger 16 :=
  (.endCut face131)

theorem node483 : Proves ledger selector483 :=
  PaidTree.accepted (P := test483) (by decide +kernel)

def selector484 : Fin 16 → Fin 108 := ![39,16,1,2,19,43,5,107,23,9,10,11,12,13,14,15]

def test484 : PaidTree.Plan ledger 16 :=
  (.endCut face192)

theorem node484 : Proves ledger selector484 :=
  PaidTree.accepted (P := test484) (by decide +kernel)

def selector485 : Fin 16 → Fin 108 := ![39,16,1,2,19,43,107,6,23,9,10,11,12,13,14,15]

def test485 : PaidTree.Plan ledger 16 :=
  (.endCut face58)

theorem node485 : Proves ledger selector485 :=
  PaidTree.accepted (P := test485) (by decide +kernel)

def selector486 : Fin 16 → Fin 108 := ![39,16,1,2,19,43,5,6,107,9,10,11,12,13,14,15]

def test486 : PaidTree.Plan ledger 16 :=
  (.endCut face129)

theorem node486 : Proves ledger selector486 :=
  PaidTree.accepted (P := test486) (by decide +kernel)

def selector487 : Fin 16 → Fin 108 := ![39,16,1,2,19,43,5,6,23,9,10,11,12,13,14,15]

theorem node487 : Proves ledger selector487 := by
  refine divide (g := {0,3,7,6,8}) (t := 107) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 107) node482 (by decide +kernel)
  · exact take_child (i := 3) (t := 107) node483 (by decide +kernel)
  · exact take_child (i := 7) (t := 107) node484 (by decide +kernel)
  · exact take_child (i := 6) (t := 107) node485 (by decide +kernel)
  · exact take_child (i := 8) (t := 107) node486 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint153
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector488 : Fin 16 → Fin 108 := ![39,16,1,2,3,43,5,6,23,9,10,11,12,13,14,15]

theorem node488 : Proves ledger selector488 := by
  refine divide (g := {3,5,6,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 19) node479 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node480 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node481 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node487 (by decide +kernel)

def selector489 : Fin 16 → Fin 108 := ![39,16,23,2,3,43,19,6,8,9,10,11,12,13,14,15]

def test489 : PaidTree.Plan ledger 16 :=
  (.endCut face40)

theorem node489 : Proves ledger selector489 :=
  PaidTree.accepted (P := test489) (by decide +kernel)

def selector490 : Fin 16 → Fin 108 := ![39,16,23,2,3,19,5,6,8,9,10,11,12,13,14,15]

def test490 : PaidTree.Plan ledger 16 :=
  (.fork r12 5 0 (.endCut face130) (.endCut face42))

theorem node490 : Proves ledger selector490 :=
  PaidTree.accepted (P := test490) (by decide +kernel)

def selector491 : Fin 16 → Fin 108 := ![39,16,23,2,19,43,5,6,8,9,10,11,12,13,14,15]

def test491 : PaidTree.Plan ledger 16 :=
  (.fork r8 3 2 (.fork r12 4 0 (.endCut face201) (.endCut face199)) (.fork r12 4 0 (.endCut face200) (.endCut face48)))

theorem node491 : Proves ledger selector491 :=
  PaidTree.accepted (P := test491) (by decide +kernel)

def selector492 : Fin 16 → Fin 108 := ![39,16,23,19,3,43,5,6,8,9,10,11,12,13,14,15]

def test492 : PaidTree.Plan ledger 16 :=
  (.fork r12 3 0 (.endCut face43) (.endCut face199))

theorem node492 : Proves ledger selector492 :=
  PaidTree.accepted (P := test492) (by decide +kernel)

def selector493 : Fin 16 → Fin 108 := ![39,16,23,2,3,43,5,6,8,9,10,11,12,13,14,15]

theorem node493 : Proves ledger selector493 := by
  refine divide (g := {6,5,4,3}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 19) node489 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node490 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node491 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node492 (by decide +kernel)

def selector494 : Fin 16 → Fin 108 := ![39,16,1,2,23,43,5,6,8,9,10,11,12,13,14,15]

def test494 : PaidTree.Plan ledger 16 :=
  (.fork r10 4 3 (.endCut face200) (.endCut face201))

theorem node494 : Proves ledger selector494 :=
  PaidTree.accepted (P := test494) (by decide +kernel)

def selector495 : Fin 16 → Fin 108 := ![39,16,1,2,3,43,5,6,8,9,10,11,12,13,14,15]

theorem node495 : Proves ledger selector495 := by
  refine divide (g := {8,2,4}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 23) node488 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node493 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node494 (by decide +kernel)

def selector496 : Fin 16 → Fin 108 := ![39,16,1,2,3,4,5,6,8,9,10,11,12,13,14,15]

theorem node496 : Proves ledger selector496 := by
  refine divide (g := {8,2,5}) (t := 43) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 8) (t := 43) node258 (by decide +kernel)
  · exact take_child (i := 2) (t := 43) node478 (by decide +kernel)
  · exact take_child (i := 5) (t := 43) node495 (by decide +kernel)

def selector497 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,5,6,8,9,10,11,12,13,14,15]

def test497 : PaidTree.Plan ledger 16 :=
  (.fork r11 9 1 (.proved selector249 node249) (.proved selector496 node496))

theorem node497 : Proves ledger selector497 :=
  PaidTree.accepted (P := test497) (by decide +kernel)

def selector498 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,5,6,7,81,10,11,12,13,14,15]

def test498 : PaidTree.Plan ledger 16 :=
  (.endCut face121)

theorem node498 : Proves ledger selector498 :=
  PaidTree.accepted (P := test498) (by decide +kernel)

def selector499 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,81,6,7,16,10,11,12,13,14,15]

def test499 : PaidTree.Plan ledger 16 :=
  (.endCut face122)

theorem node499 : Proves ledger selector499 :=
  PaidTree.accepted (P := test499) (by decide +kernel)

def selector500 : Fin 16 → Fin 108 := ![39,0,1,2,81,4,5,6,7,16,10,11,12,13,14,15]

def test500 : PaidTree.Plan ledger 16 :=
  (.endCut face125)

theorem node500 : Proves ledger selector500 :=
  PaidTree.accepted (P := test500) (by decide +kernel)

def selector501 : Fin 16 → Fin 108 := ![39,0,1,81,3,4,5,6,7,16,10,11,12,13,14,15]

def test501 : PaidTree.Plan ledger 16 :=
  (.endCut face124)

theorem node501 : Proves ledger selector501 :=
  PaidTree.accepted (P := test501) (by decide +kernel)

def selector502 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,5,6,7,16,10,11,12,13,14,15]

theorem node502 : Proves ledger selector502 := by
  refine divide (g := {9,6,4,3}) (t := 81) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 9) (t := 81) node498 (by decide +kernel)
  · exact take_child (i := 6) (t := 81) node499 (by decide +kernel)
  · exact take_child (i := 4) (t := 81) node500 (by decide +kernel)
  · exact take_child (i := 3) (t := 81) node501 (by decide +kernel)

def selector503 : Fin 16 → Fin 108 := ![39,19,1,2,3,4,5,6,7,9,10,11,12,13,14,15]

def test503 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node503 : Proves ledger selector503 :=
  PaidTree.accepted (P := test503) (by decide +kernel)

def selector504 : Fin 16 → Fin 108 := ![39,16,1,19,3,4,5,6,7,9,10,11,12,13,14,15]

def test504 : PaidTree.Plan ledger 16 :=
  (.endCut face131)

theorem node504 : Proves ledger selector504 :=
  PaidTree.accepted (P := test504) (by decide +kernel)

def selector505 : Fin 16 → Fin 108 := ![39,16,1,2,3,19,5,6,7,9,10,11,12,13,14,15]

def test505 : PaidTree.Plan ledger 16 :=
  (.endCut face190)

theorem node505 : Proves ledger selector505 :=
  PaidTree.accepted (P := test505) (by decide +kernel)

def selector506 : Fin 16 → Fin 108 := ![39,16,1,2,3,4,19,6,7,9,10,11,12,13,14,15]

def test506 : PaidTree.Plan ledger 16 :=
  (.endCut face58)

theorem node506 : Proves ledger selector506 :=
  PaidTree.accepted (P := test506) (by decide +kernel)

def selector507 : Fin 16 → Fin 108 := ![39,16,1,2,19,4,5,6,7,9,10,11,12,13,14,15]

def test507 : PaidTree.Plan ledger 16 :=
  (.endCut face129)

theorem node507 : Proves ledger selector507 :=
  PaidTree.accepted (P := test507) (by decide +kernel)

def selector508 : Fin 16 → Fin 108 := ![39,16,1,2,3,4,5,6,7,9,10,11,12,13,14,15]

theorem node508 : Proves ledger selector508 := by
  refine divide (g := {1,3,5,6,4}) (t := 19) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 19) node503 (by decide +kernel)
  · exact take_child (i := 3) (t := 19) node504 (by decide +kernel)
  · exact take_child (i := 5) (t := 19) node505 (by decide +kernel)
  · exact take_child (i := 6) (t := 19) node506 (by decide +kernel)
  · exact take_child (i := 4) (t := 19) node507 (by decide +kernel)

def selector509 : Fin 16 → Fin 108 := ![39,0,1,2,3,4,5,6,7,9,10,11,12,13,14,15]

def test509 : PaidTree.Plan ledger 16 :=
  (.fork r11 9 1 (.proved selector502 node502) (.proved selector508 node508))

theorem node509 : Proves ledger selector509 :=
  PaidTree.accepted (P := test509) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint153
