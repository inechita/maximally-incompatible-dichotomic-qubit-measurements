import QubitMeasurements.Seven.TenJoint720Ops02

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector340 : Fin 15 → Fin 191 := ![0,75,2,43,3,15,48,7,8,9,10,11,12,13,14]

theorem node340 : Proves ledger selector340 := by
  refine divide (g := {0,2,9,6,7}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node318 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node319 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node320 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node338 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node339 (by decide +kernel)

def selector341 : Fin 15 → Fin 191 := ![0,1,2,47,3,17,75,7,8,9,10,11,12,13,14]

def test341 : PaidTree.Plan ledger 15 :=
  (.endCut face212)

theorem node341 : Proves ledger selector341 :=
  PaidTree.accepted (P := test341) (by decide +kernel)

def selector342 : Fin 15 → Fin 191 := ![0,1,47,43,3,17,75,7,8,9,10,11,12,13,14]

def test342 : PaidTree.Plan ledger 15 :=
  (.endCut face87)

theorem node342 : Proves ledger selector342 :=
  PaidTree.accepted (P := test342) (by decide +kernel)

def selector343 : Fin 15 → Fin 191 := ![47,1,2,43,3,17,75,7,8,9,10,11,12,13,14]

def test343 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node343 : Proves ledger selector343 :=
  PaidTree.accepted (P := test343) (by decide +kernel)

def selector344 : Fin 15 → Fin 191 := ![0,1,2,43,3,17,75,7,8,47,10,11,12,13,14]

def test344 : PaidTree.Plan ledger 15 :=
  (.endCut face694)

theorem node344 : Proves ledger selector344 :=
  PaidTree.accepted (P := test344) (by decide +kernel)

def selector345 : Fin 15 → Fin 191 := ![0,1,2,43,3,17,75,47,8,9,10,11,12,13,14]

def test345 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node345 : Proves ledger selector345 :=
  PaidTree.accepted (P := test345) (by decide +kernel)

def selector346 : Fin 15 → Fin 191 := ![0,1,2,43,3,17,75,7,47,9,10,11,12,13,14]

def test346 : PaidTree.Plan ledger 15 :=
  (.fork r90 6 14 (.endCut face93) (.endCut face272))

theorem node346 : Proves ledger selector346 :=
  PaidTree.accepted (P := test346) (by decide +kernel)

def selector347 : Fin 15 → Fin 191 := ![0,47,2,72,3,56,75,7,8,9,10,11,12,13,14]

def test347 : PaidTree.Plan ledger 15 :=
  (.endCut face571)

theorem node347 : Proves ledger selector347 :=
  PaidTree.accepted (P := test347) (by decide +kernel)

def selector348 : Fin 15 → Fin 191 := ![72,47,2,43,3,56,75,7,8,9,10,11,12,13,14]

def test348 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node348 : Proves ledger selector348 :=
  PaidTree.accepted (P := test348) (by decide +kernel)

def selector349 : Fin 15 → Fin 191 := ![0,47,72,43,3,56,75,7,8,9,10,11,12,13,14]

def test349 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node349 : Proves ledger selector349 :=
  PaidTree.accepted (P := test349) (by decide +kernel)

def selector350 : Fin 15 → Fin 191 := ![0,47,2,43,3,56,75,7,8,72,10,11,12,13,14]

def test350 : PaidTree.Plan ledger 15 :=
  (.endCut face694)

theorem node350 : Proves ledger selector350 :=
  PaidTree.accepted (P := test350) (by decide +kernel)

def selector351 : Fin 15 → Fin 191 := ![0,47,2,43,3,56,75,72,8,9,10,11,12,13,14]

def test351 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node351 : Proves ledger selector351 :=
  PaidTree.accepted (P := test351) (by decide +kernel)

def selector352 : Fin 15 → Fin 191 := ![0,47,2,43,3,56,75,7,72,9,10,11,12,13,14]

def test352 : PaidTree.Plan ledger 15 :=
  (.endCut face261)

theorem node352 : Proves ledger selector352 :=
  PaidTree.accepted (P := test352) (by decide +kernel)

def selector353 : Fin 15 → Fin 191 := ![0,47,2,43,3,56,75,7,8,9,10,11,12,13,14]

theorem node353 : Proves ledger selector353 := by
  refine divide (g := {3,0,2,9,7,8}) (t := 72) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 72) node347 (by decide +kernel)
  · exact take_child (i := 0) (t := 72) node348 (by decide +kernel)
  · exact take_child (i := 2) (t := 72) node349 (by decide +kernel)
  · exact take_child (i := 9) (t := 72) node350 (by decide +kernel)
  · exact take_child (i := 7) (t := 72) node351 (by decide +kernel)
  · exact take_child (i := 8) (t := 72) node352 (by decide +kernel)

def selector354 : Fin 15 → Fin 191 := ![0,47,2,43,3,17,75,7,8,9,10,11,12,13,14]

def test354 : PaidTree.Plan ledger 15 :=
  (.fork r91 8 5 (.endCut face261) (.proved selector353 node353))

theorem node354 : Proves ledger selector354 :=
  PaidTree.accepted (P := test354) (by decide +kernel)

def selector355 : Fin 15 → Fin 191 := ![0,1,2,43,3,17,75,7,8,9,10,11,12,13,14]

theorem node355 : Proves ledger selector355 := by
  refine divide (g := {3,2,0,9,7,8,1}) (t := 47) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 47) node341 (by decide +kernel)
  · exact take_child (i := 2) (t := 47) node342 (by decide +kernel)
  · exact take_child (i := 0) (t := 47) node343 (by decide +kernel)
  · exact take_child (i := 9) (t := 47) node344 (by decide +kernel)
  · exact take_child (i := 7) (t := 47) node345 (by decide +kernel)
  · exact take_child (i := 8) (t := 47) node346 (by decide +kernel)
  · exact take_child (i := 1) (t := 47) node354 (by decide +kernel)

def selector356 : Fin 15 → Fin 191 := ![0,1,17,43,3,15,75,7,8,9,10,11,12,13,14]

def test356 : PaidTree.Plan ledger 15 :=
  (.endCut face87)

theorem node356 : Proves ledger selector356 :=
  PaidTree.accepted (P := test356) (by decide +kernel)

def selector357 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,75,7,8,17,10,11,12,13,14]

def test357 : PaidTree.Plan ledger 15 :=
  (.endCut face694)

theorem node357 : Proves ledger selector357 :=
  PaidTree.accepted (P := test357) (by decide +kernel)

def selector358 : Fin 15 → Fin 191 := ![17,1,2,43,3,15,75,7,8,9,10,11,12,13,14]

def test358 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node358 : Proves ledger selector358 :=
  PaidTree.accepted (P := test358) (by decide +kernel)

def selector359 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,75,17,8,9,10,11,12,13,14]

def test359 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node359 : Proves ledger selector359 :=
  PaidTree.accepted (P := test359) (by decide +kernel)

def selector360 : Fin 15 → Fin 191 := ![72,56,2,43,3,30,75,7,8,9,10,11,12,13,14]

def test360 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node360 : Proves ledger selector360 :=
  PaidTree.accepted (P := test360) (by decide +kernel)

def selector361 : Fin 15 → Fin 191 := ![0,56,72,43,3,30,75,7,8,9,10,11,12,13,14]

def test361 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node361 : Proves ledger selector361 :=
  PaidTree.accepted (P := test361) (by decide +kernel)

def selector362 : Fin 15 → Fin 191 := ![0,56,2,72,3,30,75,7,8,9,10,11,12,13,14]

def test362 : PaidTree.Plan ledger 15 :=
  (.endCut face571)

theorem node362 : Proves ledger selector362 :=
  PaidTree.accepted (P := test362) (by decide +kernel)

def selector363 : Fin 15 → Fin 191 := ![0,56,2,43,3,30,75,7,8,72,10,11,12,13,14]

def test363 : PaidTree.Plan ledger 15 :=
  (.endCut face694)

theorem node363 : Proves ledger selector363 :=
  PaidTree.accepted (P := test363) (by decide +kernel)

def selector364 : Fin 15 → Fin 191 := ![0,56,2,43,3,30,75,72,8,9,10,11,12,13,14]

def test364 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node364 : Proves ledger selector364 :=
  PaidTree.accepted (P := test364) (by decide +kernel)

def selector365 : Fin 15 → Fin 191 := ![0,56,2,43,3,30,75,7,72,9,10,11,12,13,14]

def test365 : PaidTree.Plan ledger 15 :=
  (.endCut face261)

theorem node365 : Proves ledger selector365 :=
  PaidTree.accepted (P := test365) (by decide +kernel)

def selector366 : Fin 15 → Fin 191 := ![0,56,2,43,3,30,75,7,8,9,10,11,12,13,14]

theorem node366 : Proves ledger selector366 := by
  refine divide (g := {0,2,3,9,7,8}) (t := 72) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 72) node360 (by decide +kernel)
  · exact take_child (i := 2) (t := 72) node361 (by decide +kernel)
  · exact take_child (i := 3) (t := 72) node362 (by decide +kernel)
  · exact take_child (i := 9) (t := 72) node363 (by decide +kernel)
  · exact take_child (i := 7) (t := 72) node364 (by decide +kernel)
  · exact take_child (i := 8) (t := 72) node365 (by decide +kernel)

def selector367 : Fin 15 → Fin 191 := ![0,17,2,43,3,30,75,7,8,9,10,11,12,13,14]

def test367 : PaidTree.Plan ledger 15 :=
  (.fork r91 8 1 (.endCut face261) (.proved selector366 node366))

theorem node367 : Proves ledger selector367 :=
  PaidTree.accepted (P := test367) (by decide +kernel)

def selector368 : Fin 15 → Fin 191 := ![30,17,2,43,3,15,75,7,8,9,10,11,12,13,14]

def test368 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node368 : Proves ledger selector368 :=
  PaidTree.accepted (P := test368) (by decide +kernel)

def selector369 : Fin 15 → Fin 191 := ![0,17,30,43,3,15,75,7,8,9,10,11,12,13,14]

def test369 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node369 : Proves ledger selector369 :=
  PaidTree.accepted (P := test369) (by decide +kernel)

def selector370 : Fin 15 → Fin 191 := ![0,17,2,43,3,15,75,7,8,30,10,11,12,13,14]

def test370 : PaidTree.Plan ledger 15 :=
  (.endCut face694)

theorem node370 : Proves ledger selector370 :=
  PaidTree.accepted (P := test370) (by decide +kernel)

def selector371 : Fin 15 → Fin 191 := ![0,17,2,43,3,15,75,30,8,9,10,11,12,13,14]

def test371 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node371 : Proves ledger selector371 :=
  PaidTree.accepted (P := test371) (by decide +kernel)

def selector372 : Fin 15 → Fin 191 := ![0,17,2,43,3,15,75,7,30,9,10,11,12,13,14]

def test372 : PaidTree.Plan ledger 15 :=
  (.fork r55 0 14 (.endCut face88) (.endCut face215))

theorem node372 : Proves ledger selector372 :=
  PaidTree.accepted (P := test372) (by decide +kernel)

def selector373 : Fin 15 → Fin 191 := ![0,17,2,43,3,15,75,7,8,9,10,11,12,13,14]

theorem node373 : Proves ledger selector373 := by
  refine divide (g := {5,0,2,9,7,8}) (t := 30) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 30) node367 (by decide +kernel)
  · exact take_child (i := 0) (t := 30) node368 (by decide +kernel)
  · exact take_child (i := 2) (t := 30) node369 (by decide +kernel)
  · exact take_child (i := 9) (t := 30) node370 (by decide +kernel)
  · exact take_child (i := 7) (t := 30) node371 (by decide +kernel)
  · exact take_child (i := 8) (t := 30) node372 (by decide +kernel)

def selector374 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,75,7,8,9,10,11,12,13,14]

theorem node374 : Proves ledger selector374 := by
  refine divide (g := {5,2,9,0,7,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 17) node355 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node356 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node357 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node358 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node359 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node373 (by decide +kernel)

def selector375 : Fin 15 → Fin 191 := ![121,1,2,43,3,15,79,7,75,9,10,11,12,13,14]

def test375 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node375 : Proves ledger selector375 :=
  PaidTree.accepted (P := test375) (by decide +kernel)

def selector376 : Fin 15 → Fin 191 := ![0,1,121,43,3,15,79,7,75,9,10,11,12,13,14]

def test376 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node376 : Proves ledger selector376 :=
  PaidTree.accepted (P := test376) (by decide +kernel)

def selector377 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,79,7,75,121,10,11,12,13,14]

def test377 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node377 : Proves ledger selector377 :=
  PaidTree.accepted (P := test377) (by decide +kernel)

def selector378 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,79,121,75,9,10,11,12,13,14]

def test378 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node378 : Proves ledger selector378 :=
  PaidTree.accepted (P := test378) (by decide +kernel)

def selector379 : Fin 15 → Fin 191 := ![0,1,16,43,3,15,121,7,75,9,10,11,12,13,14]

def test379 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node379 : Proves ledger selector379 :=
  PaidTree.accepted (P := test379) (by decide +kernel)

def selector380 : Fin 15 → Fin 191 := ![0,1,2,43,3,16,121,7,75,9,10,11,12,13,14]

def test380 : PaidTree.Plan ledger 15 :=
  (.fork r90 8 14 (.endCut face93) (.endCut face272))

theorem node380 : Proves ledger selector380 :=
  PaidTree.accepted (P := test380) (by decide +kernel)

def selector381 : Fin 15 → Fin 191 := ![16,1,2,43,3,15,121,7,75,9,10,11,12,13,14]

def test381 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node381 : Proves ledger selector381 :=
  PaidTree.accepted (P := test381) (by decide +kernel)

def selector382 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,121,7,75,16,10,11,12,13,14]

def test382 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node382 : Proves ledger selector382 :=
  PaidTree.accepted (P := test382) (by decide +kernel)

def selector383 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,121,16,75,9,10,11,12,13,14]

def test383 : PaidTree.Plan ledger 15 :=
  (.endCut face96)

theorem node383 : Proves ledger selector383 :=
  PaidTree.accepted (P := test383) (by decide +kernel)

def selector384 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,121,7,75,9,10,11,12,13,14]

theorem node384 : Proves ledger selector384 := by
  refine divide (g := {2,5,0,9,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 16) node379 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node380 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node381 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node382 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node383 (by decide +kernel)

def selector385 : Fin 15 → Fin 191 := ![16,1,2,121,3,15,79,7,75,9,10,11,12,13,14]

def test385 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node385 : Proves ledger selector385 :=
  PaidTree.accepted (P := test385) (by decide +kernel)

def selector386 : Fin 15 → Fin 191 := ![0,1,16,121,3,15,79,7,75,9,10,11,12,13,14]

def test386 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node386 : Proves ledger selector386 :=
  PaidTree.accepted (P := test386) (by decide +kernel)

def selector387 : Fin 15 → Fin 191 := ![0,1,2,121,3,15,79,7,75,16,10,11,12,13,14]

def test387 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node387 : Proves ledger selector387 :=
  PaidTree.accepted (P := test387) (by decide +kernel)

def selector388 : Fin 15 → Fin 191 := ![0,1,2,121,3,16,79,7,75,9,10,11,12,13,14]

def test388 : PaidTree.Plan ledger 15 :=
  (.fork r5 5 1 (.fork r4 0 13 (.endCut face465) (.fork r3 0 13 (.endCut face465) (.fork r39 0 13 (.endCut face465) (.fork r38 2 13 (.endCut face101) (.endCut face505))))) (.fork r4 0 13 (.endCut face465) (.fork r3 0 13 (.endCut face465) (.fork r93 13 11 (.fork r11 5 11 (.endCut face505) (.endCut face136)) (.fork r92 5 6 (.fork r39 0 13 (.endCut face465) (.endCut face136)) (.endCut face288))))))

theorem node388 : Proves ledger selector388 :=
  PaidTree.accepted (P := test388) (by decide +kernel)

def selector389 : Fin 15 → Fin 191 := ![0,1,2,121,3,15,79,16,75,9,10,11,12,13,14]

def test389 : PaidTree.Plan ledger 15 :=
  (.fork r5 7 1 (.endCut face29) (.fork r15 7 13 (.endCut face29) (.endCut face222)))

theorem node389 : Proves ledger selector389 :=
  PaidTree.accepted (P := test389) (by decide +kernel)

def selector390 : Fin 15 → Fin 191 := ![0,1,2,121,3,15,79,7,75,9,10,11,12,13,14]

theorem node390 : Proves ledger selector390 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node385 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node386 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node387 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node388 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node389 (by decide +kernel)

def selector391 : Fin 15 → Fin 191 := ![45,121,2,43,3,15,79,7,75,9,10,11,12,18,14]

def test391 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node391 : Proves ledger selector391 :=
  PaidTree.accepted (P := test391) (by decide +kernel)

def selector392 : Fin 15 → Fin 191 := ![0,121,45,43,3,15,79,7,75,9,10,11,12,18,14]

def test392 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node392 : Proves ledger selector392 :=
  PaidTree.accepted (P := test392) (by decide +kernel)

def selector393 : Fin 15 → Fin 191 := ![0,121,2,43,3,15,79,7,75,45,10,11,12,18,14]

def test393 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node393 : Proves ledger selector393 :=
  PaidTree.accepted (P := test393) (by decide +kernel)

def selector394 : Fin 15 → Fin 191 := ![16,121,2,45,3,15,79,7,75,9,10,60,12,26,66]

def test394 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node394 : Proves ledger selector394 :=
  PaidTree.accepted (P := test394) (by decide +kernel)

def selector395 : Fin 15 → Fin 191 := ![0,121,16,45,3,15,79,7,75,9,10,60,12,26,66]

def test395 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node395 : Proves ledger selector395 :=
  PaidTree.accepted (P := test395) (by decide +kernel)

def selector396 : Fin 15 → Fin 191 := ![0,121,2,45,3,15,79,7,75,16,10,60,12,26,66]

def test396 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node396 : Proves ledger selector396 :=
  PaidTree.accepted (P := test396) (by decide +kernel)

def selector397 : Fin 15 → Fin 191 := ![0,121,2,45,3,16,79,7,75,9,10,60,12,26,66]

def test397 : PaidTree.Plan ledger 15 :=
  (.fork r39 0 13 (.endCut face88) (.endCut face663))

theorem node397 : Proves ledger selector397 :=
  PaidTree.accepted (P := test397) (by decide +kernel)

def selector398 : Fin 15 → Fin 191 := ![0,121,2,45,3,15,79,16,75,9,10,60,12,26,66]

def test398 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node398 : Proves ledger selector398 :=
  PaidTree.accepted (P := test398) (by decide +kernel)

def selector399 : Fin 15 → Fin 191 := ![0,121,2,45,3,15,79,7,75,9,10,60,12,26,66]

theorem node399 : Proves ledger selector399 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node394 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node395 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node396 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node397 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node398 (by decide +kernel)

def selector400 : Fin 15 → Fin 191 := ![0,121,2,45,3,15,79,7,75,9,10,11,12,18,14]

def test400 : PaidTree.Plan ledger 15 :=
  (.fork r94 0 11 (.endCut face88) (.fork r55 0 14 (.endCut face88) (.fork r3 0 13 (.endCut face88) (.proved selector399 node399))))

theorem node400 : Proves ledger selector400 :=
  PaidTree.accepted (P := test400) (by decide +kernel)

def selector401 : Fin 15 → Fin 191 := ![0,121,2,43,3,15,79,45,75,9,10,11,12,18,14]

def test401 : PaidTree.Plan ledger 15 :=
  (.endCut face292)

theorem node401 : Proves ledger selector401 :=
  PaidTree.accepted (P := test401) (by decide +kernel)

def selector402 : Fin 15 → Fin 191 := ![0,121,2,43,3,15,79,7,75,9,10,11,12,18,14]

theorem node402 : Proves ledger selector402 := by
  refine divide (g := {0,2,9,3,7}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node391 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node392 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node393 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node400 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node401 (by decide +kernel)

def selector403 : Fin 15 → Fin 191 := ![0,121,2,43,3,15,79,7,75,9,10,11,12,13,14]

def test403 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face88) (.proved selector402 node402))

theorem node403 : Proves ledger selector403 :=
  PaidTree.accepted (P := test403) (by decide +kernel)

def selector404 : Fin 15 → Fin 191 := ![0,1,2,43,3,15,79,7,75,9,10,11,12,13,14]

theorem node404 : Proves ledger selector404 := by
  refine divide (g := {0,2,9,7,6,3,1}) (t := 121) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 121) node375 (by decide +kernel)
  · exact take_child (i := 2) (t := 121) node376 (by decide +kernel)
  · exact take_child (i := 9) (t := 121) node377 (by decide +kernel)
  · exact take_child (i := 7) (t := 121) node378 (by decide +kernel)
  · exact take_child (i := 6) (t := 121) node384 (by decide +kernel)
  · exact take_child (i := 3) (t := 121) node390 (by decide +kernel)
  · exact take_child (i := 1) (t := 121) node403 (by decide +kernel)

def selector405 : Fin 15 → Fin 191 := ![49,1,2,43,79,15,48,7,75,9,10,11,12,18,14]

def test405 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node405 : Proves ledger selector405 :=
  PaidTree.accepted (P := test405) (by decide +kernel)

def selector406 : Fin 15 → Fin 191 := ![0,1,49,43,79,15,48,7,75,9,10,11,12,18,14]

def test406 : PaidTree.Plan ledger 15 :=
  (.fork r29 2 1 (.endCut face101) (.endCut face294))

theorem node406 : Proves ledger selector406 :=
  PaidTree.accepted (P := test406) (by decide +kernel)

def selector407 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,48,7,75,49,10,11,12,18,14]

def test407 : PaidTree.Plan ledger 15 :=
  (.endCut face295)

theorem node407 : Proves ledger selector407 :=
  PaidTree.accepted (P := test407) (by decide +kernel)

def selector408 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,48,49,75,9,10,11,12,18,14]

def test408 : PaidTree.Plan ledger 15 :=
  (.fork r28 7 11 (.endCut face29) (.fork r30 7 12 (.endCut face29) (.endCut face296)))

theorem node408 : Proves ledger selector408 :=
  PaidTree.accepted (P := test408) (by decide +kernel)

def selector409 : Fin 15 → Fin 191 := ![45,1,2,43,79,15,55,7,75,9,10,11,12,18,14]

def test409 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node409 : Proves ledger selector409 :=
  PaidTree.accepted (P := test409) (by decide +kernel)

def selector410 : Fin 15 → Fin 191 := ![0,1,45,43,79,15,55,7,75,9,10,11,12,18,14]

def test410 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node410 : Proves ledger selector410 :=
  PaidTree.accepted (P := test410) (by decide +kernel)

def selector411 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,55,7,75,45,10,11,12,18,14]

def test411 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node411 : Proves ledger selector411 :=
  PaidTree.accepted (P := test411) (by decide +kernel)

def selector412 : Fin 15 → Fin 191 := ![16,1,2,45,79,15,55,7,75,9,10,11,12,18,14]

def test412 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node412 : Proves ledger selector412 :=
  PaidTree.accepted (P := test412) (by decide +kernel)

def selector413 : Fin 15 → Fin 191 := ![0,1,16,45,79,15,55,7,75,9,10,11,12,18,14]

def test413 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node413 : Proves ledger selector413 :=
  PaidTree.accepted (P := test413) (by decide +kernel)

def selector414 : Fin 15 → Fin 191 := ![0,1,2,45,79,15,55,7,75,16,10,11,12,18,14]

def test414 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node414 : Proves ledger selector414 :=
  PaidTree.accepted (P := test414) (by decide +kernel)

def selector415 : Fin 15 → Fin 191 := ![0,1,2,45,79,16,55,7,75,9,10,11,12,18,14]

def test415 : PaidTree.Plan ledger 15 :=
  (.fork r98 3 13 (.fork r3 0 13 (.endCut face465) (.fork r47 1 5 (.fork r39 0 13 (.endCut face465) (.fork r11 5 11 (.endCut face136) (.endCut face663))) (.fork r39 0 13 (.endCut face465) (.fork r95 0 3 (.endCut face465) (.fork r38 2 13 (.endCut face101) (.endCut face505)))))) (.fork r31 3 1 (.fork r96 5 13 (.fork r95 0 13 (.endCut face465) (.endCut face505)) (.fork r11 5 11 (.endCut face505) (.endCut face627))) (.fork r97 3 11 (.endCut face136) (.endCut face663))))

theorem node415 : Proves ledger selector415 :=
  PaidTree.accepted (P := test415) (by decide +kernel)

def selector416 : Fin 15 → Fin 191 := ![0,1,2,45,79,15,55,16,75,9,10,11,12,18,14]

def test416 : PaidTree.Plan ledger 15 :=
  (.fork r5 7 1 (.fork r31 3 1 (.endCut face29) (.endCut face222)) (.endCut face222))

theorem node416 : Proves ledger selector416 :=
  PaidTree.accepted (P := test416) (by decide +kernel)

def selector417 : Fin 15 → Fin 191 := ![0,1,2,45,79,15,55,7,75,9,10,11,12,18,14]

theorem node417 : Proves ledger selector417 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node412 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node413 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node414 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node415 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node416 (by decide +kernel)

def selector418 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,55,45,75,9,10,11,12,18,14]

def test418 : PaidTree.Plan ledger 15 :=
  (.fork r31 7 1 (.endCut face29) (.endCut face292))

theorem node418 : Proves ledger selector418 :=
  PaidTree.accepted (P := test418) (by decide +kernel)

def selector419 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,55,7,75,9,10,11,12,18,14]

theorem node419 : Proves ledger selector419 := by
  refine divide (g := {0,2,9,3,7}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node409 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node410 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node411 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node417 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node418 (by decide +kernel)

def selector420 : Fin 15 → Fin 191 := ![121,1,2,43,79,15,98,7,75,9,10,11,12,18,55]

def test420 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node420 : Proves ledger selector420 :=
  PaidTree.accepted (P := test420) (by decide +kernel)

def selector421 : Fin 15 → Fin 191 := ![0,1,121,43,79,15,98,7,75,9,10,11,12,18,55]

def test421 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node421 : Proves ledger selector421 :=
  PaidTree.accepted (P := test421) (by decide +kernel)

def selector422 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,98,7,75,121,10,11,12,18,55]

def test422 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node422 : Proves ledger selector422 :=
  PaidTree.accepted (P := test422) (by decide +kernel)

def selector423 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,98,121,75,9,10,11,12,18,55]

def test423 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node423 : Proves ledger selector423 :=
  PaidTree.accepted (P := test423) (by decide +kernel)

def selector424 : Fin 15 → Fin 191 := ![0,1,2,43,121,17,98,7,75,9,10,11,12,18,55]

def test424 : PaidTree.Plan ledger 15 :=
  (.endCut face272)

theorem node424 : Proves ledger selector424 :=
  PaidTree.accepted (P := test424) (by decide +kernel)

def selector425 : Fin 15 → Fin 191 := ![0,1,17,43,121,15,98,7,75,9,10,11,12,18,55]

def test425 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node425 : Proves ledger selector425 :=
  PaidTree.accepted (P := test425) (by decide +kernel)

def selector426 : Fin 15 → Fin 191 := ![17,1,2,43,121,15,98,7,75,9,10,11,12,18,55]

def test426 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node426 : Proves ledger selector426 :=
  PaidTree.accepted (P := test426) (by decide +kernel)

def selector427 : Fin 15 → Fin 191 := ![0,1,2,43,121,15,98,7,75,17,10,11,12,18,55]

def test427 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node427 : Proves ledger selector427 :=
  PaidTree.accepted (P := test427) (by decide +kernel)

def selector428 : Fin 15 → Fin 191 := ![0,1,2,43,121,15,98,17,75,9,10,11,12,18,55]

def test428 : PaidTree.Plan ledger 15 :=
  (.endCut face29)

theorem node428 : Proves ledger selector428 :=
  PaidTree.accepted (P := test428) (by decide +kernel)

def selector429 : Fin 15 → Fin 191 := ![0,17,2,43,121,15,98,7,75,9,10,11,12,18,55]

def test429 : PaidTree.Plan ledger 15 :=
  (.endCut face215)

theorem node429 : Proves ledger selector429 :=
  PaidTree.accepted (P := test429) (by decide +kernel)

def selector430 : Fin 15 → Fin 191 := ![0,1,2,43,121,15,98,7,75,9,10,11,12,18,55]

theorem node430 : Proves ledger selector430 := by
  refine divide (g := {5,2,0,9,7,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 17) node424 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node425 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node426 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node427 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node428 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node429 (by decide +kernel)

def selector431 : Fin 15 → Fin 191 := ![16,1,2,121,79,15,98,7,75,9,10,11,12,18,55]

def test431 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node431 : Proves ledger selector431 :=
  PaidTree.accepted (P := test431) (by decide +kernel)

def selector432 : Fin 15 → Fin 191 := ![0,1,16,121,79,15,98,7,75,9,10,11,12,18,55]

def test432 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node432 : Proves ledger selector432 :=
  PaidTree.accepted (P := test432) (by decide +kernel)

def selector433 : Fin 15 → Fin 191 := ![0,1,2,121,79,15,98,7,75,16,10,11,12,18,55]

def test433 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node433 : Proves ledger selector433 :=
  PaidTree.accepted (P := test433) (by decide +kernel)

def selector434 : Fin 15 → Fin 191 := ![0,1,2,121,79,16,98,7,75,9,10,11,12,18,55]

def test434 : PaidTree.Plan ledger 15 :=
  (.fork r3 0 13 (.endCut face465) (.fork r40 5 13 (.fork r39 0 13 (.endCut face465) (.fork r38 2 13 (.endCut face101) (.endCut face505))) (.fork r11 5 11 (.endCut face505) (.endCut face627))))

theorem node434 : Proves ledger selector434 :=
  PaidTree.accepted (P := test434) (by decide +kernel)

def selector435 : Fin 15 → Fin 191 := ![0,1,2,121,79,15,98,16,75,9,10,11,12,18,55]

def test435 : PaidTree.Plan ledger 15 :=
  (.fork r6 7 13 (.endCut face29) (.endCut face235))

theorem node435 : Proves ledger selector435 :=
  PaidTree.accepted (P := test435) (by decide +kernel)

def selector436 : Fin 15 → Fin 191 := ![0,1,2,121,79,15,98,7,75,9,10,11,12,18,55]

theorem node436 : Proves ledger selector436 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node431 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node432 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node433 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node434 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node435 (by decide +kernel)

def selector437 : Fin 15 → Fin 191 := ![45,121,2,43,79,15,98,7,75,9,10,11,12,18,55]

def test437 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node437 : Proves ledger selector437 :=
  PaidTree.accepted (P := test437) (by decide +kernel)

def selector438 : Fin 15 → Fin 191 := ![0,121,45,43,79,15,98,7,75,9,10,11,12,18,55]

def test438 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node438 : Proves ledger selector438 :=
  PaidTree.accepted (P := test438) (by decide +kernel)

def selector439 : Fin 15 → Fin 191 := ![0,121,2,43,79,15,98,7,75,45,10,11,12,18,55]

def test439 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node439 : Proves ledger selector439 :=
  PaidTree.accepted (P := test439) (by decide +kernel)

def selector440 : Fin 15 → Fin 191 := ![0,121,2,43,79,15,98,45,75,9,10,11,12,18,55]

def test440 : PaidTree.Plan ledger 15 :=
  (.endCut face292)

theorem node440 : Proves ledger selector440 :=
  PaidTree.accepted (P := test440) (by decide +kernel)

def selector441 : Fin 15 → Fin 191 := ![16,121,2,45,79,15,98,7,75,9,10,11,12,18,55]

def test441 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node441 : Proves ledger selector441 :=
  PaidTree.accepted (P := test441) (by decide +kernel)

def selector442 : Fin 15 → Fin 191 := ![0,121,16,45,79,15,98,7,75,9,10,11,12,18,55]

def test442 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node442 : Proves ledger selector442 :=
  PaidTree.accepted (P := test442) (by decide +kernel)

def selector443 : Fin 15 → Fin 191 := ![0,121,2,45,79,15,98,7,75,16,10,11,12,18,55]

def test443 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node443 : Proves ledger selector443 :=
  PaidTree.accepted (P := test443) (by decide +kernel)

def selector444 : Fin 15 → Fin 191 := ![85,121,2,76,79,16,98,7,75,9,10,11,12,26,55]

def test444 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node444 : Proves ledger selector444 :=
  PaidTree.accepted (P := test444) (by decide +kernel)

def selector445 : Fin 15 → Fin 191 := ![0,121,85,76,79,16,98,7,75,9,10,11,12,26,55]

def test445 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node445 : Proves ledger selector445 :=
  PaidTree.accepted (P := test445) (by decide +kernel)

def selector446 : Fin 15 → Fin 191 := ![0,121,2,76,79,16,98,7,75,85,10,11,12,26,55]

def test446 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node446 : Proves ledger selector446 :=
  PaidTree.accepted (P := test446) (by decide +kernel)

def selector447 : Fin 15 → Fin 191 := ![0,121,2,76,85,16,98,7,75,9,10,11,12,26,55]

def test447 : PaidTree.Plan ledger 15 :=
  (.endCut face648)

theorem node447 : Proves ledger selector447 :=
  PaidTree.accepted (P := test447) (by decide +kernel)

def selector448 : Fin 15 → Fin 191 := ![0,121,2,76,79,16,98,85,75,9,10,11,12,26,55]

def test448 : PaidTree.Plan ledger 15 :=
  (.endCut face524)

theorem node448 : Proves ledger selector448 :=
  PaidTree.accepted (P := test448) (by decide +kernel)

def selector449 : Fin 15 → Fin 191 := ![0,121,2,76,79,16,98,7,75,9,10,11,12,26,55]

theorem node449 : Proves ledger selector449 := by
  refine divide (g := {0,2,9,4,7}) (t := 85) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 85) node444 (by decide +kernel)
  · exact take_child (i := 2) (t := 85) node445 (by decide +kernel)
  · exact take_child (i := 9) (t := 85) node446 (by decide +kernel)
  · exact take_child (i := 4) (t := 85) node447 (by decide +kernel)
  · exact take_child (i := 7) (t := 85) node448 (by decide +kernel)

def selector450 : Fin 15 → Fin 191 := ![0,121,2,45,79,16,98,7,75,9,10,11,12,18,55]

def test450 : PaidTree.Plan ledger 15 :=
  (.fork r3 0 13 (.endCut face88) (.fork r97 3 11 (.proved selector449 node449) (.fork r39 0 13 (.endCut face88) (.endCut face663))))

theorem node450 : Proves ledger selector450 :=
  PaidTree.accepted (P := test450) (by decide +kernel)

def selector451 : Fin 15 → Fin 191 := ![0,121,2,45,79,15,98,16,75,9,10,11,12,18,55]

def test451 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node451 : Proves ledger selector451 :=
  PaidTree.accepted (P := test451) (by decide +kernel)

def selector452 : Fin 15 → Fin 191 := ![0,121,2,45,79,15,98,7,75,9,10,11,12,18,55]

theorem node452 : Proves ledger selector452 := by
  refine divide (g := {0,2,9,5,7}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node441 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node442 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node443 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node450 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node451 (by decide +kernel)

def selector453 : Fin 15 → Fin 191 := ![0,121,2,43,79,15,98,7,75,9,10,11,12,18,55]

theorem node453 : Proves ledger selector453 := by
  refine divide (g := {0,2,9,7,3}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node437 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node438 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node439 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node440 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node452 (by decide +kernel)

def selector454 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,98,7,75,9,10,11,12,18,55]

theorem node454 : Proves ledger selector454 := by
  refine divide (g := {0,2,9,7,4,3,1}) (t := 121) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 121) node420 (by decide +kernel)
  · exact take_child (i := 2) (t := 121) node421 (by decide +kernel)
  · exact take_child (i := 9) (t := 121) node422 (by decide +kernel)
  · exact take_child (i := 7) (t := 121) node423 (by decide +kernel)
  · exact take_child (i := 4) (t := 121) node430 (by decide +kernel)
  · exact take_child (i := 3) (t := 121) node436 (by decide +kernel)
  · exact take_child (i := 1) (t := 121) node453 (by decide +kernel)

def selector455 : Fin 15 → Fin 191 := ![45,1,2,43,79,15,52,7,75,9,10,11,12,98,55]

def test455 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node455 : Proves ledger selector455 :=
  PaidTree.accepted (P := test455) (by decide +kernel)

def selector456 : Fin 15 → Fin 191 := ![0,1,45,43,79,15,52,7,75,9,10,11,12,98,55]

def test456 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node456 : Proves ledger selector456 :=
  PaidTree.accepted (P := test456) (by decide +kernel)

def selector457 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,52,7,75,45,10,11,12,98,55]

def test457 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node457 : Proves ledger selector457 :=
  PaidTree.accepted (P := test457) (by decide +kernel)

def selector458 : Fin 15 → Fin 191 := ![16,1,2,45,79,15,52,7,75,9,10,11,12,98,55]

def test458 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node458 : Proves ledger selector458 :=
  PaidTree.accepted (P := test458) (by decide +kernel)

def selector459 : Fin 15 → Fin 191 := ![0,1,16,45,79,15,52,7,75,9,10,11,12,98,55]

def test459 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node459 : Proves ledger selector459 :=
  PaidTree.accepted (P := test459) (by decide +kernel)

def selector460 : Fin 15 → Fin 191 := ![0,1,2,45,79,15,52,7,75,16,10,11,12,98,55]

def test460 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node460 : Proves ledger selector460 :=
  PaidTree.accepted (P := test460) (by decide +kernel)

def selector461 : Fin 15 → Fin 191 := ![0,1,2,45,79,16,52,7,75,9,10,11,12,98,55]

def test461 : PaidTree.Plan ledger 15 :=
  (.fork r97 3 11 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.fork r99 1 3 (.endCut face663) (.endCut face627)))

theorem node461 : Proves ledger selector461 :=
  PaidTree.accepted (P := test461) (by decide +kernel)

def selector462 : Fin 15 → Fin 191 := ![0,1,2,45,79,15,52,16,75,9,10,11,12,98,55]

def test462 : PaidTree.Plan ledger 15 :=
  (.endCut face235)

theorem node462 : Proves ledger selector462 :=
  PaidTree.accepted (P := test462) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
