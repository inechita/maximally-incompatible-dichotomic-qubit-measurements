import QubitMeasurements.Seven.TenJoint903Ops02

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector398 : Fin 16 → Fin 99 := ![0,51,1,3,17,40,16,7,8,55,10,11,12,13,14,15]

theorem node398 : Proves ledger selector398 := by
  refine divide (g := {0,10,2,8,4,5,6,1}) (t := 56) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 56) node372 (by decide +kernel)
  · exact take_child (i := 10) (t := 56) node373 (by decide +kernel)
  · exact take_child (i := 2) (t := 56) node374 (by decide +kernel)
  · exact take_child (i := 8) (t := 56) node375 (by decide +kernel)
  · exact take_child (i := 4) (t := 56) node376 (by decide +kernel)
  · exact take_child (i := 5) (t := 56) node377 (by decide +kernel)
  · exact take_child (i := 6) (t := 56) node383 (by decide +kernel)
  · exact take_child (i := 1) (t := 56) node397 (by decide +kernel)

def selector399 : Fin 16 → Fin 99 := ![56,51,1,40,17,42,16,7,8,55,10,11,12,13,14,15]

def test399 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node399 : Proves ledger selector399 :=
  PaidTree.accepted (P := test399) (by decide +kernel)

def selector400 : Fin 16 → Fin 99 := ![0,51,1,40,17,42,16,7,8,55,56,11,12,13,14,15]

def test400 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node400 : Proves ledger selector400 :=
  PaidTree.accepted (P := test400) (by decide +kernel)

def selector401 : Fin 16 → Fin 99 := ![0,51,56,40,17,42,16,7,8,55,10,11,12,13,14,15]

def test401 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node401 : Proves ledger selector401 :=
  PaidTree.accepted (P := test401) (by decide +kernel)

def selector402 : Fin 16 → Fin 99 := ![0,51,1,40,17,42,16,7,56,55,10,11,12,13,14,15]

def test402 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node402 : Proves ledger selector402 :=
  PaidTree.accepted (P := test402) (by decide +kernel)

def selector403 : Fin 16 → Fin 99 := ![0,51,1,40,56,42,16,7,8,55,10,11,12,13,14,15]

def test403 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node403 : Proves ledger selector403 :=
  PaidTree.accepted (P := test403) (by decide +kernel)

def selector404 : Fin 16 → Fin 99 := ![0,51,1,56,17,42,16,7,8,55,10,11,12,13,14,15]

def test404 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node404 : Proves ledger selector404 :=
  PaidTree.accepted (P := test404) (by decide +kernel)

def selector405 : Fin 16 → Fin 99 := ![22,51,1,40,17,42,56,7,8,55,10,11,12,13,14,15]

def test405 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node405 : Proves ledger selector405 :=
  PaidTree.accepted (P := test405) (by decide +kernel)

def selector406 : Fin 16 → Fin 99 := ![0,51,22,40,17,42,56,7,8,55,10,11,12,13,14,15]

def test406 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node406 : Proves ledger selector406 :=
  PaidTree.accepted (P := test406) (by decide +kernel)

def selector407 : Fin 16 → Fin 99 := ![0,51,1,40,17,42,56,7,8,55,22,11,12,13,14,15]

def test407 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node407 : Proves ledger selector407 :=
  PaidTree.accepted (P := test407) (by decide +kernel)

def selector408 : Fin 16 → Fin 99 := ![0,51,1,40,22,42,56,7,8,55,10,11,12,13,14,15]

def test408 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node408 : Proves ledger selector408 :=
  PaidTree.accepted (P := test408) (by decide +kernel)

def selector409 : Fin 16 → Fin 99 := ![0,51,1,40,17,42,56,7,22,55,10,11,12,13,14,15]

def test409 : PaidTree.Plan ledger 16 :=
  (.endCut face159)

theorem node409 : Proves ledger selector409 :=
  PaidTree.accepted (P := test409) (by decide +kernel)

def selector410 : Fin 16 → Fin 99 := ![0,51,1,40,17,42,56,7,8,55,10,11,12,13,14,15]

theorem node410 : Proves ledger selector410 := by
  refine divide (g := {0,2,10,4,8}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node405 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node406 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node407 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node408 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node409 (by decide +kernel)

def selector411 : Fin 16 → Fin 99 := ![45,56,1,40,17,42,16,7,8,55,10,11,12,13,14,15]

def test411 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node411 : Proves ledger selector411 :=
  PaidTree.accepted (P := test411) (by decide +kernel)

def selector412 : Fin 16 → Fin 99 := ![0,56,1,40,17,42,16,7,8,55,45,11,12,13,14,15]

def test412 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node412 : Proves ledger selector412 :=
  PaidTree.accepted (P := test412) (by decide +kernel)

def selector413 : Fin 16 → Fin 99 := ![0,56,45,40,17,42,16,7,8,55,10,11,12,13,14,15]

def test413 : PaidTree.Plan ledger 16 :=
  (.endCut face123)

theorem node413 : Proves ledger selector413 :=
  PaidTree.accepted (P := test413) (by decide +kernel)

def selector414 : Fin 16 → Fin 99 := ![0,56,1,40,17,42,16,7,45,55,10,11,12,13,14,15]

def test414 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node414 : Proves ledger selector414 :=
  PaidTree.accepted (P := test414) (by decide +kernel)

def selector415 : Fin 16 → Fin 99 := ![0,56,1,40,45,42,16,7,8,55,10,11,12,13,14,15]

def test415 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node415 : Proves ledger selector415 :=
  PaidTree.accepted (P := test415) (by decide +kernel)

def selector416 : Fin 16 → Fin 99 := ![0,56,1,45,17,42,16,7,8,55,10,11,12,13,14,15]

def test416 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node416 : Proves ledger selector416 :=
  PaidTree.accepted (P := test416) (by decide +kernel)

def selector417 : Fin 16 → Fin 99 := ![22,56,1,40,17,42,45,7,8,55,10,11,12,13,14,44]

def test417 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node417 : Proves ledger selector417 :=
  PaidTree.accepted (P := test417) (by decide +kernel)

def selector418 : Fin 16 → Fin 99 := ![0,56,1,40,17,42,45,7,8,55,22,11,12,13,14,44]

def test418 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node418 : Proves ledger selector418 :=
  PaidTree.accepted (P := test418) (by decide +kernel)

def selector419 : Fin 16 → Fin 99 := ![0,56,22,40,17,42,45,7,8,55,10,11,12,13,14,44]

def test419 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node419 : Proves ledger selector419 :=
  PaidTree.accepted (P := test419) (by decide +kernel)

def selector420 : Fin 16 → Fin 99 := ![0,56,1,40,17,42,45,7,22,55,10,11,12,13,14,44]

def test420 : PaidTree.Plan ledger 16 :=
  (.endCut face66)

theorem node420 : Proves ledger selector420 :=
  PaidTree.accepted (P := test420) (by decide +kernel)

def selector421 : Fin 16 → Fin 99 := ![0,56,1,40,22,42,45,7,8,55,10,11,12,13,14,44]

def test421 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node421 : Proves ledger selector421 :=
  PaidTree.accepted (P := test421) (by decide +kernel)

def selector422 : Fin 16 → Fin 99 := ![0,56,1,40,17,42,45,7,8,55,10,11,12,13,14,44]

theorem node422 : Proves ledger selector422 := by
  refine divide (g := {0,10,2,8,4}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node417 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node418 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node419 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node420 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node421 (by decide +kernel)

def selector423 : Fin 16 → Fin 99 := ![0,56,1,40,17,42,45,7,8,55,10,11,12,13,14,15]

def test423 : PaidTree.Plan ledger 16 :=
  (.fork r13 3 15 (.endCut face63) (.proved selector422 node422))

theorem node423 : Proves ledger selector423 :=
  PaidTree.accepted (P := test423) (by decide +kernel)

def selector424 : Fin 16 → Fin 99 := ![0,56,1,40,17,42,16,7,8,55,10,11,12,13,14,15]

theorem node424 : Proves ledger selector424 := by
  refine divide (g := {0,10,2,8,4,3,6}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node411 (by decide +kernel)
  · exact take_child (i := 10) (t := 45) node412 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node413 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node414 (by decide +kernel)
  · exact take_child (i := 4) (t := 45) node415 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node416 (by decide +kernel)
  · exact take_child (i := 6) (t := 45) node423 (by decide +kernel)

def selector425 : Fin 16 → Fin 99 := ![0,51,1,40,17,42,16,7,8,55,10,11,12,13,14,15]

theorem node425 : Proves ledger selector425 := by
  refine divide (g := {0,10,2,8,4,3,6,1}) (t := 56) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 56) node399 (by decide +kernel)
  · exact take_child (i := 10) (t := 56) node400 (by decide +kernel)
  · exact take_child (i := 2) (t := 56) node401 (by decide +kernel)
  · exact take_child (i := 8) (t := 56) node402 (by decide +kernel)
  · exact take_child (i := 4) (t := 56) node403 (by decide +kernel)
  · exact take_child (i := 3) (t := 56) node404 (by decide +kernel)
  · exact take_child (i := 6) (t := 56) node410 (by decide +kernel)
  · exact take_child (i := 1) (t := 56) node424 (by decide +kernel)

def selector426 : Fin 16 → Fin 99 := ![22,51,1,40,17,32,16,7,8,55,10,11,12,13,14,42]

def test426 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node426 : Proves ledger selector426 :=
  PaidTree.accepted (P := test426) (by decide +kernel)

def selector427 : Fin 16 → Fin 99 := ![0,51,1,40,17,32,16,7,8,55,22,11,12,13,14,42]

def test427 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node427 : Proves ledger selector427 :=
  PaidTree.accepted (P := test427) (by decide +kernel)

def selector428 : Fin 16 → Fin 99 := ![0,51,22,40,17,32,16,7,8,55,10,11,12,13,14,42]

def test428 : PaidTree.Plan ledger 16 :=
  (.endCut face162)

theorem node428 : Proves ledger selector428 :=
  PaidTree.accepted (P := test428) (by decide +kernel)

def selector429 : Fin 16 → Fin 99 := ![0,51,1,40,17,32,16,7,22,55,10,11,12,13,14,42]

def test429 : PaidTree.Plan ledger 16 :=
  (.endCut face163)

theorem node429 : Proves ledger selector429 :=
  PaidTree.accepted (P := test429) (by decide +kernel)

def selector430 : Fin 16 → Fin 99 := ![33,51,1,40,22,32,52,7,8,55,10,11,12,13,14,42]

def test430 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node430 : Proves ledger selector430 :=
  PaidTree.accepted (P := test430) (by decide +kernel)

def selector431 : Fin 16 → Fin 99 := ![0,51,1,40,22,32,52,7,8,55,33,11,12,13,14,42]

def test431 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node431 : Proves ledger selector431 :=
  PaidTree.accepted (P := test431) (by decide +kernel)

def selector432 : Fin 16 → Fin 99 := ![0,51,1,40,22,32,52,7,33,55,10,11,12,13,14,42]

def test432 : PaidTree.Plan ledger 16 :=
  (.endCut face164)

theorem node432 : Proves ledger selector432 :=
  PaidTree.accepted (P := test432) (by decide +kernel)

def selector433 : Fin 16 → Fin 99 := ![0,51,33,40,22,32,52,7,8,55,10,11,12,13,14,42]

def test433 : PaidTree.Plan ledger 16 :=
  (.endCut face357)

theorem node433 : Proves ledger selector433 :=
  PaidTree.accepted (P := test433) (by decide +kernel)

def selector434 : Fin 16 → Fin 99 := ![0,51,1,40,22,33,52,7,8,55,10,11,12,13,14,42]

def test434 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node434 : Proves ledger selector434 :=
  PaidTree.accepted (P := test434) (by decide +kernel)

def selector435 : Fin 16 → Fin 99 := ![0,51,1,40,22,32,52,7,8,55,10,11,12,13,14,42]

theorem node435 : Proves ledger selector435 := by
  refine divide (g := {0,10,8,2,5}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node430 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node431 (by decide +kernel)
  · exact take_child (i := 8) (t := 33) node432 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node433 (by decide +kernel)
  · exact take_child (i := 5) (t := 33) node434 (by decide +kernel)

def selector436 : Fin 16 → Fin 99 := ![0,51,1,40,22,32,16,7,8,55,10,11,12,13,14,42]

def test436 : PaidTree.Plan ledger 16 :=
  (.fork r23 8 6 (.endCut face164) (.proved selector435 node435))

theorem node436 : Proves ledger selector436 :=
  PaidTree.accepted (P := test436) (by decide +kernel)

def selector437 : Fin 16 → Fin 99 := ![0,51,1,40,17,32,16,7,8,55,10,11,12,13,14,42]

theorem node437 : Proves ledger selector437 := by
  refine divide (g := {0,10,2,8,4}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node426 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node427 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node428 (by decide +kernel)
  · exact take_child (i := 8) (t := 22) node429 (by decide +kernel)
  · exact take_child (i := 4) (t := 22) node436 (by decide +kernel)

def selector438 : Fin 16 → Fin 99 := ![0,51,1,3,17,5,16,7,8,55,10,11,12,13,14,15]

def test438 : PaidTree.Plan ledger 16 :=
  (.fork r14 4 5 (.proved selector371 node371) (.fork r11 5 3 (.proved selector398 node398) (.fork r12 5 15 (.proved selector425 node425) (.proved selector437 node437))))

theorem node438 : Proves ledger selector438 :=
  PaidTree.accepted (P := test438) (by decide +kernel)

def selector439 : Fin 16 → Fin 99 := ![0,51,1,3,17,5,16,7,8,9,10,11,12,13,14,15]

theorem node439 : Proves ledger selector439 := by
  refine divide (g := {4,0,10,8,2,1,9}) (t := 55) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 55) node288 (by decide +kernel)
  · exact take_child (i := 0) (t := 55) node289 (by decide +kernel)
  · exact take_child (i := 10) (t := 55) node290 (by decide +kernel)
  · exact take_child (i := 8) (t := 55) node291 (by decide +kernel)
  · exact take_child (i := 2) (t := 55) node292 (by decide +kernel)
  · exact take_child (i := 1) (t := 55) node358 (by decide +kernel)
  · exact take_child (i := 9) (t := 55) node438 (by decide +kernel)

def selector440 : Fin 16 → Fin 99 := ![0,51,1,3,4,5,6,7,8,9,10,11,12,13,14,15]

def test440 : PaidTree.Plan ledger 16 :=
  (.fork r0 3 4 (.fork r21 2 6 (.endCut face179) (.proved selector287 node287)) (.fork r21 2 6 (.endCut face123) (.proved selector439 node439)))

theorem node440 : Proves ledger selector440 :=
  PaidTree.accepted (P := test440) (by decide +kernel)

def selector441 : Fin 16 → Fin 99 := ![0,51,1,2,4,25,6,7,8,9,10,11,12,13,14,15]

def test441 : PaidTree.Plan ledger 16 :=
  (.endCut face167)

theorem node441 : Proves ledger selector441 :=
  PaidTree.accepted (P := test441) (by decide +kernel)

def selector442 : Fin 16 → Fin 99 := ![0,51,25,2,4,17,6,7,8,9,10,11,12,13,14,15]

def test442 : PaidTree.Plan ledger 16 :=
  (.endCut face168)

theorem node442 : Proves ledger selector442 :=
  PaidTree.accepted (P := test442) (by decide +kernel)

def selector443 : Fin 16 → Fin 99 := ![0,51,1,2,4,17,6,7,25,9,10,11,12,13,14,15]

def test443 : PaidTree.Plan ledger 16 :=
  (.fork r21 2 6 (.endCut face168) (.endCut face169))

theorem node443 : Proves ledger selector443 :=
  PaidTree.accepted (P := test443) (by decide +kernel)

def selector444 : Fin 16 → Fin 99 := ![0,51,1,2,4,17,6,7,8,9,10,11,12,13,14,15]

theorem node444 : Proves ledger selector444 := by
  refine divide (g := {5,2,8}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 25) node441 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node442 (by decide +kernel)
  · exact take_child (i := 8) (t := 25) node443 (by decide +kernel)

def selector445 : Fin 16 → Fin 99 := ![0,51,1,57,4,5,6,7,8,9,10,11,12,13,14,15]

def test445 : PaidTree.Plan ledger 16 :=
  (.fork r24 3 15 (.endCut face170) (.endCut face171))

theorem node445 : Proves ledger selector445 :=
  PaidTree.accepted (P := test445) (by decide +kernel)

def selector446 : Fin 16 → Fin 99 := ![0,51,1,17,4,5,6,7,57,9,10,11,12,13,14,15]

def test446 : PaidTree.Plan ledger 16 :=
  (.fork r25 6 8 (.fork r24 8 15 (.endCut face175) (.fork r14 3 5 (.endCut face173) (.endCut face174))) (.endCut face175))

theorem node446 : Proves ledger selector446 :=
  PaidTree.accepted (P := test446) (by decide +kernel)

def selector447 : Fin 16 → Fin 99 := ![0,51,1,17,4,5,6,7,8,9,57,11,12,13,14,15]

def test447 : PaidTree.Plan ledger 16 :=
  (.fork r25 6 10 (.endCut face176) (.endCut face177))

theorem node447 : Proves ledger selector447 :=
  PaidTree.accepted (P := test447) (by decide +kernel)

def selector448 : Fin 16 → Fin 99 := ![0,51,57,17,4,5,6,7,8,9,10,11,12,13,14,15]

def test448 : PaidTree.Plan ledger 16 :=
  (.fork r26 1 2 (.endCut face178) (.endCut face179))

theorem node448 : Proves ledger selector448 :=
  PaidTree.accepted (P := test448) (by decide +kernel)

def selector449 : Fin 16 → Fin 99 := ![0,51,1,17,4,5,6,7,8,9,10,11,12,13,14,15]

theorem node449 : Proves ledger selector449 := by
  refine divide (g := {3,8,10,2}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 3) (t := 57) node445 (by decide +kernel)
  · exact take_child (i := 8) (t := 57) node446 (by decide +kernel)
  · exact take_child (i := 10) (t := 57) node447 (by decide +kernel)
  · exact take_child (i := 2) (t := 57) node448 (by decide +kernel)

def selector450 : Fin 16 → Fin 99 := ![0,51,1,2,4,5,6,7,8,9,10,11,12,13,14,15]

def test450 : PaidTree.Plan ledger 16 :=
  (.fork r20 5 3 (.proved selector444 node444) (.proved selector449 node449))

theorem node450 : Proves ledger selector450 :=
  PaidTree.accepted (P := test450) (by decide +kernel)

def selector451 : Fin 16 → Fin 99 := ![0,51,1,2,72,4,25,7,8,9,10,11,12,13,14,15]

def test451 : PaidTree.Plan ledger 16 :=
  (.endCut face180)

theorem node451 : Proves ledger selector451 :=
  PaidTree.accepted (P := test451) (by decide +kernel)

def selector452 : Fin 16 → Fin 99 := ![0,51,1,2,72,4,17,7,25,9,10,11,12,13,14,15]

def test452 : PaidTree.Plan ledger 16 :=
  (.endCut face169)

theorem node452 : Proves ledger selector452 :=
  PaidTree.accepted (P := test452) (by decide +kernel)

def selector453 : Fin 16 → Fin 99 := ![0,51,25,2,72,4,17,7,8,9,10,11,12,13,14,15]

def test453 : PaidTree.Plan ledger 16 :=
  (.endCut face168)

theorem node453 : Proves ledger selector453 :=
  PaidTree.accepted (P := test453) (by decide +kernel)

def selector454 : Fin 16 → Fin 99 := ![0,51,1,2,72,4,17,7,8,9,10,11,12,13,14,15]

theorem node454 : Proves ledger selector454 := by
  refine divide (g := {6,8,2}) (t := 25) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 25) node451 (by decide +kernel)
  · exact take_child (i := 8) (t := 25) node452 (by decide +kernel)
  · exact take_child (i := 2) (t := 25) node453 (by decide +kernel)

def selector455 : Fin 16 → Fin 99 := ![0,72,1,2,24,4,17,7,57,9,10,11,12,13,14,15]

def test455 : PaidTree.Plan ledger 16 :=
  (.endCut face169)

theorem node455 : Proves ledger selector455 :=
  PaidTree.accepted (P := test455) (by decide +kernel)

def selector456 : Fin 16 → Fin 99 := ![0,72,57,2,24,4,17,7,8,9,10,11,12,13,14,15]

def test456 : PaidTree.Plan ledger 16 :=
  (.endCut face168)

theorem node456 : Proves ledger selector456 :=
  PaidTree.accepted (P := test456) (by decide +kernel)

def selector457 : Fin 16 → Fin 99 := ![0,72,1,2,24,4,17,7,8,9,57,11,12,13,14,15]

def test457 : PaidTree.Plan ledger 16 :=
  (.endCut face183)

theorem node457 : Proves ledger selector457 :=
  PaidTree.accepted (P := test457) (by decide +kernel)

def selector458 : Fin 16 → Fin 99 := ![0,72,23,2,24,4,57,7,8,9,10,11,12,13,14,15]

def test458 : PaidTree.Plan ledger 16 :=
  (.endCut face168)

theorem node458 : Proves ledger selector458 :=
  PaidTree.accepted (P := test458) (by decide +kernel)

def selector459 : Fin 16 → Fin 99 := ![0,72,1,2,23,4,57,7,8,9,10,11,12,13,14,15]

def test459 : PaidTree.Plan ledger 16 :=
  (.endCut face180)

theorem node459 : Proves ledger selector459 :=
  PaidTree.accepted (P := test459) (by decide +kernel)

def selector460 : Fin 16 → Fin 99 := ![0,72,1,2,24,4,57,7,8,9,23,11,12,13,14,15]

def test460 : PaidTree.Plan ledger 16 :=
  (.endCut face183)

theorem node460 : Proves ledger selector460 :=
  PaidTree.accepted (P := test460) (by decide +kernel)

def selector461 : Fin 16 → Fin 99 := ![0,72,1,2,24,4,57,7,23,9,10,11,12,13,14,15]

def test461 : PaidTree.Plan ledger 16 :=
  (.endCut face169)

theorem node461 : Proves ledger selector461 :=
  PaidTree.accepted (P := test461) (by decide +kernel)

def selector462 : Fin 16 → Fin 99 := ![0,72,1,2,24,4,57,7,8,23,10,11,12,13,14,15]

def test462 : PaidTree.Plan ledger 16 :=
  (.endCut face184)

theorem node462 : Proves ledger selector462 :=
  PaidTree.accepted (P := test462) (by decide +kernel)

def selector463 : Fin 16 → Fin 99 := ![0,72,1,2,24,4,57,7,8,9,10,11,12,13,14,15]

theorem node463 : Proves ledger selector463 := by
  refine divide (g := {2,4,10,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 23) node458 (by decide +kernel)
  · exact take_child (i := 4) (t := 23) node459 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node460 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node461 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node462 (by decide +kernel)

def selector464 : Fin 16 → Fin 99 := ![0,72,1,2,24,4,17,7,8,9,10,11,12,13,14,15]

theorem node464 : Proves ledger selector464 := by
  refine divide (g := {8,2,10,6}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 8) (t := 57) node455 (by decide +kernel)
  · exact take_child (i := 2) (t := 57) node456 (by decide +kernel)
  · exact take_child (i := 10) (t := 57) node457 (by decide +kernel)
  · exact take_child (i := 6) (t := 57) node463 (by decide +kernel)

def selector465 : Fin 16 → Fin 99 := ![0,51,1,2,24,4,17,7,8,9,10,11,12,13,14,15]

def test465 : PaidTree.Plan ledger 16 :=
  (.fork r27 4 1 (.proved selector454 node454) (.proved selector464 node464))

theorem node465 : Proves ledger selector465 :=
  PaidTree.accepted (P := test465) (by decide +kernel)

def selector466 : Fin 16 → Fin 99 := ![0,51,1,2,3,72,55,7,8,9,10,11,12,13,14,15]

def test466 : PaidTree.Plan ledger 16 :=
  (.endCut face196)

theorem node466 : Proves ledger selector466 :=
  PaidTree.accepted (P := test466) (by decide +kernel)

def selector467 : Fin 16 → Fin 99 := ![55,51,1,2,3,72,17,7,8,9,10,11,12,13,14,15]

def test467 : PaidTree.Plan ledger 16 :=
  (.endCut face186)

theorem node467 : Proves ledger selector467 :=
  PaidTree.accepted (P := test467) (by decide +kernel)

def selector468 : Fin 16 → Fin 99 := ![0,51,55,2,3,72,17,7,8,9,10,11,12,13,14,15]

def test468 : PaidTree.Plan ledger 16 :=
  (.endCut face151)

theorem node468 : Proves ledger selector468 :=
  PaidTree.accepted (P := test468) (by decide +kernel)

def selector469 : Fin 16 → Fin 99 := ![0,51,1,2,3,72,17,7,8,9,55,11,12,13,14,15]

def test469 : PaidTree.Plan ledger 16 :=
  (.endCut face188)

theorem node469 : Proves ledger selector469 :=
  PaidTree.accepted (P := test469) (by decide +kernel)

def selector470 : Fin 16 → Fin 99 := ![0,51,1,2,3,72,17,7,55,9,10,11,12,13,14,15]

def test470 : PaidTree.Plan ledger 16 :=
  (.endCut face189)

theorem node470 : Proves ledger selector470 :=
  PaidTree.accepted (P := test470) (by decide +kernel)

def selector471 : Fin 16 → Fin 99 := ![0,51,1,2,3,72,17,7,8,55,10,11,12,13,14,15]

def test471 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node471 : Proves ledger selector471 :=
  PaidTree.accepted (P := test471) (by decide +kernel)

def selector472 : Fin 16 → Fin 99 := ![0,55,1,2,3,72,23,7,8,9,10,11,12,13,14,15]

def test472 : PaidTree.Plan ledger 16 :=
  (.endCut face196)

theorem node472 : Proves ledger selector472 :=
  PaidTree.accepted (P := test472) (by decide +kernel)

def selector473 : Fin 16 → Fin 99 := ![0,55,23,2,3,72,17,7,8,9,10,11,12,13,14,15]

def test473 : PaidTree.Plan ledger 16 :=
  (.endCut face151)

theorem node473 : Proves ledger selector473 :=
  PaidTree.accepted (P := test473) (by decide +kernel)

def selector474 : Fin 16 → Fin 99 := ![23,55,1,2,3,72,17,7,8,9,10,11,12,13,14,15]

def test474 : PaidTree.Plan ledger 16 :=
  (.endCut face186)

theorem node474 : Proves ledger selector474 :=
  PaidTree.accepted (P := test474) (by decide +kernel)

def selector475 : Fin 16 → Fin 99 := ![0,55,1,2,3,72,17,7,8,9,23,11,12,13,14,15]

def test475 : PaidTree.Plan ledger 16 :=
  (.endCut face195)

theorem node475 : Proves ledger selector475 :=
  PaidTree.accepted (P := test475) (by decide +kernel)

def selector476 : Fin 16 → Fin 99 := ![0,55,1,2,3,72,17,7,23,9,10,11,12,13,14,15]

def test476 : PaidTree.Plan ledger 16 :=
  (.endCut face192)

theorem node476 : Proves ledger selector476 :=
  PaidTree.accepted (P := test476) (by decide +kernel)

def selector477 : Fin 16 → Fin 99 := ![0,55,1,2,3,72,17,7,8,23,10,11,12,13,14,15]

def test477 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node477 : Proves ledger selector477 :=
  PaidTree.accepted (P := test477) (by decide +kernel)

def selector478 : Fin 16 → Fin 99 := ![0,55,1,2,3,72,17,7,8,9,10,11,12,13,14,15]

theorem node478 : Proves ledger selector478 := by
  refine divide (g := {6,2,0,10,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 23) node472 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node473 (by decide +kernel)
  · exact take_child (i := 0) (t := 23) node474 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node475 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node476 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node477 (by decide +kernel)

def selector479 : Fin 16 → Fin 99 := ![0,51,1,2,3,72,17,7,8,9,10,11,12,13,14,15]

theorem node479 : Proves ledger selector479 := by
  refine divide (g := {6,0,2,10,8,9,1}) (t := 55) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 55) node466 (by decide +kernel)
  · exact take_child (i := 0) (t := 55) node467 (by decide +kernel)
  · exact take_child (i := 2) (t := 55) node468 (by decide +kernel)
  · exact take_child (i := 10) (t := 55) node469 (by decide +kernel)
  · exact take_child (i := 8) (t := 55) node470 (by decide +kernel)
  · exact take_child (i := 9) (t := 55) node471 (by decide +kernel)
  · exact take_child (i := 1) (t := 55) node478 (by decide +kernel)

def selector480 : Fin 16 → Fin 99 := ![0,72,57,2,3,24,17,7,8,9,10,11,12,13,14,15]

def test480 : PaidTree.Plan ledger 16 :=
  (.endCut face194)

theorem node480 : Proves ledger selector480 :=
  PaidTree.accepted (P := test480) (by decide +kernel)

def selector481 : Fin 16 → Fin 99 := ![0,72,1,2,3,24,17,7,8,9,57,11,12,13,14,15]

def test481 : PaidTree.Plan ledger 16 :=
  (.endCut face195)

theorem node481 : Proves ledger selector481 :=
  PaidTree.accepted (P := test481) (by decide +kernel)

def selector482 : Fin 16 → Fin 99 := ![0,72,23,2,3,24,57,7,8,9,10,11,12,13,14,15]

def test482 : PaidTree.Plan ledger 16 :=
  (.endCut face194)

theorem node482 : Proves ledger selector482 :=
  PaidTree.accepted (P := test482) (by decide +kernel)

def selector483 : Fin 16 → Fin 99 := ![0,72,1,2,3,24,57,7,8,9,23,11,12,13,14,15]

def test483 : PaidTree.Plan ledger 16 :=
  (.endCut face195)

theorem node483 : Proves ledger selector483 :=
  PaidTree.accepted (P := test483) (by decide +kernel)

def selector484 : Fin 16 → Fin 99 := ![0,72,1,2,3,23,57,7,8,9,10,11,12,13,14,15]

def test484 : PaidTree.Plan ledger 16 :=
  (.endCut face196)

theorem node484 : Proves ledger selector484 :=
  PaidTree.accepted (P := test484) (by decide +kernel)

def selector485 : Fin 16 → Fin 99 := ![0,72,1,2,3,24,57,7,23,9,10,11,12,13,14,15]

def test485 : PaidTree.Plan ledger 16 :=
  (.fork r28 4 1 (.endCut face169) (.endCut face198))

theorem node485 : Proves ledger selector485 :=
  PaidTree.accepted (P := test485) (by decide +kernel)

def selector486 : Fin 16 → Fin 99 := ![0,72,1,2,3,24,57,7,8,23,10,11,12,13,14,15]

def test486 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node486 : Proves ledger selector486 :=
  PaidTree.accepted (P := test486) (by decide +kernel)

def selector487 : Fin 16 → Fin 99 := ![0,72,1,2,3,24,57,7,8,9,10,11,12,13,14,15]

theorem node487 : Proves ledger selector487 := by
  refine divide (g := {2,10,5,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 23) node482 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node483 (by decide +kernel)
  · exact take_child (i := 5) (t := 23) node484 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node485 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node486 (by decide +kernel)

def selector488 : Fin 16 → Fin 99 := ![0,72,1,2,3,24,17,7,57,9,10,11,12,13,14,15]

def test488 : PaidTree.Plan ledger 16 :=
  (.fork r29 9 8 (.endCut face199) (.endCut face192))

theorem node488 : Proves ledger selector488 :=
  PaidTree.accepted (P := test488) (by decide +kernel)

def selector489 : Fin 16 → Fin 99 := ![0,72,1,2,3,24,17,7,8,9,10,11,12,13,14,15]

theorem node489 : Proves ledger selector489 := by
  refine divide (g := {2,10,6,8}) (t := 57) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 57) node480 (by decide +kernel)
  · exact take_child (i := 10) (t := 57) node481 (by decide +kernel)
  · exact take_child (i := 6) (t := 57) node487 (by decide +kernel)
  · exact take_child (i := 8) (t := 57) node488 (by decide +kernel)

def selector490 : Fin 16 → Fin 99 := ![0,51,1,2,3,24,17,7,8,9,10,11,12,13,14,15]

def test490 : PaidTree.Plan ledger 16 :=
  (.fork r27 5 1 (.proved selector479 node479) (.proved selector489 node489))

theorem node490 : Proves ledger selector490 :=
  PaidTree.accepted (P := test490) (by decide +kernel)

def selector491 : Fin 16 → Fin 99 := ![55,51,1,2,3,20,17,7,8,9,10,11,12,13,14,15]

def test491 : PaidTree.Plan ledger 16 :=
  (.endCut face186)

theorem node491 : Proves ledger selector491 :=
  PaidTree.accepted (P := test491) (by decide +kernel)

def selector492 : Fin 16 → Fin 99 := ![24,51,1,2,3,20,17,7,8,9,55,11,12,13,14,15]

def test492 : PaidTree.Plan ledger 16 :=
  (.endCut face188)

theorem node492 : Proves ledger selector492 :=
  PaidTree.accepted (P := test492) (by decide +kernel)

def selector493 : Fin 16 → Fin 99 := ![24,51,55,2,3,20,17,7,8,9,10,11,12,13,14,15]

def test493 : PaidTree.Plan ledger 16 :=
  (.fork r2 5 8 (.endCut face200) (.endCut face201))

theorem node493 : Proves ledger selector493 :=
  PaidTree.accepted (P := test493) (by decide +kernel)

def selector494 : Fin 16 → Fin 99 := ![24,51,1,2,3,20,17,7,55,9,10,11,12,13,14,15]

def test494 : PaidTree.Plan ledger 16 :=
  (.endCut face189)

theorem node494 : Proves ledger selector494 :=
  PaidTree.accepted (P := test494) (by decide +kernel)

def selector495 : Fin 16 → Fin 99 := ![24,51,1,2,3,20,17,7,8,55,10,11,12,13,14,15]

def test495 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node495 : Proves ledger selector495 :=
  PaidTree.accepted (P := test495) (by decide +kernel)

def selector496 : Fin 16 → Fin 99 := ![63,55,1,2,3,20,17,7,8,9,10,11,12,13,14,15]

def test496 : PaidTree.Plan ledger 16 :=
  (.endCut face186)

theorem node496 : Proves ledger selector496 :=
  PaidTree.accepted (P := test496) (by decide +kernel)

def selector497 : Fin 16 → Fin 99 := ![24,55,63,2,3,20,17,7,8,9,10,11,12,13,14,15]

def test497 : PaidTree.Plan ledger 16 :=
  (.endCut face202)

theorem node497 : Proves ledger selector497 :=
  PaidTree.accepted (P := test497) (by decide +kernel)

def selector498 : Fin 16 → Fin 99 := ![24,55,1,2,3,20,17,7,8,9,63,11,12,13,14,15]

def test498 : PaidTree.Plan ledger 16 :=
  (.endCut face195)

theorem node498 : Proves ledger selector498 :=
  PaidTree.accepted (P := test498) (by decide +kernel)

def selector499 : Fin 16 → Fin 99 := ![24,55,1,2,3,20,17,7,63,9,10,11,12,13,14,15]

def test499 : PaidTree.Plan ledger 16 :=
  (.endCut face198)

theorem node499 : Proves ledger selector499 :=
  PaidTree.accepted (P := test499) (by decide +kernel)

def selector500 : Fin 16 → Fin 99 := ![23,55,1,2,63,20,17,7,8,9,10,11,12,13,14,15]

def test500 : PaidTree.Plan ledger 16 :=
  (.endCut face186)

theorem node500 : Proves ledger selector500 :=
  PaidTree.accepted (P := test500) (by decide +kernel)

def selector501 : Fin 16 → Fin 99 := ![24,55,23,2,63,20,17,7,8,9,10,11,12,13,14,15]

def test501 : PaidTree.Plan ledger 16 :=
  (.endCut face204)

theorem node501 : Proves ledger selector501 :=
  PaidTree.accepted (P := test501) (by decide +kernel)

def selector502 : Fin 16 → Fin 99 := ![24,55,1,2,63,20,17,7,8,9,23,11,12,13,14,15]

def test502 : PaidTree.Plan ledger 16 :=
  (.endCut face195)

theorem node502 : Proves ledger selector502 :=
  PaidTree.accepted (P := test502) (by decide +kernel)

def selector503 : Fin 16 → Fin 99 := ![24,55,1,2,63,20,17,7,23,9,10,11,12,13,14,15]

def test503 : PaidTree.Plan ledger 16 :=
  (.endCut face198)

theorem node503 : Proves ledger selector503 :=
  PaidTree.accepted (P := test503) (by decide +kernel)

def selector504 : Fin 16 → Fin 99 := ![24,55,1,2,63,20,17,7,8,23,10,11,12,13,14,15]

def test504 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node504 : Proves ledger selector504 :=
  PaidTree.accepted (P := test504) (by decide +kernel)

def selector505 : Fin 16 → Fin 99 := ![24,55,1,2,63,20,17,7,8,9,10,11,12,13,14,15]

theorem node505 : Proves ledger selector505 := by
  refine divide (g := {0,2,10,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 23) node500 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node501 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node502 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node503 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node504 (by decide +kernel)

def selector506 : Fin 16 → Fin 99 := ![24,55,1,2,3,20,17,7,8,63,10,11,12,13,14,15]

def test506 : PaidTree.Plan ledger 16 :=
  (.endCut face63)

theorem node506 : Proves ledger selector506 :=
  PaidTree.accepted (P := test506) (by decide +kernel)

def selector507 : Fin 16 → Fin 99 := ![24,55,1,2,3,20,17,7,8,9,10,11,12,13,14,15]

theorem node507 : Proves ledger selector507 := by
  refine divide (g := {0,2,10,8,4,9}) (t := 63) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 63) node496 (by decide +kernel)
  · exact take_child (i := 2) (t := 63) node497 (by decide +kernel)
  · exact take_child (i := 10) (t := 63) node498 (by decide +kernel)
  · exact take_child (i := 8) (t := 63) node499 (by decide +kernel)
  · exact take_child (i := 4) (t := 63) node505 (by decide +kernel)
  · exact take_child (i := 9) (t := 63) node506 (by decide +kernel)

def selector508 : Fin 16 → Fin 99 := ![24,51,1,2,3,20,17,7,8,9,10,11,12,13,14,15]

theorem node508 : Proves ledger selector508 := by
  refine divide (g := {0,10,2,8,9,1}) (t := 55) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 55) node491 (by decide +kernel)
  · exact take_child (i := 10) (t := 55) node492 (by decide +kernel)
  · exact take_child (i := 2) (t := 55) node493 (by decide +kernel)
  · exact take_child (i := 8) (t := 55) node494 (by decide +kernel)
  · exact take_child (i := 9) (t := 55) node495 (by decide +kernel)
  · exact take_child (i := 1) (t := 55) node507 (by decide +kernel)

def selector509 : Fin 16 → Fin 99 := ![24,72,54,2,20,4,17,7,8,9,10,11,12,13,14,15]

def test509 : PaidTree.Plan ledger 16 :=
  (.fork r1 8 4 (.endCut face169) (.endCut face168))

theorem node509 : Proves ledger selector509 :=
  PaidTree.accepted (P := test509) (by decide +kernel)

def selector510 : Fin 16 → Fin 99 := ![24,72,1,2,20,4,17,7,54,9,10,11,12,13,14,15]

def test510 : PaidTree.Plan ledger 16 :=
  (.endCut face169)

theorem node510 : Proves ledger selector510 :=
  PaidTree.accepted (P := test510) (by decide +kernel)

def selector511 : Fin 16 → Fin 99 := ![24,72,1,2,20,4,17,7,8,9,54,11,12,13,14,15]

def test511 : PaidTree.Plan ledger 16 :=
  (.endCut face183)

theorem node511 : Proves ledger selector511 :=
  PaidTree.accepted (P := test511) (by decide +kernel)

def selector512 : Fin 16 → Fin 99 := ![23,54,1,2,20,4,17,7,8,9,10,11,12,13,14,15]

def test512 : PaidTree.Plan ledger 16 :=
  (.endCut face203)

theorem node512 : Proves ledger selector512 :=
  PaidTree.accepted (P := test512) (by decide +kernel)

def selector513 : Fin 16 → Fin 99 := ![24,54,23,2,20,4,17,7,8,9,10,11,12,13,14,15]

def test513 : PaidTree.Plan ledger 16 :=
  (.endCut face204)

theorem node513 : Proves ledger selector513 :=
  PaidTree.accepted (P := test513) (by decide +kernel)

def selector514 : Fin 16 → Fin 99 := ![24,54,1,2,20,4,17,7,8,9,23,11,12,13,14,15]

def test514 : PaidTree.Plan ledger 16 :=
  (.endCut face183)

theorem node514 : Proves ledger selector514 :=
  PaidTree.accepted (P := test514) (by decide +kernel)

def selector515 : Fin 16 → Fin 99 := ![24,54,1,2,20,4,17,7,23,9,10,11,12,13,14,15]

def test515 : PaidTree.Plan ledger 16 :=
  (.endCut face169)

theorem node515 : Proves ledger selector515 :=
  PaidTree.accepted (P := test515) (by decide +kernel)

def selector516 : Fin 16 → Fin 99 := ![24,54,1,2,20,4,17,7,8,23,10,11,12,13,14,15]

def test516 : PaidTree.Plan ledger 16 :=
  (.endCut face219)

theorem node516 : Proves ledger selector516 :=
  PaidTree.accepted (P := test516) (by decide +kernel)

def selector517 : Fin 16 → Fin 99 := ![24,54,1,2,20,4,17,7,8,9,10,11,12,13,14,15]

theorem node517 : Proves ledger selector517 := by
  refine divide (g := {0,2,10,8,9}) (t := 23) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 23) node512 (by decide +kernel)
  · exact take_child (i := 2) (t := 23) node513 (by decide +kernel)
  · exact take_child (i := 10) (t := 23) node514 (by decide +kernel)
  · exact take_child (i := 8) (t := 23) node515 (by decide +kernel)
  · exact take_child (i := 9) (t := 23) node516 (by decide +kernel)

def selector518 : Fin 16 → Fin 99 := ![24,72,1,2,20,4,17,7,8,9,10,11,12,13,14,15]

theorem node518 : Proves ledger selector518 := by
  refine divide (g := {2,8,10,1}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 54) node509 (by decide +kernel)
  · exact take_child (i := 8) (t := 54) node510 (by decide +kernel)
  · exact take_child (i := 10) (t := 54) node511 (by decide +kernel)
  · exact take_child (i := 1) (t := 54) node517 (by decide +kernel)

def selector519 : Fin 16 → Fin 99 := ![24,51,1,2,20,4,17,7,8,9,10,11,12,13,14,15]

def test519 : PaidTree.Plan ledger 16 :=
  (.fork r27 0 1 (.endCut face203) (.proved selector518 node518))

theorem node519 : Proves ledger selector519 :=
  PaidTree.accepted (P := test519) (by decide +kernel)

def selector520 : Fin 16 → Fin 99 := ![24,51,20,2,3,4,17,7,74,9,10,11,12,13,14,15]

def test520 : PaidTree.Plan ledger 16 :=
  (.endCut face206)

theorem node520 : Proves ledger selector520 :=
  PaidTree.accepted (P := test520) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
