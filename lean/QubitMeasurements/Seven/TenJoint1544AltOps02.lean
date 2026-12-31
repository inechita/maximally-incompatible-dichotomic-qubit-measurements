import QubitMeasurements.Seven.TenJoint1544AltOps01

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector361 : Fin 13 → Fin 227 := ![77,78,79,80,81,82,83,84,85,86,87,88,89]

def test361 : PaidTree.Plan ledger 13 :=
  (.fork r75 3 4 (.fork r60 1 9 (.fork r30 3 4 (.endCut face89) (.fork r29 2 1 (.fork r27 3 2 (.endCut face89) (.endCut face7)) (.fork r27 3 1 (.endCut face132) (.fork r28 4 5 (.endCut face66) (.endCut face67))))) (.fork r59 3 12 (.endCut face70) (.fork r29 2 9 (.fork r27 3 2 (.endCut face70) (.endCut face69)) (.fork r58 3 5 (.fork r31 3 4 (.endCut face70) (.proved selector10 node10)) (.fork r30 3 4 (.fork r33 3 5 (.proved selector24 node24) (.fork r32 3 5 (.proved selector29 node29) (.proved selector42 node42))) (.fork r27 3 9 (.fork r36 5 4 (.fork r32 4 5 (.proved selector49 node49) (.fork r34 4 5 (.proved selector56 node56) (.proved selector63 node63))) (.fork r35 5 4 (.proved selector70 node70) (.proved selector75 node75))) (.fork r36 5 4 (.fork r48 3 5 (.proved selector104 node104) (.fork r47 0 12 (.endCut face36) (.fork r46 3 4 (.fork r42 3 5 (.proved selector123 node123) (.fork r41 3 5 (.proved selector130 node130) (.proved selector137 node137))) (.fork r45 3 5 (.fork r44 3 4 (.proved selector144 node144) (.proved selector150 node150)) (.proved selector172 node172))))) (.fork r57 3 5 (.fork r49 3 4 (.proved selector179 node179) (.proved selector200 node200)) (.fork r48 3 4 (.fork r51 5 3 (.proved selector207 node207) (.fork r50 3 5 (.proved selector214 node214) (.proved selector221 node221))) (.fork r45 3 4 (.fork r52 3 5 (.proved selector228 node228) (.proved selector235 node235)) (.fork r56 2 12 (.endCut face69) (.fork r55 3 4 (.proved selector242 node242) (.proved selector256 node256))))))))))))) (.fork r60 1 9 (.fork r29 2 1 (.endCut face228) (.endCut face229)) (.fork r74 3 12 (.fork r59 4 12 (.endCut face70) (.fork r29 2 9 (.fork r27 4 2 (.endCut face70) (.endCut face69)) (.fork r27 4 9 (.endCut face70) (.fork r58 4 5 (.proved selector264 node264) (.fork r56 2 12 (.endCut face69) (.fork r57 4 5 (.proved selector278 node278) (.fork r65 4 5 (.proved selector283 node283) (.proved selector298 node298)))))))) (.fork r29 2 9 (.fork r27 4 2 (.endCut face265) (.endCut face231)) (.fork r27 4 9 (.endCut face265) (.fork r58 4 5 (.fork r67 4 3 (.endCut face267) (.fork r66 4 3 (.endCut face267) (.proved selector313 node313))) (.fork r57 4 5 (.fork r70 4 3 (.fork r69 5 4 (.proved selector319 node319) (.fork r67 5 3 (.proved selector325 node325) (.fork r68 5 4 (.proved selector331 node331) (.proved selector337 node337)))) (.proved selector349 node349)) (.proved selector360 node360))))))))

theorem node361 : Proves ledger selector361 :=
  PaidTree.accepted (P := test361) (by decide +kernel)

def selector362 : Fin 13 → Fin 227 := ![154,155,156,183,172,159,160,161,162,169,186,165,182]

def test362 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node362 : Proves ledger selector362 :=
  PaidTree.accepted (P := test362) (by decide +kernel)

def selector363 : Fin 13 → Fin 227 := ![154,155,156,183,172,159,186,161,162,169,164,165,182]

def test363 : PaidTree.Plan ledger 13 :=
  (.endCut face91)

theorem node363 : Proves ledger selector363 :=
  PaidTree.accepted (P := test363) (by decide +kernel)

def selector364 : Fin 13 → Fin 227 := ![186,155,156,183,172,159,160,161,162,169,164,165,182]

def test364 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node364 : Proves ledger selector364 :=
  PaidTree.accepted (P := test364) (by decide +kernel)

def selector365 : Fin 13 → Fin 227 := ![154,155,156,183,186,159,160,161,162,169,164,165,182]

def test365 : PaidTree.Plan ledger 13 :=
  (.endCut face70)

theorem node365 : Proves ledger selector365 :=
  PaidTree.accepted (P := test365) (by decide +kernel)

def selector366 : Fin 13 → Fin 227 := ![154,155,156,183,172,159,160,161,186,169,164,165,182]

def test366 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node366 : Proves ledger selector366 :=
  PaidTree.accepted (P := test366) (by decide +kernel)

def selector367 : Fin 13 → Fin 227 := ![154,155,186,183,172,159,160,161,162,169,164,165,182]

def test367 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node367 : Proves ledger selector367 :=
  PaidTree.accepted (P := test367) (by decide +kernel)

def selector368 : Fin 13 → Fin 227 := ![154,186,156,183,172,159,160,161,162,169,164,165,182]

def test368 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node368 : Proves ledger selector368 :=
  PaidTree.accepted (P := test368) (by decide +kernel)

def selector369 : Fin 13 → Fin 227 := ![154,155,156,183,172,159,160,161,162,169,164,165,182]

theorem node369 : Proves ledger selector369 := by
  refine divide (g := {10,6,0,4,8,2,1}) (t := 186) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 186) node362 (by decide +kernel)
  · exact take_child (i := 6) (t := 186) node363 (by decide +kernel)
  · exact take_child (i := 0) (t := 186) node364 (by decide +kernel)
  · exact take_child (i := 4) (t := 186) node365 (by decide +kernel)
  · exact take_child (i := 8) (t := 186) node366 (by decide +kernel)
  · exact take_child (i := 2) (t := 186) node367 (by decide +kernel)
  · exact take_child (i := 1) (t := 186) node368 (by decide +kernel)

def selector370 : Fin 13 → Fin 227 := ![154,155,156,192,185,191,160,161,162,169,164,165,188]

def test370 : PaidTree.Plan ledger 13 :=
  (.endCut face70)

theorem node370 : Proves ledger selector370 :=
  PaidTree.accepted (P := test370) (by decide +kernel)

def selector371 : Fin 13 → Fin 227 := ![154,155,156,192,167,191,185,161,162,169,164,165,188]

def test371 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node371 : Proves ledger selector371 :=
  PaidTree.accepted (P := test371) (by decide +kernel)

def selector372 : Fin 13 → Fin 227 := ![154,155,156,192,167,191,160,161,162,169,185,165,188]

def test372 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node372 : Proves ledger selector372 :=
  PaidTree.accepted (P := test372) (by decide +kernel)

def selector373 : Fin 13 → Fin 227 := ![154,155,185,192,167,191,160,161,162,169,164,165,188]

def test373 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node373 : Proves ledger selector373 :=
  PaidTree.accepted (P := test373) (by decide +kernel)

def selector374 : Fin 13 → Fin 227 := ![185,155,156,192,167,191,160,161,162,169,164,165,188]

def test374 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node374 : Proves ledger selector374 :=
  PaidTree.accepted (P := test374) (by decide +kernel)

def selector375 : Fin 13 → Fin 227 := ![154,155,156,192,167,191,160,161,185,169,164,165,188]

def test375 : PaidTree.Plan ledger 13 :=
  (.endCut face174)

theorem node375 : Proves ledger selector375 :=
  PaidTree.accepted (P := test375) (by decide +kernel)

def selector376 : Fin 13 → Fin 227 := ![154,185,156,192,167,191,160,161,162,169,164,165,188]

def test376 : PaidTree.Plan ledger 13 :=
  (.endCut face312)

theorem node376 : Proves ledger selector376 :=
  PaidTree.accepted (P := test376) (by decide +kernel)

def selector377 : Fin 13 → Fin 227 := ![154,155,156,192,167,191,160,161,162,169,164,165,188]

theorem node377 : Proves ledger selector377 := by
  refine divide (g := {4,6,10,2,0,8,1}) (t := 185) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 185) node370 (by decide +kernel)
  · exact take_child (i := 6) (t := 185) node371 (by decide +kernel)
  · exact take_child (i := 10) (t := 185) node372 (by decide +kernel)
  · exact take_child (i := 2) (t := 185) node373 (by decide +kernel)
  · exact take_child (i := 0) (t := 185) node374 (by decide +kernel)
  · exact take_child (i := 8) (t := 185) node375 (by decide +kernel)
  · exact take_child (i := 1) (t := 185) node376 (by decide +kernel)

def selector378 : Fin 13 → Fin 227 := ![154,155,156,183,179,172,160,161,162,169,196,165,187]

def test378 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node378 : Proves ledger selector378 :=
  PaidTree.accepted (P := test378) (by decide +kernel)

def selector379 : Fin 13 → Fin 227 := ![154,155,156,183,179,172,196,161,162,169,164,165,187]

def test379 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node379 : Proves ledger selector379 :=
  PaidTree.accepted (P := test379) (by decide +kernel)

def selector380 : Fin 13 → Fin 227 := ![196,155,156,183,179,172,160,161,162,169,164,165,187]

def test380 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node380 : Proves ledger selector380 :=
  PaidTree.accepted (P := test380) (by decide +kernel)

def selector381 : Fin 13 → Fin 227 := ![154,155,196,183,179,172,160,161,162,169,164,165,187]

def test381 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node381 : Proves ledger selector381 :=
  PaidTree.accepted (P := test381) (by decide +kernel)

def selector382 : Fin 13 → Fin 227 := ![154,155,156,183,196,172,160,161,162,169,186,165,187]

def test382 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node382 : Proves ledger selector382 :=
  PaidTree.accepted (P := test382) (by decide +kernel)

def selector383 : Fin 13 → Fin 227 := ![186,155,156,183,196,172,160,161,162,169,164,165,187]

def test383 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node383 : Proves ledger selector383 :=
  PaidTree.accepted (P := test383) (by decide +kernel)

def selector384 : Fin 13 → Fin 227 := ![154,155,156,183,196,172,186,161,162,169,164,165,187]

def test384 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node384 : Proves ledger selector384 :=
  PaidTree.accepted (P := test384) (by decide +kernel)

def selector385 : Fin 13 → Fin 227 := ![154,155,156,183,196,186,160,161,162,169,164,165,187]

def test385 : PaidTree.Plan ledger 13 :=
  (.endCut face70)

theorem node385 : Proves ledger selector385 :=
  PaidTree.accepted (P := test385) (by decide +kernel)

def selector386 : Fin 13 → Fin 227 := ![154,155,156,183,196,172,160,161,186,169,164,165,187]

def test386 : PaidTree.Plan ledger 13 :=
  (.endCut face200)

theorem node386 : Proves ledger selector386 :=
  PaidTree.accepted (P := test386) (by decide +kernel)

def selector387 : Fin 13 → Fin 227 := ![154,186,156,183,196,172,160,161,162,169,164,165,187]

def test387 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node387 : Proves ledger selector387 :=
  PaidTree.accepted (P := test387) (by decide +kernel)

def selector388 : Fin 13 → Fin 227 := ![154,155,186,183,196,172,160,161,162,169,164,165,187]

def test388 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node388 : Proves ledger selector388 :=
  PaidTree.accepted (P := test388) (by decide +kernel)

def selector389 : Fin 13 → Fin 227 := ![154,155,156,183,196,172,160,161,162,169,164,165,187]

theorem node389 : Proves ledger selector389 := by
  refine divide (g := {10,0,6,5,8,1,2}) (t := 186) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 186) node382 (by decide +kernel)
  · exact take_child (i := 0) (t := 186) node383 (by decide +kernel)
  · exact take_child (i := 6) (t := 186) node384 (by decide +kernel)
  · exact take_child (i := 5) (t := 186) node385 (by decide +kernel)
  · exact take_child (i := 8) (t := 186) node386 (by decide +kernel)
  · exact take_child (i := 1) (t := 186) node387 (by decide +kernel)
  · exact take_child (i := 2) (t := 186) node388 (by decide +kernel)

def selector390 : Fin 13 → Fin 227 := ![154,155,156,183,179,172,160,161,196,169,164,165,187]

def test390 : PaidTree.Plan ledger 13 :=
  (.endCut face174)

theorem node390 : Proves ledger selector390 :=
  PaidTree.accepted (P := test390) (by decide +kernel)

def selector391 : Fin 13 → Fin 227 := ![154,196,156,183,179,172,160,161,162,169,164,165,187]

def test391 : PaidTree.Plan ledger 13 :=
  (.endCut face312)

theorem node391 : Proves ledger selector391 :=
  PaidTree.accepted (P := test391) (by decide +kernel)

def selector392 : Fin 13 → Fin 227 := ![154,155,156,183,179,172,160,161,162,169,164,165,187]

theorem node392 : Proves ledger selector392 := by
  refine divide (g := {10,6,0,2,4,8,1}) (t := 196) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 196) node378 (by decide +kernel)
  · exact take_child (i := 6) (t := 196) node379 (by decide +kernel)
  · exact take_child (i := 0) (t := 196) node380 (by decide +kernel)
  · exact take_child (i := 2) (t := 196) node381 (by decide +kernel)
  · exact take_child (i := 4) (t := 196) node389 (by decide +kernel)
  · exact take_child (i := 8) (t := 196) node390 (by decide +kernel)
  · exact take_child (i := 1) (t := 196) node391 (by decide +kernel)

def selector393 : Fin 13 → Fin 227 := ![154,155,156,183,197,179,160,161,162,169,198,165,187]

def test393 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node393 : Proves ledger selector393 :=
  PaidTree.accepted (P := test393) (by decide +kernel)

def selector394 : Fin 13 → Fin 227 := ![154,155,156,183,197,179,198,161,162,169,164,165,187]

def test394 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node394 : Proves ledger selector394 :=
  PaidTree.accepted (P := test394) (by decide +kernel)

def selector395 : Fin 13 → Fin 227 := ![198,155,156,183,197,179,160,161,162,169,164,165,187]

def test395 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node395 : Proves ledger selector395 :=
  PaidTree.accepted (P := test395) (by decide +kernel)

def selector396 : Fin 13 → Fin 227 := ![154,155,198,183,197,179,160,161,162,169,164,165,187]

def test396 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node396 : Proves ledger selector396 :=
  PaidTree.accepted (P := test396) (by decide +kernel)

def selector397 : Fin 13 → Fin 227 := ![154,155,156,183,198,179,160,161,162,169,196,165,187]

def test397 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node397 : Proves ledger selector397 :=
  PaidTree.accepted (P := test397) (by decide +kernel)

def selector398 : Fin 13 → Fin 227 := ![196,155,156,183,198,179,160,161,162,169,164,165,187]

def test398 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node398 : Proves ledger selector398 :=
  PaidTree.accepted (P := test398) (by decide +kernel)

def selector399 : Fin 13 → Fin 227 := ![154,155,156,183,198,179,196,161,162,169,164,165,187]

def test399 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node399 : Proves ledger selector399 :=
  PaidTree.accepted (P := test399) (by decide +kernel)

def selector400 : Fin 13 → Fin 227 := ![154,155,196,183,198,179,160,161,162,169,164,165,187]

def test400 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node400 : Proves ledger selector400 :=
  PaidTree.accepted (P := test400) (by decide +kernel)

def selector401 : Fin 13 → Fin 227 := ![154,155,156,183,198,196,160,161,162,169,164,165,187]

def test401 : PaidTree.Plan ledger 13 :=
  (.endCut face191)

theorem node401 : Proves ledger selector401 :=
  PaidTree.accepted (P := test401) (by decide +kernel)

def selector402 : Fin 13 → Fin 227 := ![154,155,156,183,198,179,160,161,196,169,164,165,187]

def test402 : PaidTree.Plan ledger 13 :=
  (.endCut face174)

theorem node402 : Proves ledger selector402 :=
  PaidTree.accepted (P := test402) (by decide +kernel)

def selector403 : Fin 13 → Fin 227 := ![154,196,156,183,198,179,160,161,162,169,164,165,187]

def test403 : PaidTree.Plan ledger 13 :=
  (.endCut face312)

theorem node403 : Proves ledger selector403 :=
  PaidTree.accepted (P := test403) (by decide +kernel)

def selector404 : Fin 13 → Fin 227 := ![154,155,156,183,198,179,160,161,162,169,164,165,187]

theorem node404 : Proves ledger selector404 := by
  refine divide (g := {10,0,6,2,5,8,1}) (t := 196) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 196) node397 (by decide +kernel)
  · exact take_child (i := 0) (t := 196) node398 (by decide +kernel)
  · exact take_child (i := 6) (t := 196) node399 (by decide +kernel)
  · exact take_child (i := 2) (t := 196) node400 (by decide +kernel)
  · exact take_child (i := 5) (t := 196) node401 (by decide +kernel)
  · exact take_child (i := 8) (t := 196) node402 (by decide +kernel)
  · exact take_child (i := 1) (t := 196) node403 (by decide +kernel)

def selector405 : Fin 13 → Fin 227 := ![154,155,156,183,197,179,160,161,198,169,164,165,187]

def test405 : PaidTree.Plan ledger 13 :=
  (.endCut face174)

theorem node405 : Proves ledger selector405 :=
  PaidTree.accepted (P := test405) (by decide +kernel)

def selector406 : Fin 13 → Fin 227 := ![154,198,156,183,197,179,160,161,162,169,164,165,187]

def test406 : PaidTree.Plan ledger 13 :=
  (.endCut face312)

theorem node406 : Proves ledger selector406 :=
  PaidTree.accepted (P := test406) (by decide +kernel)

def selector407 : Fin 13 → Fin 227 := ![154,155,156,183,197,179,160,161,162,169,164,165,187]

theorem node407 : Proves ledger selector407 := by
  refine divide (g := {10,6,0,2,4,8,1}) (t := 198) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 198) node393 (by decide +kernel)
  · exact take_child (i := 6) (t := 198) node394 (by decide +kernel)
  · exact take_child (i := 0) (t := 198) node395 (by decide +kernel)
  · exact take_child (i := 2) (t := 198) node396 (by decide +kernel)
  · exact take_child (i := 4) (t := 198) node404 (by decide +kernel)
  · exact take_child (i := 8) (t := 198) node405 (by decide +kernel)
  · exact take_child (i := 1) (t := 198) node406 (by decide +kernel)

def selector408 : Fin 13 → Fin 227 := ![154,155,156,183,199,197,160,161,162,169,200,165,190]

def test408 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node408 : Proves ledger selector408 :=
  PaidTree.accepted (P := test408) (by decide +kernel)

def selector409 : Fin 13 → Fin 227 := ![154,155,156,183,199,197,200,161,162,169,164,165,190]

def test409 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node409 : Proves ledger selector409 :=
  PaidTree.accepted (P := test409) (by decide +kernel)

def selector410 : Fin 13 → Fin 227 := ![200,155,156,183,199,197,160,161,162,169,164,165,190]

def test410 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node410 : Proves ledger selector410 :=
  PaidTree.accepted (P := test410) (by decide +kernel)

def selector411 : Fin 13 → Fin 227 := ![154,155,200,183,199,197,160,161,162,169,164,165,190]

def test411 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node411 : Proves ledger selector411 :=
  PaidTree.accepted (P := test411) (by decide +kernel)

def selector412 : Fin 13 → Fin 227 := ![154,155,156,183,199,197,160,161,200,169,164,165,190]

def test412 : PaidTree.Plan ledger 13 :=
  (.endCut face174)

theorem node412 : Proves ledger selector412 :=
  PaidTree.accepted (P := test412) (by decide +kernel)

def selector413 : Fin 13 → Fin 227 := ![154,155,156,183,200,197,160,161,162,169,198,165,190]

def test413 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node413 : Proves ledger selector413 :=
  PaidTree.accepted (P := test413) (by decide +kernel)

def selector414 : Fin 13 → Fin 227 := ![154,155,156,183,200,197,198,161,162,169,164,165,190]

def test414 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node414 : Proves ledger selector414 :=
  PaidTree.accepted (P := test414) (by decide +kernel)

def selector415 : Fin 13 → Fin 227 := ![198,155,156,183,200,197,160,161,162,169,164,165,190]

def test415 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node415 : Proves ledger selector415 :=
  PaidTree.accepted (P := test415) (by decide +kernel)

def selector416 : Fin 13 → Fin 227 := ![154,155,198,183,200,197,160,161,162,169,164,165,190]

def test416 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node416 : Proves ledger selector416 :=
  PaidTree.accepted (P := test416) (by decide +kernel)

def selector417 : Fin 13 → Fin 227 := ![154,155,156,183,200,198,160,161,162,169,164,165,190]

def test417 : PaidTree.Plan ledger 13 :=
  (.endCut face191)

theorem node417 : Proves ledger selector417 :=
  PaidTree.accepted (P := test417) (by decide +kernel)

def selector418 : Fin 13 → Fin 227 := ![154,155,156,183,200,197,160,161,198,169,164,165,190]

def test418 : PaidTree.Plan ledger 13 :=
  (.endCut face174)

theorem node418 : Proves ledger selector418 :=
  PaidTree.accepted (P := test418) (by decide +kernel)

def selector419 : Fin 13 → Fin 227 := ![154,198,156,183,200,197,160,161,162,169,164,165,190]

def test419 : PaidTree.Plan ledger 13 :=
  (.endCut face312)

theorem node419 : Proves ledger selector419 :=
  PaidTree.accepted (P := test419) (by decide +kernel)

def selector420 : Fin 13 → Fin 227 := ![154,155,156,183,200,197,160,161,162,169,164,165,190]

theorem node420 : Proves ledger selector420 := by
  refine divide (g := {10,6,0,2,5,8,1}) (t := 198) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 198) node413 (by decide +kernel)
  · exact take_child (i := 6) (t := 198) node414 (by decide +kernel)
  · exact take_child (i := 0) (t := 198) node415 (by decide +kernel)
  · exact take_child (i := 2) (t := 198) node416 (by decide +kernel)
  · exact take_child (i := 5) (t := 198) node417 (by decide +kernel)
  · exact take_child (i := 8) (t := 198) node418 (by decide +kernel)
  · exact take_child (i := 1) (t := 198) node419 (by decide +kernel)

def selector421 : Fin 13 → Fin 227 := ![154,200,156,183,199,197,160,161,162,169,164,165,190]

def test421 : PaidTree.Plan ledger 13 :=
  (.endCut face312)

theorem node421 : Proves ledger selector421 :=
  PaidTree.accepted (P := test421) (by decide +kernel)

def selector422 : Fin 13 → Fin 227 := ![154,155,156,183,199,197,160,161,162,169,164,165,190]

theorem node422 : Proves ledger selector422 := by
  refine divide (g := {10,6,0,2,8,4,1}) (t := 200) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 200) node408 (by decide +kernel)
  · exact take_child (i := 6) (t := 200) node409 (by decide +kernel)
  · exact take_child (i := 0) (t := 200) node410 (by decide +kernel)
  · exact take_child (i := 2) (t := 200) node411 (by decide +kernel)
  · exact take_child (i := 8) (t := 200) node412 (by decide +kernel)
  · exact take_child (i := 4) (t := 200) node420 (by decide +kernel)
  · exact take_child (i := 1) (t := 200) node421 (by decide +kernel)

def selector423 : Fin 13 → Fin 227 := ![175,155,156,183,167,199,160,161,162,169,164,165,190]

def test423 : PaidTree.Plan ledger 13 :=
  (.endCut face354)

theorem node423 : Proves ledger selector423 :=
  PaidTree.accepted (P := test423) (by decide +kernel)

def selector424 : Fin 13 → Fin 227 := ![154,155,156,183,167,199,160,161,162,169,175,165,190]

def test424 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node424 : Proves ledger selector424 :=
  PaidTree.accepted (P := test424) (by decide +kernel)

def selector425 : Fin 13 → Fin 227 := ![154,155,156,183,167,199,175,161,162,169,164,165,190]

def test425 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node425 : Proves ledger selector425 :=
  PaidTree.accepted (P := test425) (by decide +kernel)

def selector426 : Fin 13 → Fin 227 := ![154,155,156,183,175,199,160,161,162,169,200,165,190]

def test426 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node426 : Proves ledger selector426 :=
  PaidTree.accepted (P := test426) (by decide +kernel)

def selector427 : Fin 13 → Fin 227 := ![154,155,156,183,175,199,200,161,162,169,164,165,190]

def test427 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node427 : Proves ledger selector427 :=
  PaidTree.accepted (P := test427) (by decide +kernel)

def selector428 : Fin 13 → Fin 227 := ![200,155,156,183,175,199,160,161,162,169,164,165,190]

def test428 : PaidTree.Plan ledger 13 :=
  (.endCut face354)

theorem node428 : Proves ledger selector428 :=
  PaidTree.accepted (P := test428) (by decide +kernel)

def selector429 : Fin 13 → Fin 227 := ![154,155,200,183,175,199,160,161,162,169,164,165,190]

def test429 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node429 : Proves ledger selector429 :=
  PaidTree.accepted (P := test429) (by decide +kernel)

def selector430 : Fin 13 → Fin 227 := ![154,155,156,183,175,199,160,161,200,169,164,165,190]

def test430 : PaidTree.Plan ledger 13 :=
  (.endCut face366)

theorem node430 : Proves ledger selector430 :=
  PaidTree.accepted (P := test430) (by decide +kernel)

def selector431 : Fin 13 → Fin 227 := ![154,155,156,183,175,200,160,161,162,169,164,165,190]

def test431 : PaidTree.Plan ledger 13 :=
  (.endCut face191)

theorem node431 : Proves ledger selector431 :=
  PaidTree.accepted (P := test431) (by decide +kernel)

def selector432 : Fin 13 → Fin 227 := ![154,200,156,183,175,199,160,161,162,169,164,165,190]

def test432 : PaidTree.Plan ledger 13 :=
  (.endCut face312)

theorem node432 : Proves ledger selector432 :=
  PaidTree.accepted (P := test432) (by decide +kernel)

def selector433 : Fin 13 → Fin 227 := ![154,155,156,183,175,199,160,161,162,169,164,165,190]

theorem node433 : Proves ledger selector433 := by
  refine divide (g := {10,6,0,2,8,5,1}) (t := 200) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 200) node426 (by decide +kernel)
  · exact take_child (i := 6) (t := 200) node427 (by decide +kernel)
  · exact take_child (i := 0) (t := 200) node428 (by decide +kernel)
  · exact take_child (i := 2) (t := 200) node429 (by decide +kernel)
  · exact take_child (i := 8) (t := 200) node430 (by decide +kernel)
  · exact take_child (i := 5) (t := 200) node431 (by decide +kernel)
  · exact take_child (i := 1) (t := 200) node432 (by decide +kernel)

def selector434 : Fin 13 → Fin 227 := ![154,155,175,183,167,199,160,161,162,169,164,165,190]

def test434 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node434 : Proves ledger selector434 :=
  PaidTree.accepted (P := test434) (by decide +kernel)

def selector435 : Fin 13 → Fin 227 := ![154,155,156,183,167,199,160,161,175,169,164,165,190]

def test435 : PaidTree.Plan ledger 13 :=
  (.endCut face366)

theorem node435 : Proves ledger selector435 :=
  PaidTree.accepted (P := test435) (by decide +kernel)

def selector436 : Fin 13 → Fin 227 := ![154,155,156,183,167,199,160,161,162,169,164,165,190]

theorem node436 : Proves ledger selector436 := by
  refine divide (g := {0,10,6,4,2,8}) (t := 175) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 175) node423 (by decide +kernel)
  · exact take_child (i := 10) (t := 175) node424 (by decide +kernel)
  · exact take_child (i := 6) (t := 175) node425 (by decide +kernel)
  · exact take_child (i := 4) (t := 175) node433 (by decide +kernel)
  · exact take_child (i := 2) (t := 175) node434 (by decide +kernel)
  · exact take_child (i := 8) (t := 175) node435 (by decide +kernel)

def selector437 : Fin 13 → Fin 227 := ![154,155,156,157,167,159,160,161,162,169,194,165,183]

def test437 : PaidTree.Plan ledger 13 :=
  (.endCut face360)

theorem node437 : Proves ledger selector437 :=
  PaidTree.accepted (P := test437) (by decide +kernel)

def selector438 : Fin 13 → Fin 227 := ![154,155,156,157,194,159,160,161,162,169,164,165,183]

def test438 : PaidTree.Plan ledger 13 :=
  (.endCut face367)

theorem node438 : Proves ledger selector438 :=
  PaidTree.accepted (P := test438) (by decide +kernel)

def selector439 : Fin 13 → Fin 227 := ![154,155,194,157,167,159,160,161,162,169,164,165,183]

def test439 : PaidTree.Plan ledger 13 :=
  (.fork r94 10 9 (.endCut face360) (.endCut face372))

theorem node439 : Proves ledger selector439 :=
  PaidTree.accepted (P := test439) (by decide +kernel)

def selector440 : Fin 13 → Fin 227 := ![194,155,156,157,167,159,160,161,162,169,164,165,183]

def test440 : PaidTree.Plan ledger 13 :=
  (.endCut face354)

theorem node440 : Proves ledger selector440 :=
  PaidTree.accepted (P := test440) (by decide +kernel)

def selector441 : Fin 13 → Fin 227 := ![154,194,156,157,167,159,160,161,162,169,164,165,183]

def test441 : PaidTree.Plan ledger 13 :=
  (.fork r96 8 1 (.endCut face374) (.fork r81 4 5 (.endCut face375) (.fork r95 6 1 (.endCut face376) (.fork r79 5 3 (.endCut face311) (.endCut face312)))))

theorem node441 : Proves ledger selector441 :=
  PaidTree.accepted (P := test441) (by decide +kernel)

def selector442 : Fin 13 → Fin 227 := ![154,155,156,157,167,159,160,161,162,169,164,165,183]

theorem node442 : Proves ledger selector442 := by
  refine divide (g := {10,4,2,0,1}) (t := 194) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 194) node437 (by decide +kernel)
  · exact take_child (i := 4) (t := 194) node438 (by decide +kernel)
  · exact take_child (i := 2) (t := 194) node439 (by decide +kernel)
  · exact take_child (i := 0) (t := 194) node440 (by decide +kernel)
  · exact take_child (i := 1) (t := 194) node441 (by decide +kernel)

def selector443 : Fin 13 → Fin 227 := ![154,155,156,157,201,193,160,161,162,169,164,165,203]

def test443 : PaidTree.Plan ledger 13 :=
  (.endCut face386)

theorem node443 : Proves ledger selector443 :=
  PaidTree.accepted (P := test443) (by decide +kernel)

def selector444 : Fin 13 → Fin 227 := ![193,155,156,157,201,167,160,161,162,169,164,165,203]

def test444 : PaidTree.Plan ledger 13 :=
  (.fork r100 0 9 (.endCut face61) (.endCut face303))

theorem node444 : Proves ledger selector444 :=
  PaidTree.accepted (P := test444) (by decide +kernel)

def selector445 : Fin 13 → Fin 227 := ![154,155,156,157,201,167,160,161,162,169,193,165,203]

def test445 : PaidTree.Plan ledger 13 :=
  (.endCut face390)

theorem node445 : Proves ledger selector445 :=
  PaidTree.accepted (P := test445) (by decide +kernel)

def selector446 : Fin 13 → Fin 227 := ![154,155,193,157,201,167,160,161,162,169,164,165,203]

def test446 : PaidTree.Plan ledger 13 :=
  (.fork r100 2 9 (.endCut face32) (.endCut face392))

theorem node446 : Proves ledger selector446 :=
  PaidTree.accepted (P := test446) (by decide +kernel)

def selector447 : Fin 13 → Fin 227 := ![154,155,156,157,201,167,160,161,162,169,164,165,203]

theorem node447 : Proves ledger selector447 := by
  refine divide (g := {5,0,10,2}) (t := 193) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 193) node443 (by decide +kernel)
  · exact take_child (i := 0) (t := 193) node444 (by decide +kernel)
  · exact take_child (i := 10) (t := 193) node445 (by decide +kernel)
  · exact take_child (i := 2) (t := 193) node446 (by decide +kernel)

def selector448 : Fin 13 → Fin 227 := ![154,155,156,171,203,185,160,161,162,169,164,165,192]

def test448 : PaidTree.Plan ledger 13 :=
  (.endCut face393)

theorem node448 : Proves ledger selector448 :=
  PaidTree.accepted (P := test448) (by decide +kernel)

def selector449 : Fin 13 → Fin 227 := ![154,155,156,171,203,167,185,161,162,169,164,165,192]

def test449 : PaidTree.Plan ledger 13 :=
  (.endCut face395)

theorem node449 : Proves ledger selector449 :=
  PaidTree.accepted (P := test449) (by decide +kernel)

def selector450 : Fin 13 → Fin 227 := ![154,155,156,171,203,167,160,161,162,169,185,165,192]

def test450 : PaidTree.Plan ledger 13 :=
  (.endCut face128)

theorem node450 : Proves ledger selector450 :=
  PaidTree.accepted (P := test450) (by decide +kernel)

def selector451 : Fin 13 → Fin 227 := ![154,155,185,171,203,167,160,161,162,169,164,165,192]

def test451 : PaidTree.Plan ledger 13 :=
  (.endCut face32)

theorem node451 : Proves ledger selector451 :=
  PaidTree.accepted (P := test451) (by decide +kernel)

def selector452 : Fin 13 → Fin 227 := ![185,155,156,171,203,167,160,161,162,169,164,165,192]

def test452 : PaidTree.Plan ledger 13 :=
  (.endCut face354)

theorem node452 : Proves ledger selector452 :=
  PaidTree.accepted (P := test452) (by decide +kernel)

def selector453 : Fin 13 → Fin 227 := ![154,155,156,171,203,167,160,161,185,169,164,165,192]

def test453 : PaidTree.Plan ledger 13 :=
  (.endCut face174)

theorem node453 : Proves ledger selector453 :=
  PaidTree.accepted (P := test453) (by decide +kernel)

def selector454 : Fin 13 → Fin 227 := ![154,185,156,171,203,167,160,161,162,169,164,165,192]

def test454 : PaidTree.Plan ledger 13 :=
  (.endCut face311)

theorem node454 : Proves ledger selector454 :=
  PaidTree.accepted (P := test454) (by decide +kernel)

def selector455 : Fin 13 → Fin 227 := ![154,155,156,171,203,167,160,161,162,169,164,165,192]

theorem node455 : Proves ledger selector455 := by
  refine divide (g := {5,6,10,2,0,8,1}) (t := 185) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 185) node448 (by decide +kernel)
  · exact take_child (i := 6) (t := 185) node449 (by decide +kernel)
  · exact take_child (i := 10) (t := 185) node450 (by decide +kernel)
  · exact take_child (i := 2) (t := 185) node451 (by decide +kernel)
  · exact take_child (i := 0) (t := 185) node452 (by decide +kernel)
  · exact take_child (i := 8) (t := 185) node453 (by decide +kernel)
  · exact take_child (i := 1) (t := 185) node454 (by decide +kernel)

def selector456 : Fin 13 → Fin 227 := ![154,155,156,192,205,185,160,161,162,169,164,165,189]

def test456 : PaidTree.Plan ledger 13 :=
  (.endCut face70)

theorem node456 : Proves ledger selector456 :=
  PaidTree.accepted (P := test456) (by decide +kernel)

def selector457 : Fin 13 → Fin 227 := ![154,155,156,192,205,167,160,161,162,169,185,165,189]

def test457 : PaidTree.Plan ledger 13 :=
  (.endCut face77)

theorem node457 : Proves ledger selector457 :=
  PaidTree.accepted (P := test457) (by decide +kernel)

def selector458 : Fin 13 → Fin 227 := ![154,155,156,192,205,167,185,161,162,169,164,165,189]

def test458 : PaidTree.Plan ledger 13 :=
  (.endCut face102)

theorem node458 : Proves ledger selector458 :=
  PaidTree.accepted (P := test458) (by decide +kernel)

def selector459 : Fin 13 → Fin 227 := ![154,155,185,192,205,167,160,161,162,169,164,165,189]

def test459 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node459 : Proves ledger selector459 :=
  PaidTree.accepted (P := test459) (by decide +kernel)

def selector460 : Fin 13 → Fin 227 := ![185,155,156,192,205,167,160,161,162,169,164,165,189]

def test460 : PaidTree.Plan ledger 13 :=
  (.endCut face36)

theorem node460 : Proves ledger selector460 :=
  PaidTree.accepted (P := test460) (by decide +kernel)

def selector461 : Fin 13 → Fin 227 := ![154,185,156,192,205,167,160,161,162,169,164,165,189]

def test461 : PaidTree.Plan ledger 13 :=
  (.endCut face312)

theorem node461 : Proves ledger selector461 :=
  PaidTree.accepted (P := test461) (by decide +kernel)

def selector462 : Fin 13 → Fin 227 := ![154,155,156,192,205,167,160,161,185,169,164,165,189]

def test462 : PaidTree.Plan ledger 13 :=
  (.endCut face174)

theorem node462 : Proves ledger selector462 :=
  PaidTree.accepted (P := test462) (by decide +kernel)

def selector463 : Fin 13 → Fin 227 := ![154,155,156,192,205,167,160,161,162,169,164,165,189]

theorem node463 : Proves ledger selector463 := by
  refine divide (g := {5,10,6,2,0,1,8}) (t := 185) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 185) node456 (by decide +kernel)
  · exact take_child (i := 10) (t := 185) node457 (by decide +kernel)
  · exact take_child (i := 6) (t := 185) node458 (by decide +kernel)
  · exact take_child (i := 2) (t := 185) node459 (by decide +kernel)
  · exact take_child (i := 0) (t := 185) node460 (by decide +kernel)
  · exact take_child (i := 1) (t := 185) node461 (by decide +kernel)
  · exact take_child (i := 8) (t := 185) node462 (by decide +kernel)

def selector464 : Fin 13 → Fin 227 := ![154,155,156,183,158,195,160,161,162,169,164,165,202]

def test464 : PaidTree.Plan ledger 13 :=
  (.endCut face265)

theorem node464 : Proves ledger selector464 :=
  PaidTree.accepted (P := test464) (by decide +kernel)

def selector465 : Fin 13 → Fin 227 := ![154,155,156,183,158,167,195,161,162,169,164,165,202]

def test465 : PaidTree.Plan ledger 13 :=
  (.endCut face413)

theorem node465 : Proves ledger selector465 :=
  PaidTree.accepted (P := test465) (by decide +kernel)

def selector466 : Fin 13 → Fin 227 := ![154,155,195,183,158,167,160,161,162,169,164,165,202]

def test466 : PaidTree.Plan ledger 13 :=
  (.endCut face231)

theorem node466 : Proves ledger selector466 :=
  PaidTree.accepted (P := test466) (by decide +kernel)

def selector467 : Fin 13 → Fin 227 := ![195,155,156,183,158,167,160,161,162,169,164,165,202]

def test467 : PaidTree.Plan ledger 13 :=
  (.endCut face304)

theorem node467 : Proves ledger selector467 :=
  PaidTree.accepted (P := test467) (by decide +kernel)

def selector468 : Fin 13 → Fin 227 := ![154,155,156,183,158,167,160,161,162,169,195,165,202]

def test468 : PaidTree.Plan ledger 13 :=
  (.endCut face296)

theorem node468 : Proves ledger selector468 :=
  PaidTree.accepted (P := test468) (by decide +kernel)

def selector469 : Fin 13 → Fin 227 := ![154,195,156,183,158,167,160,161,162,169,164,165,202]

def test469 : PaidTree.Plan ledger 13 :=
  (.endCut face417)

theorem node469 : Proves ledger selector469 :=
  PaidTree.accepted (P := test469) (by decide +kernel)

def selector470 : Fin 13 → Fin 227 := ![154,155,156,183,158,167,160,161,162,169,164,165,202]

theorem node470 : Proves ledger selector470 := by
  refine divide (g := {5,6,2,0,10,1}) (t := 195) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 195) node464 (by decide +kernel)
  · exact take_child (i := 6) (t := 195) node465 (by decide +kernel)
  · exact take_child (i := 2) (t := 195) node466 (by decide +kernel)
  · exact take_child (i := 0) (t := 195) node467 (by decide +kernel)
  · exact take_child (i := 10) (t := 195) node468 (by decide +kernel)
  · exact take_child (i := 1) (t := 195) node469 (by decide +kernel)

def selector471 : Fin 13 → Fin 227 := ![154,155,156,157,158,159,160,161,162,163,164,165,166]

def test471 : PaidTree.Plan ledger 13 :=
  (.fork r108 4 5 (.fork r98 1 9 (.fork r82 0 1 (.fork r78 10 0 (.endCut face305) (.fork r77 6 0 (.endCut face306) (.fork r76 4 0 (.endCut face15) (.endCut face47)))) (.fork r81 4 5 (.endCut face375) (.fork r78 10 1 (.endCut face305) (.fork r80 1 5 (.fork r79 5 3 (.endCut face311) (.endCut face312)) (.endCut face313))))) (.fork r97 3 12 (.fork r93 4 12 (.endCut face70) (.fork r92 2 9 (.fork r83 4 2 (.endCut face70) (.endCut face69)) (.fork r83 4 9 (.endCut face70) (.fork r81 4 5 (.proved selector369 node369) (.fork r91 5 12 (.fork r87 0 12 (.endCut face36) (.fork r86 2 5 (.endCut face69) (.fork r85 10 5 (.endCut face77) (.fork r84 2 3 (.endCut face69) (.proved selector377 node377))))) (.fork r90 4 5 (.proved selector392 node392) (.fork r89 4 5 (.proved selector407 node407) (.fork r86 2 12 (.endCut face69) (.fork r88 4 5 (.proved selector422 node422) (.proved selector436 node436)))))))))) (.fork r92 2 9 (.fork r83 4 2 (.endCut face19) (.fork r94 10 2 (.endCut face128) (.endCut face22))) (.fork r83 4 9 (.endCut face367) (.proved selector442 node442))))) (.fork r98 1 9 (.fork r99 1 2 (.fork r83 5 1 (.endCut face29) (.endCut face380)) (.fork r83 5 2 (.endCut face29) (.endCut face31))) (.fork r107 12 3 (.fork r92 2 9 (.fork r83 5 2 (.endCut face30) (.endCut face32)) (.fork r83 5 9 (.endCut face385) (.fork r103 12 4 (.fork r101 5 4 (.endCut face386) (.proved selector447 node447)) (.fork r102 5 3 (.endCut face393) (.fork r84 2 12 (.endCut face32) (.proved selector455 node455)))))) (.fork r106 4 12 (.fork r93 5 12 (.endCut face70) (.fork r92 2 9 (.fork r83 5 2 (.endCut face70) (.endCut face69)) (.fork r83 5 9 (.endCut face70) (.fork r105 2 12 (.endCut face69) (.fork r104 0 4 (.endCut face36) (.fork r84 2 3 (.endCut face69) (.proved selector463 node463))))))) (.fork r92 2 9 (.fork r83 5 2 (.endCut face265) (.endCut face231)) (.fork r83 5 9 (.endCut face265) (.proved selector470 node470)))))))

theorem node471 : Proves ledger selector471 :=
  PaidTree.accepted (P := test471) (by decide +kernel)

def selector472 : Fin 13 → Fin 227 := ![206,207,208,209,210,211,212,213,214,215,216,217,218]

def test472 : PaidTree.Plan ledger 13 :=
  (.fork r115 5 3 (.fork r113 1 9 (.endCut face418) (.fork r112 2 9 (.endCut face8) (.fork r111 5 9 (.endCut face39) (.fork r110 5 6 (.endCut face281) (.fork r109 6 3 (.endCut face422) (.endCut face423)))))) (.fork r113 1 9 (.endCut face424) (.fork r110 3 6 (.endCut face110) (.fork r112 2 9 (.endCut face4) (.fork r111 3 9 (.endCut face200) (.fork r114 6 5 (.endCut face427) (.endCut face428)))))))

theorem node472 : Proves ledger selector472 :=
  PaidTree.accepted (P := test472) (by decide +kernel)

def selector473 : Fin 13 → Fin 227 := ![226,0,53,1,2,3,4,6,7,9,11,12,13]

def test473 : PaidTree.Plan ledger 13 :=
  (.fork r20 4 6 (.fork r1 1 9 (.endCut face429) (.fork r17 2 9 (.endCut face13) (.endCut face431))) (.fork r1 1 9 (.endCut face432) (.fork r17 2 9 (.endCut face23) (.fork r16 6 9 (.endCut face56) (.endCut face435)))))

theorem node473 : Proves ledger selector473 :=
  PaidTree.accepted (P := test473) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint1544Alt
