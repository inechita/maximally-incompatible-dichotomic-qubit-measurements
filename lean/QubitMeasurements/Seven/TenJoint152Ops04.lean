import QubitMeasurements.Seven.TenJoint152Ops03

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint152
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector426 : Fin 14 → Fin 166 := ![78,17,1,2,3,4,5,23,7,8,9,11,43,13]

def test426 : PaidTree.Plan ledger 14 :=
  (.fork r6 11 2 (.endCut face211) (.endCut face261))

theorem node426 : Proves ledger selector426 :=
  PaidTree.accepted (P := test426) (by decide +kernel)

def selector427 : Fin 14 → Fin 166 := ![78,15,17,2,3,4,5,23,7,8,9,11,43,13]

def test427 : PaidTree.Plan ledger 14 :=
  (.endCut face261)

theorem node427 : Proves ledger selector427 :=
  PaidTree.accepted (P := test427) (by decide +kernel)

def selector428 : Fin 14 → Fin 166 := ![78,15,1,2,3,17,5,23,7,8,9,11,43,13]

def test428 : PaidTree.Plan ledger 14 :=
  (.endCut face97)

theorem node428 : Proves ledger selector428 :=
  PaidTree.accepted (P := test428) (by decide +kernel)

def selector429 : Fin 14 → Fin 166 := ![78,15,1,2,17,4,5,23,7,8,9,11,43,13]

def test429 : PaidTree.Plan ledger 14 :=
  (.endCut face85)

theorem node429 : Proves ledger selector429 :=
  PaidTree.accepted (P := test429) (by decide +kernel)

def selector430 : Fin 14 → Fin 166 := ![78,15,1,17,3,4,5,23,7,8,9,11,43,13]

def test430 : PaidTree.Plan ledger 14 :=
  (.fork r17 13 1 (.endCut face209) (.endCut face210))

theorem node430 : Proves ledger selector430 :=
  PaidTree.accepted (P := test430) (by decide +kernel)

def selector431 : Fin 14 → Fin 166 := ![78,61,1,2,3,4,17,23,7,8,18,11,43,22]

def test431 : PaidTree.Plan ledger 14 :=
  (.fork r6 11 2 (.fork r130 10 9 (.fork r46 11 2 (.endCut face245) (.endCut face260)) (.endCut face247)) (.endCut face260))

theorem node431 : Proves ledger selector431 :=
  PaidTree.accepted (P := test431) (by decide +kernel)

def selector432 : Fin 14 → Fin 166 := ![78,15,61,2,3,4,17,23,7,8,18,11,43,22]

def test432 : PaidTree.Plan ledger 14 :=
  (.fork r131 13 2 (.endCut face249) (.endCut face261))

theorem node432 : Proves ledger selector432 :=
  PaidTree.accepted (P := test432) (by decide +kernel)

def selector433 : Fin 14 → Fin 166 := ![78,15,1,2,61,4,17,23,7,8,18,11,43,22]

def test433 : PaidTree.Plan ledger 14 :=
  (.endCut face253)

theorem node433 : Proves ledger selector433 :=
  PaidTree.accepted (P := test433) (by decide +kernel)

def selector434 : Fin 14 → Fin 166 := ![78,15,1,61,3,4,17,23,7,8,18,11,43,22]

def test434 : PaidTree.Plan ledger 14 :=
  (.fork r131 13 3 (.fork r132 10 0 (.endCut face251) (.endCut face252)) (.endCut face209))

theorem node434 : Proves ledger selector434 :=
  PaidTree.accepted (P := test434) (by decide +kernel)

def selector435 : Fin 14 → Fin 166 := ![78,15,1,2,3,4,17,23,7,8,18,11,43,22]

theorem node435 : Proves ledger selector435 := by
  refine divide (g := {1,2,4,3}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 61) node431 (by decide +kernel)
  · exact take_child (i := 2) (t := 61) node432 (by decide +kernel)
  · exact take_child (i := 4) (t := 61) node433 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node434 (by decide +kernel)

def selector436 : Fin 14 → Fin 166 := ![78,15,1,2,3,4,17,23,7,8,9,11,43,13]

def test436 : PaidTree.Plan ledger 14 :=
  (.fork r17 13 1 (.fork r11 10 1 (.proved selector435 node435) (.fork r133 9 1 (.fork r6 11 2 (.endCut face247) (.endCut face261)) (.fork r6 11 2 (.fork r46 11 2 (.endCut face237) (.endCut face261)) (.endCut face261)))) (.fork r6 11 2 (.endCut face211) (.endCut face261)))

theorem node436 : Proves ledger selector436 :=
  PaidTree.accepted (P := test436) (by decide +kernel)

def selector437 : Fin 14 → Fin 166 := ![78,15,1,2,3,4,5,23,7,8,9,11,43,13]

theorem node437 : Proves ledger selector437 := by
  refine divide (g := {1,2,5,4,3,6}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 17) node426 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node427 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node428 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node429 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node430 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node436 (by decide +kernel)

def selector438 : Fin 14 → Fin 166 := ![78,15,1,2,32,4,5,43,7,8,9,11,12,13]

def test438 : PaidTree.Plan ledger 14 :=
  (.endCut face253)

theorem node438 : Proves ledger selector438 :=
  PaidTree.accepted (P := test438) (by decide +kernel)

def selector439 : Fin 14 → Fin 166 := ![78,32,1,2,3,4,5,43,7,8,9,11,12,13]

def test439 : PaidTree.Plan ledger 14 :=
  (.fork r41 11 1 (.fork r135 10 1 (.endCut face254) (.fork r134 11 1 (.endCut face237) (.endCut face211))) (.fork r138 11 10 (.fork r137 9 0 (.endCut face255) (.fork r136 11 2 (.endCut face211) (.endCut face212))) (.endCut face256)))

theorem node439 : Proves ledger selector439 :=
  PaidTree.accepted (P := test439) (by decide +kernel)

def selector440 : Fin 14 → Fin 166 := ![78,15,1,2,3,32,5,43,7,8,9,11,12,13]

def test440 : PaidTree.Plan ledger 14 :=
  (.endCut face257)

theorem node440 : Proves ledger selector440 :=
  PaidTree.accepted (P := test440) (by decide +kernel)

def selector441 : Fin 14 → Fin 166 := ![78,15,1,32,3,4,5,43,7,8,9,11,12,13]

def test441 : PaidTree.Plan ledger 14 :=
  (.fork r70 12 3 (.fork r68 13 3 (.fork r41 11 3 (.fork r69 13 3 (.fork r78 6 3 (.fork r81 12 3 (.endCut face258) (.endCut face209)) (.endCut face209)) (.endCut face209)) (.endCut face209)) (.fork r17 13 1 (.endCut face209) (.endCut face210))) (.fork r51 12 11 (.fork r17 13 1 (.endCut face209) (.endCut face210)) (.endCut face143)))

theorem node441 : Proves ledger selector441 :=
  PaidTree.accepted (P := test441) (by decide +kernel)

def selector442 : Fin 14 → Fin 166 := ![78,15,32,2,3,4,5,43,7,8,9,11,12,13]

def test442 : PaidTree.Plan ledger 14 :=
  (.fork r21 12 1 (.fork r47 12 1 (.fork r68 13 2 (.fork r78 6 2 (.fork r129 9 1 (.endCut face259) (.endCut face260)) (.endCut face261)) (.endCut face261)) (.fork r68 13 2 (.fork r41 11 2 (.endCut face262) (.endCut face212)) (.endCut face212))) (.fork r41 11 2 (.fork r139 9 2 (.endCut face263) (.endCut face264)) (.endCut face212)))

theorem node442 : Proves ledger selector442 :=
  PaidTree.accepted (P := test442) (by decide +kernel)

def selector443 : Fin 14 → Fin 166 := ![78,15,1,2,3,4,5,43,7,8,9,11,12,13]

theorem node443 : Proves ledger selector443 := by
  refine divide (g := {4,1,5,3,2}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 32) node438 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node439 (by decide +kernel)
  · exact take_child (i := 5) (t := 32) node440 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node441 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node442 (by decide +kernel)

def selector444 : Fin 14 → Fin 166 := ![78,15,1,2,3,4,5,14,7,8,9,11,12,13]

def test444 : PaidTree.Plan ledger 14 :=
  (.fork r24 12 7 (.fork r19 13 7 (.fork r129 9 1 (.fork r11 10 1 (.proved selector353 node353) (.fork r89 11 7 (.fork r121 2 0 (.endCut face225) (.fork r120 10 9 (.fork r116 13 0 (.proved selector376 node376) (.proved selector389 node389)) (.fork r119 3 0 (.endCut face154) (.proved selector395 node395)))) (.fork r6 11 2 (.fork r120 10 9 (.proved selector407 node407) (.fork r46 11 2 (.proved selector413 node413) (.endCut face261))) (.endCut face261)))) (.fork r6 11 2 (.fork r113 7 0 (.proved selector418 node418) (.fork r128 11 1 (.proved selector425 node425) (.endCut face211))) (.endCut face261))) (.proved selector437 node437)) (.proved selector443 node443))

theorem node444 : Proves ledger selector444 :=
  PaidTree.accepted (P := test444) (by decide +kernel)

def selector445 : Fin 14 → Fin 166 := ![72,15,1,2,3,4,5,14,7,8,9,11,12,13]

theorem node445 : Proves ledger selector445 := by
  refine divide (g := {5,3,4,1,2,0}) (t := 78) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 78) node310 (by decide +kernel)
  · exact take_child (i := 3) (t := 78) node311 (by decide +kernel)
  · exact take_child (i := 4) (t := 78) node312 (by decide +kernel)
  · exact take_child (i := 1) (t := 78) node313 (by decide +kernel)
  · exact take_child (i := 2) (t := 78) node318 (by decide +kernel)
  · exact take_child (i := 0) (t := 78) node444 (by decide +kernel)

def selector446 : Fin 14 → Fin 166 := ![14,15,118,2,3,4,5,6,7,8,9,11,12,13]

def test446 : PaidTree.Plan ledger 14 :=
  (.fork r24 12 0 (.endCut face265) (.fork r21 12 1 (.fork r47 12 1 (.endCut face265) (.endCut face61)) (.endCut face61)))

theorem node446 : Proves ledger selector446 :=
  PaidTree.accepted (P := test446) (by decide +kernel)

def selector447 : Fin 14 → Fin 166 := ![14,15,1,2,118,4,5,6,7,8,9,11,12,13]

def test447 : PaidTree.Plan ledger 14 :=
  (.endCut face24)

theorem node447 : Proves ledger selector447 :=
  PaidTree.accepted (P := test447) (by decide +kernel)

def selector448 : Fin 14 → Fin 166 := ![14,15,1,2,3,118,5,6,7,8,9,11,12,13]

def test448 : PaidTree.Plan ledger 14 :=
  (.endCut face57)

theorem node448 : Proves ledger selector448 :=
  PaidTree.accepted (P := test448) (by decide +kernel)

def selector449 : Fin 14 → Fin 166 := ![14,118,1,2,3,4,5,6,7,8,9,11,12,13]

def test449 : PaidTree.Plan ledger 14 :=
  (.fork r53 11 7 (.endCut face269) (.fork r89 11 0 (.endCut face211) (.fork r6 11 2 (.endCut face275) (.endCut face61))))

theorem node449 : Proves ledger selector449 :=
  PaidTree.accepted (P := test449) (by decide +kernel)

def selector450 : Fin 14 → Fin 166 := ![118,17,1,2,3,4,5,6,7,8,9,48,20,13]

def test450 : PaidTree.Plan ledger 14 :=
  (.endCut face275)

theorem node450 : Proves ledger selector450 :=
  PaidTree.accepted (P := test450) (by decide +kernel)

def selector451 : Fin 14 → Fin 166 := ![118,15,1,2,17,4,5,6,7,8,9,48,20,13]

def test451 : PaidTree.Plan ledger 14 :=
  (.endCut face24)

theorem node451 : Proves ledger selector451 :=
  PaidTree.accepted (P := test451) (by decide +kernel)

def selector452 : Fin 14 → Fin 166 := ![118,15,1,2,3,17,5,6,7,8,9,48,20,13]

def test452 : PaidTree.Plan ledger 14 :=
  (.endCut face57)

theorem node452 : Proves ledger selector452 :=
  PaidTree.accepted (P := test452) (by decide +kernel)

def selector453 : Fin 14 → Fin 166 := ![118,15,1,17,3,4,5,6,7,8,9,48,20,13]

def test453 : PaidTree.Plan ledger 14 :=
  (.fork r36 13 7 (.endCut face80) (.endCut face143))

theorem node453 : Proves ledger selector453 :=
  PaidTree.accepted (P := test453) (by decide +kernel)

def selector454 : Fin 14 → Fin 166 := ![118,15,17,2,3,4,5,6,7,8,9,48,20,13]

def test454 : PaidTree.Plan ledger 14 :=
  (.fork r47 12 1 (.endCut face265) (.endCut face275))

theorem node454 : Proves ledger selector454 :=
  PaidTree.accepted (P := test454) (by decide +kernel)

def selector455 : Fin 14 → Fin 166 := ![118,15,1,2,3,4,17,6,7,8,9,48,20,13]

def test455 : PaidTree.Plan ledger 14 :=
  (.fork r17 13 1 (.fork r15 13 1 (.fork r47 12 1 (.endCut face173) (.endCut face275)) (.endCut face275)) (.endCut face275))

theorem node455 : Proves ledger selector455 :=
  PaidTree.accepted (P := test455) (by decide +kernel)

def selector456 : Fin 14 → Fin 166 := ![118,15,1,2,3,4,5,6,7,8,9,48,20,13]

theorem node456 : Proves ledger selector456 := by
  refine divide (g := {1,4,5,3,2,6}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 1) (t := 17) node450 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node451 (by decide +kernel)
  · exact take_child (i := 5) (t := 17) node452 (by decide +kernel)
  · exact take_child (i := 3) (t := 17) node453 (by decide +kernel)
  · exact take_child (i := 2) (t := 17) node454 (by decide +kernel)
  · exact take_child (i := 6) (t := 17) node455 (by decide +kernel)

def selector457 : Fin 14 → Fin 166 := ![118,15,1,2,3,32,48,6,7,8,18,36,20,42]

def test457 : PaidTree.Plan ledger 14 :=
  (.endCut face68)

theorem node457 : Proves ledger selector457 :=
  PaidTree.accepted (P := test457) (by decide +kernel)

def selector458 : Fin 14 → Fin 166 := ![118,15,32,2,3,4,48,6,7,8,18,36,20,42]

def test458 : PaidTree.Plan ledger 14 :=
  (.endCut face19)

theorem node458 : Proves ledger selector458 :=
  PaidTree.accepted (P := test458) (by decide +kernel)

def selector459 : Fin 14 → Fin 166 := ![118,15,1,2,32,4,48,6,7,8,18,36,20,42]

def test459 : PaidTree.Plan ledger 14 :=
  (.endCut face145)

theorem node459 : Proves ledger selector459 :=
  PaidTree.accepted (P := test459) (by decide +kernel)

def selector460 : Fin 14 → Fin 166 := ![118,15,1,32,3,4,48,6,7,8,18,36,20,42]

def test460 : PaidTree.Plan ledger 14 :=
  (.endCut face167)

theorem node460 : Proves ledger selector460 :=
  PaidTree.accepted (P := test460) (by decide +kernel)

def selector461 : Fin 14 → Fin 166 := ![118,32,1,2,3,4,48,6,7,8,18,36,20,42]

def test461 : PaidTree.Plan ledger 14 :=
  (.endCut face68)

theorem node461 : Proves ledger selector461 :=
  PaidTree.accepted (P := test461) (by decide +kernel)

def selector462 : Fin 14 → Fin 166 := ![118,15,1,2,3,4,48,6,7,8,18,36,20,42]

theorem node462 : Proves ledger selector462 := by
  refine divide (g := {5,2,4,3,1}) (t := 32) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 32) node457 (by decide +kernel)
  · exact take_child (i := 2) (t := 32) node458 (by decide +kernel)
  · exact take_child (i := 4) (t := 32) node459 (by decide +kernel)
  · exact take_child (i := 3) (t := 32) node460 (by decide +kernel)
  · exact take_child (i := 1) (t := 32) node461 (by decide +kernel)

def selector463 : Fin 14 → Fin 166 := ![118,15,1,2,3,4,5,6,7,8,9,11,12,13]

def test463 : PaidTree.Plan ledger 14 :=
  (.fork r21 12 1 (.fork r42 11 6 (.proved selector456 node456) (.fork r6 11 2 (.fork r17 13 1 (.fork r15 13 1 (.fork r11 10 1 (.proved selector462 node462) (.endCut face69)) (.endCut face275)) (.endCut face275)) (.fork r47 12 1 (.endCut face19) (.endCut face19)))) (.fork r6 11 2 (.endCut face275) (.endCut face61)))

theorem node463 : Proves ledger selector463 :=
  PaidTree.accepted (P := test463) (by decide +kernel)

def selector464 : Fin 14 → Fin 166 := ![14,15,1,2,3,4,5,6,7,8,9,11,12,13]

theorem node464 : Proves ledger selector464 := by
  refine divide (g := {2,4,5,1,0}) (t := 118) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 118) node446 (by decide +kernel)
  · exact take_child (i := 4) (t := 118) node447 (by decide +kernel)
  · exact take_child (i := 5) (t := 118) node448 (by decide +kernel)
  · exact take_child (i := 1) (t := 118) node449 (by decide +kernel)
  · exact take_child (i := 0) (t := 118) node463 (by decide +kernel)

def selector465 : Fin 14 → Fin 166 := ![72,0,1,2,3,4,5,6,7,8,9,11,12,13]

def test465 : PaidTree.Plan ledger 14 :=
  (.fork r49 9 1 (.proved selector309 node309) (.fork r52 7 0 (.proved selector445 node445) (.proved selector464 node464)))

theorem node465 : Proves ledger selector465 :=
  PaidTree.accepted (P := test465) (by decide +kernel)

def selector466 : Fin 14 → Fin 166 := ![161,0,1,2,3,4,5,6,7,8,10,162,11,12]

def test466 : PaidTree.Plan ledger 14 :=
  (.fork r49 9 1 (.fork r45 6 1 (.fork r26 13 1 (.endCut face276) (.endCut face309)) (.fork r141 13 5 (.endCut face309) (.fork r140 9 5 (.endCut face309) (.endCut face309)))) (.endCut face309))

theorem node466 : Proves ledger selector466 :=
  PaidTree.accepted (P := test466) (by decide +kernel)

def selector467 : Fin 14 → Fin 166 := ![161,72,0,1,3,4,5,6,7,8,10,162,11,12]

def test467 : PaidTree.Plan ledger 14 :=
  (.fork r49 9 2 (.fork r21 13 9 (.endCut face282) (.endCut face283)) (.fork r52 7 1 (.endCut face284) (.endCut face309)))

theorem node467 : Proves ledger selector467 :=
  PaidTree.accepted (P := test467) (by decide +kernel)

def selector468 : Fin 14 → Fin 166 := ![161,72,0,1,2,4,5,6,7,8,10,162,11,12]

def test468 : PaidTree.Plan ledger 14 :=
  (.fork r49 9 2 (.fork r50 13 7 (.endCut face286) (.fork r45 6 2 (.fork r26 13 2 (.endCut face287) (.endCut face310)) (.endCut face310))) (.fork r50 13 7 (.endCut face310) (.endCut face310)))

theorem node468 : Proves ledger selector468 :=
  PaidTree.accepted (P := test468) (by decide +kernel)

def selector469 : Fin 14 → Fin 166 := ![161,72,0,1,2,3,5,6,7,8,10,162,11,12]

def test469 : PaidTree.Plan ledger 14 :=
  (.fork r49 9 2 (.fork r21 13 9 (.fork r52 7 1 (.fork r142 13 2 (.endCut face290) (.endCut face295)) (.fork r143 13 6 (.endCut face290) (.endCut face292))) (.fork r26 13 2 (.endCut face293) (.endCut face294))) (.fork r52 7 1 (.endCut face295) (.endCut face309)))

theorem node469 : Proves ledger selector469 :=
  PaidTree.accepted (P := test469) (by decide +kernel)

def selector470 : Fin 14 → Fin 166 := ![161,72,0,1,2,3,4,5,6,7,10,162,11,12]

def test470 : PaidTree.Plan ledger 14 :=
  (.fork r50 13 8 (.endCut face296) (.fork r45 7 2 (.fork r26 13 2 (.endCut face297) (.endCut face298)) (.endCut face298)))

theorem node470 : Proves ledger selector470 :=
  PaidTree.accepted (P := test470) (by decide +kernel)

def selector471 : Fin 14 → Fin 166 := ![161,72,0,1,2,3,4,14,14,7,69,162,11,24]

def test471 : PaidTree.Plan ledger 14 :=
  (.endCut face299)

theorem node471 : Proves ledger selector471 :=
  PaidTree.accepted (P := test471) (by decide +kernel)

def selector472 : Fin 14 → Fin 166 := ![161,72,0,1,69,3,4,14,14,7,15,162,11,24]

def test472 : PaidTree.Plan ledger 14 :=
  (.endCut face300)

theorem node472 : Proves ledger selector472 :=
  PaidTree.accepted (P := test472) (by decide +kernel)

def selector473 : Fin 14 → Fin 166 := ![161,72,0,69,2,3,4,14,14,7,15,162,11,24]

def test473 : PaidTree.Plan ledger 14 :=
  (.endCut face301)

theorem node473 : Proves ledger selector473 :=
  PaidTree.accepted (P := test473) (by decide +kernel)

def selector474 : Fin 14 → Fin 166 := ![161,72,0,1,2,3,4,14,14,7,15,162,11,24]

theorem node474 : Proves ledger selector474 := by
  refine divide (g := {10,4,3}) (t := 69) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 10) (t := 69) node471 (by decide +kernel)
  · exact take_child (i := 4) (t := 69) node472 (by decide +kernel)
  · exact take_child (i := 3) (t := 69) node473 (by decide +kernel)

def selector475 : Fin 14 → Fin 166 := ![161,72,24,1,2,3,4,14,14,7,78,162,11,19]

def test475 : PaidTree.Plan ledger 14 :=
  (.endCut face313)

theorem node475 : Proves ledger selector475 :=
  PaidTree.accepted (P := test475) (by decide +kernel)

def selector476 : Fin 14 → Fin 166 := ![161,72,24,1,78,3,4,14,14,7,15,162,11,19]

def test476 : PaidTree.Plan ledger 14 :=
  (.endCut face284)

theorem node476 : Proves ledger selector476 :=
  PaidTree.accepted (P := test476) (by decide +kernel)

def selector477 : Fin 14 → Fin 166 := ![161,72,24,1,2,3,78,14,14,7,15,162,11,19]

def test477 : PaidTree.Plan ledger 14 :=
  (.endCut face295)

theorem node477 : Proves ledger selector477 :=
  PaidTree.accepted (P := test477) (by decide +kernel)

def selector478 : Fin 14 → Fin 166 := ![161,72,24,1,2,78,4,14,14,7,15,162,11,19]

def test478 : PaidTree.Plan ledger 14 :=
  (.endCut face310)

theorem node478 : Proves ledger selector478 :=
  PaidTree.accepted (P := test478) (by decide +kernel)

def selector479 : Fin 14 → Fin 166 := ![161,72,24,78,2,3,4,14,14,7,15,162,11,19]

def test479 : PaidTree.Plan ledger 14 :=
  (.endCut face302)

theorem node479 : Proves ledger selector479 :=
  PaidTree.accepted (P := test479) (by decide +kernel)

def selector480 : Fin 14 → Fin 166 := ![161,78,24,1,2,3,4,14,14,7,15,162,11,19]

def test480 : PaidTree.Plan ledger 14 :=
  (.endCut face317)

theorem node480 : Proves ledger selector480 :=
  PaidTree.accepted (P := test480) (by decide +kernel)

def selector481 : Fin 14 → Fin 166 := ![161,72,24,1,2,3,4,14,14,7,15,162,11,19]

theorem node481 : Proves ledger selector481 := by
  refine divide (g := {10,4,6,5,3,1}) (t := 78) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 78) node475 (by decide +kernel)
  · exact take_child (i := 4) (t := 78) node476 (by decide +kernel)
  · exact take_child (i := 6) (t := 78) node477 (by decide +kernel)
  · exact take_child (i := 5) (t := 78) node478 (by decide +kernel)
  · exact take_child (i := 3) (t := 78) node479 (by decide +kernel)
  · exact take_child (i := 1) (t := 78) node480 (by decide +kernel)

def selector482 : Fin 14 → Fin 166 := ![161,72,25,1,2,3,4,14,14,7,61,162,11,67]

def test482 : PaidTree.Plan ledger 14 :=
  (.endCut face304)

theorem node482 : Proves ledger selector482 :=
  PaidTree.accepted (P := test482) (by decide +kernel)

def selector483 : Fin 14 → Fin 166 := ![161,72,25,1,61,3,4,14,14,7,15,162,11,67]

def test483 : PaidTree.Plan ledger 14 :=
  (.endCut face300)

theorem node483 : Proves ledger selector483 :=
  PaidTree.accepted (P := test483) (by decide +kernel)

def selector484 : Fin 14 → Fin 166 := ![161,72,25,1,2,61,4,14,14,7,15,162,11,67]

def test484 : PaidTree.Plan ledger 14 :=
  (.endCut face305)

theorem node484 : Proves ledger selector484 :=
  PaidTree.accepted (P := test484) (by decide +kernel)

def selector485 : Fin 14 → Fin 166 := ![161,72,25,61,2,3,4,14,14,7,15,162,11,67]

def test485 : PaidTree.Plan ledger 14 :=
  (.endCut face306)

theorem node485 : Proves ledger selector485 :=
  PaidTree.accepted (P := test485) (by decide +kernel)

def selector486 : Fin 14 → Fin 166 := ![161,72,25,1,2,3,4,14,14,7,15,162,11,67]

theorem node486 : Proves ledger selector486 := by
  refine divide (g := {10,4,5,3}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 61) node482 (by decide +kernel)
  · exact take_child (i := 4) (t := 61) node483 (by decide +kernel)
  · exact take_child (i := 5) (t := 61) node484 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node485 (by decide +kernel)

def selector487 : Fin 14 → Fin 166 := ![161,72,14,1,2,3,4,5,14,7,165,162,11,20]

def test487 : PaidTree.Plan ledger 14 :=
  (.endCut face304)

theorem node487 : Proves ledger selector487 :=
  PaidTree.accepted (P := test487) (by decide +kernel)

def selector488 : Fin 14 → Fin 166 := ![161,72,14,1,2,3,165,5,14,7,15,162,11,20]

def test488 : PaidTree.Plan ledger 14 :=
  (.endCut face307)

theorem node488 : Proves ledger selector488 :=
  PaidTree.accepted (P := test488) (by decide +kernel)

def selector489 : Fin 14 → Fin 166 := ![161,72,14,1,165,3,4,5,14,7,15,162,11,20]

def test489 : PaidTree.Plan ledger 14 :=
  (.endCut face308)

theorem node489 : Proves ledger selector489 :=
  PaidTree.accepted (P := test489) (by decide +kernel)

def selector490 : Fin 14 → Fin 166 := ![161,72,14,165,2,3,4,5,14,7,15,162,11,20]

def test490 : PaidTree.Plan ledger 14 :=
  (.fork r47 13 10 (.endCut face306) (.endCut face304))

theorem node490 : Proves ledger selector490 :=
  PaidTree.accepted (P := test490) (by decide +kernel)

def selector491 : Fin 14 → Fin 166 := ![161,72,14,1,2,3,4,5,14,7,15,162,11,20]

theorem node491 : Proves ledger selector491 := by
  refine divide (g := {10,6,4,3}) (t := 165) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 165) node487 (by decide +kernel)
  · exact take_child (i := 6) (t := 165) node488 (by decide +kernel)
  · exact take_child (i := 4) (t := 165) node489 (by decide +kernel)
  · exact take_child (i := 3) (t := 165) node490 (by decide +kernel)

def selector492 : Fin 14 → Fin 166 := ![161,72,15,1,2,78,4,5,6,7,8,162,11,12]

def test492 : PaidTree.Plan ledger 14 :=
  (.endCut face310)

theorem node492 : Proves ledger selector492 :=
  PaidTree.accepted (P := test492) (by decide +kernel)

def selector493 : Fin 14 → Fin 166 := ![161,72,15,1,78,3,4,5,6,7,8,162,11,12]

def test493 : PaidTree.Plan ledger 14 :=
  (.fork r52 8 1 (.endCut face284) (.endCut face311))

theorem node493 : Proves ledger selector493 :=
  PaidTree.accepted (P := test493) (by decide +kernel)

def selector494 : Fin 14 → Fin 166 := ![161,72,15,1,2,3,78,5,6,7,8,162,11,12]

def test494 : PaidTree.Plan ledger 14 :=
  (.fork r52 8 1 (.endCut face295) (.endCut face312))

theorem node494 : Proves ledger selector494 :=
  PaidTree.accepted (P := test494) (by decide +kernel)

def selector495 : Fin 14 → Fin 166 := ![161,72,78,1,2,3,4,5,6,7,8,162,11,12]

def test495 : PaidTree.Plan ledger 14 :=
  (.fork r52 8 1 (.endCut face313) (.endCut face314))

theorem node495 : Proves ledger selector495 :=
  PaidTree.accepted (P := test495) (by decide +kernel)

def selector496 : Fin 14 → Fin 166 := ![161,72,15,78,2,3,4,5,6,7,8,162,11,12]

def test496 : PaidTree.Plan ledger 14 :=
  (.fork r52 8 1 (.fork r21 13 2 (.fork r47 13 2 (.endCut face315) (.endCut face313)) (.endCut face313)) (.fork r21 13 2 (.endCut face317) (.endCut face314)))

theorem node496 : Proves ledger selector496 :=
  PaidTree.accepted (P := test496) (by decide +kernel)

def selector497 : Fin 14 → Fin 166 := ![161,78,15,1,2,3,4,5,6,7,8,162,11,12]

def test497 : PaidTree.Plan ledger 14 :=
  (.fork r21 13 2 (.endCut face317) (.endCut face314))

theorem node497 : Proves ledger selector497 :=
  PaidTree.accepted (P := test497) (by decide +kernel)

def selector498 : Fin 14 → Fin 166 := ![161,72,15,1,2,3,4,5,6,7,8,162,11,12]

theorem node498 : Proves ledger selector498 := by
  refine divide (g := {5,4,6,2,3,1}) (t := 78) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 78) node492 (by decide +kernel)
  · exact take_child (i := 4) (t := 78) node493 (by decide +kernel)
  · exact take_child (i := 6) (t := 78) node494 (by decide +kernel)
  · exact take_child (i := 2) (t := 78) node495 (by decide +kernel)
  · exact take_child (i := 3) (t := 78) node496 (by decide +kernel)
  · exact take_child (i := 1) (t := 78) node497 (by decide +kernel)

def selector499 : Fin 14 → Fin 166 := ![161,72,0,1,2,3,4,5,6,7,8,162,11,12]

def test499 : PaidTree.Plan ledger 14 :=
  (.fork r49 10 2 (.fork r45 7 2 (.fork r52 8 1 (.fork r26 13 2 (.fork r9 13 2 (.proved selector474 node474) (.proved selector481 node481)) (.fork r21 13 10 (.fork r47 13 10 (.fork r25 10 2 (.endCut face313) (.proved selector486 node486)) (.endCut face313)) (.endCut face313))) (.fork r26 13 2 (.endCut face276) (.endCut face309))) (.fork r52 8 1 (.fork r21 13 10 (.proved selector491 node491) (.endCut face313)) (.endCut face309))) (.proved selector498 node498))

theorem node499 : Proves ledger selector499 :=
  PaidTree.accepted (P := test499) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint152
