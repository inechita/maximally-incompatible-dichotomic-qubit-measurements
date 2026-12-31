import QubitMeasurements.Seven.TenJoint720Ops04

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector566 : Fin 15 → Fin 191 := ![0,1,2,48,16,4,5,7,8,9,10,11,12,13,14]

theorem node566 : Proves ledger selector566 := by
  refine divide (g := {0,9,7,2,3}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node561 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node562 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node563 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node564 (by decide +kernel)
  · exact take_child (i := 3) (t := 49) node565 (by decide +kernel)

def selector567 : Fin 15 → Fin 191 := ![16,1,2,48,15,4,5,7,8,9,10,11,12,13,14]

def test567 : PaidTree.Plan ledger 15 :=
  (.fork r5 0 1 (.endCut face402) (.fork r17 0 5 (.endCut face402) (.endCut face32)))

theorem node567 : Proves ledger selector567 :=
  PaidTree.accepted (P := test567) (by decide +kernel)

def selector568 : Fin 15 → Fin 191 := ![0,1,2,48,15,4,5,7,8,16,10,11,12,13,14]

def test568 : PaidTree.Plan ledger 15 :=
  (.fork r47 1 9 (.fork r11 9 11 (.endCut face38) (.fork r25 5 9 (.fork r15 9 13 (.endCut face38) (.endCut face371)) (.endCut face38))) (.endCut face38))

theorem node568 : Proves ledger selector568 :=
  PaidTree.accepted (P := test568) (by decide +kernel)

def selector569 : Fin 15 → Fin 191 := ![0,1,2,48,15,4,5,16,8,9,10,11,12,13,14]

def test569 : PaidTree.Plan ledger 15 :=
  (.fork r11 7 11 (.endCut face537) (.fork r47 1 7 (.fork r114 7 4 (.fork r112 7 12 (.endCut face537) (.fork r111 7 14 (.endCut face537) (.fork r110 7 13 (.endCut face537) (.fork r109 7 11 (.endCut face537) (.endCut face377))))) (.fork r112 4 12 (.fork r8 7 12 (.endCut face537) (.fork r21 7 11 (.endCut face537) (.fork r15 7 13 (.endCut face537) (.fork r9 7 14 (.endCut face537) (.endCut face382))))) (.fork r109 4 11 (.fork r17 7 5 (.endCut face537) (.fork r15 7 13 (.endCut face537) (.fork r113 6 7 (.endCut face380) (.endCut face381)))) (.fork r110 4 13 (.fork r15 7 13 (.endCut face537) (.fork r9 7 14 (.endCut face537) (.endCut face382))) (.fork r111 4 14 (.fork r9 7 14 (.endCut face537) (.endCut face382)) (.endCut face382)))))) (.endCut face537)))

theorem node569 : Proves ledger selector569 :=
  PaidTree.accepted (P := test569) (by decide +kernel)

def selector570 : Fin 15 → Fin 191 := ![0,1,16,48,15,4,5,7,8,9,10,11,12,13,14]

def test570 : PaidTree.Plan ledger 15 :=
  (.fork r12 2 8 (.endCut face384) (.fork r17 2 5 (.endCut face384) (.fork r116 7 2 (.fork r5 2 1 (.fork r115 7 1 (.endCut face384) (.endCut face385)) (.fork r24 5 11 (.fork r11 2 11 (.endCut face385) (.fork r19 1 12 (.fork r15 2 13 (.endCut face385) (.fork r26 6 4 (.endCut face101) (.endCut face386))) (.fork r15 2 13 (.endCut face385) (.endCut face387)))) (.fork r8 2 12 (.endCut face385) (.fork r20 1 13 (.fork r15 2 13 (.endCut face385) (.endCut face388)) (.endCut face388))))) (.fork r115 2 1 (.endCut face384) (.endCut face385)))))

theorem node570 : Proves ledger selector570 :=
  PaidTree.accepted (P := test570) (by decide +kernel)

def selector571 : Fin 15 → Fin 191 := ![0,1,2,48,15,4,5,7,8,9,10,11,12,13,14]

theorem node571 : Proves ledger selector571 := by
  refine divide (g := {4,0,9,7,2}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 16) node566 (by decide +kernel)
  · exact take_child (i := 0) (t := 16) node567 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node568 (by decide +kernel)
  · exact take_child (i := 7) (t := 16) node569 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node570 (by decide +kernel)

def selector572 : Fin 15 → Fin 191 := ![45,1,2,43,56,4,48,7,8,9,10,11,12,13,14]

def test572 : PaidTree.Plan ledger 15 :=
  (.endCut face71)

theorem node572 : Proves ledger selector572 :=
  PaidTree.accepted (P := test572) (by decide +kernel)

def selector573 : Fin 15 → Fin 191 := ![0,1,2,43,56,4,48,7,8,45,10,11,12,13,14]

def test573 : PaidTree.Plan ledger 15 :=
  (.endCut face72)

theorem node573 : Proves ledger selector573 :=
  PaidTree.accepted (P := test573) (by decide +kernel)

def selector574 : Fin 15 → Fin 191 := ![49,1,2,45,56,4,48,7,8,9,10,11,12,13,14]

def test574 : PaidTree.Plan ledger 15 :=
  (.endCut face73)

theorem node574 : Proves ledger selector574 :=
  PaidTree.accepted (P := test574) (by decide +kernel)

def selector575 : Fin 15 → Fin 191 := ![0,1,2,45,56,4,48,7,8,49,10,11,12,13,14]

def test575 : PaidTree.Plan ledger 15 :=
  (.fork r28 9 11 (.endCut face72) (.endCut face74))

theorem node575 : Proves ledger selector575 :=
  PaidTree.accepted (P := test575) (by decide +kernel)

def selector576 : Fin 15 → Fin 191 := ![0,1,2,45,56,4,48,49,8,9,10,11,12,13,14]

def test576 : PaidTree.Plan ledger 15 :=
  (.fork r28 7 11 (.endCut face75) (.fork r31 3 1 (.endCut face65) (.endCut face401)))

theorem node576 : Proves ledger selector576 :=
  PaidTree.accepted (P := test576) (by decide +kernel)

def selector577 : Fin 15 → Fin 191 := ![0,1,49,45,56,4,48,7,8,9,10,11,12,13,14]

def test577 : PaidTree.Plan ledger 15 :=
  (.fork r89 2 8 (.fork r31 3 1 (.endCut face384) (.endCut face403)) (.fork r30 2 12 (.endCut face389) (.fork r28 2 11 (.endCut face389) (.endCut face390))))

theorem node577 : Proves ledger selector577 :=
  PaidTree.accepted (P := test577) (by decide +kernel)

def selector578 : Fin 15 → Fin 191 := ![0,1,2,45,56,4,49,7,8,9,10,11,12,13,14]

def test578 : PaidTree.Plan ledger 15 :=
  (.fork r28 6 11 (.endCut face341) (.fork r34 6 14 (.endCut face341) (.fork r29 6 1 (.endCut face341) (.endCut face457))))

theorem node578 : Proves ledger selector578 :=
  PaidTree.accepted (P := test578) (by decide +kernel)

def selector579 : Fin 15 → Fin 191 := ![0,1,2,45,56,4,48,7,8,9,10,11,12,13,14]

theorem node579 : Proves ledger selector579 := by
  refine divide (g := {0,9,7,2,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node574 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node575 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node576 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node577 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node578 (by decide +kernel)

def selector580 : Fin 15 → Fin 191 := ![0,1,2,43,56,4,48,45,8,9,10,11,12,13,14]

def test580 : PaidTree.Plan ledger 15 :=
  (.endCut face75)

theorem node580 : Proves ledger selector580 :=
  PaidTree.accepted (P := test580) (by decide +kernel)

def selector581 : Fin 15 → Fin 191 := ![0,1,45,43,56,4,48,7,8,9,10,11,12,13,14]

def test581 : PaidTree.Plan ledger 15 :=
  (.fork r31 2 1 (.endCut face384) (.endCut face403))

theorem node581 : Proves ledger selector581 :=
  PaidTree.accepted (P := test581) (by decide +kernel)

def selector582 : Fin 15 → Fin 191 := ![0,1,2,43,56,4,48,7,8,9,10,11,12,13,14]

theorem node582 : Proves ledger selector582 := by
  refine divide (g := {0,9,3,7,2}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node572 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node573 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node579 (by decide +kernel)
  · exact take_child (i := 7) (t := 45) node580 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node581 (by decide +kernel)

def selector583 : Fin 15 → Fin 191 := ![56,1,2,43,15,4,48,7,8,9,10,11,12,13,14]

def test583 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node583 : Proves ledger selector583 :=
  PaidTree.accepted (P := test583) (by decide +kernel)

def selector584 : Fin 15 → Fin 191 := ![0,1,2,43,15,4,48,7,8,56,10,11,12,13,14]

def test584 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node584 : Proves ledger selector584 :=
  PaidTree.accepted (P := test584) (by decide +kernel)

def selector585 : Fin 15 → Fin 191 := ![0,1,56,43,15,4,48,7,8,9,10,11,12,13,14]

def test585 : PaidTree.Plan ledger 15 :=
  (.endCut face384)

theorem node585 : Proves ledger selector585 :=
  PaidTree.accepted (P := test585) (by decide +kernel)

def selector586 : Fin 15 → Fin 191 := ![0,1,2,43,15,4,48,56,8,9,10,11,12,13,14]

def test586 : PaidTree.Plan ledger 15 :=
  (.endCut face537)

theorem node586 : Proves ledger selector586 :=
  PaidTree.accepted (P := test586) (by decide +kernel)

def selector587 : Fin 15 → Fin 191 := ![49,56,2,43,15,4,48,7,8,9,10,11,12,13,14]

def test587 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node587 : Proves ledger selector587 :=
  PaidTree.accepted (P := test587) (by decide +kernel)

def selector588 : Fin 15 → Fin 191 := ![0,56,49,43,15,4,48,7,8,9,10,11,12,13,14]

def test588 : PaidTree.Plan ledger 15 :=
  (.fork r28 2 11 (.endCut face384) (.endCut face393))

theorem node588 : Proves ledger selector588 :=
  PaidTree.accepted (P := test588) (by decide +kernel)

def selector589 : Fin 15 → Fin 191 := ![0,56,2,43,15,4,48,7,8,49,10,11,12,13,14]

def test589 : PaidTree.Plan ledger 15 :=
  (.fork r28 9 11 (.endCut face38) (.endCut face404))

theorem node589 : Proves ledger selector589 :=
  PaidTree.accepted (P := test589) (by decide +kernel)

def selector590 : Fin 15 → Fin 191 := ![0,56,2,43,15,4,48,49,8,9,10,11,12,13,14]

def test590 : PaidTree.Plan ledger 15 :=
  (.fork r28 7 11 (.endCut face537) (.endCut face401))

theorem node590 : Proves ledger selector590 :=
  PaidTree.accepted (P := test590) (by decide +kernel)

def selector591 : Fin 15 → Fin 191 := ![0,56,44,43,112,4,52,7,8,9,10,11,12,13,14]

def test591 : PaidTree.Plan ledger 15 :=
  (.endCut face342)

theorem node591 : Proves ledger selector591 :=
  PaidTree.accepted (P := test591) (by decide +kernel)

def selector592 : Fin 15 → Fin 191 := ![44,56,2,43,112,4,52,7,8,9,10,11,12,13,14]

def test592 : PaidTree.Plan ledger 15 :=
  (.endCut face396)

theorem node592 : Proves ledger selector592 :=
  PaidTree.accepted (P := test592) (by decide +kernel)

def selector593 : Fin 15 → Fin 191 := ![0,56,2,44,112,4,52,7,8,9,10,11,12,13,14]

def test593 : PaidTree.Plan ledger 15 :=
  (.endCut face341)

theorem node593 : Proves ledger selector593 :=
  PaidTree.accepted (P := test593) (by decide +kernel)

def selector594 : Fin 15 → Fin 191 := ![0,56,2,43,112,4,52,44,8,9,10,11,12,13,14]

def test594 : PaidTree.Plan ledger 15 :=
  (.endCut face397)

theorem node594 : Proves ledger selector594 :=
  PaidTree.accepted (P := test594) (by decide +kernel)

def selector595 : Fin 15 → Fin 191 := ![0,56,2,43,112,4,52,7,8,9,10,11,12,13,14]

theorem node595 : Proves ledger selector595 := by
  refine divide (g := {2,0,3,7}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 44) node591 (by decide +kernel)
  · exact take_child (i := 0) (t := 44) node592 (by decide +kernel)
  · exact take_child (i := 3) (t := 44) node593 (by decide +kernel)
  · exact take_child (i := 7) (t := 44) node594 (by decide +kernel)

def selector596 : Fin 15 → Fin 191 := ![0,56,112,43,15,4,52,7,8,9,10,11,12,13,14]

def test596 : PaidTree.Plan ledger 15 :=
  (.endCut face352)

theorem node596 : Proves ledger selector596 :=
  PaidTree.accepted (P := test596) (by decide +kernel)

def selector597 : Fin 15 → Fin 191 := ![112,56,2,43,15,4,52,7,8,9,10,11,12,13,14]

def test597 : PaidTree.Plan ledger 15 :=
  (.endCut face396)

theorem node597 : Proves ledger selector597 :=
  PaidTree.accepted (P := test597) (by decide +kernel)

def selector598 : Fin 15 → Fin 191 := ![0,56,2,43,15,4,52,112,8,9,10,11,12,13,14]

def test598 : PaidTree.Plan ledger 15 :=
  (.endCut face397)

theorem node598 : Proves ledger selector598 :=
  PaidTree.accepted (P := test598) (by decide +kernel)

def selector599 : Fin 15 → Fin 191 := ![0,56,2,43,15,4,52,7,8,9,10,11,12,13,14]

theorem node599 : Proves ledger selector599 := by
  refine divide (g := {4,2,0,7}) (t := 112) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 112) node595 (by decide +kernel)
  · exact take_child (i := 2) (t := 112) node596 (by decide +kernel)
  · exact take_child (i := 0) (t := 112) node597 (by decide +kernel)
  · exact take_child (i := 7) (t := 112) node598 (by decide +kernel)

def selector600 : Fin 15 → Fin 191 := ![0,56,112,43,15,4,49,7,8,9,10,52,12,13,14]

def test600 : PaidTree.Plan ledger 15 :=
  (.endCut face393)

theorem node600 : Proves ledger selector600 :=
  PaidTree.accepted (P := test600) (by decide +kernel)

def selector601 : Fin 15 → Fin 191 := ![112,56,2,43,15,4,49,7,8,9,10,52,12,13,14]

def test601 : PaidTree.Plan ledger 15 :=
  (.endCut face398)

theorem node601 : Proves ledger selector601 :=
  PaidTree.accepted (P := test601) (by decide +kernel)

def selector602 : Fin 15 → Fin 191 := ![0,56,2,43,112,4,49,7,8,9,10,52,12,13,14]

def test602 : PaidTree.Plan ledger 15 :=
  (.fork r34 6 14 (.fork r55 0 14 (.endCut face396) (.endCut face399)) (.endCut face400))

theorem node602 : Proves ledger selector602 :=
  PaidTree.accepted (P := test602) (by decide +kernel)

def selector603 : Fin 15 → Fin 191 := ![0,56,2,43,15,4,49,112,8,9,10,52,12,13,14]

def test603 : PaidTree.Plan ledger 15 :=
  (.endCut face401)

theorem node603 : Proves ledger selector603 :=
  PaidTree.accepted (P := test603) (by decide +kernel)

def selector604 : Fin 15 → Fin 191 := ![0,56,2,43,15,4,49,7,8,9,10,52,12,13,14]

theorem node604 : Proves ledger selector604 := by
  refine divide (g := {2,0,4,7}) (t := 112) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 112) node600 (by decide +kernel)
  · exact take_child (i := 0) (t := 112) node601 (by decide +kernel)
  · exact take_child (i := 4) (t := 112) node602 (by decide +kernel)
  · exact take_child (i := 7) (t := 112) node603 (by decide +kernel)

def selector605 : Fin 15 → Fin 191 := ![0,56,2,43,15,4,49,7,8,9,10,11,12,13,14]

def test605 : PaidTree.Plan ledger 15 :=
  (.fork r28 6 11 (.proved selector599 node599) (.proved selector604 node604))

theorem node605 : Proves ledger selector605 :=
  PaidTree.accepted (P := test605) (by decide +kernel)

def selector606 : Fin 15 → Fin 191 := ![0,56,2,43,15,4,48,7,8,9,10,11,12,13,14]

theorem node606 : Proves ledger selector606 := by
  refine divide (g := {0,2,9,7,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node587 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node588 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node589 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node590 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node605 (by decide +kernel)

def selector607 : Fin 15 → Fin 191 := ![49,1,2,43,68,4,48,7,56,9,10,11,12,13,14]

def test607 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node607 : Proves ledger selector607 :=
  PaidTree.accepted (P := test607) (by decide +kernel)

def selector608 : Fin 15 → Fin 191 := ![0,1,49,43,68,4,48,7,56,9,10,11,12,13,14]

def test608 : PaidTree.Plan ledger 15 :=
  (.fork r29 2 1 (.endCut face384) (.endCut face403))

theorem node608 : Proves ledger selector608 :=
  PaidTree.accepted (P := test608) (by decide +kernel)

def selector609 : Fin 15 → Fin 191 := ![0,1,2,43,68,4,48,7,56,49,10,11,12,13,14]

def test609 : PaidTree.Plan ledger 15 :=
  (.fork r28 9 11 (.endCut face38) (.endCut face404))

theorem node609 : Proves ledger selector609 :=
  PaidTree.accepted (P := test609) (by decide +kernel)

def selector610 : Fin 15 → Fin 191 := ![0,1,2,43,68,4,48,49,56,9,10,11,12,13,14]

def test610 : PaidTree.Plan ledger 15 :=
  (.fork r28 7 11 (.endCut face537) (.fork r30 7 12 (.endCut face537) (.endCut face411)))

theorem node610 : Proves ledger selector610 :=
  PaidTree.accepted (P := test610) (by decide +kernel)

def selector611 : Fin 15 → Fin 191 := ![0,1,44,43,68,4,50,7,56,9,10,11,12,13,14]

def test611 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node611 : Proves ledger selector611 :=
  PaidTree.accepted (P := test611) (by decide +kernel)

def selector612 : Fin 15 → Fin 191 := ![44,1,2,43,68,4,50,7,56,9,10,11,12,13,14]

def test612 : PaidTree.Plan ledger 15 :=
  (.endCut face354)

theorem node612 : Proves ledger selector612 :=
  PaidTree.accepted (P := test612) (by decide +kernel)

def selector613 : Fin 15 → Fin 191 := ![0,1,2,44,68,4,50,7,56,9,10,11,12,13,14]

def test613 : PaidTree.Plan ledger 15 :=
  (.endCut face406)

theorem node613 : Proves ledger selector613 :=
  PaidTree.accepted (P := test613) (by decide +kernel)

def selector614 : Fin 15 → Fin 191 := ![0,1,2,43,68,4,50,44,56,9,10,11,12,13,14]

def test614 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node614 : Proves ledger selector614 :=
  PaidTree.accepted (P := test614) (by decide +kernel)

def selector615 : Fin 15 → Fin 191 := ![0,1,2,43,68,4,50,7,56,9,10,11,12,13,14]

theorem node615 : Proves ledger selector615 := by
  refine divide (g := {2,0,3,7}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 44) node611 (by decide +kernel)
  · exact take_child (i := 0) (t := 44) node612 (by decide +kernel)
  · exact take_child (i := 3) (t := 44) node613 (by decide +kernel)
  · exact take_child (i := 7) (t := 44) node614 (by decide +kernel)

def selector616 : Fin 15 → Fin 191 := ![0,1,2,43,68,4,49,7,56,9,10,11,12,13,14]

def test616 : PaidTree.Plan ledger 15 :=
  (.fork r29 6 1 (.proved selector615 node615) (.fork r28 6 11 (.fork r117 1 14 (.fork r55 0 14 (.endCut face402) (.endCut face407)) (.endCut face423)) (.fork r117 1 14 (.fork r34 6 14 (.fork r55 0 14 (.endCut face402) (.endCut face399)) (.endCut face409)) (.endCut face409))))

theorem node616 : Proves ledger selector616 :=
  PaidTree.accepted (P := test616) (by decide +kernel)

def selector617 : Fin 15 → Fin 191 := ![0,1,2,43,68,4,48,7,56,9,10,11,12,13,14]

theorem node617 : Proves ledger selector617 := by
  refine divide (g := {0,2,9,7,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node607 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node608 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node609 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node610 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node616 (by decide +kernel)

def selector618 : Fin 15 → Fin 191 := ![49,1,2,43,15,68,48,7,56,9,10,11,12,13,14]

def test618 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node618 : Proves ledger selector618 :=
  PaidTree.accepted (P := test618) (by decide +kernel)

def selector619 : Fin 15 → Fin 191 := ![0,1,49,43,15,68,48,7,56,9,10,11,12,13,14]

def test619 : PaidTree.Plan ledger 15 :=
  (.fork r29 2 1 (.endCut face384) (.fork r28 2 11 (.endCut face384) (.endCut face410)))

theorem node619 : Proves ledger selector619 :=
  PaidTree.accepted (P := test619) (by decide +kernel)

def selector620 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,48,7,56,49,10,11,12,13,14]

def test620 : PaidTree.Plan ledger 15 :=
  (.fork r28 9 11 (.endCut face38) (.endCut face404))

theorem node620 : Proves ledger selector620 :=
  PaidTree.accepted (P := test620) (by decide +kernel)

def selector621 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,48,49,56,9,10,11,12,13,14]

def test621 : PaidTree.Plan ledger 15 :=
  (.fork r28 7 11 (.endCut face537) (.fork r30 7 12 (.endCut face537) (.endCut face411)))

theorem node621 : Proves ledger selector621 :=
  PaidTree.accepted (P := test621) (by decide +kernel)

def selector622 : Fin 15 → Fin 191 := ![0,1,112,43,15,68,55,7,56,9,10,11,12,13,14]

def test622 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node622 : Proves ledger selector622 :=
  PaidTree.accepted (P := test622) (by decide +kernel)

def selector623 : Fin 15 → Fin 191 := ![112,1,2,43,15,68,55,7,56,9,10,11,12,13,14]

def test623 : PaidTree.Plan ledger 15 :=
  (.endCut face354)

theorem node623 : Proves ledger selector623 :=
  PaidTree.accepted (P := test623) (by decide +kernel)

def selector624 : Fin 15 → Fin 191 := ![0,1,131,43,112,68,55,7,56,9,10,11,12,13,14]

def test624 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node624 : Proves ledger selector624 :=
  PaidTree.accepted (P := test624) (by decide +kernel)

def selector625 : Fin 15 → Fin 191 := ![131,1,2,43,112,68,55,7,56,9,10,11,12,13,14]

def test625 : PaidTree.Plan ledger 15 :=
  (.endCut face354)

theorem node625 : Proves ledger selector625 :=
  PaidTree.accepted (P := test625) (by decide +kernel)

def selector626 : Fin 15 → Fin 191 := ![0,1,2,43,112,68,55,131,56,9,10,11,12,13,14]

def test626 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node626 : Proves ledger selector626 :=
  PaidTree.accepted (P := test626) (by decide +kernel)

def selector627 : Fin 15 → Fin 191 := ![0,1,2,43,112,68,55,7,56,131,10,11,12,13,14]

def test627 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node627 : Proves ledger selector627 :=
  PaidTree.accepted (P := test627) (by decide +kernel)

def selector628 : Fin 15 → Fin 191 := ![0,1,2,131,112,68,55,7,56,9,10,11,12,13,14]

def test628 : PaidTree.Plan ledger 15 :=
  (.endCut face406)

theorem node628 : Proves ledger selector628 :=
  PaidTree.accepted (P := test628) (by decide +kernel)

def selector629 : Fin 15 → Fin 191 := ![0,1,2,43,112,131,55,7,56,9,10,11,12,13,14]

def test629 : PaidTree.Plan ledger 15 :=
  (.endCut face93)

theorem node629 : Proves ledger selector629 :=
  PaidTree.accepted (P := test629) (by decide +kernel)

def selector630 : Fin 15 → Fin 191 := ![0,131,2,43,112,68,55,7,56,9,10,11,12,13,14]

def test630 : PaidTree.Plan ledger 15 :=
  (.endCut face414)

theorem node630 : Proves ledger selector630 :=
  PaidTree.accepted (P := test630) (by decide +kernel)

def selector631 : Fin 15 → Fin 191 := ![0,1,2,43,112,68,55,7,56,9,10,11,12,13,14]

theorem node631 : Proves ledger selector631 := by
  refine divide (g := {2,0,7,9,3,5,1}) (t := 131) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 131) node624 (by decide +kernel)
  · exact take_child (i := 0) (t := 131) node625 (by decide +kernel)
  · exact take_child (i := 7) (t := 131) node626 (by decide +kernel)
  · exact take_child (i := 9) (t := 131) node627 (by decide +kernel)
  · exact take_child (i := 3) (t := 131) node628 (by decide +kernel)
  · exact take_child (i := 5) (t := 131) node629 (by decide +kernel)
  · exact take_child (i := 1) (t := 131) node630 (by decide +kernel)

def selector632 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,55,112,56,9,10,11,12,13,14]

def test632 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node632 : Proves ledger selector632 :=
  PaidTree.accepted (P := test632) (by decide +kernel)

def selector633 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,55,7,56,9,10,11,12,13,14]

theorem node633 : Proves ledger selector633 := by
  refine divide (g := {2,0,4,7}) (t := 112) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 112) node622 (by decide +kernel)
  · exact take_child (i := 0) (t := 112) node623 (by decide +kernel)
  · exact take_child (i := 4) (t := 112) node631 (by decide +kernel)
  · exact take_child (i := 7) (t := 112) node632 (by decide +kernel)

def selector634 : Fin 15 → Fin 191 := ![0,1,17,43,15,68,52,7,56,9,10,11,12,13,55]

def test634 : PaidTree.Plan ledger 15 :=
  (.endCut face384)

theorem node634 : Proves ledger selector634 :=
  PaidTree.accepted (P := test634) (by decide +kernel)

def selector635 : Fin 15 → Fin 191 := ![17,1,2,43,15,68,52,7,56,9,10,11,12,13,55]

def test635 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node635 : Proves ledger selector635 :=
  PaidTree.accepted (P := test635) (by decide +kernel)

def selector636 : Fin 15 → Fin 191 := ![0,1,2,43,17,68,52,7,56,9,10,11,12,13,55]

def test636 : PaidTree.Plan ledger 15 :=
  (.endCut face423)

theorem node636 : Proves ledger selector636 :=
  PaidTree.accepted (P := test636) (by decide +kernel)

def selector637 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,52,7,56,17,10,11,12,13,55]

def test637 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node637 : Proves ledger selector637 :=
  PaidTree.accepted (P := test637) (by decide +kernel)

def selector638 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,52,17,56,9,10,11,12,13,55]

def test638 : PaidTree.Plan ledger 15 :=
  (.endCut face537)

theorem node638 : Proves ledger selector638 :=
  PaidTree.accepted (P := test638) (by decide +kernel)

def selector639 : Fin 15 → Fin 191 := ![0,17,112,43,15,68,52,7,56,9,10,11,12,13,55]

def test639 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node639 : Proves ledger selector639 :=
  PaidTree.accepted (P := test639) (by decide +kernel)

def selector640 : Fin 15 → Fin 191 := ![0,17,2,43,112,68,52,7,56,9,10,11,12,13,55]

def test640 : PaidTree.Plan ledger 15 :=
  (.endCut face423)

theorem node640 : Proves ledger selector640 :=
  PaidTree.accepted (P := test640) (by decide +kernel)

def selector641 : Fin 15 → Fin 191 := ![112,17,2,43,15,68,52,7,56,9,10,11,12,13,55]

def test641 : PaidTree.Plan ledger 15 :=
  (.endCut face354)

theorem node641 : Proves ledger selector641 :=
  PaidTree.accepted (P := test641) (by decide +kernel)

def selector642 : Fin 15 → Fin 191 := ![0,17,2,43,15,68,52,112,56,9,10,11,12,13,55]

def test642 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node642 : Proves ledger selector642 :=
  PaidTree.accepted (P := test642) (by decide +kernel)

def selector643 : Fin 15 → Fin 191 := ![0,17,2,43,15,68,52,7,56,9,10,11,12,13,55]

theorem node643 : Proves ledger selector643 := by
  refine divide (g := {2,4,0,7}) (t := 112) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 112) node639 (by decide +kernel)
  · exact take_child (i := 4) (t := 112) node640 (by decide +kernel)
  · exact take_child (i := 0) (t := 112) node641 (by decide +kernel)
  · exact take_child (i := 7) (t := 112) node642 (by decide +kernel)

def selector644 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,52,7,56,9,10,11,12,13,55]

theorem node644 : Proves ledger selector644 := by
  refine divide (g := {2,0,4,9,7,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 17) node634 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node635 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node636 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node637 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node638 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node643 (by decide +kernel)

def selector645 : Fin 15 → Fin 191 := ![0,1,17,43,15,68,50,7,56,9,10,52,12,13,55]

def test645 : PaidTree.Plan ledger 15 :=
  (.endCut face384)

theorem node645 : Proves ledger selector645 :=
  PaidTree.accepted (P := test645) (by decide +kernel)

def selector646 : Fin 15 → Fin 191 := ![17,1,2,43,15,68,50,7,56,9,10,52,12,13,55]

def test646 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node646 : Proves ledger selector646 :=
  PaidTree.accepted (P := test646) (by decide +kernel)

def selector647 : Fin 15 → Fin 191 := ![0,1,2,43,17,68,50,7,56,9,10,52,12,13,55]

def test647 : PaidTree.Plan ledger 15 :=
  (.endCut face423)

theorem node647 : Proves ledger selector647 :=
  PaidTree.accepted (P := test647) (by decide +kernel)

def selector648 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,50,7,56,17,10,52,12,13,55]

def test648 : PaidTree.Plan ledger 15 :=
  (.endCut face38)

theorem node648 : Proves ledger selector648 :=
  PaidTree.accepted (P := test648) (by decide +kernel)

def selector649 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,50,17,56,9,10,52,12,13,55]

def test649 : PaidTree.Plan ledger 15 :=
  (.endCut face537)

theorem node649 : Proves ledger selector649 :=
  PaidTree.accepted (P := test649) (by decide +kernel)

def selector650 : Fin 15 → Fin 191 := ![0,17,2,43,15,68,50,7,56,9,10,52,12,13,55]

def test650 : PaidTree.Plan ledger 15 :=
  (.fork r118 6 13 (.endCut face437) (.endCut face417))

theorem node650 : Proves ledger selector650 :=
  PaidTree.accepted (P := test650) (by decide +kernel)

def selector651 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,50,7,56,9,10,52,12,13,55]

theorem node651 : Proves ledger selector651 := by
  refine divide (g := {2,0,4,9,7,1}) (t := 17) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 17) node645 (by decide +kernel)
  · exact take_child (i := 0) (t := 17) node646 (by decide +kernel)
  · exact take_child (i := 4) (t := 17) node647 (by decide +kernel)
  · exact take_child (i := 9) (t := 17) node648 (by decide +kernel)
  · exact take_child (i := 7) (t := 17) node649 (by decide +kernel)
  · exact take_child (i := 1) (t := 17) node650 (by decide +kernel)

def selector652 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,49,7,56,9,10,11,12,13,14]

def test652 : PaidTree.Plan ledger 15 :=
  (.fork r34 6 14 (.proved selector633 node633) (.fork r28 6 11 (.proved selector644 node644) (.fork r29 6 1 (.proved selector651 node651) (.fork r118 1 13 (.fork r51 6 13 (.endCut face437) (.fork r82 6 11 (.endCut face437) (.endCut face419))) (.fork r103 1 12 (.endCut face419) (.endCut face420))))))

theorem node652 : Proves ledger selector652 :=
  PaidTree.accepted (P := test652) (by decide +kernel)

def selector653 : Fin 15 → Fin 191 := ![0,1,2,43,15,68,48,7,56,9,10,11,12,13,14]

theorem node653 : Proves ledger selector653 := by
  refine divide (g := {0,2,9,7,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node618 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node619 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node620 (by decide +kernel)
  · exact take_child (i := 7) (t := 49) node621 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node652 (by decide +kernel)

def selector654 : Fin 15 → Fin 191 := ![0,1,2,43,15,4,48,7,56,9,10,11,12,13,14]

def test654 : PaidTree.Plan ledger 15 :=
  (.fork r119 4 5 (.proved selector617 node617) (.proved selector653 node653))

theorem node654 : Proves ledger selector654 :=
  PaidTree.accepted (P := test654) (by decide +kernel)

def selector655 : Fin 15 → Fin 191 := ![0,1,2,43,15,4,48,7,8,9,10,11,12,13,14]

theorem node655 : Proves ledger selector655 := by
  refine divide (g := {4,0,9,2,7,1,8}) (t := 56) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 56) node582 (by decide +kernel)
  · exact take_child (i := 0) (t := 56) node583 (by decide +kernel)
  · exact take_child (i := 9) (t := 56) node584 (by decide +kernel)
  · exact take_child (i := 2) (t := 56) node585 (by decide +kernel)
  · exact take_child (i := 7) (t := 56) node586 (by decide +kernel)
  · exact take_child (i := 1) (t := 56) node606 (by decide +kernel)
  · exact take_child (i := 8) (t := 56) node654 (by decide +kernel)

def selector656 : Fin 15 → Fin 191 := ![0,1,2,42,3,4,5,7,8,9,10,11,12,13,14]

def test656 : PaidTree.Plan ledger 15 :=
  (.fork r27 5 4 (.fork r36 6 3 (.proved selector77 node77) (.fork r35 3 6 (.fork r26 6 5 (.fork r70 3 4 (.proved selector89 node89) (.proved selector178 node178)) (.proved selector190 node190)) (.proved selector540 node540))) (.fork r36 6 3 (.proved selector560 node560) (.fork r35 3 6 (.proved selector571 node571) (.proved selector655 node655))))

theorem node656 : Proves ledger selector656 :=
  PaidTree.accepted (P := test656) (by decide +kernel)

def selector657 : Fin 15 → Fin 191 := ![0,1,2,42,3,4,5,6,8,9,10,11,12,13,14]

def test657 : PaidTree.Plan ledger 15 :=
  (.fork r36 6 3 (.fork r27 5 4 (.endCut face92) (.endCut face355)) (.fork r27 5 4 (.fork r4 0 13 (.endCut face122) (.endCut face421)) (.endCut face537)))

theorem node657 : Proves ledger selector657 :=
  PaidTree.accepted (P := test657) (by decide +kernel)

def selector658 : Fin 15 → Fin 191 := ![0,1,112,42,15,4,43,6,7,9,10,11,12,13,14]

def test658 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node658 : Proves ledger selector658 :=
  PaidTree.accepted (P := test658) (by decide +kernel)

def selector659 : Fin 15 → Fin 191 := ![0,1,44,42,112,4,43,6,7,9,10,11,12,13,14]

def test659 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node659 : Proves ledger selector659 :=
  PaidTree.accepted (P := test659) (by decide +kernel)

def selector660 : Fin 15 → Fin 191 := ![44,1,2,42,112,4,43,6,7,9,10,11,12,13,14]

def test660 : PaidTree.Plan ledger 15 :=
  (.endCut face354)

theorem node660 : Proves ledger selector660 :=
  PaidTree.accepted (P := test660) (by decide +kernel)

def selector661 : Fin 15 → Fin 191 := ![0,1,2,42,112,4,44,6,7,9,10,11,12,13,14]

def test661 : PaidTree.Plan ledger 15 :=
  (.endCut face341)

theorem node661 : Proves ledger selector661 :=
  PaidTree.accepted (P := test661) (by decide +kernel)

def selector662 : Fin 15 → Fin 191 := ![0,1,2,42,112,4,43,6,44,9,10,11,12,13,14]

def test662 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node662 : Proves ledger selector662 :=
  PaidTree.accepted (P := test662) (by decide +kernel)

def selector663 : Fin 15 → Fin 191 := ![0,1,2,42,112,4,43,6,7,9,10,11,12,13,14]

theorem node663 : Proves ledger selector663 := by
  refine divide (g := {2,0,6,8}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 44) node659 (by decide +kernel)
  · exact take_child (i := 0) (t := 44) node660 (by decide +kernel)
  · exact take_child (i := 6) (t := 44) node661 (by decide +kernel)
  · exact take_child (i := 8) (t := 44) node662 (by decide +kernel)

def selector664 : Fin 15 → Fin 191 := ![112,1,2,42,15,4,43,6,7,9,10,11,12,13,14]

def test664 : PaidTree.Plan ledger 15 :=
  (.endCut face354)

theorem node664 : Proves ledger selector664 :=
  PaidTree.accepted (P := test664) (by decide +kernel)

def selector665 : Fin 15 → Fin 191 := ![0,1,2,42,15,4,43,6,112,9,10,11,12,13,14]

def test665 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node665 : Proves ledger selector665 :=
  PaidTree.accepted (P := test665) (by decide +kernel)

def selector666 : Fin 15 → Fin 191 := ![0,1,2,42,15,4,43,6,7,9,10,11,12,13,14]

theorem node666 : Proves ledger selector666 := by
  refine divide (g := {2,4,0,8}) (t := 112) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 112) node658 (by decide +kernel)
  · exact take_child (i := 4) (t := 112) node663 (by decide +kernel)
  · exact take_child (i := 0) (t := 112) node664 (by decide +kernel)
  · exact take_child (i := 8) (t := 112) node665 (by decide +kernel)

def selector667 : Fin 15 → Fin 191 := ![49,1,2,43,15,4,48,6,7,9,10,11,12,13,14]

def test667 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node667 : Proves ledger selector667 :=
  PaidTree.accepted (P := test667) (by decide +kernel)

def selector668 : Fin 15 → Fin 191 := ![0,1,49,43,15,4,48,6,7,9,10,11,12,13,14]

def test668 : PaidTree.Plan ledger 15 :=
  (.fork r29 2 1 (.endCut face384) (.fork r28 2 11 (.endCut face384) (.endCut face410)))

theorem node668 : Proves ledger selector668 :=
  PaidTree.accepted (P := test668) (by decide +kernel)

def selector669 : Fin 15 → Fin 191 := ![0,1,2,43,15,4,48,6,7,49,10,11,12,13,14]

def test669 : PaidTree.Plan ledger 15 :=
  (.fork r28 9 11 (.endCut face38) (.endCut face404))

theorem node669 : Proves ledger selector669 :=
  PaidTree.accepted (P := test669) (by decide +kernel)

def selector670 : Fin 15 → Fin 191 := ![0,1,2,43,15,4,48,6,49,9,10,11,12,13,14]

def test670 : PaidTree.Plan ledger 15 :=
  (.fork r28 8 11 (.endCut face537) (.fork r30 8 12 (.endCut face537) (.endCut face411)))

theorem node670 : Proves ledger selector670 :=
  PaidTree.accepted (P := test670) (by decide +kernel)

def selector671 : Fin 15 → Fin 191 := ![0,1,112,43,15,4,55,6,7,9,10,11,12,13,14]

def test671 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node671 : Proves ledger selector671 :=
  PaidTree.accepted (P := test671) (by decide +kernel)

def selector672 : Fin 15 → Fin 191 := ![0,1,44,43,112,4,55,6,7,9,10,11,12,13,14]

def test672 : PaidTree.Plan ledger 15 :=
  (.endCut face422)

theorem node672 : Proves ledger selector672 :=
  PaidTree.accepted (P := test672) (by decide +kernel)

def selector673 : Fin 15 → Fin 191 := ![44,1,2,43,112,4,55,6,7,9,10,11,12,13,14]

def test673 : PaidTree.Plan ledger 15 :=
  (.endCut face354)

theorem node673 : Proves ledger selector673 :=
  PaidTree.accepted (P := test673) (by decide +kernel)

def selector674 : Fin 15 → Fin 191 := ![0,1,2,44,112,4,55,6,7,9,10,11,12,13,14]

def test674 : PaidTree.Plan ledger 15 :=
  (.endCut face341)

theorem node674 : Proves ledger selector674 :=
  PaidTree.accepted (P := test674) (by decide +kernel)

def selector675 : Fin 15 → Fin 191 := ![0,1,2,43,112,4,55,6,44,9,10,11,12,13,14]

def test675 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node675 : Proves ledger selector675 :=
  PaidTree.accepted (P := test675) (by decide +kernel)

def selector676 : Fin 15 → Fin 191 := ![0,1,2,43,112,4,55,6,7,9,10,11,12,13,14]

theorem node676 : Proves ledger selector676 := by
  refine divide (g := {2,0,3,8}) (t := 44) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 44) node672 (by decide +kernel)
  · exact take_child (i := 0) (t := 44) node673 (by decide +kernel)
  · exact take_child (i := 3) (t := 44) node674 (by decide +kernel)
  · exact take_child (i := 8) (t := 44) node675 (by decide +kernel)

def selector677 : Fin 15 → Fin 191 := ![112,1,2,43,15,4,55,6,7,9,10,11,12,13,14]

def test677 : PaidTree.Plan ledger 15 :=
  (.endCut face354)

theorem node677 : Proves ledger selector677 :=
  PaidTree.accepted (P := test677) (by decide +kernel)

def selector678 : Fin 15 → Fin 191 := ![0,1,2,43,15,4,55,6,112,9,10,11,12,13,14]

def test678 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node678 : Proves ledger selector678 :=
  PaidTree.accepted (P := test678) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
