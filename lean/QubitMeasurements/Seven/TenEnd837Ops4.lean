import QubitMeasurements.Seven.TenEnd837Ops2

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector81 : Fin 13 → Fin 150 := ![13,1,71,3,4,5,6,15,8,9,10,11,96]

theorem node81 : Proves ledger selector81 := by
  refine divide (g := {0,6,8,4,5,3}) (t := 99) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 99) node61 (by decide +kernel)
  · exact take_child (i := 6) (t := 99) node62 (by decide +kernel)
  · exact take_child (i := 8) (t := 99) node63 (by decide +kernel)
  · exact take_child (i := 4) (t := 99) node64 (by decide +kernel)
  · exact take_child (i := 5) (t := 99) node65 (by decide +kernel)
  · exact take_child (i := 3) (t := 99) node80 (by decide +kernel)

def selector82 : Fin 13 → Fin 150 := ![98,1,2,3,4,5,6,15,8,70,10,96,72]

def test82 : PaidTree.Plan ledger 13 :=
  (.fork r109 3 0 (.fork r108 9 0 (.endCut face143) (.fork r82 9 2 (.endCut face143) (.endCut face183))) (.fork r82 9 2 (.endCut face131) (.endCut face183)))

theorem node82 : Proves ledger selector82 :=
  PaidTree.accepted (P := test82) (by decide +kernel)

def selector83 : Fin 13 → Fin 150 := ![13,1,2,3,98,5,6,15,8,70,10,96,72]

def test83 : PaidTree.Plan ledger 13 :=
  (.fork r111 11 4 (.fork r110 4 3 (.endCut face146) (.endCut face147)) (.endCut face148))

theorem node83 : Proves ledger selector83 :=
  PaidTree.accepted (P := test83) (by decide +kernel)

def selector84 : Fin 13 → Fin 150 := ![13,1,2,3,4,5,98,15,8,70,10,96,72]

def test84 : PaidTree.Plan ledger 13 :=
  (.fork r110 6 3 (.endCut face149) (.endCut face150))

theorem node84 : Proves ledger selector84 :=
  PaidTree.accepted (P := test84) (by decide +kernel)

def selector85 : Fin 13 → Fin 150 := ![13,1,2,3,4,98,6,15,8,70,10,96,72]

def test85 : PaidTree.Plan ledger 13 :=
  (.fork r110 5 3 (.fork r82 9 2 (.fork r122 5 2 (.fork r118 11 2 (.fork r115 12 9 (.fork r77 1 0 (.fork r112 9 2 (.endCut face84) (.endCut face151)) (.endCut face152)) (.fork r1 10 4 (.fork r114 12 0 (.fork r113 11 2 (.endCut face153) (.endCut face154)) (.endCut face116)) (.endCut face78))) (.fork r77 1 0 (.fork r117 12 5 (.fork r116 11 5 (.endCut face151) (.endCut face158)) (.endCut face91)) (.endCut face155))) (.fork r121 12 5 (.fork r116 11 2 (.fork r119 12 10 (.endCut face159) (.endCut face157)) (.fork r8 0 1 (.endCut face103) (.endCut face158))) (.fork r117 12 2 (.fork r116 11 2 (.fork r120 10 5 (.endCut face157) (.endCut face159)) (.fork r77 1 0 (.endCut face158) (.endCut face103))) (.fork r77 1 0 (.endCut face91) (.endCut face155))))) (.fork r123 12 10 (.fork r8 0 1 (.endCut face103) (.endCut face158)) (.fork r121 12 5 (.fork r8 0 1 (.endCut face103) (.endCut face158)) (.fork r94 9 0 (.endCut face175) (.endCut face183))))) (.fork r82 9 2 (.fork r122 3 2 (.fork r116 11 3 (.fork r114 12 0 (.fork r88 9 4 (.endCut face161) (.endCut face147)) (.endCut face143)) (.fork r112 9 2 (.endCut face162) (.endCut face163))) (.fork r77 1 0 (.fork r124 8 3 (.endCut face174) (.fork r115 12 9 (.endCut face165) (.endCut face166))) (.fork r127 12 5 (.fork r116 11 2 (.fork r125 10 5 (.endCut face167) (.endCut face155)) (.fork r126 3 0 (.endCut face141) (.endCut face45))) (.endCut face155)))) (.fork r127 12 5 (.fork r94 9 0 (.fork r95 11 0 (.fork r130 11 5 (.fork r129 9 4 (.fork r128 12 5 (.endCut face169) (.endCut face171)) (.endCut face142)) (.endCut face171)) (.endCut face45)) (.endCut face45)) (.fork r121 12 3 (.fork r8 0 1 (.endCut face103) (.endCut face158)) (.fork r1 10 4 (.endCut face172) (.endCut face23))))))

theorem node85 : Proves ledger selector85 :=
  PaidTree.accepted (P := test85) (by decide +kernel)

def selector86 : Fin 13 → Fin 150 := ![13,1,2,3,4,5,6,15,8,70,10,96,72]

theorem node86 : Proves ledger selector86 := by
  refine divide (g := {0,4,6,5}) (t := 98) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 98) node82 (by decide +kernel)
  · exact take_child (i := 4) (t := 98) node83 (by decide +kernel)
  · exact take_child (i := 6) (t := 98) node84 (by decide +kernel)
  · exact take_child (i := 5) (t := 98) node85 (by decide +kernel)

def selector87 : Fin 13 → Fin 150 := ![99,1,70,3,4,5,6,15,8,9,10,96,72]

def test87 : PaidTree.Plan ledger 13 :=
  (.endCut face183)

theorem node87 : Proves ledger selector87 :=
  PaidTree.accepted (P := test87) (by decide +kernel)

def selector88 : Fin 13 → Fin 150 := ![13,1,70,3,4,5,99,15,8,9,10,96,72]

def test88 : PaidTree.Plan ledger 13 :=
  (.endCut face1)

theorem node88 : Proves ledger selector88 :=
  PaidTree.accepted (P := test88) (by decide +kernel)

def selector89 : Fin 13 → Fin 150 := ![13,1,70,3,99,5,6,15,8,9,10,96,72]

def test89 : PaidTree.Plan ledger 13 :=
  (.endCut face173)

theorem node89 : Proves ledger selector89 :=
  PaidTree.accepted (P := test89) (by decide +kernel)

def selector90 : Fin 13 → Fin 150 := ![13,1,70,3,4,5,6,15,99,9,10,96,72]

def test90 : PaidTree.Plan ledger 13 :=
  (.endCut face174)

theorem node90 : Proves ledger selector90 :=
  PaidTree.accepted (P := test90) (by decide +kernel)

def selector91 : Fin 13 → Fin 150 := ![13,1,70,3,4,99,6,15,8,9,10,96,72]

def test91 : PaidTree.Plan ledger 13 :=
  (.fork r5 9 0 (.fork r123 12 10 (.fork r8 0 1 (.endCut face103) (.endCut face158)) (.fork r131 12 5 (.fork r8 0 1 (.endCut face103) (.endCut face158)) (.fork r94 2 0 (.endCut face175) (.endCut face183)))) (.endCut face183))

theorem node91 : Proves ledger selector91 :=
  PaidTree.accepted (P := test91) (by decide +kernel)

def selector92 : Fin 13 → Fin 150 := ![143,1,87,141,4,5,6,15,8,53,10,96,93]

def test92 : PaidTree.Plan ledger 13 :=
  (.endCut face176)

theorem node92 : Proves ledger selector92 :=
  PaidTree.accepted (P := test92) (by decide +kernel)

def selector93 : Fin 13 → Fin 150 := ![13,1,87,141,4,143,6,15,8,53,10,96,93]

def test93 : PaidTree.Plan ledger 13 :=
  (.fork r1 10 4 (.endCut face57) (.endCut face23))

theorem node93 : Proves ledger selector93 :=
  PaidTree.accepted (P := test93) (by decide +kernel)

def selector94 : Fin 13 → Fin 150 := ![13,1,87,141,143,5,6,15,8,53,10,96,93]

def test94 : PaidTree.Plan ledger 13 :=
  (.endCut face23)

theorem node94 : Proves ledger selector94 :=
  PaidTree.accepted (P := test94) (by decide +kernel)

def selector95 : Fin 13 → Fin 150 := ![13,1,87,141,4,5,6,15,8,53,10,96,93]

theorem node95 : Proves ledger selector95 := by
  refine divide (g := {0,5,4}) (t := 143) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 143) node92 (by decide +kernel)
  · exact take_child (i := 5) (t := 143) node93 (by decide +kernel)
  · exact take_child (i := 4) (t := 143) node94 (by decide +kernel)

def selector96 : Fin 13 → Fin 150 := ![143,16,108,99,4,5,6,15,8,142,10,144,93]

def test96 : PaidTree.Plan ledger 13 :=
  (.endCut face127)

theorem node96 : Proves ledger selector96 :=
  PaidTree.accepted (P := test96) (by decide +kernel)

def selector97 : Fin 13 → Fin 150 := ![13,16,108,99,4,143,6,15,8,142,10,144,93]

def test97 : PaidTree.Plan ledger 13 :=
  (.endCut face128)

theorem node97 : Proves ledger selector97 :=
  PaidTree.accepted (P := test97) (by decide +kernel)

def selector98 : Fin 13 → Fin 150 := ![13,16,108,99,143,5,6,15,8,142,10,144,93]

def test98 : PaidTree.Plan ledger 13 :=
  (.endCut face134)

theorem node98 : Proves ledger selector98 :=
  PaidTree.accepted (P := test98) (by decide +kernel)

def selector99 : Fin 13 → Fin 150 := ![13,16,108,99,4,5,6,15,8,142,10,144,93]

theorem node99 : Proves ledger selector99 := by
  refine divide (g := {0,5,4}) (t := 143) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 143) node96 (by decide +kernel)
  · exact take_child (i := 5) (t := 143) node97 (by decide +kernel)
  · exact take_child (i := 4) (t := 143) node98 (by decide +kernel)

def selector100 : Fin 13 → Fin 150 := ![143,1,87,140,4,5,6,15,8,18,10,96,93]

def test100 : PaidTree.Plan ledger 13 :=
  (.endCut face176)

theorem node100 : Proves ledger selector100 :=
  PaidTree.accepted (P := test100) (by decide +kernel)

def selector101 : Fin 13 → Fin 150 := ![13,1,87,140,4,143,6,15,8,18,10,96,93]

def test101 : PaidTree.Plan ledger 13 :=
  (.fork r1 10 4 (.endCut face57) (.endCut face23))

theorem node101 : Proves ledger selector101 :=
  PaidTree.accepted (P := test101) (by decide +kernel)

def selector102 : Fin 13 → Fin 150 := ![13,1,87,140,143,5,6,15,8,18,10,96,93]

def test102 : PaidTree.Plan ledger 13 :=
  (.endCut face23)

theorem node102 : Proves ledger selector102 :=
  PaidTree.accepted (P := test102) (by decide +kernel)

def selector103 : Fin 13 → Fin 150 := ![13,1,87,140,4,5,6,15,8,18,10,96,93]

theorem node103 : Proves ledger selector103 := by
  refine divide (g := {0,5,4}) (t := 143) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 143) node100 (by decide +kernel)
  · exact take_child (i := 5) (t := 143) node101 (by decide +kernel)
  · exact take_child (i := 4) (t := 143) node102 (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector104 : Fin 13 → Fin 150 := ![13,1,70,99,4,5,6,15,8,9,10,96,72]

def test104 : PaidTree.Plan ledger 13 :=
  (.fork r114 12 0 (.fork r107 9 3 (.fork r106 9 0 (.fork r136 3 2 (.fork r94 2 0 (.proved selector95 node95) (.endCut face183)) (.fork r77 1 0 (.fork r135 9 0 (.fork r133 2 0 (.fork r132 11 3 (.proved selector99 node99) (.endCut face30)) (.fork r132 11 3 (.endCut face127) (.endCut face177))) (.fork r134 11 1 (.endCut face178) (.endCut face183))) (.fork r134 11 0 (.endCut face178) (.endCut face183)))) (.endCut face183)) (.fork r5 9 0 (.fork r137 4 3 (.endCut face23) (.fork r94 2 0 (.proved selector103 node103) (.endCut face183))) (.endCut face183))) (.endCut face183))

theorem node104 : Proves ledger selector104 :=
  PaidTree.accepted (P := test104) (by decide +kernel)

def selector105 : Fin 13 → Fin 150 := ![13,1,70,3,4,5,6,15,8,9,10,96,72]

theorem node105 : Proves ledger selector105 := by
  refine divide (g := {0,6,4,8,5,3}) (t := 99) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 99) node87 (by decide +kernel)
  · exact take_child (i := 6) (t := 99) node88 (by decide +kernel)
  · exact take_child (i := 4) (t := 99) node89 (by decide +kernel)
  · exact take_child (i := 8) (t := 99) node90 (by decide +kernel)
  · exact take_child (i := 5) (t := 99) node91 (by decide +kernel)
  · exact take_child (i := 3) (t := 99) node104 (by decide +kernel)

def selector106 : Fin 13 → Fin 150 := ![13,1,72,3,4,5,63,15,8,9,10,11,20]

def test106 : PaidTree.Plan ledger 13 :=
  (.fork r139 11 2 (.endCut face181) (.endCut face69))

theorem node106 : Proves ledger selector106 :=
  PaidTree.accepted (P := test106) (by decide +kernel)

def selector107 : Fin 13 → Fin 150 := ![109,1,72,63,4,5,6,15,8,9,10,11,20]

def test107 : PaidTree.Plan ledger 13 :=
  (.fork r142 12 0 (.fork r141 2 0 (.fork r140 3 0 (.endCut face45) (.endCut face182)) (.endCut face183)) (.endCut face183))

theorem node107 : Proves ledger selector107 :=
  PaidTree.accepted (P := test107) (by decide +kernel)

def selector108 : Fin 13 → Fin 150 := ![13,1,72,63,109,5,6,15,8,9,10,11,20]

def test108 : PaidTree.Plan ledger 13 :=
  (.fork r12 11 0 (.fork r34 11 0 (.fork r99 9 4 (.fork r142 12 4 (.fork r143 4 2 (.endCut face184) (.endCut face142)) (.endCut face184)) (.endCut face184)) (.fork r142 12 4 (.fork r143 4 2 (.endCut face183) (.endCut face185)) (.endCut face183))) (.fork r146 4 3 (.endCut face186) (.fork r145 11 3 (.fork r144 3 0 (.endCut face23) (.endCut face187)) (.endCut face41))))

theorem node108 : Proves ledger selector108 :=
  PaidTree.accepted (P := test108) (by decide +kernel)

def selector109 : Fin 13 → Fin 150 := ![13,1,72,63,4,5,109,15,8,9,10,11,20]

def test109 : PaidTree.Plan ledger 13 :=
  (.fork r142 12 6 (.fork r143 6 2 (.fork r139 11 2 (.endCut face181) (.endCut face69)) (.fork r99 9 6 (.fork r147 11 6 (.endCut face188) (.endCut face69)) (.endCut face69))) (.fork r139 11 2 (.endCut face181) (.endCut face69)))

theorem node109 : Proves ledger selector109 :=
  PaidTree.accepted (P := test109) (by decide +kernel)

def selector110 : Fin 13 → Fin 150 := ![13,1,72,63,4,5,6,15,109,9,10,11,20]

def test110 : PaidTree.Plan ledger 13 :=
  (.fork r143 8 2 (.fork r148 10 2 (.endCut face189) (.endCut face190)) (.fork r142 12 8 (.fork r99 9 8 (.fork r147 11 8 (.endCut face191) (.endCut face190)) (.endCut face190)) (.endCut face190)))

theorem node110 : Proves ledger selector110 :=
  PaidTree.accepted (P := test110) (by decide +kernel)

def selector111 : Fin 13 → Fin 150 := ![13,1,72,63,4,109,6,15,8,9,10,11,20]

def test111 : PaidTree.Plan ledger 13 :=
  (.fork r143 5 2 (.fork r1 10 4 (.fork r12 11 0 (.fork r5 9 0 (.endCut face192) (.endCut face183)) (.endCut face183)) (.fork r12 11 0 (.endCut face60) (.endCut face183))) (.fork r142 12 5 (.fork r99 9 5 (.fork r147 11 5 (.fork r102 10 5 (.fork r146 5 3 (.endCut face194) (.endCut face193)) (.endCut face194)) (.fork r12 11 0 (.endCut face194) (.endCut face183))) (.fork r5 9 0 (.fork r12 11 0 (.endCut face194) (.endCut face183)) (.endCut face183))) (.fork r1 10 4 (.fork r12 11 0 (.fork r5 9 0 (.endCut face192) (.endCut face183)) (.endCut face183)) (.fork r12 11 0 (.endCut face60) (.endCut face183)))))

theorem node111 : Proves ledger selector111 :=
  PaidTree.accepted (P := test111) (by decide +kernel)

def selector112 : Fin 13 → Fin 150 := ![13,1,72,63,4,5,6,15,8,9,10,11,20]

theorem node112 : Proves ledger selector112 := by
  refine divide (g := {0,4,6,8,5}) (t := 109) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 109) node107 (by decide +kernel)
  · exact take_child (i := 4) (t := 109) node108 (by decide +kernel)
  · exact take_child (i := 6) (t := 109) node109 (by decide +kernel)
  · exact take_child (i := 8) (t := 109) node110 (by decide +kernel)
  · exact take_child (i := 5) (t := 109) node111 (by decide +kernel)

def selector113 : Fin 13 → Fin 150 := ![13,1,72,3,4,5,6,15,63,9,10,11,20]

def test113 : PaidTree.Plan ledger 13 :=
  (.fork r148 10 2 (.endCut face189) (.endCut face190))

theorem node113 : Proves ledger selector113 :=
  PaidTree.accepted (P := test113) (by decide +kernel)

def selector114 : Fin 13 → Fin 150 := ![63,1,72,3,4,5,6,15,8,9,10,11,20]

def test114 : PaidTree.Plan ledger 13 :=
  (.endCut face183)

theorem node114 : Proves ledger selector114 :=
  PaidTree.accepted (P := test114) (by decide +kernel)

def selector115 : Fin 13 → Fin 150 := ![13,1,72,3,4,5,6,15,8,9,10,11,20]

theorem node115 : Proves ledger selector115 := by
  refine divide (g := {6,3,8,0}) (t := 63) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 63) node106 (by decide +kernel)
  · exact take_child (i := 3) (t := 63) node112 (by decide +kernel)
  · exact take_child (i := 8) (t := 63) node113 (by decide +kernel)
  · exact take_child (i := 0) (t := 63) node114 (by decide +kernel)

def selector116 : Fin 13 → Fin 150 := ![13,1,2,3,4,5,6,15,8,9,10,11,12]

def test116 : PaidTree.Plan ledger 13 :=
  (.fork r56 12 2 (.fork r138 12 11 (.fork r55 11 2 (.fork r54 9 2 (.fork r95 12 0 (.proved selector54 node54) (.fork r53 11 2 (.fork r82 9 2 (.endCut face131) (.endCut face183)) (.endCut face183))) (.proved selector60 node60)) (.proved selector81 node81)) (.fork r54 9 2 (.proved selector86 node86) (.proved selector105 node105))) (.fork r10 12 0 (.proved selector115 node115) (.endCut face73)))

theorem node116 : Proves ledger selector116 :=
  PaidTree.accepted (P := test116) (by decide +kernel)

def selector117 : Fin 13 → Fin 150 := ![13,1,2,3,4,5,6,7,8,9,10,11,12]

theorem node117 : Proves ledger selector117 := by
  refine divide (g := {0,6,8,4,5,3,7}) (t := 15) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 15) node27 (by decide +kernel)
  · exact take_child (i := 6) (t := 15) node28 (by decide +kernel)
  · exact take_child (i := 8) (t := 15) node33 (by decide +kernel)
  · exact take_child (i := 4) (t := 15) node34 (by decide +kernel)
  · exact take_child (i := 5) (t := 15) node35 (by decide +kernel)
  · exact take_child (i := 3) (t := 15) node36 (by decide +kernel)
  · exact take_child (i := 7) (t := 15) node116 (by decide +kernel)

def selector118 : Fin 13 → Fin 150 := ![0,1,2,3,4,5,6,7,8,9,10,11,12]

def test118 : PaidTree.Plan ledger 13 :=
  (.fork r149 2 0 (.proved selector26 node26) (.proved selector117 node117))

theorem node118 : Proves ledger selector118 :=
  PaidTree.accepted (P := test118) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
