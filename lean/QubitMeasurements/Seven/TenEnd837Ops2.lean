import QubitMeasurements.Seven.TenEnd837Ops0

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector35 : Fin 13 → Fin 150 := ![13,1,2,3,4,15,6,7,8,9,10,11,12]

def test35 : PaidTree.Plan ledger 13 :=
  (.fork r55 11 2 (.fork r5 9 0 (.fork r80 12 9 (.fork r79 9 2 (.fork r77 1 0 (.fork r76 12 2 (.fork r53 11 2 (.fork r75 9 7 (.fork r72 12 2 (.endCut face84) (.endCut face89)) (.fork r72 12 2 (.fork r74 12 2 (.fork r73 9 2 (.endCut face86) (.endCut face104)) (.endCut face104)) (.endCut face158))) (.fork r75 9 7 (.endCut face89) (.endCut face158))) (.fork r2 10 7 (.endCut face90) (.endCut face91))) (.fork r53 11 2 (.fork r76 12 2 (.fork r72 12 2 (.fork r75 9 7 (.endCut face92) (.endCut face93)) (.endCut face94)) (.fork r2 10 7 (.endCut face101) (.endCut face103))) (.fork r2 10 7 (.endCut face96) (.endCut face103)))) (.fork r9 9 0 (.fork r78 11 0 (.fork r1 10 4 (.endCut face101) (.endCut face97)) (.endCut face73)) (.endCut face73))) (.fork r56 12 2 (.fork r76 9 2 (.fork r78 11 0 (.fork r72 9 2 (.fork r63 11 2 (.fork r1 10 4 (.fork r8 0 1 (.endCut face98) (.endCut face99)) (.endCut face100)) (.fork r1 10 4 (.endCut face101) (.endCut face97))) (.fork r1 10 4 (.endCut face101) (.endCut face97))) (.fork r70 2 0 (.endCut face73) (.fork r53 11 2 (.endCut face116) (.endCut face73)))) (.fork r78 11 0 (.fork r1 10 4 (.endCut face101) (.endCut face97)) (.endCut face73))) (.fork r10 12 0 (.fork r78 11 0 (.fork r1 10 4 (.endCut face101) (.endCut face97)) (.endCut face73)) (.endCut face73)))) (.fork r54 9 2 (.fork r83 2 0 (.endCut face73) (.fork r82 9 2 (.fork r53 11 2 (.fork r81 2 0 (.endCut face73) (.endCut face102)) (.endCut face73)) (.endCut face73))) (.endCut face73))) (.fork r11 12 10 (.fork r12 11 0 (.fork r7 9 7 (.fork r2 10 7 (.fork r4 9 0 (.fork r8 0 1 (.endCut face96) (.endCut face90)) (.endCut face73)) (.fork r4 9 0 (.fork r8 0 1 (.endCut face103) (.endCut face91)) (.endCut face183))) (.fork r5 9 0 (.fork r6 12 4 (.fork r4 7 0 (.endCut face104) (.endCut face183)) (.endCut face105)) (.endCut face183))) (.endCut face73)) (.fork r12 11 0 (.fork r5 9 0 (.fork r10 12 0 (.fork r9 9 0 (.fork r8 0 1 (.endCut face12) (.endCut face90)) (.endCut face73)) (.endCut face73)) (.endCut face73)) (.endCut face73))))

theorem node35 : Proves ledger selector35 :=
  PaidTree.accepted (P := test35) (by decide +kernel)

def selector36 : Fin 13 → Fin 150 := ![13,1,2,15,4,5,6,7,8,9,10,11,12]

def test36 : PaidTree.Plan ledger 13 :=
  (.fork r55 11 2 (.fork r5 9 0 (.fork r79 9 2 (.fork r53 11 2 (.fork r73 9 2 (.fork r77 1 0 (.endCut face106) (.endCut face107)) (.fork r1 10 4 (.endCut face108) (.endCut face23))) (.fork r77 1 0 (.endCut face30) (.fork r1 10 4 (.endCut face27) (.endCut face23)))) (.fork r9 9 0 (.fork r77 1 0 (.endCut face30) (.fork r1 10 4 (.endCut face27) (.endCut face23))) (.endCut face73))) (.fork r54 9 2 (.fork r83 2 0 (.endCut face73) (.fork r82 9 2 (.fork r53 11 2 (.fork r81 2 0 (.endCut face73) (.endCut face110)) (.endCut face73)) (.endCut face73))) (.endCut face73))) (.fork r12 11 0 (.fork r5 9 0 (.fork r9 9 0 (.fork r77 1 0 (.endCut face30) (.fork r1 10 4 (.endCut face27) (.endCut face23))) (.endCut face73)) (.endCut face73)) (.endCut face73)))

theorem node36 : Proves ledger selector36 :=
  PaidTree.accepted (P := test36) (by decide +kernel)

def selector37 : Fin 13 → Fin 150 := ![13,1,74,3,99,5,6,15,8,70,10,71,83]

def test37 : PaidTree.Plan ledger 13 :=
  (.fork r84 12 0 (.fork r78 11 0 (.endCut face111) (.endCut face183)) (.endCut face183))

theorem node37 : Proves ledger selector37 :=
  PaidTree.accepted (P := test37) (by decide +kernel)

def selector38 : Fin 13 → Fin 150 := ![13,1,2,74,99,5,6,15,8,70,10,71,83]

def test38 : PaidTree.Plan ledger 13 :=
  (.fork r53 11 2 (.endCut face113) (.fork r78 11 0 (.endCut face114) (.endCut face183)))

theorem node38 : Proves ledger selector38 :=
  PaidTree.accepted (P := test38) (by decide +kernel)

def selector39 : Fin 13 → Fin 150 := ![13,1,2,3,99,5,74,15,8,70,10,71,83]

def test39 : PaidTree.Plan ledger 13 :=
  (.fork r85 11 6 (.endCut face115) (.endCut face74))

theorem node39 : Proves ledger selector39 :=
  PaidTree.accepted (P := test39) (by decide +kernel)

def selector40 : Fin 13 → Fin 150 := ![13,1,2,3,99,5,6,15,8,70,10,71,83]

theorem node40 : Proves ledger selector40 := by
  refine divide (g := {2,3,6}) (t := 74) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 2) (t := 74) node37 (by decide +kernel)
  · exact take_child (i := 3) (t := 74) node38 (by decide +kernel)
  · exact take_child (i := 6) (t := 74) node39 (by decide +kernel)

def selector41 : Fin 13 → Fin 150 := ![13,1,2,3,4,5,99,15,8,70,10,71,83]

def test41 : PaidTree.Plan ledger 13 :=
  (.endCut face74)

theorem node41 : Proves ledger selector41 :=
  PaidTree.accepted (P := test41) (by decide +kernel)

def selector42 : Fin 13 → Fin 150 := ![99,1,2,3,4,5,6,15,8,70,10,71,83]

def test42 : PaidTree.Plan ledger 13 :=
  (.fork r53 11 2 (.endCut face116) (.endCut face183))

theorem node42 : Proves ledger selector42 :=
  PaidTree.accepted (P := test42) (by decide +kernel)

def selector43 : Fin 13 → Fin 150 := ![13,1,2,3,4,5,6,15,99,70,10,71,83]

def test43 : PaidTree.Plan ledger 13 :=
  (.fork r78 11 0 (.fork r86 12 2 (.endCut face118) (.endCut face190)) (.endCut face120))

theorem node43 : Proves ledger selector43 :=
  PaidTree.accepted (P := test43) (by decide +kernel)

def selector44 : Fin 13 → Fin 150 := ![13,1,2,3,4,99,6,15,8,70,10,71,83]

def test44 : PaidTree.Plan ledger 13 :=
  (.fork r82 9 2 (.fork r53 11 2 (.fork r88 9 4 (.fork r84 12 0 (.fork r87 12 2 (.endCut face121) (.endCut face104)) (.endCut face116)) (.endCut face123)) (.endCut face104)) (.endCut face104))

theorem node44 : Proves ledger selector44 :=
  PaidTree.accepted (P := test44) (by decide +kernel)

def selector45 : Fin 13 → Fin 150 := ![143,16,89,99,4,5,6,15,8,108,10,73,83]

def test45 : PaidTree.Plan ledger 13 :=
  (.endCut face127)

theorem node45 : Proves ledger selector45 :=
  PaidTree.accepted (P := test45) (by decide +kernel)

def selector46 : Fin 13 → Fin 150 := ![13,16,89,99,4,143,6,15,8,108,10,73,83]

def test46 : PaidTree.Plan ledger 13 :=
  (.endCut face128)

theorem node46 : Proves ledger selector46 :=
  PaidTree.accepted (P := test46) (by decide +kernel)

def selector47 : Fin 13 → Fin 150 := ![13,16,89,99,143,5,6,15,8,108,10,73,83]

def test47 : PaidTree.Plan ledger 13 :=
  (.endCut face134)

theorem node47 : Proves ledger selector47 :=
  PaidTree.accepted (P := test47) (by decide +kernel)

def selector48 : Fin 13 → Fin 150 := ![13,16,89,99,4,5,6,15,8,108,10,73,83]

theorem node48 : Proves ledger selector48 := by
  refine divide (g := {0,5,4}) (t := 143) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 143) node45 (by decide +kernel)
  · exact take_child (i := 5) (t := 143) node46 (by decide +kernel)
  · exact take_child (i := 4) (t := 143) node47 (by decide +kernel)

def selector49 : Fin 13 → Fin 150 := ![143,16,73,99,4,5,6,15,8,108,10,76,83]

def test49 : PaidTree.Plan ledger 13 :=
  (.endCut face127)

theorem node49 : Proves ledger selector49 :=
  PaidTree.accepted (P := test49) (by decide +kernel)

def selector50 : Fin 13 → Fin 150 := ![13,16,73,99,4,143,6,15,8,108,10,76,83]

def test50 : PaidTree.Plan ledger 13 :=
  (.endCut face128)

theorem node50 : Proves ledger selector50 :=
  PaidTree.accepted (P := test50) (by decide +kernel)

def selector51 : Fin 13 → Fin 150 := ![13,16,73,99,143,5,6,15,8,108,10,76,83]

def test51 : PaidTree.Plan ledger 13 :=
  (.endCut face134)

theorem node51 : Proves ledger selector51 :=
  PaidTree.accepted (P := test51) (by decide +kernel)

def selector52 : Fin 13 → Fin 150 := ![13,16,73,99,4,5,6,15,8,108,10,76,83]

theorem node52 : Proves ledger selector52 := by
  refine divide (g := {0,5,4}) (t := 143) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 143) node49 (by decide +kernel)
  · exact take_child (i := 5) (t := 143) node50 (by decide +kernel)
  · exact take_child (i := 4) (t := 143) node51 (by decide +kernel)

def selector53 : Fin 13 → Fin 150 := ![13,1,2,99,4,5,6,15,8,70,10,71,83]

def test53 : PaidTree.Plan ledger 13 :=
  (.fork r94 9 0 (.fork r53 11 2 (.fork r73 9 2 (.fork r77 1 0 (.fork r91 12 9 (.fork r89 9 4 (.endCut face124) (.endCut face113)) (.fork r90 12 1 (.endCut face124) (.endCut face125))) (.fork r92 3 2 (.endCut face126) (.endCut face127))) (.fork r77 1 0 (.fork r93 9 3 (.proved selector48 node48) (.endCut face30)) (.endCut face127))) (.fork r78 11 0 (.fork r77 1 0 (.fork r93 9 3 (.proved selector52 node52) (.endCut face30)) (.endCut face127)) (.endCut face183))) (.fork r86 12 2 (.fork r53 11 2 (.endCut face71) (.endCut face183)) (.endCut face183)))

theorem node53 : Proves ledger selector53 :=
  PaidTree.accepted (P := test53) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector54 : Fin 13 → Fin 150 := ![13,1,2,3,4,5,6,15,8,70,10,71,83]

theorem node54 : Proves ledger selector54 := by
  refine divide (g := {4,6,0,8,5,3}) (t := 99) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 4) (t := 99) node40 (by decide +kernel)
  · exact take_child (i := 6) (t := 99) node41 (by decide +kernel)
  · exact take_child (i := 0) (t := 99) node42 (by decide +kernel)
  · exact take_child (i := 8) (t := 99) node43 (by decide +kernel)
  · exact take_child (i := 5) (t := 99) node44 (by decide +kernel)
  · exact take_child (i := 3) (t := 99) node53 (by decide +kernel)

def selector55 : Fin 13 → Fin 150 := ![109,1,70,3,4,5,6,15,8,9,10,71,96]

def test55 : PaidTree.Plan ledger 13 :=
  (.fork r96 3 0 (.endCut face45) (.endCut face183))

theorem node55 : Proves ledger selector55 :=
  PaidTree.accepted (P := test55) (by decide +kernel)

def selector56 : Fin 13 → Fin 150 := ![13,1,70,3,4,5,6,15,109,9,10,71,96]

def test56 : PaidTree.Plan ledger 13 :=
  (.fork r97 8 3 (.endCut face190) (.endCut face132))

theorem node56 : Proves ledger selector56 :=
  PaidTree.accepted (P := test56) (by decide +kernel)

def selector57 : Fin 13 → Fin 150 := ![13,1,70,3,4,5,109,15,8,9,10,71,96]

def test57 : PaidTree.Plan ledger 13 :=
  (.fork r97 6 3 (.endCut face69) (.endCut face133))

theorem node57 : Proves ledger selector57 :=
  PaidTree.accepted (P := test57) (by decide +kernel)

def selector58 : Fin 13 → Fin 150 := ![13,1,70,3,109,5,6,15,8,9,10,71,96]

def test58 : PaidTree.Plan ledger 13 :=
  (.fork r97 4 3 (.fork r78 11 0 (.fork r95 12 0 (.fork r59 11 0 (.endCut face81) (.endCut face183)) (.endCut face183)) (.endCut face183)) (.fork r78 11 0 (.fork r99 9 4 (.fork r98 12 4 (.endCut face134) (.endCut face135)) (.endCut face135)) (.endCut face45)))

theorem node58 : Proves ledger selector58 :=
  PaidTree.accepted (P := test58) (by decide +kernel)

def selector59 : Fin 13 → Fin 150 := ![13,1,70,3,4,109,6,15,8,9,10,71,96]

def test59 : PaidTree.Plan ledger 13 :=
  (.fork r98 12 5 (.fork r97 5 3 (.fork r5 9 0 (.endCut face104) (.endCut face183)) (.fork r99 9 5 (.fork r103 5 2 (.endCut face104) (.fork r102 10 5 (.fork r101 11 5 (.fork r100 9 5 (.endCut face137) (.endCut face104)) (.endCut face104)) (.endCut face104))) (.fork r5 9 0 (.endCut face104) (.endCut face183)))) (.fork r95 12 0 (.fork r5 9 0 (.endCut face104) (.endCut face183)) (.endCut face183)))

theorem node59 : Proves ledger selector59 :=
  PaidTree.accepted (P := test59) (by decide +kernel)

def selector60 : Fin 13 → Fin 150 := ![13,1,70,3,4,5,6,15,8,9,10,71,96]

theorem node60 : Proves ledger selector60 := by
  refine divide (g := {0,8,6,4,5}) (t := 109) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 109) node55 (by decide +kernel)
  · exact take_child (i := 8) (t := 109) node56 (by decide +kernel)
  · exact take_child (i := 6) (t := 109) node57 (by decide +kernel)
  · exact take_child (i := 4) (t := 109) node58 (by decide +kernel)
  · exact take_child (i := 5) (t := 109) node59 (by decide +kernel)

def selector61 : Fin 13 → Fin 150 := ![99,1,71,3,4,5,6,15,8,9,10,11,96]

def test61 : PaidTree.Plan ledger 13 :=
  (.endCut face183)

theorem node61 : Proves ledger selector61 :=
  PaidTree.accepted (P := test61) (by decide +kernel)

def selector62 : Fin 13 → Fin 150 := ![13,1,71,3,4,5,99,15,8,9,10,11,96]

def test62 : PaidTree.Plan ledger 13 :=
  (.endCut face69)

theorem node62 : Proves ledger selector62 :=
  PaidTree.accepted (P := test62) (by decide +kernel)

def selector63 : Fin 13 → Fin 150 := ![13,1,71,3,4,5,6,15,99,9,10,11,96]

def test63 : PaidTree.Plan ledger 13 :=
  (.endCut face190)

theorem node63 : Proves ledger selector63 :=
  PaidTree.accepted (P := test63) (by decide +kernel)

def selector64 : Fin 13 → Fin 150 := ![13,1,71,3,99,5,6,15,8,9,10,11,96]

def test64 : PaidTree.Plan ledger 13 :=
  (.fork r12 11 0 (.fork r34 11 0 (.fork r78 2 0 (.fork r67 11 0 (.fork r95 12 0 (.fork r59 2 0 (.endCut face81) (.endCut face183)) (.endCut face183)) (.endCut face183)) (.endCut face183)) (.endCut face183)) (.endCut face183))

theorem node64 : Proves ledger selector64 :=
  PaidTree.accepted (P := test64) (by decide +kernel)

def selector65 : Fin 13 → Fin 150 := ![13,1,71,3,4,99,6,15,8,9,10,11,96]

def test65 : PaidTree.Plan ledger 13 :=
  (.fork r104 12 10 (.fork r12 11 0 (.fork r5 9 0 (.endCut face104) (.endCut face183)) (.endCut face183)) (.fork r5 9 0 (.fork r12 11 0 (.endCut face138) (.endCut face183)) (.endCut face183)))

theorem node65 : Proves ledger selector65 :=
  PaidTree.accepted (P := test65) (by decide +kernel)

def selector66 : Fin 13 → Fin 150 := ![109,1,71,99,4,5,6,15,8,117,10,19,96]

def test66 : PaidTree.Plan ledger 13 :=
  (.endCut face45)

theorem node66 : Proves ledger selector66 :=
  PaidTree.accepted (P := test66) (by decide +kernel)

def selector67 : Fin 13 → Fin 150 := ![13,1,71,99,4,5,109,15,8,117,10,19,96]

def test67 : PaidTree.Plan ledger 13 :=
  (.endCut face133)

theorem node67 : Proves ledger selector67 :=
  PaidTree.accepted (P := test67) (by decide +kernel)

def selector68 : Fin 13 → Fin 150 := ![13,1,71,99,4,5,6,15,109,117,10,19,96]

def test68 : PaidTree.Plan ledger 13 :=
  (.endCut face132)

theorem node68 : Proves ledger selector68 :=
  PaidTree.accepted (P := test68) (by decide +kernel)

def selector69 : Fin 13 → Fin 150 := ![13,1,71,99,4,109,6,15,8,117,10,19,96]

def test69 : PaidTree.Plan ledger 13 :=
  (.fork r77 1 0 (.fork r105 9 5 (.endCut face128) (.endCut face158)) (.endCut face141))

theorem node69 : Proves ledger selector69 :=
  PaidTree.accepted (P := test69) (by decide +kernel)

def selector70 : Fin 13 → Fin 150 := ![13,1,76,138,109,5,6,15,8,117,10,41,96]

def test70 : PaidTree.Plan ledger 13 :=
  (.endCut face23)

theorem node70 : Proves ledger selector70 :=
  PaidTree.accepted (P := test70) (by decide +kernel)

def selector71 : Fin 13 → Fin 150 := ![138,1,76,99,109,5,6,15,8,117,10,41,96]

def test71 : PaidTree.Plan ledger 13 :=
  (.endCut face45)

theorem node71 : Proves ledger selector71 :=
  PaidTree.accepted (P := test71) (by decide +kernel)

def selector72 : Fin 13 → Fin 150 := ![13,1,76,99,109,5,6,15,8,117,10,41,138]

def test72 : PaidTree.Plan ledger 13 :=
  (.endCut face142)

theorem node72 : Proves ledger selector72 :=
  PaidTree.accepted (P := test72) (by decide +kernel)

def selector73 : Fin 13 → Fin 150 := ![13,1,76,99,109,5,6,15,8,117,10,41,96]

theorem node73 : Proves ledger selector73 := by
  refine divide (g := {3,0,12}) (t := 138) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 3) (t := 138) node70 (by decide +kernel)
  · exact take_child (i := 0) (t := 138) node71 (by decide +kernel)
  · exact take_child (i := 12) (t := 138) node72 (by decide +kernel)

def selector74 : Fin 13 → Fin 150 := ![13,1,71,99,109,5,6,15,8,117,10,19,96]

def test74 : PaidTree.Plan ledger 13 :=
  (.fork r34 11 0 (.fork r78 2 0 (.proved selector73 node73) (.endCut face45)) (.endCut face45))

theorem node74 : Proves ledger selector74 :=
  PaidTree.accepted (P := test74) (by decide +kernel)

def selector75 : Fin 13 → Fin 150 := ![13,1,71,99,4,5,6,15,8,117,10,19,96]

theorem node75 : Proves ledger selector75 := by
  refine divide (g := {0,6,8,5,4}) (t := 109) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 109) node66 (by decide +kernel)
  · exact take_child (i := 6) (t := 109) node67 (by decide +kernel)
  · exact take_child (i := 8) (t := 109) node68 (by decide +kernel)
  · exact take_child (i := 5) (t := 109) node69 (by decide +kernel)
  · exact take_child (i := 4) (t := 109) node74 (by decide +kernel)

def selector76 : Fin 13 → Fin 150 := ![143,1,71,53,4,5,6,15,8,18,10,19,96]

def test76 : PaidTree.Plan ledger 13 :=
  (.endCut face45)

theorem node76 : Proves ledger selector76 :=
  PaidTree.accepted (P := test76) (by decide +kernel)

def selector77 : Fin 13 → Fin 150 := ![13,1,71,53,4,143,6,15,8,18,10,19,96]

def test77 : PaidTree.Plan ledger 13 :=
  (.fork r1 10 4 (.endCut face57) (.endCut face23))

theorem node77 : Proves ledger selector77 :=
  PaidTree.accepted (P := test77) (by decide +kernel)

def selector78 : Fin 13 → Fin 150 := ![13,1,71,53,143,5,6,15,8,18,10,19,96]

def test78 : PaidTree.Plan ledger 13 :=
  (.endCut face23)

theorem node78 : Proves ledger selector78 :=
  PaidTree.accepted (P := test78) (by decide +kernel)

def selector79 : Fin 13 → Fin 150 := ![13,1,71,53,4,5,6,15,8,18,10,19,96]

theorem node79 : Proves ledger selector79 := by
  refine divide (g := {0,5,4}) (t := 143) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 0) (t := 143) node76 (by decide +kernel)
  · exact take_child (i := 5) (t := 143) node77 (by decide +kernel)
  · exact take_child (i := 4) (t := 143) node78 (by decide +kernel)

def selector80 : Fin 13 → Fin 150 := ![13,1,71,99,4,5,6,15,8,9,10,11,96]

def test80 : PaidTree.Plan ledger 13 :=
  (.fork r12 11 0 (.fork r107 9 3 (.proved selector75 node75) (.fork r5 9 0 (.fork r106 3 0 (.proved selector79 node79) (.endCut face183)) (.endCut face183))) (.endCut face183))

theorem node80 : Proves ledger selector80 :=
  PaidTree.accepted (P := test80) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint837.Case3_2
