import QubitMeasurements.Seven.TenJoint720Ops08

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint720
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector985 : Fin 15 → Fin 191 := ![0,17,2,178,79,16,98,6,7,9,10,73,12,18,14]

theorem node985 : Proves ledger selector985 := by
  refine divide (g := {0,2,9,8,4}) (t := 85) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 85) node980 (by decide +kernel)
  · exact take_child (i := 2) (t := 85) node981 (by decide +kernel)
  · exact take_child (i := 9) (t := 85) node982 (by decide +kernel)
  · exact take_child (i := 8) (t := 85) node983 (by decide +kernel)
  · exact take_child (i := 4) (t := 85) node984 (by decide +kernel)

def selector986 : Fin 15 → Fin 191 := ![85,1,2,178,79,17,98,6,7,9,10,73,12,26,14]

def test986 : PaidTree.Plan ledger 15 :=
  (.endCut face465)

theorem node986 : Proves ledger selector986 :=
  PaidTree.accepted (P := test986) (by decide +kernel)

def selector987 : Fin 15 → Fin 191 := ![0,1,2,178,79,17,98,6,7,85,10,73,12,26,14]

def test987 : PaidTree.Plan ledger 15 :=
  (.endCut face172)

theorem node987 : Proves ledger selector987 :=
  PaidTree.accepted (P := test987) (by decide +kernel)

def selector988 : Fin 15 → Fin 191 := ![0,1,85,178,79,17,98,6,7,9,10,73,12,26,14]

def test988 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node988 : Proves ledger selector988 :=
  PaidTree.accepted (P := test988) (by decide +kernel)

def selector989 : Fin 15 → Fin 191 := ![0,1,2,178,79,17,98,6,85,9,10,73,12,26,14]

def test989 : PaidTree.Plan ledger 15 :=
  (.endCut face524)

theorem node989 : Proves ledger selector989 :=
  PaidTree.accepted (P := test989) (by decide +kernel)

def selector990 : Fin 15 → Fin 191 := ![0,1,2,178,85,17,98,6,7,9,10,73,12,26,14]

def test990 : PaidTree.Plan ledger 15 :=
  (.endCut face648)

theorem node990 : Proves ledger selector990 :=
  PaidTree.accepted (P := test990) (by decide +kernel)

def selector991 : Fin 15 → Fin 191 := ![0,1,2,178,79,17,98,6,7,9,10,73,12,26,14]

theorem node991 : Proves ledger selector991 := by
  refine divide (g := {0,9,2,8,4}) (t := 85) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 85) node986 (by decide +kernel)
  · exact take_child (i := 9) (t := 85) node987 (by decide +kernel)
  · exact take_child (i := 2) (t := 85) node988 (by decide +kernel)
  · exact take_child (i := 8) (t := 85) node989 (by decide +kernel)
  · exact take_child (i := 4) (t := 85) node990 (by decide +kernel)

def selector992 : Fin 15 → Fin 191 := ![0,1,2,53,79,16,49,6,7,9,10,73,12,18,14]

def test992 : PaidTree.Plan ledger 15 :=
  (.fork r60 6 13 (.fork r180 3 13 (.fork r47 1 5 (.proved selector985 node985) (.fork r3 0 13 (.endCut face465) (.proved selector991 node991))) (.fork r140 7 5 (.endCut face627) (.fork r132 4 7 (.endCut face478) (.fork r179 3 6 (.endCut face505) (.endCut face657))))) (.fork r138 7 6 (.fork r29 6 1 (.endCut face627) (.fork r59 6 13 (.endCut face627) (.fork r50 6 11 (.endCut face627) (.fork r182 3 14 (.fork r30 6 12 (.endCut face627) (.fork r34 6 14 (.endCut face627) (.endCut face154))) (.fork r181 3 12 (.endCut face154) (.endCut face176)))))) (.fork r184 5 0 (.fork r183 7 5 (.endCut face627) (.fork r132 4 7 (.endCut face478) (.endCut face657))) (.endCut face658))))

theorem node992 : Proves ledger selector992 :=
  PaidTree.accepted (P := test992) (by decide +kernel)

def selector993 : Fin 15 → Fin 191 := ![0,1,2,53,79,16,48,6,7,9,10,73,12,18,14]

theorem node993 : Proves ledger selector993 := by
  refine divide (g := {0,9,2,8,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node976 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node977 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node978 (by decide +kernel)
  · exact take_child (i := 8) (t := 49) node979 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node992 (by decide +kernel)

def selector994 : Fin 15 → Fin 191 := ![0,1,2,53,79,15,48,6,7,9,10,73,12,18,14]

theorem node994 : Proves ledger selector994 := by
  refine divide (g := {0,2,9,8,5}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node972 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node973 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node974 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node975 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node993 (by decide +kernel)

def selector995 : Fin 15 → Fin 191 := ![0,1,2,53,79,15,48,6,7,9,10,11,12,13,14]

def test995 : PaidTree.Plan ledger 15 :=
  (.fork r4 0 13 (.endCut face465) (.fork r56 6 11 (.proved selector971 node971) (.proved selector994 node994)))

theorem node995 : Proves ledger selector995 :=
  PaidTree.accepted (P := test995) (by decide +kernel)

def selector996 : Fin 15 → Fin 191 := ![16,53,2,43,161,15,73,6,7,9,10,11,12,13,14]

def test996 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node996 : Proves ledger selector996 :=
  PaidTree.accepted (P := test996) (by decide +kernel)

def selector997 : Fin 15 → Fin 191 := ![0,53,16,43,161,15,73,6,7,9,10,11,12,13,14]

def test997 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node997 : Proves ledger selector997 :=
  PaidTree.accepted (P := test997) (by decide +kernel)

def selector998 : Fin 15 → Fin 191 := ![0,53,2,43,161,15,73,6,7,16,10,11,12,13,14]

def test998 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node998 : Proves ledger selector998 :=
  PaidTree.accepted (P := test998) (by decide +kernel)

def selector999 : Fin 15 → Fin 191 := ![0,53,2,43,161,15,73,6,16,9,10,11,12,13,14]

def test999 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node999 : Proves ledger selector999 :=
  PaidTree.accepted (P := test999) (by decide +kernel)

def selector1000 : Fin 15 → Fin 191 := ![0,53,45,43,161,16,73,6,7,9,10,11,12,13,14]

def test1000 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node1000 : Proves ledger selector1000 :=
  PaidTree.accepted (P := test1000) (by decide +kernel)

def selector1001 : Fin 15 → Fin 191 := ![45,53,2,43,161,16,73,6,7,9,10,11,12,13,14]

def test1001 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node1001 : Proves ledger selector1001 :=
  PaidTree.accepted (P := test1001) (by decide +kernel)

def selector1002 : Fin 15 → Fin 191 := ![0,53,2,43,161,16,73,6,7,45,10,11,12,13,14]

def test1002 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node1002 : Proves ledger selector1002 :=
  PaidTree.accepted (P := test1002) (by decide +kernel)

def selector1003 : Fin 15 → Fin 191 := ![0,53,2,43,161,16,73,6,45,9,10,11,12,13,14]

def test1003 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node1003 : Proves ledger selector1003 :=
  PaidTree.accepted (P := test1003) (by decide +kernel)

def selector1004 : Fin 15 → Fin 191 := ![0,53,2,45,161,16,73,6,7,9,10,11,12,13,14]

def test1004 : PaidTree.Plan ledger 15 :=
  (.endCut face478)

theorem node1004 : Proves ledger selector1004 :=
  PaidTree.accepted (P := test1004) (by decide +kernel)

def selector1005 : Fin 15 → Fin 191 := ![0,53,2,43,161,16,73,6,7,9,10,11,12,13,14]

theorem node1005 : Proves ledger selector1005 := by
  refine divide (g := {2,0,9,8,3}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 45) node1000 (by decide +kernel)
  · exact take_child (i := 0) (t := 45) node1001 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node1002 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node1003 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node1004 (by decide +kernel)

def selector1006 : Fin 15 → Fin 191 := ![0,53,2,43,161,15,73,6,7,9,10,11,12,13,14]

theorem node1006 : Proves ledger selector1006 := by
  refine divide (g := {0,2,9,8,5}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node996 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node997 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node998 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node999 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node1005 (by decide +kernel)

def selector1007 : Fin 15 → Fin 191 := ![45,53,2,43,79,15,73,161,7,9,10,11,12,18,14]

def test1007 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node1007 : Proves ledger selector1007 :=
  PaidTree.accepted (P := test1007) (by decide +kernel)

def selector1008 : Fin 15 → Fin 191 := ![0,53,45,43,79,15,73,161,7,9,10,11,12,18,14]

def test1008 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node1008 : Proves ledger selector1008 :=
  PaidTree.accepted (P := test1008) (by decide +kernel)

def selector1009 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,73,161,7,45,10,11,12,18,14]

def test1009 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node1009 : Proves ledger selector1009 :=
  PaidTree.accepted (P := test1009) (by decide +kernel)

def selector1010 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,73,161,45,9,10,11,12,18,14]

def test1010 : PaidTree.Plan ledger 15 :=
  (.endCut face292)

theorem node1010 : Proves ledger selector1010 :=
  PaidTree.accepted (P := test1010) (by decide +kernel)

def selector1011 : Fin 15 → Fin 191 := ![16,53,2,45,79,15,73,167,7,9,10,11,12,18,14]

def test1011 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node1011 : Proves ledger selector1011 :=
  PaidTree.accepted (P := test1011) (by decide +kernel)

def selector1012 : Fin 15 → Fin 191 := ![0,53,16,45,79,15,73,167,7,9,10,11,12,18,14]

def test1012 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node1012 : Proves ledger selector1012 :=
  PaidTree.accepted (P := test1012) (by decide +kernel)

def selector1013 : Fin 15 → Fin 191 := ![0,53,2,45,79,15,73,167,7,16,10,11,12,18,14]

def test1013 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node1013 : Proves ledger selector1013 :=
  PaidTree.accepted (P := test1013) (by decide +kernel)

def selector1014 : Fin 15 → Fin 191 := ![0,53,2,45,79,16,73,167,7,9,10,11,12,18,14]

def test1014 : PaidTree.Plan ledger 15 :=
  (.fork r180 1 13 (.fork r3 0 13 (.endCut face483) (.fork r97 3 11 (.fork r39 0 13 (.endCut face465) (.fork r11 5 11 (.endCut face136) (.endCut face663))) (.fork r39 0 13 (.endCut face483) (.endCut face663)))) (.fork r185 11 1 (.fork r182 1 14 (.endCut face663) (.endCut face664)) (.fork r97 3 11 (.fork r11 5 11 (.endCut face505) (.endCut face627)) (.endCut face663))))

theorem node1014 : Proves ledger selector1014 :=
  PaidTree.accepted (P := test1014) (by decide +kernel)

def selector1015 : Fin 15 → Fin 191 := ![0,53,2,45,79,15,73,167,16,9,10,11,12,18,14]

def test1015 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node1015 : Proves ledger selector1015 :=
  PaidTree.accepted (P := test1015) (by decide +kernel)

def selector1016 : Fin 15 → Fin 191 := ![0,53,2,45,79,15,73,167,7,9,10,11,12,18,14]

theorem node1016 : Proves ledger selector1016 := by
  refine divide (g := {0,2,9,5,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node1011 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node1012 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node1013 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node1014 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node1015 (by decide +kernel)

def selector1017 : Fin 15 → Fin 191 := ![0,53,2,45,79,15,73,161,7,9,10,11,12,18,14]

def test1017 : PaidTree.Plan ledger 15 :=
  (.fork r186 0 7 (.endCut face483) (.proved selector1016 node1016))

theorem node1017 : Proves ledger selector1017 :=
  PaidTree.accepted (P := test1017) (by decide +kernel)

def selector1018 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,73,161,7,9,10,11,12,18,14]

theorem node1018 : Proves ledger selector1018 := by
  refine divide (g := {0,2,9,8,3}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node1007 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node1008 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node1009 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node1010 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node1017 (by decide +kernel)

def selector1019 : Fin 15 → Fin 191 := ![49,53,2,43,161,15,48,6,7,9,10,73,12,13,14]

def test1019 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node1019 : Proves ledger selector1019 :=
  PaidTree.accepted (P := test1019) (by decide +kernel)

def selector1020 : Fin 15 → Fin 191 := ![0,53,49,43,161,15,48,6,7,9,10,73,12,13,14]

def test1020 : PaidTree.Plan ledger 15 :=
  (.endCut face294)

theorem node1020 : Proves ledger selector1020 :=
  PaidTree.accepted (P := test1020) (by decide +kernel)

def selector1021 : Fin 15 → Fin 191 := ![0,53,2,43,161,15,48,6,7,49,10,73,12,13,14]

def test1021 : PaidTree.Plan ledger 15 :=
  (.endCut face404)

theorem node1021 : Proves ledger selector1021 :=
  PaidTree.accepted (P := test1021) (by decide +kernel)

def selector1022 : Fin 15 → Fin 191 := ![0,53,2,43,161,15,48,6,49,9,10,73,12,13,14]

def test1022 : PaidTree.Plan ledger 15 :=
  (.endCut face668)

theorem node1022 : Proves ledger selector1022 :=
  PaidTree.accepted (P := test1022) (by decide +kernel)

def selector1023 : Fin 15 → Fin 191 := ![16,53,2,43,161,15,49,6,7,9,10,73,12,13,14]

def test1023 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node1023 : Proves ledger selector1023 :=
  PaidTree.accepted (P := test1023) (by decide +kernel)

def selector1024 : Fin 15 → Fin 191 := ![0,53,16,43,161,15,49,6,7,9,10,73,12,13,14]

def test1024 : PaidTree.Plan ledger 15 :=
  (.endCut face294)

theorem node1024 : Proves ledger selector1024 :=
  PaidTree.accepted (P := test1024) (by decide +kernel)

def selector1025 : Fin 15 → Fin 191 := ![0,53,2,43,161,15,49,6,7,16,10,73,12,13,14]

def test1025 : PaidTree.Plan ledger 15 :=
  (.endCut face670)

theorem node1025 : Proves ledger selector1025 :=
  PaidTree.accepted (P := test1025) (by decide +kernel)

def selector1026 : Fin 15 → Fin 191 := ![0,53,2,43,161,15,49,6,16,9,10,73,12,13,14]

def test1026 : PaidTree.Plan ledger 15 :=
  (.fork r50 6 11 (.endCut face356) (.endCut face470))

theorem node1026 : Proves ledger selector1026 :=
  PaidTree.accepted (P := test1026) (by decide +kernel)

def selector1027 : Fin 15 → Fin 191 := ![0,53,45,43,161,16,188,6,7,9,10,73,12,13,14]

def test1027 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node1027 : Proves ledger selector1027 :=
  PaidTree.accepted (P := test1027) (by decide +kernel)

def selector1028 : Fin 15 → Fin 191 := ![45,53,2,43,161,16,188,6,7,9,10,73,12,13,14]

def test1028 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node1028 : Proves ledger selector1028 :=
  PaidTree.accepted (P := test1028) (by decide +kernel)

def selector1029 : Fin 15 → Fin 191 := ![0,53,2,43,161,16,188,6,7,45,10,73,12,13,14]

def test1029 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node1029 : Proves ledger selector1029 :=
  PaidTree.accepted (P := test1029) (by decide +kernel)

def selector1030 : Fin 15 → Fin 191 := ![0,53,2,43,161,16,188,6,45,9,10,73,12,13,14]

def test1030 : PaidTree.Plan ledger 15 :=
  (.endCut face356)

theorem node1030 : Proves ledger selector1030 :=
  PaidTree.accepted (P := test1030) (by decide +kernel)

def selector1031 : Fin 15 → Fin 191 := ![0,53,2,45,161,16,188,6,7,9,10,73,12,13,14]

def test1031 : PaidTree.Plan ledger 15 :=
  (.endCut face478)

theorem node1031 : Proves ledger selector1031 :=
  PaidTree.accepted (P := test1031) (by decide +kernel)

def selector1032 : Fin 15 → Fin 191 := ![0,53,2,43,161,16,188,6,7,9,10,73,12,13,14]

theorem node1032 : Proves ledger selector1032 := by
  refine divide (g := {2,0,9,8,3}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 2) (t := 45) node1027 (by decide +kernel)
  · exact take_child (i := 0) (t := 45) node1028 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node1029 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node1030 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node1031 (by decide +kernel)

def selector1033 : Fin 15 → Fin 191 := ![0,53,2,43,161,16,49,6,7,9,10,73,12,13,14]

def test1033 : PaidTree.Plan ledger 15 :=
  (.fork r187 4 6 (.fork r50 6 11 (.endCut face672) (.fork r182 1 14 (.fork r34 6 14 (.endCut face672) (.endCut face409)) (.endCut face409))) (.proved selector1032 node1032))

theorem node1033 : Proves ledger selector1033 :=
  PaidTree.accepted (P := test1033) (by decide +kernel)

def selector1034 : Fin 15 → Fin 191 := ![0,53,2,43,161,15,49,6,7,9,10,73,12,13,14]

theorem node1034 : Proves ledger selector1034 := by
  refine divide (g := {0,2,9,8,5}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node1023 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node1024 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node1025 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node1026 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node1033 (by decide +kernel)

def selector1035 : Fin 15 → Fin 191 := ![0,53,2,43,161,15,48,6,7,9,10,73,12,13,14]

theorem node1035 : Proves ledger selector1035 := by
  refine divide (g := {0,2,9,8,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node1019 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node1020 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node1021 (by decide +kernel)
  · exact take_child (i := 8) (t := 49) node1022 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node1034 (by decide +kernel)

def selector1036 : Fin 15 → Fin 191 := ![49,53,2,43,79,15,48,161,7,9,10,73,12,13,14]

def test1036 : PaidTree.Plan ledger 15 :=
  (.endCut face402)

theorem node1036 : Proves ledger selector1036 :=
  PaidTree.accepted (P := test1036) (by decide +kernel)

def selector1037 : Fin 15 → Fin 191 := ![0,53,49,43,79,15,48,161,7,9,10,73,12,13,14]

def test1037 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node1037 : Proves ledger selector1037 :=
  PaidTree.accepted (P := test1037) (by decide +kernel)

def selector1038 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,48,161,7,49,10,73,12,13,14]

def test1038 : PaidTree.Plan ledger 15 :=
  (.endCut face404)

theorem node1038 : Proves ledger selector1038 :=
  PaidTree.accepted (P := test1038) (by decide +kernel)

def selector1039 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,48,161,49,9,10,73,12,13,14]

def test1039 : PaidTree.Plan ledger 15 :=
  (.fork r51 8 13 (.endCut face29) (.fork r50 8 11 (.endCut face29) (.endCut face679)))

theorem node1039 : Proves ledger selector1039 :=
  PaidTree.accepted (P := test1039) (by decide +kernel)

def selector1040 : Fin 15 → Fin 191 := ![45,53,2,43,79,15,94,161,7,9,10,73,12,18,14]

def test1040 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node1040 : Proves ledger selector1040 :=
  PaidTree.accepted (P := test1040) (by decide +kernel)

def selector1041 : Fin 15 → Fin 191 := ![0,53,45,43,79,15,94,161,7,9,10,73,12,18,14]

def test1041 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node1041 : Proves ledger selector1041 :=
  PaidTree.accepted (P := test1041) (by decide +kernel)

def selector1042 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,94,161,7,45,10,73,12,18,14]

def test1042 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node1042 : Proves ledger selector1042 :=
  PaidTree.accepted (P := test1042) (by decide +kernel)

def selector1043 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,94,161,45,9,10,73,12,18,14]

def test1043 : PaidTree.Plan ledger 15 :=
  (.endCut face292)

theorem node1043 : Proves ledger selector1043 :=
  PaidTree.accepted (P := test1043) (by decide +kernel)

def selector1044 : Fin 15 → Fin 191 := ![16,53,2,45,79,15,94,161,7,9,10,73,12,18,14]

def test1044 : PaidTree.Plan ledger 15 :=
  (.endCut face88)

theorem node1044 : Proves ledger selector1044 :=
  PaidTree.accepted (P := test1044) (by decide +kernel)

def selector1045 : Fin 15 → Fin 191 := ![0,53,16,45,79,15,94,161,7,9,10,73,12,18,14]

def test1045 : PaidTree.Plan ledger 15 :=
  (.endCut face101)

theorem node1045 : Proves ledger selector1045 :=
  PaidTree.accepted (P := test1045) (by decide +kernel)

def selector1046 : Fin 15 → Fin 191 := ![0,53,2,45,79,15,94,161,7,16,10,73,12,18,14]

def test1046 : PaidTree.Plan ledger 15 :=
  (.endCut face578)

theorem node1046 : Proves ledger selector1046 :=
  PaidTree.accepted (P := test1046) (by decide +kernel)

def selector1047 : Fin 15 → Fin 191 := ![0,53,2,45,79,16,94,161,7,9,10,73,12,18,14]

def test1047 : PaidTree.Plan ledger 15 :=
  (.fork r180 1 13 (.fork r3 0 13 (.endCut face88) (.fork r156 3 7 (.fork r39 0 13 (.endCut face465) (.fork r52 0 6 (.endCut face465) (.endCut face576))) (.fork r39 0 13 (.endCut face88) (.fork r188 6 3 (.endCut face663) (.fork r52 0 6 (.endCut face465) (.endCut face663)))))) (.fork r190 1 6 (.fork r189 7 3 (.fork r188 6 3 (.endCut face663) (.fork r52 0 6 (.endCut face465) (.endCut face627))) (.fork r186 0 7 (.endCut face465) (.fork r52 0 6 (.endCut face465) (.endCut face627)))) (.fork r189 7 3 (.fork r182 1 14 (.endCut face663) (.endCut face664)) (.endCut face687))))

theorem node1047 : Proves ledger selector1047 :=
  PaidTree.accepted (P := test1047) (by decide +kernel)

def selector1048 : Fin 15 → Fin 191 := ![0,53,2,45,79,15,94,161,16,9,10,73,12,18,14]

def test1048 : PaidTree.Plan ledger 15 :=
  (.endCut face222)

theorem node1048 : Proves ledger selector1048 :=
  PaidTree.accepted (P := test1048) (by decide +kernel)

def selector1049 : Fin 15 → Fin 191 := ![0,53,2,45,79,15,94,161,7,9,10,73,12,18,14]

theorem node1049 : Proves ledger selector1049 := by
  refine divide (g := {0,2,9,5,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node1044 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node1045 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node1046 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node1047 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node1048 (by decide +kernel)

def selector1050 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,94,161,7,9,10,73,12,18,14]

theorem node1050 : Proves ledger selector1050 := by
  refine divide (g := {0,2,9,8,3}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node1040 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node1041 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node1042 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node1043 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node1049 (by decide +kernel)

def selector1051 : Fin 15 → Fin 191 := ![45,53,2,43,79,15,49,161,7,9,10,73,12,94,14]

def test1051 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node1051 : Proves ledger selector1051 :=
  PaidTree.accepted (P := test1051) (by decide +kernel)

def selector1052 : Fin 15 → Fin 191 := ![0,53,45,43,79,15,49,161,7,9,10,73,12,94,14]

def test1052 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node1052 : Proves ledger selector1052 :=
  PaidTree.accepted (P := test1052) (by decide +kernel)

def selector1053 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,49,161,7,45,10,73,12,94,14]

def test1053 : PaidTree.Plan ledger 15 :=
  (.endCut face688)

theorem node1053 : Proves ledger selector1053 :=
  PaidTree.accepted (P := test1053) (by decide +kernel)

def selector1054 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,49,161,45,9,10,73,12,94,14]

def test1054 : PaidTree.Plan ledger 15 :=
  (.fork r50 6 11 (.endCut face292) (.fork r34 6 14 (.endCut face292) (.endCut face689)))

theorem node1054 : Proves ledger selector1054 :=
  PaidTree.accepted (P := test1054) (by decide +kernel)

def selector1055 : Fin 15 → Fin 191 := ![16,53,2,45,79,15,49,161,7,9,10,73,12,94,14]

def test1055 : PaidTree.Plan ledger 15 :=
  (.endCut face483)

theorem node1055 : Proves ledger selector1055 :=
  PaidTree.accepted (P := test1055) (by decide +kernel)

def selector1056 : Fin 15 → Fin 191 := ![0,53,16,45,79,15,49,161,7,9,10,73,12,94,14]

def test1056 : PaidTree.Plan ledger 15 :=
  (.endCut face257)

theorem node1056 : Proves ledger selector1056 :=
  PaidTree.accepted (P := test1056) (by decide +kernel)

def selector1057 : Fin 15 → Fin 191 := ![0,53,2,45,79,15,49,161,7,16,10,73,12,94,14]

def test1057 : PaidTree.Plan ledger 15 :=
  (.endCut face690)

theorem node1057 : Proves ledger selector1057 :=
  PaidTree.accepted (P := test1057) (by decide +kernel)

def selector1058 : Fin 15 → Fin 191 := ![0,53,2,45,79,16,49,161,7,9,10,73,12,94,14]

def test1058 : PaidTree.Plan ledger 15 :=
  (.fork r50 6 11 (.fork r190 1 13 (.fork r189 7 3 (.fork r191 3 13 (.fork r52 0 13 (.endCut face465) (.endCut face627)) (.endCut face663)) (.fork r52 0 13 (.endCut face465) (.endCut face687))) (.fork r192 3 14 (.endCut face687) (.fork r156 3 7 (.endCut face687) (.endCut face664)))) (.fork r193 6 7 (.fork r190 1 13 (.fork r189 7 3 (.fork r52 0 13 (.endCut face88) (.endCut face663)) (.fork r186 0 7 (.endCut face465) (.fork r52 0 13 (.endCut face465) (.endCut face627)))) (.fork r156 3 7 (.endCut face687) (.fork r182 1 14 (.endCut face663) (.endCut face664)))) (.fork r190 1 13 (.fork r54 6 13 (.fork r52 0 13 (.endCut face88) (.endCut face663)) (.fork r34 6 14 (.endCut face663) (.endCut face154))) (.fork r182 1 14 (.fork r34 6 14 (.endCut face663) (.endCut face154)) (.fork r181 1 12 (.endCut face154) (.endCut face654))))))

theorem node1058 : Proves ledger selector1058 :=
  PaidTree.accepted (P := test1058) (by decide +kernel)

def selector1059 : Fin 15 → Fin 191 := ![0,53,2,45,79,15,49,161,16,9,10,73,12,94,14]

def test1059 : PaidTree.Plan ledger 15 :=
  (.fork r50 6 11 (.endCut face222) (.fork r34 6 14 (.endCut face222) (.endCut face228)))

theorem node1059 : Proves ledger selector1059 :=
  PaidTree.accepted (P := test1059) (by decide +kernel)

def selector1060 : Fin 15 → Fin 191 := ![0,53,2,45,79,15,49,161,7,9,10,73,12,94,14]

theorem node1060 : Proves ledger selector1060 := by
  refine divide (g := {0,2,9,5,8}) (t := 16) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 16) node1055 (by decide +kernel)
  · exact take_child (i := 2) (t := 16) node1056 (by decide +kernel)
  · exact take_child (i := 9) (t := 16) node1057 (by decide +kernel)
  · exact take_child (i := 5) (t := 16) node1058 (by decide +kernel)
  · exact take_child (i := 8) (t := 16) node1059 (by decide +kernel)

def selector1061 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,49,161,7,9,10,73,12,94,14]

theorem node1061 : Proves ledger selector1061 := by
  refine divide (g := {0,2,9,8,3}) (t := 45) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 45) node1051 (by decide +kernel)
  · exact take_child (i := 2) (t := 45) node1052 (by decide +kernel)
  · exact take_child (i := 9) (t := 45) node1053 (by decide +kernel)
  · exact take_child (i := 8) (t := 45) node1054 (by decide +kernel)
  · exact take_child (i := 3) (t := 45) node1060 (by decide +kernel)

def selector1062 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,49,161,7,9,10,73,12,13,14]

def test1062 : PaidTree.Plan ledger 15 :=
  (.fork r51 6 13 (.fork r4 0 13 (.endCut face88) (.proved selector1050 node1050)) (.proved selector1061 node1061))

theorem node1062 : Proves ledger selector1062 :=
  PaidTree.accepted (P := test1062) (by decide +kernel)

def selector1063 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,48,161,7,9,10,73,12,13,14]

theorem node1063 : Proves ledger selector1063 := by
  refine divide (g := {0,2,9,8,6}) (t := 49) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 49) node1036 (by decide +kernel)
  · exact take_child (i := 2) (t := 49) node1037 (by decide +kernel)
  · exact take_child (i := 9) (t := 49) node1038 (by decide +kernel)
  · exact take_child (i := 8) (t := 49) node1039 (by decide +kernel)
  · exact take_child (i := 6) (t := 49) node1062 (by decide +kernel)

def selector1064 : Fin 15 → Fin 191 := ![0,53,2,43,79,15,48,6,7,9,10,11,12,13,14]

def test1064 : PaidTree.Plan ledger 15 :=
  (.fork r56 6 11 (.fork r132 4 7 (.proved selector1006 node1006) (.fork r4 0 13 (.endCut face88) (.proved selector1018 node1018))) (.fork r132 4 7 (.proved selector1035 node1035) (.proved selector1063 node1063)))

theorem node1064 : Proves ledger selector1064 :=
  PaidTree.accepted (P := test1064) (by decide +kernel)

def selector1065 : Fin 15 → Fin 191 := ![0,1,2,43,79,15,48,6,7,9,10,11,12,13,14]

theorem node1065 : Proves ledger selector1065 := by
  refine divide (g := {0,2,9,8,6,3,1}) (t := 53) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 53) node911 (by decide +kernel)
  · exact take_child (i := 2) (t := 53) node912 (by decide +kernel)
  · exact take_child (i := 9) (t := 53) node913 (by decide +kernel)
  · exact take_child (i := 8) (t := 53) node914 (by decide +kernel)
  · exact take_child (i := 6) (t := 53) node959 (by decide +kernel)
  · exact take_child (i := 3) (t := 53) node995 (by decide +kernel)
  · exact take_child (i := 1) (t := 53) node1064 (by decide +kernel)

def selector1066 : Fin 15 → Fin 191 := ![0,1,2,42,3,4,5,6,7,9,10,11,12,13,14]

def test1066 : PaidTree.Plan ledger 15 :=
  (.fork r194 4 5 (.fork r36 6 3 (.proved selector666 node666) (.fork r131 6 3 (.proved selector714 node714) (.fork r16 4 6 (.fork r124 4 5 (.proved selector720 node720) (.proved selector731 node731)) (.fork r124 6 5 (.proved selector742 node742) (.fork r123 5 11 (.proved selector758 node758) (.proved selector782 node782)))))) (.fork r36 6 3 (.proved selector788 node788) (.fork r35 3 6 (.fork r16 5 6 (.fork r70 3 4 (.proved selector794 node794) (.proved selector805 node805)) (.fork r70 3 4 (.fork r4 0 13 (.endCut face465) (.proved selector816 node816)) (.proved selector852 node852))) (.fork r70 6 4 (.proved selector910 node910) (.proved selector1065 node1065)))))

theorem node1066 : Proves ledger selector1066 :=
  PaidTree.accepted (P := test1066) (by decide +kernel)

def selector1067 : Fin 15 → Fin 191 := ![0,1,2,42,3,4,5,6,7,8,10,11,12,13,14]

def test1067 : PaidTree.Plan ledger 15 :=
  (.fork r195 3 6 (.fork r27 5 4 (.endCut face694) (.endCut face38)) (.fork r27 5 4 (.endCut face89) (.endCut face695)))

theorem node1067 : Proves ledger selector1067 :=
  PaidTree.accepted (P := test1067) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint720
