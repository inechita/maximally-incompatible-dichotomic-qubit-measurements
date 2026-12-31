import QubitMeasurements.Seven.TenJoint903Ops07

namespace QubitSettings.Seven.Census.Deletion.Ten.Joint903
open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss PaidTree
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

noncomputable section

def selector1038 : Fin 16 → Fin 99 := ![0,54,1,61,3,22,40,18,7,8,95,11,12,13,14,70]

theorem node1038 : Proves ledger selector1038 := by
  refine divide (g := {0,2,3,9,4,8}) (t := 87) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 87) node1032 (by decide +kernel)
  · exact take_child (i := 2) (t := 87) node1033 (by decide +kernel)
  · exact take_child (i := 3) (t := 87) node1034 (by decide +kernel)
  · exact take_child (i := 9) (t := 87) node1035 (by decide +kernel)
  · exact take_child (i := 4) (t := 87) node1036 (by decide +kernel)
  · exact take_child (i := 8) (t := 87) node1037 (by decide +kernel)

def selector1039 : Fin 16 → Fin 99 := ![0,51,1,61,3,22,40,18,7,8,95,11,12,13,14,70]

theorem node1039 : Proves ledger selector1039 := by
  refine divide (g := {0,3,2,9,1}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 54) node1028 (by decide +kernel)
  · exact take_child (i := 3) (t := 54) node1029 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node1030 (by decide +kernel)
  · exact take_child (i := 9) (t := 54) node1031 (by decide +kernel)
  · exact take_child (i := 1) (t := 54) node1038 (by decide +kernel)

def selector1040 : Fin 16 → Fin 99 := ![94,51,1,61,3,22,40,18,95,8,10,11,12,13,14,70]

def test1040 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node1040 : Proves ledger selector1040 :=
  PaidTree.accepted (P := test1040) (by decide +kernel)

def selector1041 : Fin 16 → Fin 99 := ![0,51,94,61,3,22,40,18,95,8,10,11,12,13,14,70]

def test1041 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node1041 : Proves ledger selector1041 :=
  PaidTree.accepted (P := test1041) (by decide +kernel)

def selector1042 : Fin 16 → Fin 99 := ![0,51,1,61,3,22,40,18,95,94,10,11,12,13,14,70]

def test1042 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node1042 : Proves ledger selector1042 :=
  PaidTree.accepted (P := test1042) (by decide +kernel)

def selector1043 : Fin 16 → Fin 99 := ![0,51,1,94,3,22,40,18,95,8,10,11,12,13,14,70]

def test1043 : PaidTree.Plan ledger 16 :=
  (.endCut face356)

theorem node1043 : Proves ledger selector1043 :=
  PaidTree.accepted (P := test1043) (by decide +kernel)

def selector1044 : Fin 16 → Fin 99 := ![54,51,1,61,3,22,40,18,95,8,94,11,12,13,14,70]

def test1044 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node1044 : Proves ledger selector1044 :=
  PaidTree.accepted (P := test1044) (by decide +kernel)

def selector1045 : Fin 16 → Fin 99 := ![0,51,54,61,3,22,40,18,95,8,94,11,12,13,14,70]

def test1045 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node1045 : Proves ledger selector1045 :=
  PaidTree.accepted (P := test1045) (by decide +kernel)

def selector1046 : Fin 16 → Fin 99 := ![0,51,1,54,3,22,40,18,95,8,94,11,12,13,14,70]

def test1046 : PaidTree.Plan ledger 16 :=
  (.endCut face289)

theorem node1046 : Proves ledger selector1046 :=
  PaidTree.accepted (P := test1046) (by decide +kernel)

def selector1047 : Fin 16 → Fin 99 := ![0,51,1,61,3,22,40,18,95,54,94,11,12,13,14,70]

def test1047 : PaidTree.Plan ledger 16 :=
  (.endCut face286)

theorem node1047 : Proves ledger selector1047 :=
  PaidTree.accepted (P := test1047) (by decide +kernel)

def selector1048 : Fin 16 → Fin 99 := ![0,54,1,61,3,22,40,18,95,8,94,11,12,13,14,70]

def test1048 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node1048 : Proves ledger selector1048 :=
  PaidTree.accepted (P := test1048) (by decide +kernel)

def selector1049 : Fin 16 → Fin 99 := ![0,51,1,61,3,22,40,18,95,8,94,11,12,13,14,70]

theorem node1049 : Proves ledger selector1049 := by
  refine divide (g := {0,2,3,9,1}) (t := 54) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 54) node1044 (by decide +kernel)
  · exact take_child (i := 2) (t := 54) node1045 (by decide +kernel)
  · exact take_child (i := 3) (t := 54) node1046 (by decide +kernel)
  · exact take_child (i := 9) (t := 54) node1047 (by decide +kernel)
  · exact take_child (i := 1) (t := 54) node1048 (by decide +kernel)

def selector1050 : Fin 16 → Fin 99 := ![0,51,1,61,3,22,94,18,95,8,10,11,12,13,14,70]

def test1050 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node1050 : Proves ledger selector1050 :=
  PaidTree.accepted (P := test1050) (by decide +kernel)

def selector1051 : Fin 16 → Fin 99 := ![0,94,1,61,3,22,40,18,95,8,10,11,12,13,14,70]

def test1051 : PaidTree.Plan ledger 16 :=
  (.endCut face96)

theorem node1051 : Proves ledger selector1051 :=
  PaidTree.accepted (P := test1051) (by decide +kernel)

def selector1052 : Fin 16 → Fin 99 := ![0,51,1,61,3,22,40,18,95,8,10,11,12,13,14,70]

theorem node1052 : Proves ledger selector1052 := by
  refine divide (g := {0,2,9,3,10,6,1}) (t := 94) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 94) node1040 (by decide +kernel)
  · exact take_child (i := 2) (t := 94) node1041 (by decide +kernel)
  · exact take_child (i := 9) (t := 94) node1042 (by decide +kernel)
  · exact take_child (i := 3) (t := 94) node1043 (by decide +kernel)
  · exact take_child (i := 10) (t := 94) node1049 (by decide +kernel)
  · exact take_child (i := 6) (t := 94) node1050 (by decide +kernel)
  · exact take_child (i := 1) (t := 94) node1051 (by decide +kernel)

def selector1053 : Fin 16 → Fin 99 := ![0,51,1,61,3,22,40,18,7,8,10,11,12,13,14,70]

theorem node1053 : Proves ledger selector1053 := by
  refine divide (g := {0,2,3,9,6,1,10,8}) (t := 95) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 95) node1009 (by decide +kernel)
  · exact take_child (i := 2) (t := 95) node1010 (by decide +kernel)
  · exact take_child (i := 3) (t := 95) node1011 (by decide +kernel)
  · exact take_child (i := 9) (t := 95) node1012 (by decide +kernel)
  · exact take_child (i := 6) (t := 95) node1013 (by decide +kernel)
  · exact take_child (i := 1) (t := 95) node1027 (by decide +kernel)
  · exact take_child (i := 10) (t := 95) node1039 (by decide +kernel)
  · exact take_child (i := 8) (t := 95) node1052 (by decide +kernel)

def selector1054 : Fin 16 → Fin 99 := ![0,51,1,61,3,17,40,18,7,8,10,11,12,13,14,70]

theorem node1054 : Proves ledger selector1054 := by
  refine divide (g := {0,2,9,10,5}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node994 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node995 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node996 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node1008 (by decide +kernel)
  · exact take_child (i := 5) (t := 22) node1053 (by decide +kernel)

def selector1055 : Fin 16 → Fin 99 := ![22,51,1,61,3,32,5,16,7,8,10,11,12,13,14,15]

def test1055 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node1055 : Proves ledger selector1055 :=
  PaidTree.accepted (P := test1055) (by decide +kernel)

def selector1056 : Fin 16 → Fin 99 := ![0,51,1,22,3,32,5,16,7,8,41,11,12,13,14,15]

def test1056 : PaidTree.Plan ledger 16 :=
  (.endCut face335)

theorem node1056 : Proves ledger selector1056 :=
  PaidTree.accepted (P := test1056) (by decide +kernel)

def selector1057 : Fin 16 → Fin 99 := ![41,51,1,22,3,32,5,16,7,8,10,11,12,13,14,15]

def test1057 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node1057 : Proves ledger selector1057 :=
  PaidTree.accepted (P := test1057) (by decide +kernel)

def selector1058 : Fin 16 → Fin 99 := ![0,51,1,22,3,32,5,16,7,41,10,11,12,13,14,15]

def test1058 : PaidTree.Plan ledger 16 :=
  (.fork r19 3 7 (.endCut face83) (.fork r5 3 15 (.endCut face83) (.endCut face286)))

theorem node1058 : Proves ledger selector1058 :=
  PaidTree.accepted (P := test1058) (by decide +kernel)

def selector1059 : Fin 16 → Fin 99 := ![0,51,1,22,3,41,5,16,7,8,10,11,12,13,14,15]

def test1059 : PaidTree.Plan ledger 16 :=
  (.fork r50 7 3 (.endCut face279) (.endCut face56))

theorem node1059 : Proves ledger selector1059 :=
  PaidTree.accepted (P := test1059) (by decide +kernel)

def selector1060 : Fin 16 → Fin 99 := ![33,51,1,34,40,32,5,41,7,8,10,11,12,13,14,42]

def test1060 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node1060 : Proves ledger selector1060 :=
  PaidTree.accepted (P := test1060) (by decide +kernel)

def selector1061 : Fin 16 → Fin 99 := ![0,51,1,34,40,32,5,41,7,8,33,11,12,13,14,42]

def test1061 : PaidTree.Plan ledger 16 :=
  (.endCut face249)

theorem node1061 : Proves ledger selector1061 :=
  PaidTree.accepted (P := test1061) (by decide +kernel)

def selector1062 : Fin 16 → Fin 99 := ![0,51,1,34,40,32,5,41,7,33,10,11,12,13,14,42]

def test1062 : PaidTree.Plan ledger 16 :=
  (.endCut face76)

theorem node1062 : Proves ledger selector1062 :=
  PaidTree.accepted (P := test1062) (by decide +kernel)

def selector1063 : Fin 16 → Fin 99 := ![0,51,33,34,40,32,5,41,7,8,10,11,12,13,14,42]

def test1063 : PaidTree.Plan ledger 16 :=
  (.endCut face285)

theorem node1063 : Proves ledger selector1063 :=
  PaidTree.accepted (P := test1063) (by decide +kernel)

def selector1064 : Fin 16 → Fin 99 := ![0,51,1,34,40,33,5,41,7,8,10,11,12,13,14,42]

def test1064 : PaidTree.Plan ledger 16 :=
  (.endCut face56)

theorem node1064 : Proves ledger selector1064 :=
  PaidTree.accepted (P := test1064) (by decide +kernel)

def selector1065 : Fin 16 → Fin 99 := ![0,51,1,34,40,32,5,41,7,8,10,11,12,13,14,42]

theorem node1065 : Proves ledger selector1065 := by
  refine divide (g := {0,10,9,2,5}) (t := 33) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 33) node1060 (by decide +kernel)
  · exact take_child (i := 10) (t := 33) node1061 (by decide +kernel)
  · exact take_child (i := 9) (t := 33) node1062 (by decide +kernel)
  · exact take_child (i := 2) (t := 33) node1063 (by decide +kernel)
  · exact take_child (i := 5) (t := 33) node1064 (by decide +kernel)

def selector1066 : Fin 16 → Fin 99 := ![0,51,1,22,3,32,5,41,7,8,10,11,12,13,14,15]

def test1066 : PaidTree.Plan ledger 16 :=
  (.fork r43 15 3 (.fork r11 5 4 (.endCut face280) (.fork r17 2 13 (.endCut face285) (.endCut face287))) (.fork r12 5 15 (.endCut face56) (.fork r11 5 4 (.endCut face56) (.proved selector1065 node1065))))

theorem node1066 : Proves ledger selector1066 :=
  PaidTree.accepted (P := test1066) (by decide +kernel)

def selector1067 : Fin 16 → Fin 99 := ![0,51,1,22,3,32,5,16,7,8,10,11,12,13,14,15]

theorem node1067 : Proves ledger selector1067 := by
  refine divide (g := {10,0,9,5,7}) (t := 41) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact take_child (i := 10) (t := 41) node1056 (by decide +kernel)
  · exact take_child (i := 0) (t := 41) node1057 (by decide +kernel)
  · exact take_child (i := 9) (t := 41) node1058 (by decide +kernel)
  · exact take_child (i := 5) (t := 41) node1059 (by decide +kernel)
  · exact take_child (i := 7) (t := 41) node1066 (by decide +kernel)

def selector1068 : Fin 16 → Fin 99 := ![0,51,22,61,3,32,5,16,7,8,10,11,12,13,14,15]

def test1068 : PaidTree.Plan ledger 16 :=
  (.fork r50 7 2 (.endCut face285) (.endCut face123))

theorem node1068 : Proves ledger selector1068 :=
  PaidTree.accepted (P := test1068) (by decide +kernel)

def selector1069 : Fin 16 → Fin 99 := ![0,51,1,61,3,32,5,16,7,22,10,11,12,13,14,15]

def test1069 : PaidTree.Plan ledger 16 :=
  (.fork r5 9 15 (.endCut face83) (.fork r19 9 7 (.endCut face83) (.endCut face286)))

theorem node1069 : Proves ledger selector1069 :=
  PaidTree.accepted (P := test1069) (by decide +kernel)

def selector1070 : Fin 16 → Fin 99 := ![0,51,1,61,3,32,5,16,7,8,10,11,12,13,14,15]

theorem node1070 : Proves ledger selector1070 := by
  refine divide (g := {0,3,2,9}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node1055 (by decide +kernel)
  · exact take_child (i := 3) (t := 22) node1067 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node1068 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node1069 (by decide +kernel)

def selector1071 : Fin 16 → Fin 99 := ![0,51,1,61,3,17,5,16,7,8,10,11,12,13,14,15]

def test1071 : PaidTree.Plan ledger 16 :=
  (.fork r9 6 5 (.fork r49 3 7 (.fork r11 6 4 (.proved selector858 node858) (.fork r12 6 15 (.proved selector884 node884) (.proved selector895 node895))) (.fork r12 6 15 (.endCut face154) (.fork r31 1 15 (.fork r30 2 15 (.endCut face285) (.fork r41 4 6 (.fork r48 2 1 (.endCut face285) (.fork r32 0 15 (.endCut face384) (.proved selector913 node913))) (.proved selector930 node930))) (.fork r41 4 6 (.proved selector993 node993) (.proved selector1054 node1054))))) (.proved selector1070 node1070))

theorem node1071 : Proves ledger selector1071 :=
  PaidTree.accepted (P := test1071) (by decide +kernel)

def selector1072 : Fin 16 → Fin 99 := ![0,51,1,2,3,17,20,16,7,8,61,11,12,13,14,15]

def test1072 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node1072 : Proves ledger selector1072 :=
  PaidTree.accepted (P := test1072) (by decide +kernel)

def selector1073 : Fin 16 → Fin 99 := ![22,51,1,20,3,17,5,16,7,8,61,11,12,13,14,15]

def test1073 : PaidTree.Plan ledger 16 :=
  (.endCut face384)

theorem node1073 : Proves ledger selector1073 :=
  PaidTree.accepted (P := test1073) (by decide +kernel)

def selector1074 : Fin 16 → Fin 99 := ![0,51,1,20,3,17,5,16,7,8,22,11,12,13,14,15]

def test1074 : PaidTree.Plan ledger 16 :=
  (.endCut face335)

theorem node1074 : Proves ledger selector1074 :=
  PaidTree.accepted (P := test1074) (by decide +kernel)

def selector1075 : Fin 16 → Fin 99 := ![0,51,22,20,3,17,5,16,7,8,61,11,12,13,14,15]

def test1075 : PaidTree.Plan ledger 16 :=
  (.fork r1 9 3 (.fork r5 2 15 (.endCut face385) (.fork r19 2 7 (.endCut face385) (.endCut face286))) (.fork r19 2 7 (.endCut face386) (.endCut face285)))

theorem node1075 : Proves ledger selector1075 :=
  PaidTree.accepted (P := test1075) (by decide +kernel)

def selector1076 : Fin 16 → Fin 99 := ![0,51,1,20,3,17,5,16,7,22,61,11,12,13,14,15]

def test1076 : PaidTree.Plan ledger 16 :=
  (.fork r5 9 15 (.endCut face83) (.fork r19 9 7 (.endCut face83) (.endCut face286)))

theorem node1076 : Proves ledger selector1076 :=
  PaidTree.accepted (P := test1076) (by decide +kernel)

def selector1077 : Fin 16 → Fin 99 := ![0,51,1,20,3,17,5,16,7,8,61,11,12,13,14,15]

theorem node1077 : Proves ledger selector1077 := by
  refine divide (g := {0,10,2,9}) (t := 22) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 0) (t := 22) node1073 (by decide +kernel)
  · exact take_child (i := 10) (t := 22) node1074 (by decide +kernel)
  · exact take_child (i := 2) (t := 22) node1075 (by decide +kernel)
  · exact take_child (i := 9) (t := 22) node1076 (by decide +kernel)

def selector1078 : Fin 16 → Fin 99 := ![0,51,20,2,3,17,24,16,7,8,61,11,12,13,14,15]

def test1078 : PaidTree.Plan ledger 16 :=
  (.endCut face154)

theorem node1078 : Proves ledger selector1078 :=
  PaidTree.accepted (P := test1078) (by decide +kernel)

def selector1079 : Fin 16 → Fin 99 := ![24,51,20,2,3,17,5,16,7,8,61,11,12,13,14,15]

def test1079 : PaidTree.Plan ledger 16 :=
  (.endCut face341)

theorem node1079 : Proves ledger selector1079 :=
  PaidTree.accepted (P := test1079) (by decide +kernel)

def selector1080 : Fin 16 → Fin 99 := ![0,51,20,24,3,17,5,16,7,8,61,11,12,13,14,15]

def test1080 : PaidTree.Plan ledger 16 :=
  (.fork r1 9 2 (.endCut face385) (.endCut face386))

theorem node1080 : Proves ledger selector1080 :=
  PaidTree.accepted (P := test1080) (by decide +kernel)

def selector1081 : Fin 16 → Fin 99 := ![0,51,20,2,3,17,5,16,7,8,61,11,12,13,14,15]

theorem node1081 : Proves ledger selector1081 := by
  refine divide (g := {6,0,3}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 24) node1078 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node1079 (by decide +kernel)
  · exact take_child (i := 3) (t := 24) node1080 (by decide +kernel)

def selector1082 : Fin 16 → Fin 99 := ![0,51,1,2,3,17,5,16,7,8,61,11,12,13,14,15]

theorem node1082 : Proves ledger selector1082 := by
  refine divide (g := {6,3,2}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 20) node1072 (by decide +kernel)
  · exact take_child (i := 3) (t := 20) node1077 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node1081 (by decide +kernel)

def selector1083 : Fin 16 → Fin 99 := ![0,51,1,2,3,17,5,16,7,8,10,11,12,13,14,15]

theorem node1083 : Proves ledger selector1083 := by
  refine divide (g := {6,3,10}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 61) node831 (by decide +kernel)
  · exact take_child (i := 3) (t := 61) node1071 (by decide +kernel)
  · exact take_child (i := 10) (t := 61) node1082 (by decide +kernel)

def selector1084 : Fin 16 → Fin 99 := ![0,51,1,2,3,4,5,6,7,8,10,11,12,13,14,15]

def test1084 : PaidTree.Plan ledger 16 :=
  (.fork r21 2 7 (.fork r44 5 4 (.proved selector793 node793) (.proved selector797 node797)) (.fork r0 4 5 (.proved selector830 node830) (.proved selector1083 node1083)))

theorem node1084 : Proves ledger selector1084 :=
  PaidTree.accepted (P := test1084) (by decide +kernel)

def selector1085 : Fin 16 → Fin 99 := ![0,51,1,17,3,20,5,16,7,8,9,11,12,13,14,15]

def test1085 : PaidTree.Plan ledger 16 :=
  (.endCut face249)

theorem node1085 : Proves ledger selector1085 :=
  PaidTree.accepted (P := test1085) (by decide +kernel)

def selector1086 : Fin 16 → Fin 99 := ![0,51,1,17,20,4,5,16,7,8,9,11,12,13,14,15]

def test1086 : PaidTree.Plan ledger 16 :=
  (.endCut face176)

theorem node1086 : Proves ledger selector1086 :=
  PaidTree.accepted (P := test1086) (by decide +kernel)

def selector1087 : Fin 16 → Fin 99 := ![0,51,20,17,3,4,5,16,7,8,9,11,12,13,14,15]

def test1087 : PaidTree.Plan ledger 16 :=
  (.endCut face388)

theorem node1087 : Proves ledger selector1087 :=
  PaidTree.accepted (P := test1087) (by decide +kernel)

def selector1088 : Fin 16 → Fin 99 := ![0,51,1,17,3,4,5,16,7,8,9,11,12,13,14,15]

theorem node1088 : Proves ledger selector1088 := by
  refine divide (g := {5,4,2}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 20) node1085 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node1086 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node1087 (by decide +kernel)

def selector1089 : Fin 16 → Fin 99 := ![0,51,1,2,3,20,17,16,7,8,9,11,12,13,14,15]

def test1089 : PaidTree.Plan ledger 16 :=
  (.endCut face188)

theorem node1089 : Proves ledger selector1089 :=
  PaidTree.accepted (P := test1089) (by decide +kernel)

def selector1090 : Fin 16 → Fin 99 := ![0,51,1,2,20,4,17,16,7,8,9,11,12,13,14,15]

def test1090 : PaidTree.Plan ledger 16 :=
  (.endCut face389)

theorem node1090 : Proves ledger selector1090 :=
  PaidTree.accepted (P := test1090) (by decide +kernel)

def selector1091 : Fin 16 → Fin 99 := ![0,51,20,2,3,4,17,16,7,8,9,11,12,13,14,15]

def test1091 : PaidTree.Plan ledger 16 :=
  (.endCut face388)

theorem node1091 : Proves ledger selector1091 :=
  PaidTree.accepted (P := test1091) (by decide +kernel)

def selector1092 : Fin 16 → Fin 99 := ![0,51,1,2,3,4,17,16,7,8,9,11,12,13,14,15]

theorem node1092 : Proves ledger selector1092 := by
  refine divide (g := {5,4,2}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 20) node1089 (by decide +kernel)
  · exact take_child (i := 4) (t := 20) node1090 (by decide +kernel)
  · exact take_child (i := 2) (t := 20) node1091 (by decide +kernel)

def selector1093 : Fin 16 → Fin 99 := ![0,51,1,2,3,4,5,6,7,8,9,11,12,13,14,15]

def test1093 : PaidTree.Plan ledger 16 :=
  (.fork r21 2 7 (.endCut face388) (.fork r51 3 6 (.proved selector1088 node1088) (.proved selector1092 node1092)))

theorem node1093 : Proves ledger selector1093 :=
  PaidTree.accepted (P := test1093) (by decide +kernel)

def selector1094 : Fin 16 → Fin 99 := ![0,96,16,2,17,4,18,6,7,9,10,11,97,12,13,14]

def test1094 : PaidTree.Plan ledger 16 :=
  (.endCut face398)

theorem node1094 : Proves ledger selector1094 :=
  PaidTree.accepted (P := test1094) (by decide +kernel)

def selector1095 : Fin 16 → Fin 99 := ![0,96,16,18,17,4,5,6,7,9,10,11,97,12,13,14]

def test1095 : PaidTree.Plan ledger 16 :=
  (.endCut face175)

theorem node1095 : Proves ledger selector1095 :=
  PaidTree.accepted (P := test1095) (by decide +kernel)

def selector1096 : Fin 16 → Fin 99 := ![0,96,18,2,17,4,5,6,7,9,10,11,97,12,13,14]

def test1096 : PaidTree.Plan ledger 16 :=
  (.endCut face395)

theorem node1096 : Proves ledger selector1096 :=
  PaidTree.accepted (P := test1096) (by decide +kernel)

def selector1097 : Fin 16 → Fin 99 := ![0,96,16,2,17,4,5,6,7,9,18,11,97,12,13,14]

def test1097 : PaidTree.Plan ledger 16 :=
  (.endCut face392)

theorem node1097 : Proves ledger selector1097 :=
  PaidTree.accepted (P := test1097) (by decide +kernel)

def selector1098 : Fin 16 → Fin 99 := ![0,96,16,2,17,4,5,6,7,9,10,11,97,12,13,14]

theorem node1098 : Proves ledger selector1098 := by
  refine divide (g := {6,3,2,10}) (t := 18) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 6) (t := 18) node1094 (by decide +kernel)
  · exact take_child (i := 3) (t := 18) node1095 (by decide +kernel)
  · exact take_child (i := 2) (t := 18) node1096 (by decide +kernel)
  · exact take_child (i := 10) (t := 18) node1097 (by decide +kernel)

def selector1099 : Fin 16 → Fin 99 := ![0,96,16,2,3,17,98,6,7,9,10,11,97,12,13,14]

def test1099 : PaidTree.Plan ledger 16 :=
  (.endCut face393)

theorem node1099 : Proves ledger selector1099 :=
  PaidTree.accepted (P := test1099) (by decide +kernel)

def selector1100 : Fin 16 → Fin 99 := ![0,96,16,98,3,17,5,6,7,9,10,11,97,12,13,14]

def test1100 : PaidTree.Plan ledger 16 :=
  (.endCut face394)

theorem node1100 : Proves ledger selector1100 :=
  PaidTree.accepted (P := test1100) (by decide +kernel)

def selector1101 : Fin 16 → Fin 99 := ![0,96,98,2,3,17,5,6,7,9,10,11,97,12,13,14]

def test1101 : PaidTree.Plan ledger 16 :=
  (.endCut face395)

theorem node1101 : Proves ledger selector1101 :=
  PaidTree.accepted (P := test1101) (by decide +kernel)

def selector1102 : Fin 16 → Fin 99 := ![0,96,16,2,3,17,5,6,7,9,10,11,97,12,13,14]

theorem node1102 : Proves ledger selector1102 := by
  refine divide (g := {6,3,2}) (t := 98) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 6) (t := 98) node1099 (by decide +kernel)
  · exact take_child (i := 3) (t := 98) node1100 (by decide +kernel)
  · exact take_child (i := 2) (t := 98) node1101 (by decide +kernel)

def selector1103 : Fin 16 → Fin 99 := ![0,96,1,17,24,4,5,16,7,9,10,11,97,12,13,14]

def test1103 : PaidTree.Plan ledger 16 :=
  (.endCut face175)

theorem node1103 : Proves ledger selector1103 :=
  PaidTree.accepted (P := test1103) (by decide +kernel)

def selector1104 : Fin 16 → Fin 99 := ![0,96,1,17,3,24,5,16,7,9,10,11,97,12,13,14]

def test1104 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node1104 : Proves ledger selector1104 :=
  PaidTree.accepted (P := test1104) (by decide +kernel)

def selector1105 : Fin 16 → Fin 99 := ![24,96,1,17,3,4,5,16,7,9,10,11,97,12,13,14]

def test1105 : PaidTree.Plan ledger 16 :=
  (.endCut face397)

theorem node1105 : Proves ledger selector1105 :=
  PaidTree.accepted (P := test1105) (by decide +kernel)

def selector1106 : Fin 16 → Fin 99 := ![0,96,1,17,3,4,5,16,7,9,10,11,97,12,13,14]

theorem node1106 : Proves ledger selector1106 := by
  refine divide (g := {4,5,0}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 24) node1103 (by decide +kernel)
  · exact take_child (i := 5) (t := 24) node1104 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node1105 (by decide +kernel)

def selector1107 : Fin 16 → Fin 99 := ![0,96,1,2,24,4,17,16,7,9,10,11,97,12,13,14]

def test1107 : PaidTree.Plan ledger 16 :=
  (.endCut face169)

theorem node1107 : Proves ledger selector1107 :=
  PaidTree.accepted (P := test1107) (by decide +kernel)

def selector1108 : Fin 16 → Fin 99 := ![0,96,1,2,3,24,17,16,7,9,10,11,97,12,13,14]

def test1108 : PaidTree.Plan ledger 16 :=
  (.endCut face192)

theorem node1108 : Proves ledger selector1108 :=
  PaidTree.accepted (P := test1108) (by decide +kernel)

def selector1109 : Fin 16 → Fin 99 := ![24,96,1,2,3,4,17,16,7,9,10,11,97,12,13,14]

def test1109 : PaidTree.Plan ledger 16 :=
  (.endCut face397)

theorem node1109 : Proves ledger selector1109 :=
  PaidTree.accepted (P := test1109) (by decide +kernel)

def selector1110 : Fin 16 → Fin 99 := ![0,96,1,2,3,4,17,16,7,9,10,11,97,12,13,14]

theorem node1110 : Proves ledger selector1110 := by
  refine divide (g := {4,5,0}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 4) (t := 24) node1107 (by decide +kernel)
  · exact take_child (i := 5) (t := 24) node1108 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node1109 (by decide +kernel)

def selector1111 : Fin 16 → Fin 99 := ![0,96,1,2,3,4,5,6,7,9,10,11,97,12,13,14]

def test1111 : PaidTree.Plan ledger 16 :=
  (.fork r21 2 7 (.fork r0 4 5 (.proved selector1098 node1098) (.proved selector1102 node1102)) (.fork r51 3 6 (.proved selector1106 node1106) (.proved selector1110 node1110)))

theorem node1111 : Proves ledger selector1111 :=
  PaidTree.accepted (P := test1111) (by decide +kernel)

def selector1112 : Fin 16 → Fin 99 := ![0,51,96,1,3,4,5,6,7,9,10,11,97,12,13,14]

def test1112 : PaidTree.Plan ledger 16 :=
  (.fork r21 3 7 (.fork r0 4 5 (.endCut face175) (.endCut face394)) (.fork r0 4 5 (.endCut face175) (.endCut face83)))

theorem node1112 : Proves ledger selector1112 :=
  PaidTree.accepted (P := test1112) (by decide +kernel)

def selector1113 : Fin 16 → Fin 99 := ![0,51,96,1,2,4,5,6,7,9,10,11,97,12,13,14]

def test1113 : PaidTree.Plan ledger 16 :=
  (.fork r51 4 6 (.endCut face175) (.fork r21 3 7 (.endCut face398) (.endCut face169)))

theorem node1113 : Proves ledger selector1113 :=
  PaidTree.accepted (P := test1113) (by decide +kernel)

def selector1114 : Fin 16 → Fin 99 := ![0,51,96,1,17,61,4,5,7,9,10,11,97,12,13,14]

def test1114 : PaidTree.Plan ledger 16 :=
  (.endCut face175)

theorem node1114 : Proves ledger selector1114 :=
  PaidTree.accepted (P := test1114) (by decide +kernel)

def selector1115 : Fin 16 → Fin 99 := ![0,51,96,1,17,3,61,5,7,9,10,11,97,12,13,14]

def test1115 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node1115 : Proves ledger selector1115 :=
  PaidTree.accepted (P := test1115) (by decide +kernel)

def selector1116 : Fin 16 → Fin 99 := ![0,51,96,1,17,3,4,5,7,9,61,11,97,12,13,14]

def test1116 : PaidTree.Plan ledger 16 :=
  (.endCut face399)

theorem node1116 : Proves ledger selector1116 :=
  PaidTree.accepted (P := test1116) (by decide +kernel)

def selector1117 : Fin 16 → Fin 99 := ![0,51,96,1,17,3,4,5,7,9,10,11,97,12,13,14]

theorem node1117 : Proves ledger selector1117 := by
  refine divide (g := {5,6,10}) (t := 61) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 61) node1114 (by decide +kernel)
  · exact take_child (i := 6) (t := 61) node1115 (by decide +kernel)
  · exact take_child (i := 10) (t := 61) node1116 (by decide +kernel)

def selector1118 : Fin 16 → Fin 99 := ![0,51,96,1,2,24,4,17,7,9,10,11,97,12,13,14]

def test1118 : PaidTree.Plan ledger 16 :=
  (.endCut face169)

theorem node1118 : Proves ledger selector1118 :=
  PaidTree.accepted (P := test1118) (by decide +kernel)

def selector1119 : Fin 16 → Fin 99 := ![0,51,96,1,2,3,24,17,7,9,10,11,97,12,13,14]

def test1119 : PaidTree.Plan ledger 16 :=
  (.endCut face189)

theorem node1119 : Proves ledger selector1119 :=
  PaidTree.accepted (P := test1119) (by decide +kernel)

def selector1120 : Fin 16 → Fin 99 := ![24,51,96,1,2,20,4,17,7,9,10,11,97,12,13,14]

def test1120 : PaidTree.Plan ledger 16 :=
  (.endCut face169)

theorem node1120 : Proves ledger selector1120 :=
  PaidTree.accepted (P := test1120) (by decide +kernel)

def selector1121 : Fin 16 → Fin 99 := ![24,51,96,1,2,3,20,17,7,9,10,11,97,12,13,14]

def test1121 : PaidTree.Plan ledger 16 :=
  (.endCut face189)

theorem node1121 : Proves ledger selector1121 :=
  PaidTree.accepted (P := test1121) (by decide +kernel)

def selector1122 : Fin 16 → Fin 99 := ![24,51,96,20,2,3,4,17,7,9,10,11,97,12,13,14]

def test1122 : PaidTree.Plan ledger 16 :=
  (.endCut face206)

theorem node1122 : Proves ledger selector1122 :=
  PaidTree.accepted (P := test1122) (by decide +kernel)

def selector1123 : Fin 16 → Fin 99 := ![24,51,96,1,2,3,4,17,7,9,10,11,97,12,13,14]

theorem node1123 : Proves ledger selector1123 := by
  refine divide (g := {5,6,3}) (t := 20) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 20) node1120 (by decide +kernel)
  · exact take_child (i := 6) (t := 20) node1121 (by decide +kernel)
  · exact take_child (i := 3) (t := 20) node1122 (by decide +kernel)

def selector1124 : Fin 16 → Fin 99 := ![0,51,96,1,2,3,4,17,7,9,10,11,97,12,13,14]

theorem node1124 : Proves ledger selector1124 := by
  refine divide (g := {5,6,0}) (t := 24) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 24) node1118 (by decide +kernel)
  · exact take_child (i := 6) (t := 24) node1119 (by decide +kernel)
  · exact take_child (i := 0) (t := 24) node1123 (by decide +kernel)

def selector1125 : Fin 16 → Fin 99 := ![0,51,96,1,2,3,4,5,7,9,10,11,97,12,13,14]

def test1125 : PaidTree.Plan ledger 16 :=
  (.fork r51 4 7 (.proved selector1117 node1117) (.proved selector1124 node1124))

theorem node1125 : Proves ledger selector1125 :=
  PaidTree.accepted (P := test1125) (by decide +kernel)

def selector1126 : Fin 16 → Fin 99 := ![0,51,96,16,2,31,4,17,6,7,10,11,97,12,13,14]

def test1126 : PaidTree.Plan ledger 16 :=
  (.endCut face398)

theorem node1126 : Proves ledger selector1126 :=
  PaidTree.accepted (P := test1126) (by decide +kernel)

def selector1127 : Fin 16 → Fin 99 := ![0,51,96,16,2,3,31,17,6,7,10,11,97,12,13,14]

def test1127 : PaidTree.Plan ledger 16 :=
  (.endCut face393)

theorem node1127 : Proves ledger selector1127 :=
  PaidTree.accepted (P := test1127) (by decide +kernel)

def selector1128 : Fin 16 → Fin 99 := ![0,51,96,31,2,3,4,17,6,7,10,11,97,12,13,14]

def test1128 : PaidTree.Plan ledger 16 :=
  (.endCut face401)

theorem node1128 : Proves ledger selector1128 :=
  PaidTree.accepted (P := test1128) (by decide +kernel)

def selector1129 : Fin 16 → Fin 99 := ![31,51,96,16,2,3,4,17,6,7,10,11,97,12,13,14]

def test1129 : PaidTree.Plan ledger 16 :=
  (.endCut face206)

theorem node1129 : Proves ledger selector1129 :=
  PaidTree.accepted (P := test1129) (by decide +kernel)

def selector1130 : Fin 16 → Fin 99 := ![0,51,96,16,2,3,4,17,6,7,10,11,97,12,13,14]

theorem node1130 : Proves ledger selector1130 := by
  refine divide (g := {5,6,3,0}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 31) node1126 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node1127 (by decide +kernel)
  · exact take_child (i := 3) (t := 31) node1128 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node1129 (by decide +kernel)

def selector1131 : Fin 16 → Fin 99 := ![0,51,96,16,17,98,4,5,6,7,10,11,97,12,13,14]

def test1131 : PaidTree.Plan ledger 16 :=
  (.endCut face175)

theorem node1131 : Proves ledger selector1131 :=
  PaidTree.accepted (P := test1131) (by decide +kernel)

def selector1132 : Fin 16 → Fin 99 := ![0,51,96,16,17,3,98,5,6,7,10,11,97,12,13,14]

def test1132 : PaidTree.Plan ledger 16 :=
  (.endCut face394)

theorem node1132 : Proves ledger selector1132 :=
  PaidTree.accepted (P := test1132) (by decide +kernel)

def selector1133 : Fin 16 → Fin 99 := ![0,51,96,98,17,3,4,5,6,7,10,11,97,12,13,14]

def test1133 : PaidTree.Plan ledger 16 :=
  (.endCut face401)

theorem node1133 : Proves ledger selector1133 :=
  PaidTree.accepted (P := test1133) (by decide +kernel)

def selector1134 : Fin 16 → Fin 99 := ![0,51,96,16,17,3,4,5,6,7,10,11,97,12,13,14]

theorem node1134 : Proves ledger selector1134 := by
  refine divide (g := {5,6,3}) (t := 98) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact take_child (i := 5) (t := 98) node1131 (by decide +kernel)
  · exact take_child (i := 6) (t := 98) node1132 (by decide +kernel)
  · exact take_child (i := 3) (t := 98) node1133 (by decide +kernel)

def selector1135 : Fin 16 → Fin 99 := ![0,51,96,1,2,31,4,17,16,7,10,11,97,12,13,14]

def test1135 : PaidTree.Plan ledger 16 :=
  (.endCut face169)

theorem node1135 : Proves ledger selector1135 :=
  PaidTree.accepted (P := test1135) (by decide +kernel)

def selector1136 : Fin 16 → Fin 99 := ![0,51,96,1,2,3,31,17,16,7,10,11,97,12,13,14]

def test1136 : PaidTree.Plan ledger 16 :=
  (.endCut face402)

theorem node1136 : Proves ledger selector1136 :=
  PaidTree.accepted (P := test1136) (by decide +kernel)

def selector1137 : Fin 16 → Fin 99 := ![31,51,96,1,2,3,4,17,16,7,10,11,97,12,13,14]

def test1137 : PaidTree.Plan ledger 16 :=
  (.endCut face405)

theorem node1137 : Proves ledger selector1137 :=
  PaidTree.accepted (P := test1137) (by decide +kernel)

def selector1138 : Fin 16 → Fin 99 := ![0,51,96,1,2,3,4,17,31,7,10,11,97,12,13,14]

def test1138 : PaidTree.Plan ledger 16 :=
  (.endCut face404)

theorem node1138 : Proves ledger selector1138 :=
  PaidTree.accepted (P := test1138) (by decide +kernel)

def selector1139 : Fin 16 → Fin 99 := ![0,51,96,1,2,3,4,17,16,7,10,11,97,12,13,14]

theorem node1139 : Proves ledger selector1139 := by
  refine divide (g := {5,6,0,8}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 31) node1135 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node1136 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node1137 (by decide +kernel)
  · exact take_child (i := 8) (t := 31) node1138 (by decide +kernel)

def selector1140 : Fin 16 → Fin 99 := ![0,51,96,1,17,31,4,5,16,7,10,11,97,12,13,14]

def test1140 : PaidTree.Plan ledger 16 :=
  (.endCut face175)

theorem node1140 : Proves ledger selector1140 :=
  PaidTree.accepted (P := test1140) (by decide +kernel)

def selector1141 : Fin 16 → Fin 99 := ![0,51,96,1,17,3,31,5,16,7,10,11,97,12,13,14]

def test1141 : PaidTree.Plan ledger 16 :=
  (.endCut face83)

theorem node1141 : Proves ledger selector1141 :=
  PaidTree.accepted (P := test1141) (by decide +kernel)

def selector1142 : Fin 16 → Fin 99 := ![31,51,96,1,17,3,4,5,16,7,10,11,97,12,13,14]

def test1142 : PaidTree.Plan ledger 16 :=
  (.endCut face405)

theorem node1142 : Proves ledger selector1142 :=
  PaidTree.accepted (P := test1142) (by decide +kernel)

def selector1143 : Fin 16 → Fin 99 := ![0,51,96,1,17,3,4,5,31,7,10,11,97,12,13,14]

def test1143 : PaidTree.Plan ledger 16 :=
  (.endCut face404)

theorem node1143 : Proves ledger selector1143 :=
  PaidTree.accepted (P := test1143) (by decide +kernel)

def selector1144 : Fin 16 → Fin 99 := ![0,51,96,1,17,3,4,5,16,7,10,11,97,12,13,14]

theorem node1144 : Proves ledger selector1144 := by
  refine divide (g := {5,6,0,8}) (t := 31) (by decide +kernel) ?_
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact take_child (i := 5) (t := 31) node1140 (by decide +kernel)
  · exact take_child (i := 6) (t := 31) node1141 (by decide +kernel)
  · exact take_child (i := 0) (t := 31) node1142 (by decide +kernel)
  · exact take_child (i := 8) (t := 31) node1143 (by decide +kernel)

def selector1145 : Fin 16 → Fin 99 := ![0,51,96,1,2,3,4,5,6,7,10,11,97,12,13,14]

def test1145 : PaidTree.Plan ledger 16 :=
  (.fork r21 3 8 (.fork r20 7 4 (.proved selector1130 node1130) (.proved selector1134 node1134)) (.fork r20 7 4 (.proved selector1139 node1139) (.proved selector1144 node1144)))

theorem node1145 : Proves ledger selector1145 :=
  PaidTree.accepted (P := test1145) (by decide +kernel)

def selector1146 : Fin 16 → Fin 99 := ![0,51,96,1,2,3,4,5,6,7,9,11,97,12,13,14]

def test1146 : PaidTree.Plan ledger 16 :=
  (.fork r21 3 8 (.endCut face406) (.endCut face407))

theorem node1146 : Proves ledger selector1146 :=
  PaidTree.accepted (P := test1146) (by decide +kernel)


end

end QubitSettings.Seven.Census.Deletion.Ten.Joint903
