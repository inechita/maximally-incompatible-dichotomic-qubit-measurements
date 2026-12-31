import QubitMeasurements.Seven.TenA10PlainTree1798Part00
import QubitMeasurements.Seven.TenA10FastCuts1798Part03

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem pooled1798A_0 : Proves book1798 ![22,1,13,31,28,7,8,9,29,11] :=
  node1798A_3

theorem pooled1798A_1 : Proves book1798 ![22,1,44,31,29,7,8,9,10,11] :=
  node1798A_4

theorem pooled1798A_2 : Proves book1798 ![44,1,13,31,29,7,8,9,10,11] :=
  node1798A_5

theorem pooled1798A_3 : Proves book1798 ![22,1,13,31,29,7,8,9,10,11] :=
  node1798A_6

theorem pooled1798A_4 : Proves book1798 ![22,1,13,31,28,7,8,9,10,11] :=
  node1798A_7

theorem pooled1798A_5 : Proves book1798 ![31,1,13,3,28,7,8,9,10,11] :=
  node1798A_2

theorem pooled1798A_6 : Proves book1798 ![22,1,13,3,28,7,8,9,10,11] :=
  node1798A_8

theorem pooled1798A_7 : Proves book1798 ![28,1,13,3,5,7,8,9,10,11] :=
  node1798A_1

theorem pooled1798A_8 : Proves book1798 ![22,1,13,3,5,7,8,9,10,11] :=
  node1798A_9

theorem pooled1798A_9 : Proves book1798 ![0,1,22,3,5,7,8,9,10,11] :=
  node1798A_0

theorem pooled1798A_10 : Proves book1798 ![0,1,13,3,5,7,8,9,10,11] :=
  node1798A_10

theorem pooled1798A_11 : Proves book1798 ![22,1,12,13,28,7,8,9,29,11] :=
  node1798A_20

theorem pooled1798A_12 : Proves book1798 ![22,1,12,44,29,7,8,9,10,11] :=
  node1798A_21

theorem pooled1798A_13 : Proves book1798 ![44,1,12,13,29,7,8,9,10,11] :=
  node1798A_22

theorem pooled1798A_14 : Proves book1798 ![22,1,12,13,29,7,8,9,10,11] :=
  node1798A_23

theorem pooled1798A_15 : Proves book1798 ![22,1,12,13,28,7,8,9,10,11] :=
  node1798A_24

theorem pooled1798A_16 : Proves book1798 ![28,1,12,13,5,7,8,9,10,11] :=
  node1798A_19

theorem pooled1798A_17 : Proves book1798 ![22,1,12,13,5,7,8,9,10,11] :=
  node1798A_25

theorem pooled1798A_18 : Proves book1798 ![0,1,12,22,5,7,8,9,10,11] :=
  node1798A_18

theorem pooled1798A_19 : Proves book1798 ![0,1,12,13,5,7,8,9,10,11] :=
  node1798A_26

theorem pooled1798A_20 : Proves book1798 ![22,1,43,44,12,7,8,9,10,11] :=
  node1798A_13

theorem pooled1798A_21 : Proves book1798 ![44,1,43,13,12,7,8,9,10,11] :=
  node1798A_14

theorem pooled1798A_22 : Proves book1798 ![22,1,43,13,12,7,8,9,10,11] :=
  node1798A_15

theorem pooled1798A_23 : Proves book1798 ![43,1,2,13,12,7,8,9,10,11] :=
  node1798A_12

theorem pooled1798A_24 : Proves book1798 ![22,1,2,13,12,7,8,9,10,11] :=
  node1798A_16

theorem pooled1798A_25 : Proves book1798 ![0,1,2,22,12,7,8,9,10,11] :=
  node1798A_11

theorem pooled1798A_26 : Proves book1798 ![0,1,2,13,12,7,8,9,10,11] :=
  node1798A_17

theorem pooled1798A_27 : Proves book1798 ![0,1,2,13,5,7,8,9,10,11] :=
  node1798A_27

theorem pooled1798A_28 : Proves book1798 ![0,1,2,3,5,7,8,9,10,11] :=
  node1798A_28

theorem pooledFace1798A : Bounded source1798 (((Finset.univ : Finset (Fin 12)).erase 4).erase 6) :=
  from_selector (![0,1,2,3,0,4,0,5,6,7,8,9] : Fin 12 → Fin 10)
    (by decide +kernel) (by decide +kernel) payable1798 pooled1798A_28

theorem pooled1798B_30 : Proves book1798 ![22,13,31,38,32,33,8,9,10,11] :=
  thin safe1798_61 ![9,8,11,14,12,13,4,5,6,7] (by decide +kernel)

theorem pooled1798B_31 : Proves book1798 ![22,13,31,38,33,7,8,9,39,11] :=
  thin safe1798_32 ![14,8,17,23,19,3,4,5,24,6] (by decide +kernel)

theorem pooled1798B_32 : Proves book1798 ![22,13,31,39,33,7,8,9,34,11] :=
  thin safe1798_32 ![14,8,17,24,19,3,4,5,20,6] (by decide +kernel)

theorem pooled1798B_33 : Proves book1798 ![22,13,31,39,49,7,8,9,40,35] :=
  thin safe1798_32 ![14,8,17,24,27,3,4,5,25,21] (by decide +kernel)

theorem pooled1798B_34 : Proves book1798 ![22,13,31,40,49,7,8,36,10,35] :=
  thin safe1798_52 ![7,6,13,17,20,1,2,16,3,15] (by decide +kernel)

theorem pooled1798B_35 : Proves book1798 ![22,13,31,40,49,7,8,9,10,36] :=
  thin safe1798_109 ![5,4,6,8,10,0,1,2,3,7] (by decide +kernel)

theorem pooled1798B_36 : Proves book1798 ![22,13,31,40,49,7,8,9,10,35] :=
  by_pair 7 9 pair1798_16 pooled1798B_34 pooled1798B_35 (by decide +kernel)

theorem pooled1798B_37 : Proves book1798 ![22,13,31,39,49,7,8,9,10,35] :=
  by_pair 8 3 pair1798_15 pooled1798B_33 pooled1798B_36 (by decide +kernel)

theorem pooled1798B_38 : Proves book1798 ![22,13,31,49,34,7,8,36,10,35] :=
  thin safe1798_52 ![7,6,13,20,14,1,2,16,3,15] (by decide +kernel)

theorem pooled1798B_39 : Proves book1798 ![22,45,31,49,34,7,8,9,10,36] :=
  thin safe1798_111 ![4,8,5,9,6,0,1,2,3,7] (by decide +kernel)

theorem pooled1798B_40 : Proves book1798 ![22,13,31,49,45,7,8,9,10,36] :=
  thin safe1798_109 ![5,4,6,10,9,0,1,2,3,7] (by decide +kernel)

theorem pooled1798B_41 : Proves book1798 ![22,13,31,49,34,7,8,9,10,36] :=
  by_pair 1 4 pair1798_17 pooled1798B_39 pooled1798B_40 (by decide +kernel)

theorem pooled1798B_42 : Proves book1798 ![22,13,31,49,34,7,8,9,10,35] :=
  by_pair 7 9 pair1798_16 pooled1798B_38 pooled1798B_41 (by decide +kernel)

theorem pooled1798B_43 : Proves book1798 ![22,13,31,39,34,7,8,9,10,35] :=
  by_pair 4 3 pair1798_14 pooled1798B_37 pooled1798B_42 (by decide +kernel)

theorem pooled1798B_44 : Proves book1798 ![22,13,31,39,35,7,8,9,40,11] :=
  thin safe1798_32 ![14,8,17,24,21,3,4,5,25,6] (by decide +kernel)

theorem pooled1798B_45 : Proves book1798 ![22,13,31,40,35,7,8,36,10,11] :=
  thin safe1798_52 ![7,6,13,17,15,1,2,16,3,4] (by decide +kernel)

theorem pooled1798B_46 : Proves book1798 ![22,44,31,40,36,7,8,9,10,11] :=
  thin safe1798_102 ![6,12,9,11,10,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_47 : Proves book1798 ![44,13,31,40,36,7,8,9,10,11] :=
  thin safe1798_103 ![14,7,11,13,12,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_48 : Proves book1798 ![22,13,31,40,36,7,8,9,10,11] :=
  by_pair 1 0 pair1798_5 pooled1798B_46 pooled1798B_47 (by decide +kernel)

theorem pooled1798B_49 : Proves book1798 ![22,13,31,40,35,7,8,9,10,11] :=
  by_pair 7 4 pair1798_16 pooled1798B_45 pooled1798B_48 (by decide +kernel)

theorem pooled1798B_50 : Proves book1798 ![22,13,31,39,35,7,8,9,10,11] :=
  by_pair 8 3 pair1798_15 pooled1798B_44 pooled1798B_49 (by decide +kernel)

theorem pooled1798B_51 : Proves book1798 ![22,13,31,39,34,7,8,9,10,11] :=
  by_pair 9 4 pair1798_13 pooled1798B_43 pooled1798B_50 (by decide +kernel)

theorem pooled1798B_52 : Proves book1798 ![22,13,31,39,33,7,8,9,10,11] :=
  by_pair 8 4 pair1798_12 pooled1798B_32 pooled1798B_51 (by decide +kernel)

theorem pooled1798B_53 : Proves book1798 ![22,13,31,38,33,7,8,9,10,11] :=
  by_pair 8 3 pair1798_11 pooled1798B_31 pooled1798B_52 (by decide +kernel)

theorem pooled1798B_54 : Proves book1798 ![22,13,31,38,32,7,8,9,10,11] :=
  by_pair 5 4 pair1798_10 pooled1798B_30 pooled1798B_53 (by decide +kernel)

theorem pooled1798B_55 : Proves book1798 ![22,13,31,5,38,7,8,9,39,11] :=
  thin safe1798_32 ![14,8,17,1,23,3,4,5,24,6] (by decide +kernel)

theorem pooled1798B_56 : Proves book1798 ![22,13,31,28,39,7,8,9,40,11] :=
  thin safe1798_32 ![14,8,17,15,24,3,4,5,25,6] (by decide +kernel)

theorem pooled1798B_57 : Proves book1798 ![22,44,31,28,40,7,8,9,10,11] :=
  thin safe1798_102 ![6,12,9,7,11,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_58 : Proves book1798 ![44,13,31,28,40,7,8,9,10,11] :=
  thin safe1798_103 ![14,7,11,9,13,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_59 : Proves book1798 ![22,13,31,28,40,7,8,9,10,11] :=
  by_pair 1 0 pair1798_5 pooled1798B_57 pooled1798B_58 (by decide +kernel)

theorem pooled1798B_60 : Proves book1798 ![22,13,31,28,39,7,8,9,10,11] :=
  by_pair 8 4 pair1798_15 pooled1798B_56 pooled1798B_59 (by decide +kernel)

theorem pooled1798B_61 : Proves book1798 ![28,13,31,5,39,7,8,9,29,11] :=
  thin safe1798_32 ![15,8,17,1,24,3,4,5,16,6] (by decide +kernel)

theorem pooled1798B_62 : Proves book1798 ![29,13,31,5,39,7,8,9,40,11] :=
  thin safe1798_32 ![16,8,17,1,24,3,4,5,25,6] (by decide +kernel)

theorem pooled1798B_63 : Proves book1798 ![29,13,31,5,40,7,8,9,10,11] :=
  thin safe1798_1 ![11,9,12,2,13,3,4,5,6,7] (by decide +kernel)

theorem pooled1798B_64 : Proves book1798 ![29,13,31,5,39,7,8,9,10,11] :=
  by_pair 8 4 pair1798_15 pooled1798B_62 pooled1798B_63 (by decide +kernel)

theorem pooled1798B_65 : Proves book1798 ![28,13,31,5,39,7,8,9,10,11] :=
  by_pair 8 0 pair1798_4 pooled1798B_61 pooled1798B_64 (by decide +kernel)

theorem pooled1798B_66 : Proves book1798 ![22,13,31,5,39,7,8,9,10,11] :=
  by_pair 3 0 pair1798_2 pooled1798B_60 pooled1798B_65 (by decide +kernel)

theorem pooled1798B_67 : Proves book1798 ![22,13,31,5,38,7,8,9,10,11] :=
  by_pair 8 4 pair1798_11 pooled1798B_55 pooled1798B_66 (by decide +kernel)

theorem pooled1798B_68 : Proves book1798 ![22,13,31,5,32,7,8,9,10,11] :=
  by_pair 3 4 pair1798_9 pooled1798B_54 pooled1798B_67 (by decide +kernel)

theorem pooled1798B_69 : Proves book1798 ![22,13,32,28,6,7,8,9,29,11] :=
  thin safe1798_32 ![14,8,18,15,2,3,4,5,16,6] (by decide +kernel)

theorem pooled1798B_70 : Proves book1798 ![22,13,32,29,6,33,8,9,10,11] :=
  thin safe1798_61 ![9,8,12,10,3,13,4,5,6,7] (by decide +kernel)

theorem pooled1798B_71 : Proves book1798 ![22,13,33,29,6,7,8,9,34,11] :=
  thin safe1798_32 ![14,8,19,16,2,3,4,5,20,6] (by decide +kernel)

theorem pooled1798B_72 : Proves book1798 ![22,13,34,29,23,24,8,9,10,11] :=
  thin safe1798_21 ![13,7,19,17,14,15,2,3,4,5] (by decide +kernel)

theorem pooled1798B_73 : Proves book1798 ![22,13,34,29,24,7,8,36,10,35] :=
  thin safe1798_52 ![7,6,14,12,8,1,2,16,3,15] (by decide +kernel)

theorem pooled1798B_74 : Proves book1798 ![22,45,34,29,24,7,8,9,10,36] :=
  thin safe1798_162 ![4,9,7,6,5,0,1,2,3,8] (by decide +kernel)

theorem pooled1798B_75 : Proves book1798 ![22,13,45,29,24,7,8,9,10,36] :=
  thin safe1798_163 ![5,4,9,7,6,0,1,2,3,8] (by decide +kernel)

theorem pooled1798B_76 : Proves book1798 ![22,13,34,29,24,7,8,9,10,36] :=
  by_pair 1 2 pair1798_17 pooled1798B_74 pooled1798B_75 (by decide +kernel)

theorem pooled1798B_77 : Proves book1798 ![22,13,34,29,24,7,8,9,10,35] :=
  by_pair 7 9 pair1798_16 pooled1798B_73 pooled1798B_76 (by decide +kernel)

theorem pooled1798B_78 : Proves book1798 ![22,13,35,29,24,7,8,9,25,11] :=
  thin safe1798_41 ![7,6,12,10,8,1,2,3,9,4] (by decide +kernel)

theorem pooled1798B_79 : Proves book1798 ![22,13,35,29,25,7,8,36,10,26] :=
  thin safe1798_52 ![7,6,15,12,9,1,2,16,3,10] (by decide +kernel)

theorem pooled1798B_80 : Proves book1798 ![22,13,36,29,25,7,8,9,10,26] :=
  thin safe1798_25 ![7,6,11,10,8,1,2,3,4,9] (by decide +kernel)

theorem pooled1798B_81 : Proves book1798 ![22,13,35,29,25,7,8,9,10,26] :=
  by_pair 7 2 pair1798_16 pooled1798B_79 pooled1798B_80 (by decide +kernel)

theorem pooled1798B_82 : Proves book1798 ![22,13,35,29,26,7,8,27,10,11] :=
  thin safe1798_52 ![7,6,15,12,10,1,2,11,3,4] (by decide +kernel)

theorem pooled1798B_83 : Proves book1798 ![22,13,35,29,27,7,8,36,10,11] :=
  thin safe1798_52 ![7,6,15,12,11,1,2,16,3,4] (by decide +kernel)

theorem pooled1798B_84 : Proves book1798 ![22,44,36,29,27,7,8,9,10,11] :=
  thin safe1798_8 ![7,12,10,9,8,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_85 : Proves book1798 ![44,13,36,29,27,7,8,9,10,11] :=
  thin safe1798_103 ![14,7,12,10,8,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_86 : Proves book1798 ![22,13,36,29,27,7,8,9,10,11] :=
  by_pair 1 0 pair1798_5 pooled1798B_84 pooled1798B_85 (by decide +kernel)

theorem pooled1798B_87 : Proves book1798 ![22,13,35,29,27,7,8,9,10,11] :=
  by_pair 7 2 pair1798_16 pooled1798B_83 pooled1798B_86 (by decide +kernel)

theorem pooled1798B_88 : Proves book1798 ![22,13,35,29,26,7,8,9,10,11] :=
  by_pair 7 4 pair1798_22 pooled1798B_82 pooled1798B_87 (by decide +kernel)

theorem pooled1798B_89 : Proves book1798 ![22,13,35,29,25,7,8,9,10,11] :=
  by_pair 9 4 pair1798_21 pooled1798B_81 pooled1798B_88 (by decide +kernel)

theorem pooled1798B_90 : Proves book1798 ![22,13,35,29,24,7,8,9,10,11] :=
  by_pair 8 4 pair1798_20 pooled1798B_78 pooled1798B_89 (by decide +kernel)

theorem pooled1798B_91 : Proves book1798 ![22,13,34,29,24,7,8,9,10,11] :=
  by_pair 9 2 pair1798_13 pooled1798B_77 pooled1798B_90 (by decide +kernel)

theorem pooled1798B_92 : Proves book1798 ![22,13,34,29,23,7,8,9,10,11] :=
  by_pair 5 4 pair1798_19 pooled1798B_72 pooled1798B_91 (by decide +kernel)

theorem pooled1798B_93 : Proves book1798 ![23,13,34,29,6,24,8,9,10,11] :=
  thin safe1798_21 ![14,7,19,17,1,15,2,3,4,5] (by decide +kernel)

theorem pooled1798B_94 : Proves book1798 ![24,45,34,47,6,7,8,9,10,35] :=
  thin safe1798_79 ![9,16,12,18,0,1,2,3,4,13] (by decide +kernel)

theorem pooled1798B_95 : Proves book1798 ![24,13,45,47,48,7,8,9,10,35] :=
  thin safe1798_156 ![5,4,11,12,13,0,1,2,3,10] (by decide +kernel)

theorem pooled1798B_96 : Proves book1798 ![24,13,45,48,6,7,8,36,10,35] :=
  thin safe1798_95 ![6,4,13,14,0,1,2,9,3,8] (by decide +kernel)

theorem pooled1798B_97 : Proves book1798 ![24,13,45,48,6,7,8,9,10,36] :=
  thin safe1798_155 ![6,5,8,9,0,1,2,3,4,7] (by decide +kernel)

theorem pooled1798B_98 : Proves book1798 ![24,13,45,48,6,7,8,9,10,35] :=
  by_pair 7 9 pair1798_16 pooled1798B_96 pooled1798B_97 (by decide +kernel)

theorem pooled1798B_99 : Proves book1798 ![24,13,45,47,6,7,8,9,10,35] :=
  by_pair 4 3 pair1798_24 pooled1798B_95 pooled1798B_98 (by decide +kernel)

theorem pooled1798B_100 : Proves book1798 ![24,13,34,47,6,7,8,9,10,35] :=
  by_pair 1 2 pair1798_17 pooled1798B_94 pooled1798B_99 (by decide +kernel)

theorem pooled1798B_101 : Proves book1798 ![24,13,47,29,30,7,8,9,10,35] :=
  thin safe1798_156 ![5,4,12,8,9,0,1,2,3,10] (by decide +kernel)

theorem pooled1798B_102 : Proves book1798 ![24,13,47,30,48,7,8,9,10,35] :=
  thin safe1798_156 ![5,4,12,9,13,0,1,2,3,10] (by decide +kernel)

theorem pooled1798B_103 : Proves book1798 ![24,13,48,30,6,7,8,36,10,35] :=
  thin safe1798_95 ![6,4,14,7,0,1,2,9,3,8] (by decide +kernel)

theorem pooled1798B_104 : Proves book1798 ![24,13,48,30,6,7,8,9,10,36] :=
  thin safe1798_159 ![6,5,9,7,0,1,2,3,4,8] (by decide +kernel)

theorem pooled1798B_105 : Proves book1798 ![24,13,48,30,6,7,8,9,10,35] :=
  by_pair 7 9 pair1798_16 pooled1798B_103 pooled1798B_104 (by decide +kernel)

theorem pooled1798B_106 : Proves book1798 ![24,13,47,30,6,7,8,9,10,35] :=
  by_pair 4 2 pair1798_24 pooled1798B_102 pooled1798B_105 (by decide +kernel)

theorem pooled1798B_107 : Proves book1798 ![24,13,47,29,6,7,8,9,10,35] :=
  by_pair 4 3 pair1798_25 pooled1798B_101 pooled1798B_106 (by decide +kernel)

theorem pooled1798B_108 : Proves book1798 ![24,13,34,29,6,7,8,9,10,35] :=
  by_pair 3 2 pair1798_23 pooled1798B_100 pooled1798B_107 (by decide +kernel)

theorem pooled1798B_109 : Proves book1798 ![24,13,35,29,30,7,8,9,25,11] :=
  thin safe1798_41 ![8,6,12,10,11,1,2,3,9,4] (by decide +kernel)

theorem pooled1798B_110 : Proves book1798 ![25,13,35,29,30,7,8,9,10,26] :=
  thin safe1798_156 ![6,4,10,8,9,0,1,2,3,7] (by decide +kernel)

theorem pooled1798B_111 : Proves book1798 ![26,13,35,29,30,7,8,9,10,11] :=
  thin safe1798_38 ![10,7,13,11,12,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_112 : Proves book1798 ![25,13,35,29,30,7,8,9,10,11] :=
  by_pair 9 0 pair1798_21 pooled1798B_110 pooled1798B_111 (by decide +kernel)

theorem pooled1798B_113 : Proves book1798 ![24,13,35,29,30,7,8,9,10,11] :=
  by_pair 8 0 pair1798_20 pooled1798B_109 pooled1798B_112 (by decide +kernel)

theorem pooled1798B_114 : Proves book1798 ![24,13,35,30,6,7,8,9,25,11] :=
  thin safe1798_41 ![8,6,12,11,0,1,2,3,9,4] (by decide +kernel)

theorem pooled1798B_115 : Proves book1798 ![25,13,35,30,6,7,8,9,10,26] :=
  thin safe1798_148 ![9,6,12,11,0,1,2,3,4,10] (by decide +kernel)

theorem pooled1798B_116 : Proves book1798 ![26,13,35,30,14,15,8,9,10,11] :=
  thin safe1798_21 ![16,7,20,18,8,9,2,3,4,5] (by decide +kernel)

theorem pooled1798B_117 : Proves book1798 ![26,13,35,30,15,7,8,9,10,11] :=
  thin safe1798_38 ![10,7,13,12,8,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_118 : Proves book1798 ![26,13,35,30,14,7,8,9,10,11] :=
  by_pair 5 4 pair1798_27 pooled1798B_116 pooled1798B_117 (by decide +kernel)

theorem pooled1798B_119 : Proves book1798 ![26,14,35,30,6,7,8,9,10,11] :=
  thin safe1798_79 ![10,6,13,11,0,1,2,3,4,5] (by decide +kernel)

theorem pooled1798B_120 : Proves book1798 ![26,13,35,30,6,7,8,9,10,11] :=
  by_pair 4 1 pair1798_26 pooled1798B_118 pooled1798B_119 (by decide +kernel)

theorem pooled1798B_121 : Proves book1798 ![25,13,35,30,6,7,8,9,10,11] :=
  by_pair 9 0 pair1798_21 pooled1798B_115 pooled1798B_120 (by decide +kernel)

theorem pooled1798B_122 : Proves book1798 ![24,13,35,30,6,7,8,9,10,11] :=
  by_pair 8 0 pair1798_20 pooled1798B_114 pooled1798B_121 (by decide +kernel)

theorem pooled1798B_123 : Proves book1798 ![24,13,35,29,6,7,8,9,10,11] :=
  by_pair 4 3 pair1798_25 pooled1798B_113 pooled1798B_122 (by decide +kernel)

theorem pooled1798B_124 : Proves book1798 ![24,13,34,29,6,7,8,9,10,11] :=
  by_pair 9 2 pair1798_13 pooled1798B_108 pooled1798B_123 (by decide +kernel)

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
