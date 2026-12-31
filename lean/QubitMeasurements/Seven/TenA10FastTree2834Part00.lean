import QubitMeasurements.Seven.TenA10FastCuts2834Part04

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem node2834A_0 : Proves book2834 ![24,1,2,12,15,5,6,14,9,10,11] :=
  thin safe2834_3 ![11,0,1,8,10,2,3,9,5,6,7] (by decide +kernel)

theorem node2834A_1 : Proves book2834 ![0,1,28,12,15,5,6,24,9,10,11] :=
  thin safe2834_4 ![0,1,18,9,10,3,4,14,6,7,8] (by decide +kernel)

theorem node2834A_2 : Proves book2834 ![0,1,2,12,15,5,6,28,9,10,11] :=
  thin safe2834_5 ![0,1,2,8,9,3,4,10,5,6,7] (by decide +kernel)

theorem node2834A_3 : Proves book2834 ![0,1,2,12,15,5,6,24,9,10,11] :=
  by_pair 2 7 pair2834_4 node2834A_1 node2834A_2 (by decide +kernel)

theorem node2834A_4 : Proves book2834 ![0,1,2,12,15,5,6,14,9,10,11] :=
  by_pair 0 7 pair2834_3 node2834A_0 node2834A_3 (by decide +kernel)

theorem node2834A_5 : Proves book2834 ![24,1,2,14,15,5,6,7,9,10,11] :=
  thin safe2834_3 ![11,0,1,9,10,2,3,4,5,6,7] (by decide +kernel)

theorem node2834A_6 : Proves book2834 ![0,1,2,24,15,5,6,7,9,10,11] :=
  thin safe2834_2 ![0,1,2,11,10,4,5,6,7,8,9] (by decide +kernel)

theorem node2834A_7 : Proves book2834 ![0,1,2,14,15,5,6,7,9,10,11] :=
  by_pair 0 3 pair2834_3 node2834A_5 node2834A_6 (by decide +kernel)

theorem node2834A_8 : Proves book2834 ![0,1,2,12,15,5,6,7,9,10,11] :=
  by_pair 7 3 pair2834_2 node2834A_4 node2834A_7 (by decide +kernel)

theorem node2834A_9 : Proves book2834 ![0,1,2,15,4,5,6,7,9,10,11] :=
  thin safe2834_2 ![0,1,2,10,3,4,5,6,7,8,9] (by decide +kernel)

theorem node2834A_10 : Proves book2834 ![0,1,2,12,4,5,6,7,9,10,11] :=
  by_pair 4 3 pair2834_1 node2834A_8 node2834A_9 (by decide +kernel)

theorem node2834A_11 : Proves book2834 ![27,1,2,17,20,5,6,21,12,10,11] :=
  thin safe2834_80 ![14,0,1,9,11,3,4,12,8,6,7] (by decide +kernel)

theorem node2834A_12 : Proves book2834 ![0,1,33,17,20,5,6,27,12,10,11] :=
  thin safe2834_93 ![0,1,14,8,9,3,4,11,7,5,6] (by decide +kernel)

theorem node2834A_13 : Proves book2834 ![0,42,2,17,20,35,6,33,12,36,11] :=
  thin safe2834_89 ![0,21,1,7,8,16,4,14,6,17,5] (by decide +kernel)

theorem node2834A_14 : Proves book2834 ![0,42,2,17,20,36,6,33,38,10,11] :=
  thin safe2834_74 ![0,10,1,5,6,8,2,7,9,3,4] (by decide +kernel)

theorem node2834A_15 : Proves book2834 ![0,42,2,17,20,36,6,38,12,10,11] :=
  thin safe2834_75 ![0,10,1,6,7,8,2,9,5,3,4] (by decide +kernel)

theorem node2834A_16 : Proves book2834 ![0,42,2,17,20,36,6,33,12,10,11] :=
  by_pair 8 7 pair2834_13 node2834A_14 node2834A_15 (by decide +kernel)

theorem node2834A_17 : Proves book2834 ![0,42,2,17,20,35,6,33,12,10,11] :=
  by_pair 9 5 pair2834_12 node2834A_13 node2834A_16 (by decide +kernel)

theorem node2834A_18 : Proves book2834 ![0,42,2,17,20,5,6,35,12,36,11] :=
  thin safe2834_89 ![0,21,1,7,8,3,4,16,6,17,5] (by decide +kernel)

theorem node2834A_19 : Proves book2834 ![0,42,2,17,20,5,6,36,22,10,11] :=
  thin safe2834_71 ![0,13,2,7,8,3,4,11,9,5,6] (by decide +kernel)

theorem node2834A_20 : Proves book2834 ![0,42,2,22,20,5,6,36,12,10,11] :=
  thin safe2834_72 ![0,11,2,9,8,3,4,10,7,5,6] (by decide +kernel)

theorem node2834A_21 : Proves book2834 ![0,42,2,17,20,5,6,36,12,10,11] :=
  by_pair 8 3 pair2834_14 node2834A_19 node2834A_20 (by decide +kernel)

theorem node2834A_22 : Proves book2834 ![0,42,2,17,20,5,6,35,12,10,11] :=
  by_pair 9 7 pair2834_12 node2834A_18 node2834A_21 (by decide +kernel)

theorem node2834A_23 : Proves book2834 ![0,42,2,17,20,5,6,33,12,10,11] :=
  by_pair 5 7 pair2834_11 node2834A_17 node2834A_22 (by decide +kernel)

theorem node2834A_24 : Proves book2834 ![0,1,2,17,20,5,6,42,22,10,11] :=
  thin safe2834_71 ![0,1,2,7,8,3,4,13,9,5,6] (by decide +kernel)

theorem node2834A_25 : Proves book2834 ![0,1,2,22,20,5,6,42,12,10,11] :=
  thin safe2834_72 ![0,1,2,9,8,3,4,11,7,5,6] (by decide +kernel)

theorem node2834A_26 : Proves book2834 ![0,1,2,17,20,5,6,42,12,10,11] :=
  by_pair 8 3 pair2834_14 node2834A_24 node2834A_25 (by decide +kernel)

theorem node2834A_27 : Proves book2834 ![0,1,2,17,20,5,6,33,12,10,11] :=
  by_pair 1 7 pair2834_10 node2834A_23 node2834A_26 (by decide +kernel)

theorem node2834A_28 : Proves book2834 ![0,1,2,17,20,5,6,27,12,10,11] :=
  by_pair 2 7 pair2834_9 node2834A_12 node2834A_27 (by decide +kernel)

theorem node2834A_29 : Proves book2834 ![0,1,2,17,20,5,6,21,12,10,11] :=
  by_pair 0 7 pair2834_8 node2834A_11 node2834A_28 (by decide +kernel)

theorem node2834A_30 : Proves book2834 ![25,1,2,17,21,5,6,19,12,10,11] :=
  thin safe2834_80 ![13,0,1,9,12,3,4,10,8,6,7] (by decide +kernel)

theorem node2834A_31 : Proves book2834 ![27,1,2,17,21,5,6,25,12,10,11] :=
  thin safe2834_80 ![14,0,1,9,12,3,4,13,8,6,7] (by decide +kernel)

theorem node2834A_32 : Proves book2834 ![0,1,33,17,27,5,6,25,12,10,11] :=
  thin safe2834_93 ![0,1,14,8,11,3,4,10,7,5,6] (by decide +kernel)

theorem node2834A_33 : Proves book2834 ![0,42,2,17,33,35,6,25,12,36,11] :=
  thin safe2834_89 ![0,21,1,7,14,16,4,9,6,17,5] (by decide +kernel)

theorem node2834A_34 : Proves book2834 ![0,42,2,17,33,36,6,25,38,10,11] :=
  thin safe2834_83 ![0,10,1,5,7,8,2,6,9,3,4] (by decide +kernel)

theorem node2834A_35 : Proves book2834 ![0,42,2,17,38,36,6,25,12,43,11] :=
  thin safe2834_89 ![0,21,1,7,18,17,4,9,6,22,5] (by decide +kernel)

theorem node2834A_36 : Proves book2834 ![0,43,2,17,38,36,6,25,12,10,11] :=
  thin safe2834_85 ![0,10,1,6,9,8,2,7,5,3,4] (by decide +kernel)

theorem node2834A_37 : Proves book2834 ![0,42,2,17,38,36,6,25,12,10,11] :=
  by_pair 9 1 pair2834_17 node2834A_35 node2834A_36 (by decide +kernel)

theorem node2834A_38 : Proves book2834 ![0,42,2,17,33,36,6,25,12,10,11] :=
  by_pair 8 4 pair2834_13 node2834A_34 node2834A_37 (by decide +kernel)

theorem node2834A_39 : Proves book2834 ![0,42,2,17,33,35,6,25,12,10,11] :=
  by_pair 9 5 pair2834_12 node2834A_33 node2834A_38 (by decide +kernel)

theorem node2834A_40 : Proves book2834 ![0,42,29,17,35,5,6,25,12,10,11] :=
  thin safe2834_93 ![0,17,12,8,15,3,4,10,7,5,6] (by decide +kernel)

theorem node2834A_41 : Proves book2834 ![0,42,2,17,35,31,6,29,12,36,11] :=
  thin safe2834_89 ![0,21,1,7,16,12,4,10,6,17,5] (by decide +kernel)

theorem node2834A_42 : Proves book2834 ![0,42,2,17,36,31,6,29,12,10,11] :=
  thin safe2834_88 ![0,12,1,7,10,9,2,8,6,4,5] (by decide +kernel)

theorem node2834A_43 : Proves book2834 ![0,42,2,17,35,31,6,29,12,10,11] :=
  by_pair 9 4 pair2834_12 node2834A_41 node2834A_42 (by decide +kernel)

theorem node2834A_44 : Proves book2834 ![0,42,2,17,35,5,6,31,12,32,11] :=
  thin safe2834_89 ![0,21,1,7,16,3,4,12,6,13,5] (by decide +kernel)

theorem node2834A_45 : Proves book2834 ![0,42,2,17,35,5,6,32,12,36,11] :=
  thin safe2834_89 ![0,21,1,7,16,3,4,13,6,17,5] (by decide +kernel)

theorem node2834A_46 : Proves book2834 ![0,42,2,17,36,5,6,32,22,10,11] :=
  thin safe2834_71 ![0,13,2,7,11,3,4,10,9,5,6] (by decide +kernel)

theorem node2834A_47 : Proves book2834 ![0,42,2,22,36,5,6,32,12,10,11] :=
  thin safe2834_161 ![0,13,2,9,11,3,4,10,7,5,6] (by decide +kernel)

theorem node2834A_48 : Proves book2834 ![0,42,2,17,36,5,6,32,12,10,11] :=
  by_pair 8 3 pair2834_14 node2834A_46 node2834A_47 (by decide +kernel)

theorem node2834A_49 : Proves book2834 ![0,42,2,17,35,5,6,32,12,10,11] :=
  by_pair 9 4 pair2834_12 node2834A_45 node2834A_48 (by decide +kernel)

theorem node2834A_50 : Proves book2834 ![0,42,2,17,35,5,6,31,12,10,11] :=
  by_pair 9 7 pair2834_20 node2834A_44 node2834A_49 (by decide +kernel)

theorem node2834A_51 : Proves book2834 ![0,42,2,17,35,5,6,29,12,10,11] :=
  by_pair 5 7 pair2834_19 node2834A_43 node2834A_50 (by decide +kernel)

theorem node2834A_52 : Proves book2834 ![0,42,2,17,35,5,6,25,12,10,11] :=
  by_pair 2 7 pair2834_18 node2834A_40 node2834A_51 (by decide +kernel)

theorem node2834A_53 : Proves book2834 ![0,42,2,17,33,5,6,25,12,10,11] :=
  by_pair 5 4 pair2834_11 node2834A_39 node2834A_52 (by decide +kernel)

theorem node2834A_54 : Proves book2834 ![0,1,29,17,42,5,6,25,12,10,11] :=
  thin safe2834_93 ![0,1,12,8,17,3,4,10,7,5,6] (by decide +kernel)

theorem node2834A_55 : Proves book2834 ![0,40,2,17,42,31,6,29,12,10,11] :=
  thin safe2834_88 ![0,11,1,7,12,9,2,8,6,4,5] (by decide +kernel)

theorem node2834A_56 : Proves book2834 ![0,40,2,17,42,5,6,31,12,32,11] :=
  thin safe2834_89 ![0,19,1,7,21,3,4,12,6,13,5] (by decide +kernel)

theorem node2834A_57 : Proves book2834 ![0,40,2,17,42,5,6,32,22,10,11] :=
  thin safe2834_71 ![0,12,2,7,13,3,4,10,9,5,6] (by decide +kernel)

theorem node2834A_58 : Proves book2834 ![0,40,2,22,42,5,6,32,12,10,11] :=
  thin safe2834_161 ![0,12,2,9,13,3,4,10,7,5,6] (by decide +kernel)

theorem node2834A_59 : Proves book2834 ![0,40,2,17,42,5,6,32,12,10,11] :=
  by_pair 8 3 pair2834_14 node2834A_57 node2834A_58 (by decide +kernel)

theorem node2834A_60 : Proves book2834 ![0,40,2,17,42,5,6,31,12,10,11] :=
  by_pair 9 7 pair2834_20 node2834A_56 node2834A_59 (by decide +kernel)

theorem node2834A_61 : Proves book2834 ![0,40,2,17,42,5,6,29,12,10,11] :=
  by_pair 5 7 pair2834_19 node2834A_55 node2834A_60 (by decide +kernel)

theorem node2834A_62 : Proves book2834 ![0,1,2,17,42,5,6,40,22,10,11] :=
  thin safe2834_71 ![0,1,2,7,13,3,4,12,9,5,6] (by decide +kernel)

theorem node2834A_63 : Proves book2834 ![0,1,2,22,42,5,6,40,12,10,11] :=
  thin safe2834_161 ![0,1,2,9,13,3,4,12,7,5,6] (by decide +kernel)

theorem node2834A_64 : Proves book2834 ![0,1,2,17,42,5,6,40,12,10,11] :=
  by_pair 8 3 pair2834_14 node2834A_62 node2834A_63 (by decide +kernel)

theorem node2834A_65 : Proves book2834 ![0,1,2,17,42,5,6,29,12,10,11] :=
  by_pair 1 7 pair2834_21 node2834A_61 node2834A_64 (by decide +kernel)

theorem node2834A_66 : Proves book2834 ![0,1,2,17,42,5,6,25,12,10,11] :=
  by_pair 2 7 pair2834_18 node2834A_54 node2834A_65 (by decide +kernel)

theorem node2834A_67 : Proves book2834 ![0,1,2,17,33,5,6,25,12,10,11] :=
  by_pair 1 4 pair2834_10 node2834A_53 node2834A_66 (by decide +kernel)

theorem node2834A_68 : Proves book2834 ![0,1,2,17,27,5,6,25,12,10,11] :=
  by_pair 2 4 pair2834_9 node2834A_32 node2834A_67 (by decide +kernel)

theorem node2834A_69 : Proves book2834 ![0,1,2,17,21,5,6,25,12,10,11] :=
  by_pair 0 4 pair2834_8 node2834A_31 node2834A_68 (by decide +kernel)

theorem node2834A_70 : Proves book2834 ![0,1,2,17,21,5,6,19,12,10,11] :=
  by_pair 0 7 pair2834_16 node2834A_30 node2834A_69 (by decide +kernel)

theorem node2834A_71 : Proves book2834 ![25,1,2,19,21,5,6,7,12,10,11] :=
  thin safe2834_80 ![13,0,1,10,12,3,4,5,8,6,7] (by decide +kernel)

theorem node2834A_72 : Proves book2834 ![27,1,2,25,21,5,6,7,12,10,11] :=
  thin safe2834_80 ![14,0,1,13,12,3,4,5,8,6,7] (by decide +kernel)

theorem node2834A_73 : Proves book2834 ![0,1,33,25,27,5,6,7,12,10,11] :=
  thin safe2834_4 ![0,1,20,15,17,3,4,5,9,7,8] (by decide +kernel)

theorem node2834A_74 : Proves book2834 ![0,42,2,25,48,35,6,34,12,43,11] :=
  thin safe2834_89 ![0,21,1,9,25,16,4,15,6,22,5] (by decide +kernel)

theorem node2834A_75 : Proves book2834 ![0,43,2,25,48,35,6,34,12,36,11] :=
  thin safe2834_122 ![0,15,1,6,18,11,2,10,5,12,4] (by decide +kernel)

theorem node2834A_76 : Proves book2834 ![0,43,2,25,48,36,6,34,12,10,11] :=
  thin safe2834_122 ![0,15,1,6,18,12,2,10,5,3,4] (by decide +kernel)

theorem node2834A_77 : Proves book2834 ![0,43,2,25,48,35,6,34,12,10,11] :=
  by_pair 9 5 pair2834_12 node2834A_75 node2834A_76 (by decide +kernel)

theorem node2834A_78 : Proves book2834 ![0,42,2,25,48,35,6,34,12,10,11] :=
  by_pair 9 1 pair2834_17 node2834A_74 node2834A_77 (by decide +kernel)

theorem node2834A_79 : Proves book2834 ![0,48,2,25,33,35,6,34,38,10,11] :=
  thin safe2834_53 ![0,22,1,10,13,15,3,14,17,5,6] (by decide +kernel)

theorem node2834A_80 : Proves book2834 ![0,48,2,25,38,35,6,34,12,36,11] :=
  thin safe2834_122 ![0,18,1,6,13,11,2,10,5,12,4] (by decide +kernel)

theorem node2834A_81 : Proves book2834 ![0,48,2,25,38,36,6,34,12,10,11] :=
  thin safe2834_122 ![0,18,1,6,13,12,2,10,5,3,4] (by decide +kernel)

theorem node2834A_82 : Proves book2834 ![0,48,2,25,38,35,6,34,12,10,11] :=
  by_pair 9 5 pair2834_12 node2834A_80 node2834A_81 (by decide +kernel)

theorem node2834A_83 : Proves book2834 ![0,48,2,25,33,35,6,34,12,10,11] :=
  by_pair 8 4 pair2834_13 node2834A_79 node2834A_82 (by decide +kernel)

theorem node2834A_84 : Proves book2834 ![0,42,2,25,33,35,6,34,12,10,11] :=
  by_pair 4 1 pair2834_23 node2834A_78 node2834A_83 (by decide +kernel)

theorem node2834A_85 : Proves book2834 ![0,42,2,25,34,35,6,44,12,43,11] :=
  thin safe2834_89 ![0,21,1,9,15,16,4,23,6,22,5] (by decide +kernel)

theorem node2834A_86 : Proves book2834 ![0,43,2,25,34,35,6,44,12,10,11] :=
  thin safe2834_122 ![0,15,1,6,10,11,2,16,5,3,4] (by decide +kernel)

theorem node2834A_87 : Proves book2834 ![0,42,2,25,34,35,6,44,12,10,11] :=
  by_pair 9 1 pair2834_17 node2834A_85 node2834A_86 (by decide +kernel)

theorem node2834A_88 : Proves book2834 ![0,44,2,25,34,51,6,7,12,45,11] :=
  thin safe2834_25 ![0,12,1,7,8,16,2,3,5,13,4] (by decide +kernel)

theorem node2834A_89 : Proves book2834 ![0,45,2,25,34,51,6,7,12,10,11] :=
  thin safe2834_124 ![0,15,1,8,12,17,2,3,7,5,6] (by decide +kernel)

theorem node2834A_90 : Proves book2834 ![0,44,2,25,34,51,6,7,12,10,11] :=
  by_pair 9 1 pair2834_26 node2834A_88 node2834A_89 (by decide +kernel)

theorem node2834A_91 : Proves book2834 ![0,51,2,25,34,35,6,7,12,36,11] :=
  thin safe2834_25 ![0,16,1,7,8,9,2,3,5,10,4] (by decide +kernel)

theorem node2834A_92 : Proves book2834 ![0,51,2,25,34,36,6,7,12,10,11] :=
  thin safe2834_124 ![0,17,1,8,12,13,2,3,7,5,6] (by decide +kernel)

theorem node2834A_93 : Proves book2834 ![0,51,2,25,34,35,6,7,12,10,11] :=
  by_pair 9 5 pair2834_12 node2834A_91 node2834A_92 (by decide +kernel)

theorem node2834A_94 : Proves book2834 ![0,44,2,25,34,35,6,7,12,10,11] :=
  by_pair 5 1 pair2834_25 node2834A_90 node2834A_93 (by decide +kernel)

theorem node2834A_95 : Proves book2834 ![0,42,2,25,34,35,6,7,12,10,11] :=
  by_pair 7 1 pair2834_24 node2834A_87 node2834A_94 (by decide +kernel)

theorem node2834A_96 : Proves book2834 ![0,42,2,25,33,35,6,7,12,10,11] :=
  by_pair 7 4 pair2834_22 node2834A_84 node2834A_95 (by decide +kernel)

theorem node2834A_97 : Proves book2834 ![0,42,2,25,50,46,6,44,12,43,11] :=
  thin safe2834_89 ![0,21,1,9,26,24,4,23,6,22,5] (by decide +kernel)

theorem node2834A_98 : Proves book2834 ![0,43,2,25,50,46,6,44,12,10,11] :=
  thin safe2834_122 ![0,15,1,6,19,17,2,16,5,3,4] (by decide +kernel)

theorem node2834A_99 : Proves book2834 ![0,42,2,25,50,46,6,44,12,10,11] :=
  by_pair 9 1 pair2834_17 node2834A_97 node2834A_98 (by decide +kernel)

theorem node2834A_100 : Proves book2834 ![0,50,2,25,35,46,6,44,12,10,11] :=
  thin safe2834_122 ![0,19,1,6,11,17,2,16,5,3,4] (by decide +kernel)

theorem node2834A_101 : Proves book2834 ![0,42,2,25,35,46,6,44,12,10,11] :=
  by_pair 4 1 pair2834_28 node2834A_99 node2834A_100 (by decide +kernel)

theorem node2834A_102 : Proves book2834 ![0,44,2,25,51,46,6,7,12,45,11] :=
  thin safe2834_25 ![0,12,1,7,16,14,2,3,5,13,4] (by decide +kernel)

theorem node2834A_103 : Proves book2834 ![0,45,2,25,51,46,6,7,12,10,11] :=
  thin safe2834_124 ![0,15,1,8,17,16,2,3,7,5,6] (by decide +kernel)

theorem node2834A_104 : Proves book2834 ![0,44,2,25,51,46,6,7,12,10,11] :=
  by_pair 9 1 pair2834_26 node2834A_102 node2834A_103 (by decide +kernel)

theorem node2834A_105 : Proves book2834 ![0,51,2,25,35,46,6,7,12,36,11] :=
  thin safe2834_25 ![0,16,1,7,9,14,2,3,5,10,4] (by decide +kernel)

theorem node2834A_106 : Proves book2834 ![0,51,2,25,36,46,6,7,12,10,11] :=
  thin safe2834_124 ![0,17,1,8,13,16,2,3,7,5,6] (by decide +kernel)

theorem node2834A_107 : Proves book2834 ![0,51,2,25,35,46,6,7,12,10,11] :=
  by_pair 9 4 pair2834_12 node2834A_105 node2834A_106 (by decide +kernel)

theorem node2834A_108 : Proves book2834 ![0,44,2,25,35,46,6,7,12,10,11] :=
  by_pair 4 1 pair2834_25 node2834A_104 node2834A_107 (by decide +kernel)

theorem node2834A_109 : Proves book2834 ![0,42,2,25,35,46,6,7,12,10,11] :=
  by_pair 7 1 pair2834_24 node2834A_101 node2834A_108 (by decide +kernel)

theorem node2834A_110 : Proves book2834 ![0,46,29,25,35,5,6,7,12,10,11] :=
  thin safe2834_86 ![0,10,8,7,9,1,2,3,6,4,5] (by decide +kernel)

theorem node2834A_111 : Proves book2834 ![0,46,2,29,35,31,6,7,12,10,11] :=
  thin safe2834_111 ![0,10,1,7,9,8,2,3,6,4,5] (by decide +kernel)

theorem node2834A_112 : Proves book2834 ![24,46,2,31,35,5,6,14,12,10,11] :=
  thin safe2834_151 ![13,19,1,15,16,2,3,11,9,7,8] (by decide +kernel)

theorem node2834A_113 : Proves book2834 ![0,46,2,31,35,5,6,24,12,10,11] :=
  thin safe2834_114 ![0,10,1,8,9,2,3,7,6,4,5] (by decide +kernel)

theorem node2834A_114 : Proves book2834 ![0,46,2,31,35,5,6,14,12,10,11] :=
  by_pair 0 7 pair2834_3 node2834A_112 node2834A_113 (by decide +kernel)

theorem node2834A_115 : Proves book2834 ![0,46,2,31,35,5,6,7,14,10,11] :=
  thin safe2834_53 ![0,21,1,12,15,2,3,4,7,5,6] (by decide +kernel)

theorem node2834A_116 : Proves book2834 ![0,46,2,31,35,5,6,7,12,10,11] :=
  by_pair 7 8 pair2834_2 node2834A_114 node2834A_115 (by decide +kernel)

theorem node2834A_117 : Proves book2834 ![0,46,2,29,35,5,6,7,12,10,11] :=
  by_pair 5 3 pair2834_19 node2834A_111 node2834A_116 (by decide +kernel)

theorem node2834A_118 : Proves book2834 ![0,46,2,25,35,5,6,7,12,10,11] :=
  by_pair 2 3 pair2834_18 node2834A_110 node2834A_117 (by decide +kernel)

theorem node2834A_119 : Proves book2834 ![0,42,2,25,35,5,6,7,12,10,11] :=
  by_pair 5 1 pair2834_27 node2834A_109 node2834A_118 (by decide +kernel)

theorem node2834A_120 : Proves book2834 ![0,42,2,25,33,5,6,7,12,10,11] :=
  by_pair 5 4 pair2834_11 node2834A_96 node2834A_119 (by decide +kernel)

theorem node2834A_121 : Proves book2834 ![0,1,30,25,42,5,6,26,12,10,11] :=
  thin safe2834_4 ![0,1,19,15,24,3,4,16,9,7,8] (by decide +kernel)

theorem node2834A_122 : Proves book2834 ![0,41,2,25,42,46,6,30,12,43,11] :=
  thin safe2834_89 ![0,20,1,9,21,24,4,11,6,22,5] (by decide +kernel)

theorem node2834A_123 : Proves book2834 ![0,41,2,25,43,46,6,30,12,10,11] :=
  thin safe2834_122 ![0,14,1,6,15,17,2,8,5,3,4] (by decide +kernel)

theorem node2834A_124 : Proves book2834 ![0,41,2,25,42,46,6,30,12,10,11] :=
  by_pair 9 4 pair2834_17 node2834A_122 node2834A_123 (by decide +kernel)

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
