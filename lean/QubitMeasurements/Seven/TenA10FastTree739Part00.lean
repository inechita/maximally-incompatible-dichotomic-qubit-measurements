import QubitMeasurements.Seven.TenA10FastCuts739Part02

/-! Twelve-contact comparisons via unweighted exchange faces. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.A10Plain

open Thirteen.SixContacts Thirteen.NineGroups Thirteen.Loss
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

theorem node739A_0 : Proves book739 ![0,1,2,27,12,6,16,13,28,10,11] :=
  thin safe739_21 ![0,1,2,12,9,4,11,10,13,7,8] (by decide +kernel)

theorem node739A_1 : Proves book739 ![0,1,2,28,12,6,16,13,9,10,29] :=
  thin safe739_22 ![0,1,2,10,7,4,9,8,5,6,11] (by decide +kernel)

theorem node739A_2 : Proves book739 ![34,36,2,29,12,6,16,13,9,10,11] :=
  thin safe739_40 ![16,18,1,13,7,2,10,8,4,5,6] (by decide +kernel)

theorem node739A_3 : Proves book739 ![36,1,2,29,30,6,16,13,9,10,11] :=
  thin safe739_47 ![10,0,1,8,9,2,7,6,3,4,5] (by decide +kernel)

theorem node739A_4 : Proves book739 ![36,1,2,30,12,6,16,13,9,10,11] :=
  thin safe739_48 ![10,0,1,9,6,2,8,7,3,4,5] (by decide +kernel)

theorem node739A_5 : Proves book739 ![36,1,2,29,12,6,16,13,9,10,11] :=
  by_pair 4 3 pair739_8 node739A_3 node739A_4 (by decide +kernel)

theorem node739A_6 : Proves book739 ![34,1,2,29,12,6,16,13,9,10,11] :=
  by_pair 1 0 pair739_7 node739A_2 node739A_5 (by decide +kernel)

theorem node739A_7 : Proves book739 ![0,36,2,34,12,6,16,13,9,14,11] :=
  thin safe739_40 ![0,18,1,16,7,2,10,8,4,9,6] (by decide +kernel)

theorem node739A_8 : Proves book739 ![0,1,2,36,19,6,16,13,9,14,11] :=
  thin safe739_52 ![0,1,2,10,9,3,8,6,4,7,5] (by decide +kernel)

theorem node739A_9 : Proves book739 ![0,1,2,36,12,6,16,19,9,14,11] :=
  thin safe739_53 ![0,1,2,10,6,3,8,9,4,7,5] (by decide +kernel)

theorem node739A_10 : Proves book739 ![0,1,2,36,12,6,16,13,9,14,11] :=
  by_pair 4 7 pair739_10 node739A_8 node739A_9 (by decide +kernel)

theorem node739A_11 : Proves book739 ![0,1,2,34,12,6,16,13,9,14,11] :=
  by_pair 1 3 pair739_7 node739A_7 node739A_10 (by decide +kernel)

theorem node739A_12 : Proves book739 ![0,36,2,34,12,6,16,14,9,10,11] :=
  thin safe739_40 ![0,18,1,16,7,2,10,9,4,5,6] (by decide +kernel)

theorem node739A_13 : Proves book739 ![0,1,2,36,12,6,16,14,9,10,11] :=
  thin safe739_50 ![0,1,2,11,8,3,10,9,5,6,7] (by decide +kernel)

theorem node739A_14 : Proves book739 ![0,1,2,34,12,6,16,14,9,10,11] :=
  by_pair 1 3 pair739_7 node739A_12 node739A_13 (by decide +kernel)

theorem node739A_15 : Proves book739 ![0,1,2,34,12,6,16,13,9,10,11] :=
  by_pair 9 7 pair739_9 node739A_11 node739A_14 (by decide +kernel)

theorem node739A_16 : Proves book739 ![0,1,2,29,12,6,16,13,9,10,11] :=
  by_pair 0 3 pair739_6 node739A_6 node739A_15 (by decide +kernel)

theorem node739A_17 : Proves book739 ![0,1,2,28,12,6,16,13,9,10,11] :=
  by_pair 10 3 pair739_5 node739A_1 node739A_16 (by decide +kernel)

theorem node739A_18 : Proves book739 ![0,1,2,27,12,6,16,13,9,10,11] :=
  by_pair 8 3 pair739_4 node739A_0 node739A_17 (by decide +kernel)

theorem node739A_19 : Proves book739 ![0,1,2,3,12,6,27,13,28,10,11] :=
  thin safe739_21 ![0,1,2,3,9,4,12,10,13,7,8] (by decide +kernel)

theorem node739A_20 : Proves book739 ![0,1,2,3,12,6,28,13,9,10,29] :=
  thin safe739_22 ![0,1,2,3,7,4,10,8,5,6,11] (by decide +kernel)

theorem node739A_21 : Proves book739 ![0,1,2,22,12,6,29,13,23,10,11] :=
  thin safe739_6 ![0,1,2,13,8,5,16,9,14,6,7] (by decide +kernel)

theorem node739A_22 : Proves book739 ![34,36,2,23,12,6,29,13,9,10,11] :=
  thin safe739_40 ![16,18,1,11,7,2,13,8,4,5,6] (by decide +kernel)

theorem node739A_23 : Proves book739 ![36,1,2,23,30,6,29,13,9,10,11] :=
  thin safe739_34 ![10,0,1,7,9,2,8,6,3,4,5] (by decide +kernel)

theorem node739A_24 : Proves book739 ![36,1,2,23,12,6,30,13,9,10,11] :=
  thin safe739_35 ![10,0,1,8,6,2,9,7,3,4,5] (by decide +kernel)

theorem node739A_25 : Proves book739 ![36,1,2,23,12,6,29,13,9,10,11] :=
  by_pair 4 6 pair739_8 node739A_23 node739A_24 (by decide +kernel)

theorem node739A_26 : Proves book739 ![34,1,2,23,12,6,29,13,9,10,11] :=
  by_pair 1 0 pair739_7 node739A_22 node739A_25 (by decide +kernel)

theorem node739A_27 : Proves book739 ![0,1,2,23,12,6,34,13,9,10,24] :=
  thin safe739_2 ![0,1,2,10,8,5,12,9,6,7,11] (by decide +kernel)

theorem node739A_28 : Proves book739 ![33,36,2,24,12,6,34,13,9,10,11] :=
  thin safe739_40 ![15,18,1,12,7,2,16,8,4,5,6] (by decide +kernel)

theorem node739A_29 : Proves book739 ![33,1,2,24,12,6,36,13,9,10,11] :=
  thin safe739_10 ![10,0,1,9,7,3,11,8,4,5,6] (by decide +kernel)

theorem node739A_30 : Proves book739 ![33,1,2,24,12,6,34,13,9,10,11] :=
  by_pair 1 6 pair739_7 node739A_28 node739A_29 (by decide +kernel)

theorem node739A_31 : Proves book739 ![0,35,2,33,12,6,34,13,9,14,11] :=
  thin safe739_12 ![0,15,1,13,8,4,14,9,5,10,7] (by decide +kernel)

theorem node739A_32 : Proves book739 ![0,36,2,35,12,6,34,13,9,14,11] :=
  thin safe739_12 ![0,16,1,15,8,4,14,9,5,10,7] (by decide +kernel)

theorem node739A_33 : Proves book739 ![0,1,2,35,19,6,36,13,9,14,11] :=
  thin safe739_14 ![0,1,2,10,9,3,11,6,4,7,5] (by decide +kernel)

theorem node739A_34 : Proves book739 ![0,1,2,35,12,6,36,19,9,14,11] :=
  thin safe739_15 ![0,1,2,10,6,3,11,9,4,7,5] (by decide +kernel)

theorem node739A_35 : Proves book739 ![0,1,2,35,12,6,36,13,9,14,11] :=
  by_pair 4 7 pair739_10 node739A_33 node739A_34 (by decide +kernel)

theorem node739A_36 : Proves book739 ![0,1,2,35,12,6,34,13,9,14,11] :=
  by_pair 1 6 pair739_7 node739A_32 node739A_35 (by decide +kernel)

theorem node739A_37 : Proves book739 ![0,1,2,33,12,6,34,13,9,14,11] :=
  by_pair 1 3 pair739_15 node739A_31 node739A_36 (by decide +kernel)

theorem node739A_38 : Proves book739 ![0,1,2,33,12,6,34,14,9,10,11] :=
  thin safe739_28 ![0,1,2,12,8,4,13,9,5,6,7] (by decide +kernel)

theorem node739A_39 : Proves book739 ![0,1,2,33,12,6,34,13,9,10,11] :=
  by_pair 9 7 pair739_9 node739A_37 node739A_38 (by decide +kernel)

theorem node739A_40 : Proves book739 ![0,1,2,24,12,6,34,13,9,10,11] :=
  by_pair 0 3 pair739_14 node739A_30 node739A_39 (by decide +kernel)

theorem node739A_41 : Proves book739 ![0,1,2,23,12,6,34,13,9,10,11] :=
  by_pair 10 3 pair739_13 node739A_27 node739A_40 (by decide +kernel)

theorem node739A_42 : Proves book739 ![0,1,2,23,12,6,29,13,9,10,11] :=
  by_pair 0 6 pair739_6 node739A_26 node739A_41 (by decide +kernel)

theorem node739A_43 : Proves book739 ![0,1,2,22,12,6,29,13,9,10,11] :=
  by_pair 8 3 pair739_12 node739A_21 node739A_42 (by decide +kernel)

theorem node739A_44 : Proves book739 ![0,1,2,3,12,6,29,22,23,10,11] :=
  thin safe739_6 ![0,1,2,3,8,5,16,13,14,6,7] (by decide +kernel)

theorem node739A_45 : Proves book739 ![34,1,2,3,30,6,29,23,9,10,11] :=
  thin safe739_16 ![16,1,2,3,13,4,12,11,7,8,9] (by decide +kernel)

theorem node739A_46 : Proves book739 ![34,36,2,3,12,6,30,23,9,10,11] :=
  thin safe739_12 ![14,16,1,2,8,4,12,11,5,6,7] (by decide +kernel)

theorem node739A_47 : Proves book739 ![36,1,2,3,12,6,30,23,9,10,11] :=
  thin safe739_31 ![10,0,1,2,7,3,9,8,4,5,6] (by decide +kernel)

theorem node739A_48 : Proves book739 ![34,1,2,3,12,6,30,23,9,10,11] :=
  by_pair 1 0 pair739_7 node739A_46 node739A_47 (by decide +kernel)

theorem node739A_49 : Proves book739 ![34,1,2,3,12,6,29,23,9,10,11] :=
  by_pair 4 6 pair739_8 node739A_45 node739A_48 (by decide +kernel)

theorem node739A_50 : Proves book739 ![0,1,2,3,12,6,34,23,9,10,24] :=
  thin safe739_2 ![0,1,2,3,8,5,12,10,6,7,11] (by decide +kernel)

theorem node739A_51 : Proves book739 ![33,1,2,3,12,6,34,24,9,10,11] :=
  thin safe739_25 ![12,0,1,2,7,3,13,9,4,5,6] (by decide +kernel)

theorem node739A_52 : Proves book739 ![0,1,2,20,12,6,34,33,21,10,11] :=
  thin safe739_6 ![0,1,2,11,8,5,18,17,12,6,7] (by decide +kernel)

theorem node739A_53 : Proves book739 ![0,1,2,21,12,6,34,33,9,10,11] :=
  thin safe739_28 ![0,1,2,11,8,4,13,12,5,6,7] (by decide +kernel)

theorem node739A_54 : Proves book739 ![0,1,2,20,12,6,34,33,9,10,11] :=
  by_pair 8 3 pair739_17 node739A_52 node739A_53 (by decide +kernel)

theorem node739A_55 : Proves book739 ![0,1,2,3,20,6,34,33,9,10,11] :=
  thin safe739_87 ![0,1,2,3,9,5,12,11,6,7,8] (by decide +kernel)

theorem node739A_56 : Proves book739 ![0,1,2,3,12,6,34,33,9,10,11] :=
  by_pair 3 4 pair739_16 node739A_54 node739A_55 (by decide +kernel)

theorem node739A_57 : Proves book739 ![0,1,2,3,12,6,34,24,9,10,11] :=
  by_pair 0 7 pair739_14 node739A_51 node739A_56 (by decide +kernel)

theorem node739A_58 : Proves book739 ![0,1,2,3,12,6,34,23,9,10,11] :=
  by_pair 10 7 pair739_13 node739A_50 node739A_57 (by decide +kernel)

theorem node739A_59 : Proves book739 ![0,1,2,3,12,6,29,23,9,10,11] :=
  by_pair 0 6 pair739_6 node739A_49 node739A_58 (by decide +kernel)

theorem node739A_60 : Proves book739 ![0,1,2,3,12,6,29,22,9,10,11] :=
  by_pair 8 7 pair739_12 node739A_44 node739A_59 (by decide +kernel)

theorem node739A_61 : Proves book739 ![0,1,2,3,12,6,29,13,9,10,11] :=
  by_pair 3 7 pair739_11 node739A_43 node739A_60 (by decide +kernel)

theorem node739A_62 : Proves book739 ![0,1,2,3,12,6,28,13,9,10,11] :=
  by_pair 10 6 pair739_5 node739A_20 node739A_61 (by decide +kernel)

theorem node739A_63 : Proves book739 ![0,1,2,3,12,6,27,13,9,10,11] :=
  by_pair 8 6 pair739_4 node739A_19 node739A_62 (by decide +kernel)

theorem node739A_64 : Proves book739 ![0,1,2,3,12,6,16,13,9,10,11] :=
  by_pair 3 6 pair739_3 node739A_18 node739A_63 (by decide +kernel)

theorem node739A_65 : Proves book739 ![0,1,2,27,12,6,7,16,28,10,11] :=
  thin safe739_21 ![0,1,2,12,9,4,5,11,13,7,8] (by decide +kernel)

theorem node739A_66 : Proves book739 ![0,1,2,28,12,6,7,16,9,10,29] :=
  thin safe739_57 ![0,1,2,14,9,5,6,11,7,8,15] (by decide +kernel)

theorem node739A_67 : Proves book739 ![34,1,2,29,30,6,7,16,9,10,11] :=
  thin safe739_16 ![16,1,2,12,13,4,5,10,7,8,9] (by decide +kernel)

theorem node739A_68 : Proves book739 ![34,36,2,30,12,6,7,16,9,10,11] :=
  thin safe739_40 ![16,18,1,14,7,2,3,10,4,5,6] (by decide +kernel)

theorem node739A_69 : Proves book739 ![36,1,2,30,12,6,7,16,9,10,11] :=
  thin safe739_78 ![10,0,1,9,7,2,3,8,4,5,6] (by decide +kernel)

theorem node739A_70 : Proves book739 ![34,1,2,30,12,6,7,16,9,10,11] :=
  by_pair 1 0 pair739_7 node739A_68 node739A_69 (by decide +kernel)

theorem node739A_71 : Proves book739 ![34,1,2,29,12,6,7,16,9,10,11] :=
  by_pair 4 3 pair739_8 node739A_67 node739A_70 (by decide +kernel)

theorem node739A_72 : Proves book739 ![0,36,2,34,12,6,7,16,9,10,11] :=
  thin safe739_40 ![0,18,1,16,7,2,3,10,4,5,6] (by decide +kernel)

theorem node739A_73 : Proves book739 ![0,1,2,36,12,6,7,16,9,10,11] :=
  thin safe739_50 ![0,1,2,11,8,3,4,10,5,6,7] (by decide +kernel)

theorem node739A_74 : Proves book739 ![0,1,2,34,12,6,7,16,9,10,11] :=
  by_pair 1 3 pair739_7 node739A_72 node739A_73 (by decide +kernel)

theorem node739A_75 : Proves book739 ![0,1,2,29,12,6,7,16,9,10,11] :=
  by_pair 0 3 pair739_6 node739A_71 node739A_74 (by decide +kernel)

theorem node739A_76 : Proves book739 ![0,1,2,28,12,6,7,16,9,10,11] :=
  by_pair 10 3 pair739_5 node739A_66 node739A_75 (by decide +kernel)

theorem node739A_77 : Proves book739 ![0,1,2,27,12,6,7,16,9,10,11] :=
  by_pair 8 3 pair739_4 node739A_65 node739A_76 (by decide +kernel)

theorem node739A_78 : Proves book739 ![0,1,2,3,12,6,7,27,28,10,11] :=
  thin safe739_21 ![0,1,2,3,9,4,5,12,13,7,8] (by decide +kernel)

theorem node739A_79 : Proves book739 ![0,1,2,3,12,6,15,28,9,10,29] :=
  thin safe739_57 ![0,1,2,3,9,5,10,14,7,8,15] (by decide +kernel)

theorem node739A_80 : Proves book739 ![34,1,2,31,30,6,32,29,9,10,11] :=
  thin safe739_16 ![16,1,2,14,13,4,15,12,7,8,9] (by decide +kernel)

theorem node739A_81 : Proves book739 ![34,1,2,31,12,6,32,30,9,10,11] :=
  thin safe739_64 ![11,0,1,9,6,2,10,8,3,4,5] (by decide +kernel)

theorem node739A_82 : Proves book739 ![34,1,2,31,12,6,32,29,9,10,11] :=
  by_pair 4 7 pair739_8 node739A_80 node739A_81 (by decide +kernel)

theorem node739A_83 : Proves book739 ![34,1,2,32,30,6,15,29,9,10,11] :=
  thin safe739_65 ![10,0,1,9,8,2,6,7,3,4,5] (by decide +kernel)

theorem node739A_84 : Proves book739 ![34,1,2,32,12,6,15,30,9,10,11] :=
  thin safe739_66 ![11,0,1,10,6,2,7,9,3,4,5] (by decide +kernel)

theorem node739A_85 : Proves book739 ![34,1,2,32,12,6,15,29,9,10,11] :=
  by_pair 4 7 pair739_8 node739A_83 node739A_84 (by decide +kernel)

theorem node739A_86 : Proves book739 ![34,1,2,31,12,6,15,29,9,10,11] :=
  by_pair 6 3 pair739_20 node739A_82 node739A_85 (by decide +kernel)

theorem node739A_87 : Proves book739 ![34,1,2,25,12,6,15,31,9,10,26] :=
  thin safe739_57 ![17,1,2,12,9,5,10,16,7,8,13] (by decide +kernel)

theorem node739A_88 : Proves book739 ![34,1,2,26,12,6,32,31,9,10,11] :=
  thin safe739_64 ![11,0,1,7,6,2,10,9,3,4,5] (by decide +kernel)

theorem node739A_89 : Proves book739 ![34,1,2,26,12,6,15,32,9,10,11] :=
  thin safe739_66 ![11,0,1,8,6,2,7,10,3,4,5] (by decide +kernel)

theorem node739A_90 : Proves book739 ![34,1,2,26,12,6,15,31,9,10,11] :=
  by_pair 6 7 pair739_20 node739A_88 node739A_89 (by decide +kernel)

theorem node739A_91 : Proves book739 ![34,1,2,25,12,6,15,31,9,10,11] :=
  by_pair 10 3 pair739_22 node739A_87 node739A_90 (by decide +kernel)

theorem node739A_92 : Proves book739 ![34,1,2,3,12,6,25,31,9,10,26] :=
  thin safe739_57 ![17,1,2,3,9,5,12,16,7,8,13] (by decide +kernel)

theorem node739A_93 : Proves book739 ![34,1,2,3,12,6,26,31,9,10,11] :=
  thin safe739_25 ![13,0,1,2,7,3,10,11,4,5,6] (by decide +kernel)

theorem node739A_94 : Proves book739 ![34,1,2,3,12,6,25,31,9,10,11] :=
  by_pair 10 6 pair739_22 node739A_92 node739A_93 (by decide +kernel)

theorem node739A_95 : Proves book739 ![34,1,2,3,12,6,15,31,9,10,11] :=
  by_pair 3 6 pair739_21 node739A_91 node739A_94 (by decide +kernel)

theorem node739A_96 : Proves book739 ![34,1,2,3,12,6,15,29,9,10,11] :=
  by_pair 3 7 pair739_19 node739A_86 node739A_95 (by decide +kernel)

theorem node739A_97 : Proves book739 ![0,1,2,25,12,6,15,34,9,10,26] :=
  thin safe739_57 ![0,1,2,12,9,5,10,17,7,8,13] (by decide +kernel)

theorem node739A_98 : Proves book739 ![0,1,2,26,12,6,15,34,9,10,11] :=
  thin safe739_58 ![0,1,2,10,8,4,9,11,5,6,7] (by decide +kernel)

theorem node739A_99 : Proves book739 ![0,1,2,25,12,6,15,34,9,10,11] :=
  by_pair 10 3 pair739_22 node739A_97 node739A_98 (by decide +kernel)

theorem node739A_100 : Proves book739 ![0,1,2,3,12,6,25,34,9,10,26] :=
  thin safe739_57 ![0,1,2,3,9,5,12,17,7,8,13] (by decide +kernel)

theorem node739A_101 : Proves book739 ![0,1,2,20,12,6,26,34,21,10,11] :=
  thin safe739_6 ![0,1,2,11,8,5,15,18,12,6,7] (by decide +kernel)

theorem node739A_102 : Proves book739 ![0,1,2,21,12,6,26,34,9,10,11] :=
  thin safe739_62 ![0,1,2,9,8,4,10,11,5,6,7] (by decide +kernel)

theorem node739A_103 : Proves book739 ![0,1,2,20,12,6,26,34,9,10,11] :=
  by_pair 8 3 pair739_17 node739A_101 node739A_102 (by decide +kernel)

theorem node739A_104 : Proves book739 ![0,1,2,3,20,6,26,34,9,10,11] :=
  thin safe739_87 ![0,1,2,3,9,5,10,12,6,7,8] (by decide +kernel)

theorem node739A_105 : Proves book739 ![0,1,2,3,12,6,26,34,9,10,11] :=
  by_pair 3 4 pair739_16 node739A_103 node739A_104 (by decide +kernel)

theorem node739A_106 : Proves book739 ![0,1,2,3,12,6,25,34,9,10,11] :=
  by_pair 10 6 pair739_22 node739A_100 node739A_105 (by decide +kernel)

theorem node739A_107 : Proves book739 ![0,1,2,3,12,6,15,34,9,10,11] :=
  by_pair 3 6 pair739_21 node739A_99 node739A_106 (by decide +kernel)

theorem node739A_108 : Proves book739 ![0,1,2,3,12,6,15,29,9,10,11] :=
  by_pair 0 7 pair739_6 node739A_96 node739A_107 (by decide +kernel)

theorem node739A_109 : Proves book739 ![0,1,2,3,12,6,15,28,9,10,11] :=
  by_pair 10 7 pair739_5 node739A_79 node739A_108 (by decide +kernel)

theorem node739A_110 : Proves book739 ![0,1,2,3,15,6,7,28,9,10,11] :=
  thin safe739_55 ![0,1,2,3,9,4,5,10,6,7,8] (by decide +kernel)

theorem node739A_111 : Proves book739 ![0,1,2,3,12,6,7,28,9,10,11] :=
  by_pair 6 4 pair739_18 node739A_109 node739A_110 (by decide +kernel)

theorem node739A_112 : Proves book739 ![0,1,2,3,12,6,7,27,9,10,11] :=
  by_pair 8 7 pair739_4 node739A_78 node739A_111 (by decide +kernel)

theorem node739A_113 : Proves book739 ![0,1,2,3,12,6,7,16,9,10,11] :=
  by_pair 3 7 pair739_3 node739A_77 node739A_112 (by decide +kernel)

theorem node739A_114 : Proves book739 ![0,1,2,3,12,6,7,13,9,10,11] :=
  by_pair 6 7 pair739_2 node739A_64 node739A_113 (by decide +kernel)

theorem node739A_115 : Proves book739 ![0,1,2,27,13,6,16,8,28,10,11] :=
  thin safe739_21 ![0,1,2,12,10,4,11,6,13,7,8] (by decide +kernel)

theorem node739A_116 : Proves book739 ![0,1,2,28,13,6,16,8,9,10,11] :=
  thin safe739_20 ![0,1,2,10,8,3,9,4,5,6,7] (by decide +kernel)

theorem node739A_117 : Proves book739 ![0,1,2,27,13,6,16,8,9,10,11] :=
  by_pair 8 3 pair739_4 node739A_115 node739A_116 (by decide +kernel)

theorem node739A_118 : Proves book739 ![0,1,2,3,13,6,27,8,28,10,11] :=
  thin safe739_21 ![0,1,2,3,10,4,12,6,13,7,8] (by decide +kernel)

theorem node739A_119 : Proves book739 ![0,1,2,3,13,6,28,8,9,10,11] :=
  thin safe739_18 ![0,1,2,3,9,4,10,5,6,7,8] (by decide +kernel)

theorem node739A_120 : Proves book739 ![0,1,2,3,13,6,27,8,9,10,11] :=
  by_pair 8 6 pair739_4 node739A_118 node739A_119 (by decide +kernel)

theorem node739A_121 : Proves book739 ![0,1,2,3,13,6,16,8,9,10,11] :=
  by_pair 3 6 pair739_3 node739A_117 node739A_120 (by decide +kernel)

theorem node739A_122 : Proves book739 ![0,1,2,3,16,6,7,8,9,10,11] :=
  thin safe739_16 ![0,1,2,3,10,4,5,6,7,8,9] (by decide +kernel)

theorem node739A_123 : Proves book739 ![0,1,2,3,13,6,7,8,9,10,11] :=
  by_pair 6 4 pair739_2 node739A_121 node739A_122 (by decide +kernel)

theorem node739A_124 : Proves book739 ![0,1,2,3,12,6,7,8,9,10,11] :=
  by_pair 7 4 pair739_1 node739A_114 node739A_123 (by decide +kernel)

end

end QubitSettings.Seven.Census.Deletion.Ten.A10Plain
