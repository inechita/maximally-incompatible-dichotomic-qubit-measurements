import QubitMeasurements.Seven.NineTable08Part2

/-! Nine-deletion branches for chamber 8. Each fragment has a closed
lower and upper mask together with an exact remaining deletion count. -/

namespace QubitSettings.Seven.Census.Deletion.Nine

open Eight (Solves branch)

set_option maxHeartbeats 45000000 in
theorem part8_54 : Solves 8 9 103079215233 17415842776813174923 :=
  checked (w := 0x2) (f := 22) Eight.clauses_ok8 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem route8 : Covered 8 :=
  finish (branch 0 (by decide) (branch 35 (by decide) (branch 36 (by decide) (branch 55 (by decide) (branch 56 (by decide) (branch 31 (by decide) part8_0 (branch 47 (by decide) part8_1 part8_2)) (branch 3 (by decide) part8_3 (branch 52 (by decide) part8_4 part8_5))) (branch 47 (by decide) (branch 52 (by decide) (branch 61 (by decide) part8_6 part8_7) (branch 61 (by decide) part8_8 part8_9)) part8_10)) (branch 53 (by decide) (branch 56 (by decide) (branch 55 (by decide) part8_11 part8_12) part8_13) (branch 48 (by decide) (branch 47 (by decide) part8_14 part8_15) part8_16))) (branch 37 (by decide) (branch 36 (by decide) (branch 47 (by decide) (branch 61 (by decide) (branch 3 (by decide) part8_17 part8_18) part8_19) (branch 56 (by decide) part8_20 part8_21)) (branch 55 (by decide) part8_22 part8_23)) (branch 7 (by decide) (branch 56 (by decide) (branch 1 (by decide) part8_24 part8_25) part8_26) (branch 1 (by decide) (branch 47 (by decide) part8_27 part8_28) part8_29)))) (branch 36 (by decide) (branch 31 (by decide) (branch 55 (by decide) (branch 62 (by decide) (branch 35 (by decide) (branch 56 (by decide) part8_30 part8_31) (branch 7 (by decide) part8_32 part8_33)) (branch 3 (by decide) (branch 35 (by decide) part8_34 part8_35) part8_36)) (branch 56 (by decide) (branch 61 (by decide) (branch 47 (by decide) part8_37 part8_38) part8_39) part8_40)) (branch 47 (by decide) (branch 56 (by decide) (branch 35 (by decide) part8_41 part8_42) part8_43) part8_44)) (branch 35 (by decide) (branch 31 (by decide) (branch 33 (by decide) (branch 55 (by decide) (branch 62 (by decide) part8_45 part8_46) part8_47) (branch 48 (by decide) part8_48 part8_49)) (branch 33 (by decide) part8_50 part8_51)) (branch 7 (by decide) (branch 55 (by decide) part8_52 part8_53) part8_54))))

end QubitSettings.Seven.Census.Deletion.Nine
