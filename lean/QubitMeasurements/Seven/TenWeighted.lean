import QubitMeasurements.Seven.TenWeightPart0
import QubitMeasurements.Seven.TenWeightPart1
import QubitMeasurements.Seven.TenWeightPart2
import QubitMeasurements.Seven.TenWeightPart3
import QubitMeasurements.Seven.TenWeightPart4
import QubitMeasurements.Seven.TenWeightPart5
import QubitMeasurements.Seven.TenWeightPart6
import QubitMeasurements.Seven.TenWeightPart7

/-! Thirty-three strict marked-frame comparisons at twelve contacts. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Weighted

def keysWeighted : List ℕ :=
  [85900276247,
   124873869827,
   382554738953,
   1151071158741,
   2250832613911,
   2405282807891,
   3341754896387,
   4621437371651,
   13469022881541,
   18700292719879,
   566248491582803,
   1125942857839127,
   1126243588121397,
   11544911016956929,
   36029005324881323,
   72341272337056475,
   577032524657721367,
   577032524659687447,
   613053126525583379,
   1224979171659366619,
   2342435366088343811,
   2450380555783504103,
   2450380555783569635,
   2882303838960750103,
   2882306037849787927,
   3458834882866843975,
   4611967500924748005,
   5188155566891208215,
   5189281492501790743,
   5189281493578416151,
   5206165653186153495,
   5332261959964430611,
   8074954201132826647]

set_option maxHeartbeats 2000000 in
theorem strict {k : ℕ} (hk : k ∈ keysWeighted) : Nine.Canonical (· < benchmark) k := by
  simp only [keysWeighted,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact strict278
  · exact strict328
  · exact strict458
  · exact strict621
  · exact strict708
  · exact strict724
  · exact strict768
  · exact strict814
  · exact strict910
  · exact strict958
  · exact strict1530
  · exact strict1601
  · exact strict1623
  · exact strict1956
  · exact strict2122
  · exact strict2398
  · exact strict2753
  · exact strict2755
  · exact strict2829
  · exact strict3023
  · exact strict3204
  · exact strict3248
  · exact strict3249
  · exact strict3269
  · exact strict3272
  · exact strict3319
  · exact strict3452
  · exact strict3600
  · exact strict3620
  · exact strict3622
  · exact strict3635
  · exact strict3646
  · exact strict3838

theorem excluded {k : ℕ} (hk : k ∈ keysWeighted) : Nine.Canonical (· < R 7) k := by
  intro x hc he
  exact (strict hk x hc he).trans_le benchmark_le_R

end QubitSettings.Seven.Census.Deletion.Ten.Weighted
