import QubitMeasurements.Seven.TenQuintSheet02

namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem parteEdbbcbcbaCDe : Paid ⟨9/32,27/64,0,33/320,33/160,33/80,1/4,1/2,23/100,69/200⟩ :=
  leaf 79 0 0 (by decide +kernel)

theorem parteEdbbcbcbaCDE : Paid ⟨9/32,27/64,0,33/320,33/160,33/80,1/4,1/2,69/200,23/50⟩ :=
  leaf 88 0 0 (by decide +kernel)

theorem parteEdbbcbcbaCD : Paid ⟨9/32,27/64,0,33/320,33/160,33/80,1/4,1/2,23/100,23/50⟩ :=
  split4 (69/200) parteEdbbcbcbaCDe parteEdbbcbcbaCDE

theorem parteEdbbcbcbaC : Paid ⟨9/32,27/64,0,33/320,33/160,33/80,0,1/2,23/100,23/50⟩ :=
  split3 (1/4) parteEdbbcbcbaCd parteEdbbcbcbaCD

theorem parteEdbbcbcba : Paid ⟨9/32,27/64,0,33/320,0,33/80,0,1/2,23/100,23/50⟩ :=
  split2 (33/160) parteEdbbcbcbac parteEdbbcbcbaC

theorem parteEdbbcbcbA : Paid ⟨27/64,9/16,0,33/320,0,33/80,0,1/2,23/100,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEdbbcbcb : Paid ⟨9/32,9/16,0,33/320,0,33/80,0,1/2,23/100,23/50⟩ :=
  split0 (27/64) parteEdbbcbcba parteEdbbcbcbA

theorem parteEdbbcbcB : Paid ⟨9/32,9/16,33/320,33/160,0,33/80,0,1/2,23/100,23/50⟩ :=
  leaf 49 0 0 (by decide +kernel)

theorem parteEdbbcbc : Paid ⟨9/32,9/16,0,33/160,0,33/80,0,1/2,23/100,23/50⟩ :=
  split1 (33/320) parteEdbbcbcb parteEdbbcbcB

theorem parteEdbbcbC : Paid ⟨9/32,9/16,0,33/160,33/80,33/40,0,1/2,23/100,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEdbbcb : Paid ⟨9/32,9/16,0,33/160,0,33/40,0,1/2,23/100,23/50⟩ :=
  split2 (33/80) parteEdbbcbc parteEdbbcbC

theorem parteEdbbcB : Paid ⟨9/32,9/16,33/160,33/80,0,33/40,0,1/2,23/100,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEdbbc : Paid ⟨9/32,9/16,0,33/80,0,33/40,0,1/2,23/100,23/50⟩ :=
  split1 (33/160) parteEdbbcb parteEdbbcB

theorem parteEdbbC : Paid ⟨9/32,9/16,0,33/80,33/40,33/20,0,1/2,23/100,23/50⟩ :=
  leaf 0 0 0 (by decide +kernel)

theorem parteEdbb : Paid ⟨9/32,9/16,0,33/80,0,33/20,0,1/2,23/100,23/50⟩ :=
  split2 (33/40) parteEdbbc parteEdbbC

theorem parteEdbB : Paid ⟨9/32,9/16,33/80,33/40,0,33/20,0,1/2,23/100,23/50⟩ :=
  leaf 0 41 0 (by decide +kernel)

theorem parteEdb : Paid ⟨9/32,9/16,0,33/40,0,33/20,0,1/2,23/100,23/50⟩ :=
  split1 (33/80) parteEdbb parteEdbB

theorem parteEdB : Paid ⟨9/32,9/16,33/40,33/20,0,33/20,0,1/2,23/100,23/50⟩ :=
  leaf 0 71 0 (by decide +kernel)

end QubitSettings.Seven.Census.Deletion.Ten.Quint
