import QubitMeasurements.Seven.TenQuintSheet08

namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem partEc : Paid ⟨9/32,9/16,0,33/20,0,33/40,0,1,23/50,23/25⟩ :=
  split1 (33/40) partEcb partEcB

theorem partECbb : Paid ⟨9/32,9/16,0,33/80,33/40,33/20,0,1,23/50,23/25⟩ :=
  leaf 0 0 181 (by decide +kernel)

theorem partECbB : Paid ⟨9/32,9/16,33/80,33/40,33/40,33/20,0,1,23/50,23/25⟩ :=
  leaf 0 0 30209 (by decide +kernel)

theorem partECb : Paid ⟨9/32,9/16,0,33/40,33/40,33/20,0,1,23/50,23/25⟩ :=
  split1 (33/80) partECbb partECbB

theorem partECB : Paid ⟨9/32,9/16,33/40,33/20,33/40,33/20,0,1,23/50,23/25⟩ :=
  leaf 0 0 30633 (by decide +kernel)

theorem partEC : Paid ⟨9/32,9/16,0,33/20,33/40,33/20,0,1,23/50,23/25⟩ :=
  split1 (33/40) partECb partECB

theorem partE : Paid ⟨9/32,9/16,0,33/20,0,33/20,0,1,23/50,23/25⟩ :=
  split2 (33/40) partEc partEC

theorem part : Paid ⟨9/32,9/16,0,33/20,0,33/20,0,1,0,23/25⟩ :=
  split4 (23/50) parte partE

end QubitSettings.Seven.Census.Deletion.Ten.Quint
