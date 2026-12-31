import QubitMeasurements.Seven.TenQuintSplit

namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem parteeda : Paid ⟨9/32,27/64,0,33/20,0,33/20,0,1/2,0,23/100⟩ :=
  leaf 0 0 5 (by decide +kernel)

theorem parteedA : Paid ⟨27/64,9/16,0,33/20,0,33/20,0,1/2,0,23/100⟩ :=
  leaf 0 0 18 (by decide +kernel)

theorem parteed : Paid ⟨9/32,9/16,0,33/20,0,33/20,0,1/2,0,23/100⟩ :=
  split0 (27/64) parteeda parteedA

theorem parteeDbe : Paid ⟨9/32,9/16,0,33/40,0,33/20,1/2,1,0,23/200⟩ :=
  leaf 0 76 0 (by decide +kernel)

theorem parteeDbEdca : Paid ⟨9/32,27/64,0,33/40,0,33/40,1/2,3/4,23/200,23/100⟩ :=
  leaf 0 0 9 (by decide +kernel)

theorem parteeDbEdcA : Paid ⟨27/64,9/16,0,33/40,0,33/40,1/2,3/4,23/200,23/100⟩ :=
  leaf 0 72 0 (by decide +kernel)

theorem parteeDbEdc : Paid ⟨9/32,9/16,0,33/40,0,33/40,1/2,3/4,23/200,23/100⟩ :=
  split0 (27/64) parteeDbEdca parteeDbEdcA

theorem parteeDbEdC : Paid ⟨9/32,9/16,0,33/40,33/40,33/20,1/2,3/4,23/200,23/100⟩ :=
  leaf 0 119 0 (by decide +kernel)

theorem parteeDbEd : Paid ⟨9/32,9/16,0,33/40,0,33/20,1/2,3/4,23/200,23/100⟩ :=
  split2 (33/40) parteeDbEdc parteeDbEdC

theorem parteeDbEDabda : Paid ⟨9/32,45/128,0,33/80,0,33/20,3/4,7/8,23/200,23/100⟩ :=
  leaf 0 25 0 (by decide +kernel)

theorem parteeDbEDabdA : Paid ⟨45/128,27/64,0,33/80,0,33/20,3/4,7/8,23/200,23/100⟩ :=
  leaf 0 65 0 (by decide +kernel)

theorem parteeDbEDabd : Paid ⟨9/32,27/64,0,33/80,0,33/20,3/4,7/8,23/200,23/100⟩ :=
  split0 (45/128) parteeDbEDabda parteeDbEDabdA

theorem parteeDbEDabD : Paid ⟨9/32,27/64,0,33/80,0,33/20,7/8,1,23/200,23/100⟩ :=
  leaf 0 94 0 (by decide +kernel)

end QubitSettings.Seven.Census.Deletion.Ten.Quint
