import QubitMeasurements.Seven.TenQuintSheet07

namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem parteEDcDbaEb : Paid ⟨9/32,27/64,0,33/80,0,33/40,3/4,1,69/200,23/50⟩ :=
  split1 (33/160) parteEDcDbaEbb parteEDcDbaEbB

theorem parteEDcDbaEB : Paid ⟨9/32,27/64,33/80,33/40,0,33/40,3/4,1,69/200,23/50⟩ :=
  leaf 0 304 0 (by decide +kernel)

theorem parteEDcDbaE : Paid ⟨9/32,27/64,0,33/40,0,33/40,3/4,1,69/200,23/50⟩ :=
  split1 (33/80) parteEDcDbaEb parteEDcDbaEB

theorem parteEDcDba : Paid ⟨9/32,27/64,0,33/40,0,33/40,3/4,1,23/100,23/50⟩ :=
  split4 (69/200) parteEDcDbae parteEDcDbaE

theorem parteEDcDbA : Paid ⟨27/64,9/16,0,33/40,0,33/40,3/4,1,23/100,23/50⟩ :=
  leaf 0 225 0 (by decide +kernel)

theorem parteEDcDb : Paid ⟨9/32,9/16,0,33/40,0,33/40,3/4,1,23/100,23/50⟩ :=
  split0 (27/64) parteEDcDba parteEDcDbA

theorem parteEDcDB : Paid ⟨9/32,9/16,33/40,33/20,0,33/40,3/4,1,23/100,23/50⟩ :=
  leaf 0 592 0 (by decide +kernel)

theorem parteEDcD : Paid ⟨9/32,9/16,0,33/20,0,33/40,3/4,1,23/100,23/50⟩ :=
  split1 (33/40) parteEDcDb parteEDcDB

theorem parteEDc : Paid ⟨9/32,9/16,0,33/20,0,33/40,1/2,1,23/100,23/50⟩ :=
  split3 (3/4) parteEDcd parteEDcD

theorem parteEDCd : Paid ⟨9/32,9/16,0,33/20,33/40,33/20,1/2,3/4,23/100,23/50⟩ :=
  leaf 0 0 49 (by decide +kernel)

theorem parteEDCD : Paid ⟨9/32,9/16,0,33/20,33/40,33/20,3/4,1,23/100,23/50⟩ :=
  leaf 0 280 0 (by decide +kernel)

theorem parteEDC : Paid ⟨9/32,9/16,0,33/20,33/40,33/20,1/2,1,23/100,23/50⟩ :=
  split3 (3/4) parteEDCd parteEDCD

theorem parteED : Paid ⟨9/32,9/16,0,33/20,0,33/20,1/2,1,23/100,23/50⟩ :=
  split2 (33/40) parteEDc parteEDC

theorem parteE : Paid ⟨9/32,9/16,0,33/20,0,33/20,0,1,23/100,23/50⟩ :=
  split3 (1/2) parteEd parteED

theorem parte : Paid ⟨9/32,9/16,0,33/20,0,33/20,0,1,0,23/50⟩ :=
  split4 (23/100) partee parteE

theorem partEcbd : Paid ⟨9/32,9/16,0,33/40,0,33/40,0,1/2,23/50,23/25⟩ :=
  leaf 137 0 0 (by decide +kernel)

theorem partEcbDd : Paid ⟨9/32,9/16,0,33/40,0,33/40,1/2,3/4,23/50,23/25⟩ :=
  leaf 95 0 0 (by decide +kernel)

theorem partEcbDD : Paid ⟨9/32,9/16,0,33/40,0,33/40,3/4,1,23/50,23/25⟩ :=
  leaf 0 102 0 (by decide +kernel)

theorem partEcbD : Paid ⟨9/32,9/16,0,33/40,0,33/40,1/2,1,23/50,23/25⟩ :=
  split3 (3/4) partEcbDd partEcbDD

theorem partEcb : Paid ⟨9/32,9/16,0,33/40,0,33/40,0,1,23/50,23/25⟩ :=
  split3 (1/2) partEcbd partEcbD

theorem partEcB : Paid ⟨9/32,9/16,33/40,33/20,0,33/40,0,1,23/50,23/25⟩ :=
  leaf 0 267 0 (by decide +kernel)

end QubitSettings.Seven.Census.Deletion.Ten.Quint
