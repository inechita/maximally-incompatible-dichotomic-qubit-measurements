import QubitMeasurements.Seven.TenSixBridge
import QubitMeasurements.Seven.TenRays

/-! Six signed contact rows and the full and merged frame certificates. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Six

open Thirteen.SixContacts

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/- Twelve-contact ID 1256. -/
def canonical1256 : Place :=
  ⟨⟨![5,4,3,1,0,2,6], ![4,3,5,2,1,0,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,-1]⟩

def anchor1256 : Place :=
  ⟨⟨![4,5,6,0,1,2,3], ![3,4,5,6,0,1,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,-1,-1,-1]⟩

def original1256 : Fin 17 → Form 7 :=
  ![⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,0,0,1,-1,1])]⟩,
    ⟨1,[(1,![0,0,1,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,1,-1])]⟩,
    ⟨4085090102940,[(48632025035,![12,7,0,-7,7,-7,0]), (511916053,![0,95,0,-35,-49,-35,84]), (48632025035,![0,0,12,7,-7,-7,7]), (4069285,![0,0,0,629,-77,-245,-343]), (34998,![0,0,0,0,5302,-5145,1603]), (4660890,![0,0,0,0,0,307,-175]), (296544465360,![0,0,0,0,0,0,1])]⟩]

def merged1256 : Fin 17 → Form 6 :=
  ![⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,1])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,0,1,-1,1])]⟩,
    ⟨2,[(2,![1,0,0,1,0,-1]), (1,![0,2,1,-1,-1,1]), (1,![0,0,1,-1,1,-1])]⟩]

theorem binding1256 :
    Transport.mask canonical1256.σ canonical1256.d (Interpolation.retained 0 161549) =
      unpack 211106232750299 := by decide +kernel

theorem anchors1256 : Anchors anchor1256 (Interpolation.retained 0 161549) := by decide +kernel

theorem longFits1256 :
    ∀ i, Fits (original1256 i) (ray Rays.rec1256 anchor1256 i) := by decide +kernel

theorem shortFits1256 :
    ∀ i, Fits (merged1256 i) (fun s => ray Rays.rec1256 anchor1256 i (split s)) := by
  decide +kernel

theorem bound1256 : Nine.Canonical (· < benchmark) 211106232750299 :=
  six_compare Rays.rec1256 canonical1256 anchor1256 original1256 merged1256
    binding1256 anchors1256 longFits1256 shortFits1256

/- Twelve-contact ID 1432. -/
def canonical1432 : Place :=
  ⟨⟨![4,3,1,0,5,6,2], ![3,2,6,1,0,4,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,1]⟩

def anchor1432 : Place :=
  ⟨⟨![4,5,0,1,2,3,6], ![2,3,4,5,0,1,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,1,1,-1]⟩

def original1432 : Fin 17 → Form 7 :=
  ![⟨1,[(1,![0,0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,1,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,0,0,1,0,-1,1])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,-1,1,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,1,-1])]⟩,
    ⟨1098705863220,[(13079831705,![12,7,0,-7,7,0,-7]), (137682439,![0,95,0,-35,-49,84,-35]), (13079831705,![0,0,12,7,7,-7,-7]), (1094455,![0,0,0,629,-343,-77,-245]), (17499,![0,0,0,0,2852,1603,-2905]), (2330445,![0,0,0,0,0,307,-245]), (79757149680,![0,0,0,0,0,0,1])]⟩,
    ⟨4085090102940,[(48632025035,![12,7,0,-7,7,0,-7]), (511916053,![0,95,0,-35,-49,84,-35]), (48632025035,![0,0,12,7,-7,7,-7]), (4069285,![0,0,0,629,-77,-343,-245]), (34998,![0,0,0,0,5302,1603,-5145]), (4660890,![0,0,0,0,0,307,-175]), (296544465360,![0,0,0,0,0,0,1])]⟩]

def merged1432 : Fin 17 → Form 6 :=
  ![⟨1,[(1,![0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,1])]⟩,
    ⟨1,[(1,![0,1,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,1])]⟩,
    ⟨2,[(2,![1,0,0,1,-1,0]), (1,![0,2,1,1,-1,-1]), (1,![0,0,1,-1,-1,1])]⟩,
    ⟨2,[(2,![1,0,0,1,-1,0]), (1,![0,2,1,-1,1,-1]), (1,![0,0,1,-1,-1,1])]⟩]

theorem binding1432 :
    Transport.mask canonical1432.σ canonical1432.d (Interpolation.retained 0 682353) =
      unpack 299067163381947 := by decide +kernel

theorem anchors1432 : Anchors anchor1432 (Interpolation.retained 0 682353) := by decide +kernel

theorem longFits1432 :
    ∀ i, Fits (original1432 i) (ray Rays.rec1432 anchor1432 i) := by decide +kernel

theorem shortFits1432 :
    ∀ i, Fits (merged1432 i) (fun s => ray Rays.rec1432 anchor1432 i (split s)) := by
  decide +kernel

theorem bound1432 : Nine.Canonical (· < benchmark) 299067163381947 :=
  six_compare Rays.rec1432 canonical1432 anchor1432 original1432 merged1432
    binding1432 anchors1432 longFits1432 shortFits1432

/- Twelve-contact ID 1434. -/
def canonical1434 : Place :=
  ⟨⟨![5,0,1,2,4,3,6], ![1,2,3,5,4,0,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,1,-1]⟩

def anchor1434 : Place :=
  ⟨⟨![4,5,6,0,1,2,3], ![3,4,5,6,0,1,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,-1,-1,-1]⟩

def original1434 : Fin 15 → Form 7 :=
  ![⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,1,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1098705863220,[(13079831705,![12,7,0,-7,7,-7,0]), (137682439,![0,95,0,-35,-49,-35,84]), (13079831705,![0,0,12,7,7,-7,-7]), (1094455,![0,0,0,629,-343,-245,-77]), (17499,![0,0,0,0,2852,-2905,1603]), (2330445,![0,0,0,0,0,307,-245]), (79757149680,![0,0,0,0,0,0,1])]⟩]

def merged1434 : Fin 15 → Form 6 :=
  ![⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨2,[(2,![1,0,0,1,0,-1]), (1,![0,2,1,1,-1,-1]), (1,![0,0,1,-1,1,-1])]⟩]

theorem binding1434 :
    Transport.mask canonical1434.σ canonical1434.d (Interpolation.retained 0 158565) =
      unpack 299067163390011 := by decide +kernel

theorem anchors1434 : Anchors anchor1434 (Interpolation.retained 0 158565) := by decide +kernel

theorem longFits1434 :
    ∀ i, Fits (original1434 i) (ray Rays.rec1434 anchor1434 i) := by decide +kernel

theorem shortFits1434 :
    ∀ i, Fits (merged1434 i) (fun s => ray Rays.rec1434 anchor1434 i (split s)) := by
  decide +kernel

theorem bound1434 : Nine.Canonical (· < benchmark) 299067163390011 :=
  six_compare Rays.rec1434 canonical1434 anchor1434 original1434 merged1434
    binding1434 anchors1434 longFits1434 shortFits1434

/- Twelve-contact ID 1685. -/
def canonical1685 : Place :=
  ⟨⟨![3,0,2,1,6,5,4], ![1,3,2,0,6,5,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,1,-1]⟩

def anchor1685 : Place :=
  ⟨⟨![4,5,6,0,1,2,3], ![3,4,5,6,0,1,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,-1,-1,-1]⟩

def original1685 : Fin 15 → Form 7 :=
  ![⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,1,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,-1,1,0,-1])]⟩]

def merged1685 : Fin 15 → Form 6 :=
  ![⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,-1,0,1])]⟩]

theorem binding1685 :
    Transport.mask canonical1685.σ canonical1685.d (Interpolation.retained 0 158069) =
      unpack 1688858450485367 := by decide +kernel

theorem anchors1685 : Anchors anchor1685 (Interpolation.retained 0 158069) := by decide +kernel

theorem longFits1685 :
    ∀ i, Fits (original1685 i) (ray Rays.rec1685 anchor1685 i) := by decide +kernel

theorem shortFits1685 :
    ∀ i, Fits (merged1685 i) (fun s => ray Rays.rec1685 anchor1685 i (split s)) := by
  decide +kernel

theorem bound1685 : Nine.Canonical (· < benchmark) 1688858450485367 :=
  six_compare Rays.rec1685 canonical1685 anchor1685 original1685 merged1685
    binding1685 anchors1685 longFits1685 shortFits1685

/- Twelve-contact ID 2302. -/
def canonical2302 : Place :=
  ⟨⟨![2,1,0,3,5,6,4], ![2,1,0,3,6,4,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,-1,-1]⟩

def anchor2302 : Place :=
  ⟨⟨![2,3,5,0,1,4,6], ![3,4,0,1,5,2,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,-1,1,-1]⟩

def original2302 : Fin 15 → Form 7 :=
  ![⟨1,[(1,![0,0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,-1,1])]⟩]

def merged2302 : Fin 15 → Form 6 :=
  ![⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,1,-1,1,-1,1])]⟩]

theorem binding2302 :
    Transport.mask canonical2302.σ canonical2302.d (Interpolation.retained 0 544343) =
      unpack 54043212710413287 := by decide +kernel

theorem anchors2302 : Anchors anchor2302 (Interpolation.retained 0 544343) := by decide +kernel

theorem longFits2302 :
    ∀ i, Fits (original2302 i) (ray Rays.rec2302 anchor2302 i) := by decide +kernel

theorem shortFits2302 :
    ∀ i, Fits (merged2302 i) (fun s => ray Rays.rec2302 anchor2302 i (split s)) := by
  decide +kernel

theorem bound2302 : Nine.Canonical (· < benchmark) 54043212710413287 :=
  six_compare Rays.rec2302 canonical2302 anchor2302 original2302 merged2302
    binding2302 anchors2302 longFits2302 shortFits2302

end QubitSettings.Seven.Census.Deletion.Ten.Six
