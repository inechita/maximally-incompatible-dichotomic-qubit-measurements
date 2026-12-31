import QubitMeasurements.Seven.TenSixBridge
import QubitMeasurements.Seven.TenRays

/-! Six signed contact rows and the full and merged frame certificates. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Six

open Thirteen.SixContacts

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/- Twelve-contact ID 2334. -/
def canonical2334 : Place :=
  ⟨⟨![6,2,3,4,5,1,0], ![6,5,1,2,3,4,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

def anchor2334 : Place :=
  ⟨⟨![3,4,0,1,2,5,6], ![2,3,4,0,1,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,1,-1,-1]⟩

def original2334 : Fin 14 → Form 7 :=
  ![⟨1,[(1,![0,0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,1,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,-1,1])]⟩]

def merged2334 : Fin 14 → Form 6 :=
  ![⟨1,[(1,![0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,1,-1,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,1,-1,1,-1])]⟩]

theorem binding2334 :
    Transport.mask canonical2334.σ canonical2334.d (Interpolation.retained 0 739011) =
      unpack 72057603718463695 := by decide +kernel

theorem anchors2334 : Anchors anchor2334 (Interpolation.retained 0 739011) := by decide +kernel

theorem longFits2334 :
    ∀ i, Fits (original2334 i) (ray Rays.rec2334 anchor2334 i) := by decide +kernel

theorem shortFits2334 :
    ∀ i, Fits (merged2334 i) (fun s => ray Rays.rec2334 anchor2334 i (split s)) := by
  decide +kernel

theorem bound2334 : Nine.Canonical (· < benchmark) 72057603718463695 :=
  six_compare Rays.rec2334 canonical2334 anchor2334 original2334 merged2334
    binding2334 anchors2334 longFits2334 shortFits2334

/- Twelve-contact ID 2372. -/
def canonical2372 : Place :=
  ⟨⟨![0,2,1,3,4,6,5], ![0,2,1,3,4,6,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,-1,-1]⟩

def anchor2372 : Place :=
  ⟨⟨![2,3,5,0,1,4,6], ![3,4,0,1,5,2,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,-1,1,-1]⟩

def original2372 : Fin 15 → Form 7 :=
  ![⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,0,-1,1])]⟩,
    ⟨1162529615940,[(13839638285,![12,7,0,0,-7,7,-7]), (145680403,![0,95,0,84,-35,-49,-35]), (13839638285,![0,0,12,7,-7,-7,7]), (73987,![0,0,0,1969,-385,791,-1715]), (1924890,![0,0,0,0,482,-245,-245]), (1326390,![0,0,0,0,0,307,-175]), (84390237360,![0,0,0,0,0,0,1])]⟩]

def merged2372 : Fin 15 → Form 6 :=
  ![⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,-1,0,-1])]⟩,
    ⟨1,[(1,![1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,1,0,0,-1,1])]⟩,
    ⟨2,[(2,![1,0,-1,0,1,0]), (1,![0,2,1,-1,-1,1]), (1,![0,0,1,-1,1,-1])]⟩]

theorem binding2372 :
    Transport.mask canonical2372.σ canonical2372.d (Interpolation.retained 0 544347) =
      unpack 72060892573860827 := by decide +kernel

theorem anchors2372 : Anchors anchor2372 (Interpolation.retained 0 544347) := by decide +kernel

theorem longFits2372 :
    ∀ i, Fits (original2372 i) (ray Rays.rec2372 anchor2372 i) := by decide +kernel

theorem shortFits2372 :
    ∀ i, Fits (merged2372 i) (fun s => ray Rays.rec2372 anchor2372 i (split s)) := by
  decide +kernel

theorem bound2372 : Nine.Canonical (· < benchmark) 72060892573860827 :=
  six_compare Rays.rec2372 canonical2372 anchor2372 original2372 merged2372
    binding2372 anchors2372 longFits2372 shortFits2372

/- Twelve-contact ID 2467. -/
def canonical2467 : Place :=
  ⟨⟨![4,5,2,1,6,0,3], ![5,3,2,6,0,1,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,1,-1,-1]⟩

def anchor2467 : Place :=
  ⟨⟨![0,1,4,2,3,5,6], ![0,1,3,4,2,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

def original2467 : Fin 14 → Form 7 :=
  ![⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,0,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![1,0,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,0,0,1,-1])]⟩,
    ⟨1162529615940,[(13839638285,![12,7,0,7,-7,-7,0]), (145680403,![0,95,0,-49,-35,-35,84]), (13839638285,![0,0,12,7,-7,7,-7]), (73987,![0,0,0,1969,-385,-1715,791]), (1924890,![0,0,0,0,482,-245,-245]), (1326390,![0,0,0,0,0,307,-175]), (84390237360,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,1,0,0,-1])]⟩]

def merged2467 : Fin 14 → Form 6 :=
  ![⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,1,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,1,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,0,1,-1])]⟩,
    ⟨2,[(2,![1,0,1,0,0,-1]), (1,![0,2,1,-1,1,-1]), (1,![0,0,1,-1,-1,1])]⟩,
    ⟨1,[(1,![0,1,1,0,0,-1])]⟩]

theorem binding2467 :
    Transport.mask canonical2467.σ canonical2467.d (Interpolation.retained 0 2640115) =
      unpack 144537409130954959 := by decide +kernel

theorem anchors2467 : Anchors anchor2467 (Interpolation.retained 0 2640115) := by decide +kernel

theorem longFits2467 :
    ∀ i, Fits (original2467 i) (ray Rays.rec2467 anchor2467 i) := by decide +kernel

theorem shortFits2467 :
    ∀ i, Fits (merged2467 i) (fun s => ray Rays.rec2467 anchor2467 i (split s)) := by
  decide +kernel

theorem bound2467 : Nine.Canonical (· < benchmark) 144537409130954959 :=
  six_compare Rays.rec2467 canonical2467 anchor2467 original2467 merged2467
    binding2467 anchors2467 longFits2467 shortFits2467

/- Twelve-contact ID 2691. -/
def canonical2691 : Place :=
  ⟨⟨![5,2,0,1,3,6,4], ![2,3,1,4,6,0,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,1]⟩

def anchor2691 : Place :=
  ⟨⟨![0,1,5,2,3,4,6], ![0,1,3,4,5,2,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,1,-1]⟩

def original2691 : Fin 13 → Form 7 :=
  ![⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,0,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,1,0,0,-1,1])]⟩]

def merged2691 : Fin 13 → Form 6 :=
  ![⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,1])]⟩]

theorem binding2691 :
    Transport.mask canonical2691.σ canonical2691.d (Interpolation.retained 0 615033) =
      unpack 576498135699558943 := by decide +kernel

theorem anchors2691 : Anchors anchor2691 (Interpolation.retained 0 615033) := by decide +kernel

theorem longFits2691 :
    ∀ i, Fits (original2691 i) (ray Rays.rec2691 anchor2691 i) := by decide +kernel

theorem shortFits2691 :
    ∀ i, Fits (merged2691 i) (fun s => ray Rays.rec2691 anchor2691 i (split s)) := by
  decide +kernel

theorem bound2691 : Nine.Canonical (· < benchmark) 576498135699558943 :=
  six_compare Rays.rec2691 canonical2691 anchor2691 original2691 merged2691
    binding2691 anchors2691 longFits2691 shortFits2691

/- Twelve-contact ID 2779. -/
def canonical2779 : Place :=
  ⟨⟨![4,0,1,3,5,2,6], ![1,2,5,3,0,4,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,1,1]⟩

def anchor2779 : Place :=
  ⟨⟨![4,5,6,0,1,2,3], ![3,4,5,6,0,1,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,-1,-1,-1]⟩

def original2779 : Fin 14 → Form 7 :=
  ![⟨1,[(1,![1,0,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,1,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩]

def merged2779 : Fin 14 → Form 6 :=
  ![⟨1,[(1,![1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[]⟩]

theorem binding2779 :
    Transport.mask canonical2779.σ canonical2779.d (Interpolation.retained 0 158055) =
      unpack 578714751141155359 := by decide +kernel

theorem anchors2779 : Anchors anchor2779 (Interpolation.retained 0 158055) := by decide +kernel

theorem longFits2779 :
    ∀ i, Fits (original2779 i) (ray Rays.rec2779 anchor2779 i) := by decide +kernel

theorem shortFits2779 :
    ∀ i, Fits (merged2779 i) (fun s => ray Rays.rec2779 anchor2779 i (split s)) := by
  decide +kernel

theorem bound2779 : Nine.Canonical (· < benchmark) 578714751141155359 :=
  six_compare Rays.rec2779 canonical2779 anchor2779 original2779 merged2779
    binding2779 anchors2779 longFits2779 shortFits2779

end QubitSettings.Seven.Census.Deletion.Ten.Six
