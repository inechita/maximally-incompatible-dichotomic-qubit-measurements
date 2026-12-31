import QubitMeasurements.Seven.TenSixBridge
import QubitMeasurements.Seven.TenRays

/-! Six signed contact rows and the full and merged frame certificates. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Six

open Thirteen.SixContacts

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/- Twelve-contact ID 160. -/
def canonical160 : Place :=
  ⟨⟨![5,2,0,1,4,3,6], ![2,3,1,5,4,0,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,1,1,1]⟩

def anchor160 : Place :=
  ⟨⟨![4,5,6,0,1,2,3], ![3,4,5,6,0,1,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,-1,-1,-1]⟩

def original160 : Fin 17 → Form 7 :=
  ![⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,0,0,1,-1,1])]⟩,
    ⟨1,[(1,![0,0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,1,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![0,1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,1,-1])]⟩,
    ⟨27822645060,[(331221965,![12,7,0,-7,7,-7,0]), (3486547,![0,95,0,-35,-49,-35,84]), (331221965,![0,0,12,7,-7,7,-7]), (27715,![0,0,0,629,-77,-511,-77]), (28842,![0,0,0,0,482,-175,-147]), (597550,![0,0,0,0,0,69,-77]), (2534568080,![0,0,0,0,0,0,1])]⟩]

def merged160 : Fin 17 → Form 6 :=
  ![⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,1])]⟩,
    ⟨1,[(1,![0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,1,-1,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,0,1,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,-1]), (1,![0,1,1,-1,1,-1])]⟩]

theorem binding160 :
    Transport.mask canonical160.σ canonical160.d (Interpolation.retained 0 159557) =
      unpack 27380445239 := by decide +kernel

theorem anchors160 : Anchors anchor160 (Interpolation.retained 0 159557) := by decide +kernel

theorem longFits160 :
    ∀ i, Fits (original160 i) (ray Rays.rec160 anchor160 i) := by decide +kernel

theorem shortFits160 :
    ∀ i, Fits (merged160 i) (fun s => ray Rays.rec160 anchor160 i (split s)) := by
  decide +kernel

theorem bound160 : Nine.Canonical (· < benchmark) 27380445239 :=
  six_compare Rays.rec160 canonical160 anchor160 original160 merged160
    binding160 anchors160 longFits160 shortFits160

/- Twelve-contact ID 171. -/
def canonical171 : Place :=
  ⟨⟨![5,1,0,2,3,4,6], ![2,1,3,4,5,0,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,-1,1]⟩

def anchor171 : Place :=
  ⟨⟨![3,4,6,0,1,2,5], ![3,4,5,0,1,6,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,-1,-1,1]⟩

def original171 : Fin 16 → Form 7 :=
  ![⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,0,0,0,1,-1,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![1,0,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,1,-1,-1])]⟩]

def merged171 : Fin 16 → Form 6 :=
  ![⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,0,1,-1,-1])]⟩]

theorem binding171 :
    Transport.mask canonical171.σ canonical171.d (Interpolation.retained 0 157517) =
      unpack 27648864311 := by decide +kernel

theorem anchors171 : Anchors anchor171 (Interpolation.retained 0 157517) := by decide +kernel

theorem longFits171 :
    ∀ i, Fits (original171 i) (ray Rays.rec171 anchor171 i) := by decide +kernel

theorem shortFits171 :
    ∀ i, Fits (merged171 i) (fun s => ray Rays.rec171 anchor171 i (split s)) := by
  decide +kernel

theorem bound171 : Nine.Canonical (· < benchmark) 27648864311 :=
  six_compare Rays.rec171 canonical171 anchor171 original171 merged171
    binding171 anchors171 longFits171 shortFits171

/- Twelve-contact ID 316. -/
def canonical316 : Place :=
  ⟨⟨![5,0,4,2,3,1,6], ![1,5,3,4,2,0,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,1,-1]⟩

def anchor316 : Place :=
  ⟨⟨![3,4,6,0,1,2,5], ![3,4,5,0,1,6,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,-1,-1,1]⟩

def original316 : Fin 17 → Form 7 :=
  ![⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,-1,1])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,1,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,1,0,1,-1,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩]

def merged316 : Fin 17 → Form 6 :=
  ![⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,-1,1,-1,1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,0,1])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![1,0,-1,1,-1,1])]⟩,
    ⟨1,[]⟩]

theorem binding316 :
    Transport.mask canonical316.σ canonical316.d (Interpolation.retained 0 156525) =
      unpack 116417102595 := by decide +kernel

theorem anchors316 : Anchors anchor316 (Interpolation.retained 0 156525) := by decide +kernel

theorem longFits316 :
    ∀ i, Fits (original316 i) (ray Rays.rec316 anchor316 i) := by decide +kernel

theorem shortFits316 :
    ∀ i, Fits (merged316 i) (fun s => ray Rays.rec316 anchor316 i (split s)) := by
  decide +kernel

theorem bound316 : Nine.Canonical (· < benchmark) 116417102595 :=
  six_compare Rays.rec316 canonical316 anchor316 original316 merged316
    binding316 anchors316 longFits316 shortFits316

/- Twelve-contact ID 459. -/
def canonical459 : Place :=
  ⟨⟨![2,3,1,5,6,4,0], ![6,2,0,1,5,3,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,1,-1,-1]⟩

def anchor459 : Place :=
  ⟨⟨![0,1,4,2,3,5,6], ![0,1,3,4,2,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

def original459 : Fin 14 → Form 7 :=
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
    ⟨1,[(1,![0,0,1,0,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,0,1,-1])]⟩,
    ⟨1162529615940,[(13839638285,![12,7,0,7,-7,-7,0]), (145680403,![0,95,0,-49,-35,-35,84]), (13839638285,![0,0,12,7,-7,7,-7]), (73987,![0,0,0,1969,-385,-1715,791]), (1924890,![0,0,0,0,482,-245,-245]), (1326390,![0,0,0,0,0,307,-175]), (84390237360,![0,0,0,0,0,0,1])]⟩]

def merged459 : Fin 14 → Form 6 :=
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
    ⟨1,[(1,![0,1,0,-1,1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,1,-1])]⟩,
    ⟨2,[(2,![1,0,1,0,0,-1]), (1,![0,2,1,-1,1,-1]), (1,![0,0,1,-1,-1,1])]⟩]

theorem binding459 :
    Transport.mask canonical459.σ canonical459.d (Interpolation.retained 0 674035) =
      unpack 382570857227 := by decide +kernel

theorem anchors459 : Anchors anchor459 (Interpolation.retained 0 674035) := by decide +kernel

theorem longFits459 :
    ∀ i, Fits (original459 i) (ray Rays.rec459 anchor459 i) := by decide +kernel

theorem shortFits459 :
    ∀ i, Fits (merged459 i) (fun s => ray Rays.rec459 anchor459 i (split s)) := by
  decide +kernel

theorem bound459 : Nine.Canonical (· < benchmark) 382570857227 :=
  six_compare Rays.rec459 canonical459 anchor459 original459 merged459
    binding459 anchors459 longFits459 shortFits459

/- Twelve-contact ID 842. -/
def canonical842 : Place :=
  ⟨⟨![3,1,0,2,6,5,4], ![2,1,3,0,6,5,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,1,1]⟩

def anchor842 : Place :=
  ⟨⟨![4,5,6,0,1,2,3], ![3,4,5,6,0,1,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,-1,-1,-1]⟩

def original842 : Fin 19 → Form 7 :=
  ![⟨1,[(1,![0,0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,0,1,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,0,0,1,-1,1])]⟩,
    ⟨1,[(1,![0,0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,0,1,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,0,1,1,-1,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,-1,1,-1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,-1,1,0,-1])]⟩,
    ⟨1,[(1,![1,1,0,-1,0,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,-1,1,-1])]⟩]

def merged842 : Fin 19 → Form 6 :=
  ![⟨1,[(1,![0,1,1,-1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,1])]⟩,
    ⟨1,[(1,![0,1,1,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,1,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,1,-1])]⟩,
    ⟨1,[(1,![0,1,1,-1,1,-1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,-1,1,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,1,-1,0,1])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,1])]⟩]

theorem binding842 :
    Transport.mask canonical842.σ canonical842.d (Interpolation.retained 0 142709) =
      unpack 6597076059767 := by decide +kernel

theorem anchors842 : Anchors anchor842 (Interpolation.retained 0 142709) := by decide +kernel

theorem longFits842 :
    ∀ i, Fits (original842 i) (ray Rays.rec842 anchor842 i) := by decide +kernel

theorem shortFits842 :
    ∀ i, Fits (merged842 i) (fun s => ray Rays.rec842 anchor842 i (split s)) := by
  decide +kernel

theorem bound842 : Nine.Canonical (· < benchmark) 6597076059767 :=
  six_compare Rays.rec842 canonical842 anchor842 original842 merged842
    binding842 anchors842 longFits842 shortFits842

end QubitSettings.Seven.Census.Deletion.Ten.Six
