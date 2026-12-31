import QubitMeasurements.Seven.NineExtraLift
import QubitMeasurements.Seven.ThirteenNext0440
import QubitMeasurements.Seven.ThirteenNext0500
import QubitMeasurements.Seven.ThirteenNext0880
import QubitMeasurements.Seven.ThirteenNext0940
import QubitMeasurements.Seven.ThirteenNext1340

/-! Five omissions in the common frame. Every signed image is covered. -/

namespace QubitSettings.Seven.Census.Thirteen.NineExtra

open SixContacts A4 Interpolation
noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Fin 7 → V3}
variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
set_option maxRecDepth 16384
set_option maxHeartbeats 9000000

def chart447 : Place :=
  ⟨⟨![6,3,2,5,0,1,4], ![4,5,2,1,6,3,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,-1,-1,-1,1,-1,1]⟩

def key447 : Place :=
  ⟨⟨![3,4,1,0,6,5,2], ![3,2,6,0,1,5,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,1,1,-1]⟩

theorem chamber_binding447 :
    Transport.mask chart447.σ chart447.d
      (((CubeWinner.face.erase 1).erase 31).erase 35) =
        retained 1 2954769 := by decide +kernel

theorem key_binding447 :
    Transport.mask key447.σ key447.d (retained 1 2954769) =
      unpack 281526533206229 := by decide +kernel

def assignment447 : Fin 10 → Fin 14 := ![4,9,7,1,5,6,0,2,3,8]

theorem fit447 : Fit checked0447.family chart447 assignment447 := by
  constructor <;> decide +kernel

theorem benchmark447 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 281526533206229))) :
    normSum x < benchmark :=
  fit447.bound key447 key_binding447 σ d hc he

theorem benchmark447_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 281526533206229))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark447 σ d hc ht)

def chart505 : Place :=
  ⟨⟨![2,1,6,5,0,3,4], ![4,1,0,5,6,3,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,-1,-1,1,1,1]⟩

def key505 : Place :=
  ⟨⟨![4,5,0,2,6,1,3], ![2,5,3,6,0,1,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,1,1,-1]⟩

theorem chamber_binding505 :
    Transport.mask chart505.σ chart505.d
      (((CubeWinner.face.erase 1).erase 31).erase 48) =
        retained 1 857873 := by decide +kernel

theorem key_binding505 :
    Transport.mask key505.σ key505.d (retained 1 857873) =
      unpack 563164752135507 := by decide +kernel

def assignment505 : Fin 10 → Fin 14 := ![0,1,2,3,4,5,6,10,7,8]

theorem fit505 : Fit checked0505.family chart505 assignment505 := by
  constructor <;> decide +kernel

theorem benchmark505 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 563164752135507))) :
    normSum x < benchmark :=
  fit505.bound key505 key_binding505 σ d hc he

theorem benchmark505_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 563164752135507))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark505 σ d hc ht)

def chart880 : Place :=
  ⟨⟨![2,6,4,3,0,1,5], ![4,5,0,3,2,6,1],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,-1,-1]⟩

def key880 : Place :=
  ⟨⟨![3,1,6,5,4,2,0], ![6,1,5,0,4,3,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,-1,1,1,1,1]⟩

theorem chamber_binding880 :
    Transport.mask chart880.σ chart880.d
      (((CubeWinner.face.erase 1).erase 35).erase 51) =
        retained 2 1675366 := by decide +kernel

theorem key_binding880 :
    Transport.mask key880.σ key880.d (retained 2 1675366) =
      unpack 360289091180298983 := by decide +kernel

def assignment880 : Fin 10 → Fin 14 := ![2,3,5,6,7,11,1,4,12,9]

theorem fit880 : Fit checked0880.family chart880 assignment880 := by
  constructor <;> decide +kernel

theorem benchmark880 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 360289091180298983))) :
    normSum x < benchmark :=
  fit880.bound key880 key_binding880 σ d hc he

theorem benchmark880_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 360289091180298983))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark880 σ d hc ht)

def chart946 : Place :=
  ⟨⟨![6,0,5,2,3,4,1], ![1,6,3,4,5,2,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,-1,-1,-1,1]⟩

def key946 : Place :=
  ⟨⟨![0,6,5,4,1,2,3], ![0,4,5,6,3,2,1],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,-1,-1,-1]⟩

theorem chamber_binding946 :
    Transport.mask chart946.σ chart946.d
      (((CubeWinner.face.erase 1).erase 7).erase 35) =
        retained 1 1938437 := by decide +kernel

theorem key_binding946 :
    Transport.mask key946.σ key946.d (retained 1 1938437) =
      unpack 721561145747439835 := by decide +kernel

def assignment946 : Fin 9 → Fin 14 := ![5,7,2,3,9,6,13,4,1]

theorem fit946 : Fit checked0946.family chart946 assignment946 := by
  constructor <;> decide +kernel

theorem benchmark946 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 721561145747439835))) :
    normSum x < benchmark :=
  fit946.bound key946 key_binding946 σ d hc he

theorem benchmark946_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 721561145747439835))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark946 σ d hc ht)

def chart1344 : Place :=
  ⟨⟨![2,1,4,3,5,6,0], ![6,1,0,3,2,4,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,1,1,-1]⟩

def key1344 : Place :=
  ⟨⟨![2,3,6,0,4,5,1], ![3,6,0,1,4,5,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,1,-1,-1]⟩

theorem chamber_binding1344 :
    Transport.mask chart1344.σ chart1344.d
      (((CubeWinner.face.erase 1).erase 31).erase 51) =
        retained 2 1676388 := by decide +kernel

theorem key_binding1344 :
    Transport.mask key1344.σ key1344.d (retained 2 1676388) =
      unpack 9800967508780394539 := by decide +kernel

def assignment1344 : Fin 10 → Fin 14 := ![2,0,1,5,6,4,11,3,7,8]

theorem fit1344 : Fit checked1344.family chart1344 assignment1344 := by
  constructor <;> decide +kernel

theorem benchmark1344 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 9800967508780394539))) :
    normSum x < benchmark :=
  fit1344.bound key1344 key_binding1344 σ d hc he

theorem benchmark1344_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 9800967508780394539))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark1344 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.NineExtra
