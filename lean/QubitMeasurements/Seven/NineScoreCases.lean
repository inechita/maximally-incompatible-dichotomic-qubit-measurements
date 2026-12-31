import QubitMeasurements.Seven.NineScoreLift
import QubitMeasurements.Seven.FifteenBodyEndpoint
import QubitMeasurements.Seven.ThirteenNext1015
import QubitMeasurements.Seven.ThirteenNext1040
import QubitMeasurements.Seven.ThirteenNext1059
import QubitMeasurements.Seven.ThirteenNext1180

/-! In the signed cube charts, ID 1057 has all twelve type-I contacts.
Each other chart omits word 23 and two body words. -/

namespace QubitSettings.Seven.Census.Thirteen.NineScore

open SixContacts A4 Interpolation
noncomputable section

local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Fin 7 → V3}
variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
set_option maxRecDepth 16384
set_option maxHeartbeats 9000000

def chart1017 : Place :=
  ⟨⟨![0,1,4,6,5,3,2], ![0,1,6,5,2,4,3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,-1,-1,-1,-1]⟩

def key1017 : Place :=
  ⟨⟨![4,1,6,2,5,3,0], ![6,1,3,5,0,4,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,1,1,1]⟩

theorem chamber_binding1017 :
    Transport.mask chart1017.σ chart1017.d
      (((CubeWinner.face.erase 23).erase 7).erase 62) =
        retained 2 1677350 := by decide +kernel

theorem key_binding1017 :
    Transport.mask key1017.σ key1017.d (retained 2 1677350) =
      unpack 2306441220983750679 := by decide +kernel

def assignment1017 : Fin 11 → Fin 17 := ![6,8,4,5,2,9,11,3,0,10,1]

theorem fit1017 : Fit checked1017.family chart1017 assignment1017 := by
  constructor <;> decide +kernel

theorem benchmark1017 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 2306441220983750679))) :
    normSum x < benchmark :=
  fit1017.bound key1017 key_binding1017 σ d hc he

theorem benchmark1017_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 2306441220983750679))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark1017 σ d hc ht)

def chart1057 : Place :=
  ⟨⟨![0,1,5,3,4,6,2], ![0,1,6,3,4,2,5],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,1,-1]⟩

def key1057 : Place :=
  ⟨⟨![6,1,5,0,4,3,2], ![3,1,6,5,4,2,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,1,1,1]⟩

theorem chamber_binding1057 :
    Transport.mask chart1057.σ chart1057.d
      (((CubeWinner.face.erase 7).erase 32).erase 51) =
        retained 2 1677604 := by decide +kernel

theorem key_binding1057 :
    Transport.mask key1057.σ key1057.d (retained 2 1677604) =
      unpack 2882875533871415319 := by decide +kernel

def assignment1057 : Fin 12 → Fin 17 := ![7,8,2,3,4,9,12,13,14,5,15,0]

theorem fit1057 : Fit checked1057.family chart1057 assignment1057 := by
  constructor <;> decide +kernel

theorem benchmark1057 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 2882875533871415319))) :
    normSum x < benchmark :=
  fit1057.bound key1057 key_binding1057 σ d hc he

theorem benchmark1057_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 2882875533871415319))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark1057 σ d hc ht)

def chart1064 : Place :=
  ⟨⟨![1,0,5,4,3,2,6], ![1,0,5,4,3,2,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,-1,-1,-1,1]⟩

def key1064 : Place :=
  ⟨⟨![1,6,3,5,0,2,4], ![4,0,5,2,6,3,1],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,1,1,1]⟩

theorem chamber_binding1064 :
    Transport.mask chart1064.σ chart1064.d
      (((CubeWinner.face.erase 23).erase 32).erase 51) =
        retained 1 889989 := by decide +kernel

theorem key_binding1064 :
    Transport.mask key1064.σ key1064.d (retained 1 889989) =
      unpack 2891313237104528919 := by decide +kernel

def assignment1064 : Fin 10 → Fin 17 := ![4,0,3,1,7,5,15,14,2,8]

theorem fit1064 : Fit checked1064.family chart1064 assignment1064 := by
  constructor <;> decide +kernel

theorem benchmark1064 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 2891313237104528919))) :
    normSum x < benchmark :=
  fit1064.bound key1064 key_binding1064 σ d hc he

theorem benchmark1064_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 2891313237104528919))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark1064 σ d hc ht)

def chart1192 : Place :=
  ⟨⟨![3,4,5,0,1,2,6], ![3,4,5,0,1,2,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,-1,-1,1]⟩

def key1192 : Place :=
  ⟨⟨![1,5,2,4,0,3,6], ![4,0,2,5,3,1,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,1,1,1]⟩

theorem chamber_binding1192 :
    Transport.mask chart1192.σ chart1192.d
      (((CubeWinner.face.erase 23).erase 7).erase 32) =
        retained 1 889869 := by decide +kernel

theorem key_binding1192 :
    Transport.mask key1192.σ key1192.d (retained 1 889869) =
      unpack 5189281526861529111 := by decide +kernel

def assignment1192 : Fin 11 → Fin 17 := ![4,2,8,1,5,7,0,9,3,10,13]

theorem fit1192 : Fit checked1192.family chart1192 assignment1192 := by
  constructor <;> decide +kernel

theorem benchmark1192 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 5189281526861529111))) :
    normSum x < benchmark :=
  fit1192.bound key1192 key_binding1192 σ d hc he

theorem benchmark1192_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 5189281526861529111))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark1192 σ d hc ht)

def chart1194 : Place :=
  ⟨⟨![3,4,5,0,1,2,6], ![3,4,5,0,1,2,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,1,-1,-1,1]⟩

def key1194 : Place :=
  ⟨⟨![0,6,1,3,2,5,4], ![0,2,4,3,6,5,1],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,1,1,-1]⟩

theorem chamber_binding1194 :
    Transport.mask chart1194.σ chart1194.d
      (((CubeWinner.face.erase 23).erase 32).erase 62) =
        retained 1 2987013 := by decide +kernel

theorem key_binding1194 :
    Transport.mask key1194.σ key1194.d (retained 1 2987013) =
      unpack 5189343125416181783 := by decide +kernel

def assignment1194 : Fin 10 → Fin 17 := ![4,2,8,1,5,7,0,6,3,16]

theorem fit1194 : Fit checked1194.family chart1194 assignment1194 := by
  constructor <;> decide +kernel

theorem benchmark1194 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 5189343125416181783))) :
    normSum x < benchmark :=
  fit1194.bound key1194 key_binding1194 σ d hc he

theorem benchmark1194_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 5189343125416181783))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark1194 σ d hc ht)

end

end QubitSettings.Seven.Census.Thirteen.NineScore
