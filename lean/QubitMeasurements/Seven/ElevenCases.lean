import QubitMeasurements.Seven.ElevenLift
import QubitMeasurements.Seven.FifteenBodyEndpoint
import QubitMeasurements.Seven.FourteenCases10
import QubitMeasurements.Seven.FourteenCases11
import QubitMeasurements.Seven.FourteenCases12

/-! One missing type-I word and one missing type-II word in each oriented chart. -/

namespace QubitSettings.Seven.Census.Fourteen.Eleven

open Thirteen
open SixContacts A4
open MarkedPair (scaled size scale scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum
  length_bound)
noncomputable section

local notation "Idx" => Fin 7
local notation "V3" => EuclideanSpace ℝ (Fin 3)
variable {x : Idx → V3}

open Interpolation
variable (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def chart188 : Place :=
  ⟨⟨![0,6,2,1,5,3,4], ![0,3,2,5,6,4,1],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,-1,-1,-1,-1]⟩

def key188 : Place :=
  ⟨⟨![3,1,6,2,5,4,0], ![6,1,3,0,5,4,2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,-1,1,1,1,1]⟩

theorem chamber_binding188 :
    Transport.mask chart188.σ chart188.d ((CubeWinner.face.erase 23).erase 62) =
      retained 2 1675364 := by decide +kernel

theorem key_binding188 :
    Transport.mask key188.σ key188.d (retained 2 1675364) =
      unpack 1171236074090725899 := by decide +kernel

def assignment188 : Fin 8 → Fin 11 := ![1,2,4,5,8,6,0,3]

theorem fit188 : Fit checked188.family chart188 assignment188 := by
  constructor <;> decide +kernel

theorem benchmark188 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 1171236074090725899))) :
    normSum x < benchmark :=
  fit188.bound key188 key_binding188 σ d hc he

theorem benchmark188_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 1171236074090725899))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark188 σ d hc ht)

def chart206 : Place :=
  ⟨⟨![3,4,5,0,1,2,6], ![3,4,5,0,1,2,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,-1,1,1,-1]⟩

def key206 : Place :=
  ⟨⟨![1,6,3,4,0,2,5], ![4,0,5,2,3,6,1],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,1,1,1]⟩

theorem chamber_binding206 :
    Transport.mask chart206.σ chart206.d ((CubeWinner.face.erase 23).erase 32) =
      retained 1 889861 := by decide +kernel

theorem key_binding206 :
    Transport.mask key206.σ key206.d (retained 1 889861) =
      unpack 2884557820483613207 := by decide +kernel

def assignment206 : Fin 8 → Fin 11 := ![4,2,8,1,5,7,0,3]

theorem fit206 : Fit checked206.family chart206 assignment206 := by
  constructor <;> decide +kernel

theorem benchmark206 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 2884557820483613207))) :
    normSum x < benchmark :=
  fit206.bound key206 key_binding206 σ d hc he

theorem benchmark206_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 2884557820483613207))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark206 σ d hc ht)

def chart231 : Place :=
  ⟨⟨![0,1,2,3,4,5,6], ![0,1,2,3,4,5,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,1,1,1,1]⟩

def key231 : Place :=
  ⟨⟨![5,1,2,0,4,3,6], ![3,1,2,5,4,0,6],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![-1,1,1,1,1,1,-1]⟩

theorem chamber_binding231 :
    Transport.mask chart231.σ chart231.d ((CubeWinner.face.erase 7).erase 23) =
      retained 2 792089 := by decide +kernel

theorem key_binding231 :
    Transport.mask key231.σ key231.d (retained 2 792089) =
      unpack 5478633404872266775 := by decide +kernel

def assignment231 : Fin 9 → Fin 11 := ![0,1,2,3,4,9,5,8,10]

theorem fit231 : Fit checked231.family chart231 assignment231 := by
  constructor <;> decide +kernel

theorem benchmark231 (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 5478633404872266775))) :
    normSum x < benchmark :=
  fit231.bound key231 key_binding231 σ d hc he

theorem benchmark231_ratio (hx : x ≠ 0)
    (he : AtMax x (Transport.mask σ d (unpack 5478633404872266775))) :
    normSum x / maxSignedSum x < benchmark := by
  obtain ⟨hc,ht,hl⟩ := Rectangle.normalize_spec hx he
  exact hl.symm.trans_lt (benchmark231 σ d hc ht)

end

end QubitSettings.Seven.Census.Fourteen.Eleven
