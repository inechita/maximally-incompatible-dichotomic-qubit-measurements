import QubitMeasurements.Seven.TenA4Bridge
import QubitMeasurements.Seven.TenRaysBase

/-! Native placements, omitted-row prices, and integer frame payments. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Paired

open Thirteen.SixContacts (Place Form ray)

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

section
open Thirteen Rays

def pivots544 : Pivots 16 where
  seeds := ![seed003,seed007,seed009,seed010,seed012,seed013,seed023,seed024,seed045,seed148,seed149,seed154,seed155,seed156,seed157,seed228]
  tree := fork 8 [(59, fork 15 [(1, fork 1 [(38, fork 9 [(34, fork 10 [(39, fork 2 [(23, fork 5 [(54, fork 6 [(46, fork 7 [(31, fork 14 [(6, leaf)])])])]), (46, fork 3 [(23, fork 5 [(54, fork 7 [(31, fork 14 [(6, leaf)])])]), (31, fork 5 [(15, fork 12 [(23, fork 14 [(14, leaf)])])])])])])]), (39, fork 9 [(56, fork 0 [(23, fork 6 [(41, fork 13 [(46, fork 4 [(31, fork 11 [(54, fork 14 [(30, leaf)])]), (54, fork 7 [(31, fork 14 [(22, leaf)])])])]), (46, fork 5 [(41, fork 4 [(31, fork 11 [(38, fork 14 [(30, leaf)])]), (38, fork 7 [(31, fork 14 [(6, leaf)])])])])]), (31, fork 2 [(23, fork 14 [(30, fork 5 [(15, fork 11 [(54, fork 13 [(46, leaf)])]), (54, fork 6 [(15, fork 13 [(38, leaf)])])])]), (46, fork 5 [(15, fork 11 [(38, fork 12 [(23, fork 14 [(14, leaf)])])])])]), (38, fork 2 [(23, fork 5 [(54, fork 6 [(46, fork 7 [(31, fork 14 [(6, leaf)])])])]), (46, fork 3 [(23, fork 5 [(54, fork 7 [(31, fork 14 [(6, leaf)])])]), (31, fork 5 [(15, fork 12 [(23, fork 14 [(14, leaf)])])])])]), (46, fork 3 [(23, fork 5 [(41, fork 4 [(31, fork 11 [(38, fork 14 [(14, leaf)])]), (38, fork 7 [(31, fork 14 [(6, leaf)])])])]), (31, fork 5 [(15, fork 11 [(38, fork 12 [(23, fork 14 [(14, leaf)])])])])])])]), (46, fork 9 [(40, fork 10 [(39, fork 3 [(23, fork 5 [(41, fork 4 [(31, fork 11 [(38, fork 14 [(14, leaf)])]), (38, fork 7 [(31, fork 14 [(6, leaf)])])])]), (31, fork 5 [(15, fork 11 [(38, fork 12 [(23, fork 14 [(14, leaf)])])])])])])])])])]

theorem certified544 : pivots544.Good 0 167539 := by decide +kernel

def native544 : Thirteen.Family 16 0 167539 := certified544.family

end

def key544 : Place :=
  ⟨⟨![2,3,1,4,6,5,0], ![6,2,0,1,3,5,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,1,1,1,-1,-1]⟩

def orient544 : Place :=
  ⟨⟨![6,0,2,5,1,3,4], ![1,4,2,5,6,3,0],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,-1,-1,1,1,1]⟩

def rows544 : Finset (Fin 64) := {7,15,35,43,46,47,48,49,51,56,58,59}

def original544 : Fin 16 → Form 7 :=
  ![⟨1,[(1,![-1,0,1,0,1,0,0])]⟩,
    ⟨1,[(1,![0,0,1,0,1,0,1])]⟩,
    ⟨1,[(1,![0,0,1,0,1,1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,1,0,0])]⟩,
    ⟨1,[(1,![-1,0,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![-1,0,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![0,1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,0,-1,0,1,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,1,1,0,1,0,1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,1,0])]⟩,
    ⟨1,[(1,![1,1,1,0,1,1,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,0,0])]⟩]

def reduced544 : Fin 16 → Form 6 :=
  ![⟨1,[(1,![-1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,-1,0,-1,1])]⟩,
    ⟨1,[(1,![0,0,0,-1,-1,1])]⟩,
    ⟨1,[(1,![-1,0,0,0,-1,1])]⟩,
    ⟨1,[(1,![-1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![-1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![-1,0,0,1,0,-1])]⟩,
    ⟨1,[(1,![-1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,-1,1,-1,0,0])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,-1,0,-1,1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,0,0,-1,-1,1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![-1,-1,0,0,-1,0])]⟩]

theorem binding544 :
    Transport.mask key544.σ key544.d (Interpolation.retained 0 167539) =
      unpack 992221332229 := by decide +kernel

theorem positions544 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient544 (Slack.word t) ∈ Interpolation.retained 0 167539 ↔
      t ∈ rows544 := by decide +kernel

theorem pattern544 : Pattern rows544 := by
  constructor <;> decide +kernel

theorem price544 : ∀ j, ray native544 orient544 j (Slack.word 39) =
    if j = 15 then 1 else 0 := by decide +kernel

theorem longFits544 : ∀ j, Fits (original544 j) (ray native544 orient544 j) := by
  decide +kernel

theorem shortFits544 : ∀ j, Fits (reduced544 j)
    (fun s => ray native544 orient544 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound544 : Nine.Canonical (· < R 7) 992221332229 :=
  paired_compare native544 key544 orient544 rows544 15 original544 reduced544
    binding544 positions544 pattern544 price544 longFits544 rfl shortFits544 rfl

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed544 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 992221332229))) :
    normSum x < R 7 :=
  Nine.signed bound544 σ d hc he

theorem ratio544 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 992221332229))) :
    normSum x / maxSignedSum x < R 7 :=
  Nine.signed_ratio bound544 σ d hx he

theorem wrong_key544 :
    Transport.mask key544.σ key544.d (Interpolation.retained 0 167539) ≠
      unpack 992221332230 := by decide +kernel

end QubitSettings.Seven.Census.Deletion.Ten.Paired
