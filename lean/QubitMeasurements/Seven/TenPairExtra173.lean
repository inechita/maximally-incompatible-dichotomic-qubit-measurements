import QubitMeasurements.Seven.TenA4Bridge
import QubitMeasurements.Seven.TenRaysBase

/-! Native placements, omitted-row prices, and integer frame payments. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Paired

open Thirteen.SixContacts (Place Form ray)

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000

section
open Thirteen Rays

def pivots173 : Pivots 15 where
  seeds := ![seed003,seed009,seed010,seed012,seed013,seed023,seed024,seed042,seed045,seed148,seed154,seed155,seed156,seed157,seed228]
  tree := fork 7 [(51, fork 8 [(53, fork 9 [(56, fork 14 [(1, fork 0 [(23, fork 5 [(47, fork 12 [(46, fork 3 [(31, fork 10 [(54, fork 13 [(30, leaf)])]), (54, fork 6 [(31, fork 13 [(22, leaf)])])])]), (46, fork 4 [(47, fork 3 [(31, fork 10 [(38, fork 13 [(30, leaf)])]), (38, fork 6 [(31, fork 13 [(6, leaf)])])])])]), (31, fork 1 [(23, fork 13 [(30, fork 4 [(15, fork 10 [(54, fork 12 [(46, leaf)])]), (54, fork 5 [(15, fork 12 [(38, leaf)])])])]), (46, fork 4 [(15, fork 10 [(38, fork 11 [(23, fork 13 [(14, leaf)])])])])]), (38, fork 1 [(23, fork 4 [(54, fork 5 [(46, fork 6 [(31, fork 13 [(6, leaf)])])])]), (46, fork 2 [(23, fork 4 [(54, fork 6 [(31, fork 13 [(6, leaf)])])]), (31, fork 4 [(15, fork 11 [(23, fork 13 [(14, leaf)])])])])]), (46, fork 2 [(23, fork 4 [(47, fork 3 [(31, fork 10 [(38, fork 13 [(14, leaf)])]), (38, fork 6 [(31, fork 13 [(6, leaf)])])])]), (31, fork 4 [(15, fork 10 [(38, fork 11 [(23, fork 13 [(14, leaf)])])])])])])])])])]

theorem certified173 : pivots173.Good 0 175219 := by decide +kernel

def native173 : Thirteen.Family 15 0 175219 := certified173.family

end

def key173 : Place :=
  ⟨⟨![4,2,0,1,6,5,3], ![2,3,1,6,0,5,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,-1,-1,-1,-1,1,-1]⟩

def orient173 : Place :=
  ⟨⟨![1,0,2,4,6,3,5], ![1,0,2,5,3,6,4],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩,
    ![1,1,1,-1,1,-1,1]⟩

def rows173 : Finset (Fin 64) := {7,15,33,35,40,42,43,46,47,48,49,56}

def original173 : Fin 15 → Form 7 :=
  ![⟨1,[(1,![1,0,-1,0,-1,0,0])]⟩,
    ⟨1,[(1,![1,0,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,0,0,0])]⟩,
    ⟨1,[(1,![1,0,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,0,1,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,1,0])]⟩,
    ⟨1,[(1,![0,0,1,1,0,0,1])]⟩,
    ⟨1,[(1,![0,0,0,1,0,-1,1])]⟩,
    ⟨1,[(1,![0,1,0,-1,1,0,0])]⟩,
    ⟨1,[(1,![0,1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![1,1,-1,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,1,1,0,1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,1,0,0])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,1])]⟩]

def reduced173 : Fin 15 → Form 6 :=
  ![⟨1,[(1,![1,0,0,0,1,-1])]⟩,
    ⟨1,[(1,![1,0,0,1,0,-1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0])]⟩,
    ⟨1,[(1,![0,0,0,-1,1,1])]⟩,
    ⟨1,[(1,![-1,0,0,-1,0,1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[(1,![0,1,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,1,-1,1,0,0])]⟩,
    ⟨1,[(1,![-1,-1,0,0,-1,0])]⟩,
    ⟨1,[(1,![-1,0,0,1,-1,0])]⟩,
    ⟨1,[(1,![0,0,0,1,-1,-1])]⟩,
    ⟨1,[(1,![-1,0,0,0,-1,1])]⟩,
    ⟨1,[]⟩,
    ⟨1,[]⟩]

theorem binding173 :
    Transport.mask key173.σ key173.d (Interpolation.retained 0 175219) =
      unpack 27648865543 := by decide +kernel

theorem positions173 : ∀ t : Fin 64,
    Thirteen.SixContacts.index orient173 (Slack.word t) ∈ Interpolation.retained 0 175219 ↔
      t ∈ rows173 := by decide +kernel

theorem pattern173 : Pattern rows173 := by
  constructor <;> decide +kernel

theorem price173 : ∀ j, ray native173 orient173 j (Slack.word 39) =
    if j = 9 then 1 else 0 := by decide +kernel

theorem longFits173 : ∀ j, Fits (original173 j) (ray native173 orient173 j) := by
  decide +kernel

theorem shortFits173 : ∀ j, Fits (reduced173 j)
    (fun s => ray native173 orient173 j (Thirteen.A4.splitSigns s)) := by
  decide +kernel

theorem bound173 : Nine.Canonical (· < R 7) 27648865543 :=
  paired_compare native173 key173 orient173 rows173 9 original173 reduced173
    binding173 positions173 pattern173 price173 longFits173 rfl shortFits173 rfl

variable {x : Fin 7 → EuclideanSpace ℝ (Fin 3)}

theorem signed173 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 27648865543))) :
    normSum x < R 7 :=
  Nine.signed bound173 σ d hc he

theorem ratio173 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0)
    (he : Thirteen.SixContacts.AtMax x (Transport.mask σ d (unpack 27648865543))) :
    normSum x / maxSignedSum x < R 7 :=
  Nine.signed_ratio bound173 σ d hx he

theorem wrong_key173 :
    Transport.mask key173.σ key173.d (Interpolation.retained 0 175219) ≠
      unpack 27648865544 := by decide +kernel

end QubitSettings.Seven.Census.Deletion.Ten.Paired
