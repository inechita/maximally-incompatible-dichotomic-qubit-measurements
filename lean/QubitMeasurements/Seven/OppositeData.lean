import QubitMeasurements.Seven.OmitExclusion

/-! The third face of (13,411) omits the positive corner. The literal words and both signed reindexings are checked against the eleven-ray certificate. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions.Opposite

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open Interpolation

def missing : Finset (Fin 16) := {7,11,12}

def Matches (p : Place) (s : Finset (Fin 64)) : Prop :=
  ∀ i, index p (words i) ∈ s ↔ i ∉ missing

instance (p : Place) (s : Finset (Fin 64)) : Decidable (Matches p s) := by
  unfold Matches; infer_instance

structure Input (z : Fin 7 → V3) : Prop where
  cap : maxSignedSum z ≤ 1
  frame : Bound z
  pattern : ∀ i, ‖∑ j, words i j • z j‖ ^ 2 = 1 ↔ i ∉ missing

theorem gather {n m : ℕ} {i : Fin 11} (f : Family n i m) (p : Place)
    (A : Fin n → Form 7) (hp : Matches p (retained i m))
    (ha : ∀ j, SixContacts.Fits (A j) (ray f p j))
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained i m)) :
    Opposite.Input (Transport.switch p.σ p.d x) := by
  obtain ⟨c,hc',hs⟩ := on_face f p hc (fun t ht => (he t).mpr ht)
  refine ⟨?_, from_slack _ A _ c ha hc' hs, fun j => ?_⟩
  · rwa [(Transport.switch_related p.σ p.d x).cap]
  · rw [← hp j, ← he, ← eval_index, sub_eq_zero,eq_comm]

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def place411 : Place :=
  ⟨⟨![1,3,5,6,0,4,2],![4,0,6,1,5,2,3],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩,![1,1,-1,-1,1,-1,1]⟩

def forms411 : Fin 11 → Form 7 :=
  ![⟨1,[(1,![1,0,0,0,0,-1,-1])]⟩,
    ⟨1,[(1,![1,1,0,0,0,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,0,-1,0,-1])]⟩,
    ⟨1,[(1,![0,1,0,-1,0,1,0])]⟩,
    ⟨1,[(1,![0,0,1,0,-1,-1,0])]⟩,
    ⟨1,[(1,![1,0,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![0,0,1,-1,0,0,1])]⟩,
    ⟨1,[(1,![0,1,1,-1,0,0,0])]⟩,
    ⟨1,[(1,![1,1,1,-1,0,0,-1])]⟩,
    ⟨1314158614441229194667100,[(76851380961475391501,![171,0,100,-100,0,-100,-100]),
      (76851380961475391501,![0,171,100,-100,-100,0,-100]),
      (8316348984035861,![0,0,9241,2900,-7100,-7100,2900]),
      (3158731519821,![0,0,0,450211,-420000,-420000,-205900]),
      (265929929621,![0,0,0,0,1374311,924100,1214100]),
      (1523168149849461,![0,0,0,0,0,13441,7100]),
      (37555350449596052820741,![0,0,0,0,0,0,1])]⟩,
    ⟨1,[(1,![1,0,0,-1,1,0,0])]⟩]

theorem anchor411 : Matches place411 (retained 1 857745) := by decide +kernel
theorem literal411 : (fun i => index place411 (words i)) = ![7,51,32,62,56,48,58,50,3,1,35,33,23,55,31,63] := by decide +kernel
theorem frame411 : ∀ i, SixContacts.Fits (forms411 i) (ray checked0411.family place411 i) := by
  decide +kernel

def keyPlace : Place :=
  ⟨⟨![5,1,0,2,6,3,4],![2,1,3,5,6,0,4],by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩,![1,1,1,1,-1,-1,-1]⟩

theorem binding411 :
    Transport.mask keyPlace.σ keyPlace.d (retained 1 857745) = unpack 175933671902727 := by
  decide +kernel

def show411 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3) :=
  Transport.switch place411.σ place411.d
    (Transport.switch keyPlace.σ keyPlace.d (Transport.switch σ d x))

theorem identify411 (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (Transport.mask σ d (unpack 175933671902727))) :
    normSum (show411 σ d x) = normSum x ∧ Opposite.Input (show411 σ d x) := by
  unfold show411
  constructor
  · rw [(Transport.switch_related place411.σ place411.d _).length,
      (Transport.switch_related keyPlace.σ keyPlace.d _).length,
      (Transport.switch_related σ d _).length]
  · apply gather checked0411.family place411 forms411 anchor411 frame411
    · rwa [(Transport.switch_related keyPlace.σ keyPlace.d _).cap,
        (Transport.switch_related σ d _).cap]
    · rwa [Transport.exact_switch_iff,binding411,Transport.exact_switch_iff]

end

end QubitSettings.Seven.Census.Thirteen.Omissions.Opposite
