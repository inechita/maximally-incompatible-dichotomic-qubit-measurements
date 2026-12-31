import QubitMeasurements.Seven.CoverResults

/-! Appendix E.4 with the three negative corners omitted. The final
three columns carry reversed signs so that the first type II word is
all positive, as required by the frame certificate. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

open Interpolation

def words : Fin 16 → Fin 7 → ℤˣ :=
  ![![1,1,1,1,1,1,1],
    ![1,-1,-1,-1,-1,1,1],
    ![-1,1,-1,-1,1,-1,1],
    ![-1,-1,1,-1,1,1,-1],
    ![1,1,1,1,-1,1,1],
    ![1,-1,1,1,-1,1,1],
    ![1,1,-1,1,-1,1,1],
    ![1,-1,-1,1,-1,1,1],
    ![1,1,1,1,1,-1,1],
    ![1,1,-1,1,1,-1,1],
    ![-1,1,1,1,1,-1,1],
    ![-1,1,-1,1,1,-1,1],
    ![1,1,1,1,1,1,-1],
    ![-1,1,1,1,1,1,-1],
    ![1,-1,1,1,1,1,-1],
    ![-1,-1,1,1,1,1,-1]]

def missing : Finset (Fin 16) := {7,11,15}

def Matches (p : Place) (s : Finset (Fin 64)) : Prop :=
  ∀ i, index p (words i) ∈ s ↔ i ∉ missing

instance (p : Place) (s : Finset (Fin 64)) : Decidable (Matches p s) := by
  unfold Matches; infer_instance

structure Input (z : Fin 7 → V3) : Prop where
  cap : maxSignedSum z ≤ 1
  frame : Bound z
  pattern : ∀ i, ‖∑ j, words i j • z j‖ ^ 2 = 1 ↔ i ∉ missing

def Admits (key : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3),
    maxSignedSum x ≤ 1 → Transport.Exact x (Transport.mask σ d (unpack key)) →
      ∃ z, normSum z = normSum x ∧ Omissions.Input z

theorem bind (q : Packet) (p : Place) (hq : q.triple ∈ keys13)
    (h : ∀ {y : Fin 7 → V3}, maxSignedSum y ≤ 1 →
      Transport.Exact y (retained q.chamber q.deleted) →
        Omissions.Input (Transport.switch p.σ p.d y)) : Admits q.key := by
  obtain ⟨τ,b,hb⟩ := q.binding hq
  intro σ d x hc he
  let y := Transport.switch τ b (Transport.switch σ d x)
  have hc' : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related τ b _).cap, (Transport.switch_related σ d _).cap]
  have he' : Transport.Exact y (retained q.chamber q.deleted) := by
    unfold y
    rwa [Transport.exact_switch_iff, hb, Transport.exact_switch_iff]
  refine ⟨_, ?_, h hc' he'⟩
  unfold y
  rw [(Transport.switch_related p.σ p.d _).length, (Transport.switch_related τ b _).length,
    (Transport.switch_related σ d _).length]

theorem gather {n m : ℕ} {i : Fin 11} (f : Family n i m) (p : Place)
    (A : Fin n → Form 7) (hp : Matches p (retained i m))
    (ha : ∀ j, SixContacts.Fits (A j) (ray f p j))
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained i m)) :
    Omissions.Input (Transport.switch p.σ p.d x) := by
  obtain ⟨c,hc',hs⟩ := on_face f p hc (fun t ht => (he t).mpr ht)
  refine ⟨?_, from_slack _ A _ c ha hc' hs, fun j => ?_⟩
  · rwa [(Transport.switch_related p.σ p.d x).cap]
  · rw [← hp j, ← he, ← eval_index, sub_eq_zero,eq_comm]

end QubitSettings.Seven.Census.Thirteen.Omissions
