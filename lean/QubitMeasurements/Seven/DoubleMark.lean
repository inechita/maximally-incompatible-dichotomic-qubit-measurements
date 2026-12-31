import QubitMeasurements.Seven.SixResults

/-!
# The doubled contacts of Appendix E.6

Order the columns A, B, X, Y, Z, D₁, D₂. The first eight words
are the doubled marking. Both thirteen-contact masks also supply
the last two words. Keep them explicit to justify a stronger estimate.
-/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

open Interpolation

def words : Fin 10 → Fin 7 → ℤˣ :=
  ![![1,1,1,1,1,1,1], ![1,1,1,1,1,-1,-1],
    ![1,-1,1,1,1,1,1], ![1,-1,1,1,1,-1,-1],
    ![-1,1,1,1,1,1,1], ![-1,1,1,1,1,-1,-1],
    ![1,-1,-1,1,1,1,1], ![-1,1,-1,1,1,1,1],
    ![1,-1,-1,-1,1,1,1], ![1,-1,1,-1,1,-1,-1]]

def Marked (p : Place) (s : Finset (Fin 64)) : Prop := ∀ i, index p (words i) ∈ s

instance (p : Place) (s : Finset (Fin 64)) : Decidable (Marked p s) := by
  unfold Marked; infer_instance

structure Input (z : Fin 7 → V3) : Prop where
  cap : maxSignedSum z ≤ 1
  frame : Bound z
  tight : ∀ j, ‖∑ i, words j i • z i‖ ^ 2 = 1

def Admits (k : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (x : Fin 7 → V3),
    maxSignedSum x ≤ 1 → (∀ t ∈ Transport.mask σ d (unpack k), Slack.deficit x t = 0) →
      ∃ z, normSum z = normSum x ∧ Input z

theorem on_retained {n m : ℕ} {i : Fin 11} (f : Family n i m) (p : Place)
    (A : Fin n → Form 7) (hp : Marked p (retained i m))
    (ha : ∀ j, SixContacts.Fits (A j) (ray f p j))
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : ∀ t ∈ retained i m, Slack.deficit x t = 0) :
    Input (Transport.switch p.σ p.d x) := by
  obtain ⟨c,hc',hs⟩ := on_face f p hc he
  refine ⟨?_, from_slack _ A _ c ha hc' hs, fun j => ?_⟩
  · rwa [(Transport.switch_related p.σ p.d x).cap]
  · exact (sub_eq_zero.mp ((eval_index p x _).trans (he _ (hp j)))).symm

theorem pull (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    {A : Finset (Fin 64)} (he : ∀ t ∈ Transport.mask σ d A, Slack.deficit x t = 0) :
    ∀ t ∈ A, Slack.deficit (Transport.switch σ d x) t = 0 := by
  intro t ht
  rw [Transport.deficit_eq (O := LinearIsometryEquiv.refl ℝ V3) (σ := σ) (d := d)
    (x := Transport.switch σ d x) (y := x) (fun _ => rfl) t]
  exact he _ ((Transport.mem_mask σ d A t).mpr ht)

theorem apply_packet (q : Packet) (p : Place) (hq : q.triple ∈ keys13)
    (h : ∀ {y : Fin 7 → V3}, maxSignedSum y ≤ 1 →
      (∀ t ∈ retained q.chamber q.deleted, Slack.deficit y t = 0) →
        Input (Transport.switch p.σ p.d y)) : Admits q.key := by
  obtain ⟨τ,b,hb⟩ := q.binding hq
  intro σ d x hc he
  let y := Transport.switch τ b (Transport.switch σ d x)
  have hc' : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related τ b _).cap, (Transport.switch_related σ d _).cap]
  have ht := pull σ d he
  rw [← hb] at ht
  refine ⟨_, ?_, h hc' (pull τ b ht)⟩
  unfold y
  rw [(Transport.switch_related p.σ p.d _).length, (Transport.switch_related τ b _).length,
    (Transport.switch_related σ d _).length]

end QubitSettings.Seven.Census.Thirteen.Doubled
