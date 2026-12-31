import QubitMeasurements.Seven.SingleLoss

/-! Signed pullback, both frame budgets and homogeneous rescaling for a single agreeing word. -/

namespace QubitSettings.Seven.Census.Thirteen.Single

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

def place : SixContacts.Place := ⟨Equiv.refl _,1⟩

def ray (p : Packet) := SixContacts.ray p.family place
def cut (p : Packet) (a : Fin p.n) (s : Fin 6 → ℤˣ) := ray p a (SixContacts.split s)

structure Checked (p : Packet) (r : Fin 64) (A : Fin p.n → Fin 7 → ℤ)
    (B : Fin p.n → Fin 6 → ℤ) : Prop where
  key : p.triple ∈ keys13
  mark : Mark (retained p.chamber p.deleted) r
  full : Twin.FitsTable A (ray p)
  short : Twin.FitsTable B (cut p)
  index : 0 < p.n

theorem budget {n m : ℕ} (x : Fin n → V3) (A : Fin m → Fin n → ℤ)
    (q : Fin m → (Fin n → ℤˣ) → ℤ) (c : Fin m → ℝ) (ht : Twin.FitsTable A q)
    (hc : ∀ a, 0 ≤ c a) (hm : 0 < m)
    (hs : ∀ s : Fin n → ℤˣ, 1 - ‖∑ i, s i • x i‖ ^ 2 = ∑ a, c a * (q a s : ℝ)) :
    0 ≤ Twin.allowance x := by
  obtain ⟨u,hu⟩ := directions_exist x
  have hw : ∀ a, 0 ≤ c a / 8 := fun a => div_nonneg (hc a) (by norm_num)
  refine le_trans (add_nonneg (mul_nonneg (by norm_num) (error_nonneg x u))
    (mul_nonneg (mul_nonneg (by norm_num) (hw ⟨0,hm⟩)) (sq_nonneg _)))
    (Twin.frame_bound hu A q (fun a => c a / 8) ht hw ?_ ⟨0,hm⟩)
  intro s
  rw [hs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

variable {p : Packet} {r : Fin 64} {A : Fin p.n → Fin 7 → ℤ}
  {B : Fin p.n → Fin 6 → ℤ} {x : Fin 7 → V3}

theorem Checked.scene (h : Checked p r A B)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (retained p.chamber p.deleted)) :
    Scene x (retained p.chamber p.deleted) r := by
  obtain ⟨c,hp,hs⟩ := SixContacts.on_face p.family place hc (fun t ht => (he t).mpr ht)
  have hid : Transport.switch place.σ place.d x = x := by
    funext i
    simp [place,Transport.switch]
  rw [hid] at hs
  refine ⟨hc,he,h.mark,budget x A _ c h.full hp h.index hs,
    budget _ B _ c h.short hp h.index ?_⟩
  intro s
  rw [SixContacts.merge_eq]
  exact hs _

theorem Checked.strict (h : Checked p r A B) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack p.key))) :
    normSum x < R 7 := by
  obtain ⟨τ,b,hb⟩ := p.binding h.key
  let y := Transport.switch τ b (Transport.switch σ d x)
  have hy : maxSignedSum y ≤ 1 := by
    unfold y
    rwa [(Transport.switch_related τ b _).cap,(Transport.switch_related σ d _).cap]
  have ht : Transport.Exact y (retained p.chamber p.deleted) := by
    unfold y
    rwa [Transport.exact_switch_iff,hb,Transport.exact_switch_iff]
  refine lt_of_le_of_ne ((isGreatest_R 7).2 ⟨x,hc,rfl⟩) fun ho =>
    (h.scene hy ht).exclude ?_
  unfold y
  rw [(Transport.switch_related τ b _).length,(Transport.switch_related σ d _).length,ho]

theorem Checked.ratio (h : Checked p r A B) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    (hx : x ≠ 0) (he : SixContacts.AtMax x (Transport.mask σ d (unpack p.key))) :
    normSum x / maxSignedSum x < R 7 := by
  obtain ⟨y,hc,ht,hl⟩ := SixContacts.rescale hx he
  rw [← hl]
  exact h.strict σ d hc ht

end

end QubitSettings.Seven.Census.Thirteen.Single
