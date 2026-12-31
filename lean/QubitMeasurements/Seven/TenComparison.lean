import QubitMeasurements.Seven.LossEndpoint
import QubitMeasurements.Seven.TenIndex

/-!
# Exact comparison on the positive twelve-contact lists

A native chamber proof may be used directly. A canonical proof is equivalent
and gives the result for every signed permutation in either normalization.
The comparison predicate distinguishes a weak bound from a strict one.
-/

namespace QubitSettings.Seven.Census.Deletion.Ten

open ContactRank (contacts exact_contacts)
open Transport (Exact mask)
open Thirteen.SixContacts (AtMax)
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "W" => Fin 64
variable {p : ℝ → Prop} {k m : ℕ} {a : Fin 11}
variable {x : Fin 7 → V} {S : Finset W}

/-- Comparison in the original chamber rows, with all ties. -/
def Native (p : ℝ → Prop) (a : Fin 11) (m : ℕ) : Prop :=
  ∀ y : Fin 7 → V, maxSignedSum y ≤ 1 → Exact y (kept a m) → p (normSum y)

/-- One canonical fibre for each distinct positive key at this contact count. -/
def Remaining (p : ℝ → Prop) : Prop := ∀ k ∈ keyList, Nine.Canonical p k

theorem canonical_iff_native (h : (k,a,m) ∈ ledger) :
    Nine.Canonical p k ↔ Native p a m := by
  obtain ⟨_,_,σ,d,hs⟩ := address h
  change mask σ d (kept a m) = unpack k at hs
  have ht := Transport.inputs_iff σ d (kept a m) (fun c l => c ≤ 1 ∧ ¬ p l)
  rw [hs] at ht
  constructor
  · intro hc y hy he
    by_contra hn
    obtain ⟨z,⟨hz,hp⟩,hf⟩ := ht.mp ⟨y,⟨hy,hn⟩,he⟩
    exact hp (hc z hz hf)
  · intro hc y hy he
    by_contra hn
    obtain ⟨z,⟨hz,hp⟩,hf⟩ := ht.mpr ⟨y,⟨hy,hn⟩,he⟩
    exact hp (hc z hz hf)

theorem native_iff :
    Remaining p ↔ ∀ t ∈ ledger, Native p t.2.1 t.2.2 := by
  constructor
  · rintro h ⟨k,a,m⟩ ht
    exact (canonical_iff_native ht).mp
      (h k (List.mem_map.mpr ⟨(k,a,m),ht,rfl⟩))
  · intro h k hk
    obtain ⟨⟨k',a,m⟩,ht,rfl⟩ := List.mem_map.mp hk
    exact (canonical_iff_native (p := p) ht).mpr (h (k',a,m) ht)

theorem signed (h : Remaining p) (hk : k ∈ keyList)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (hc : maxSignedSum x ≤ 1)
    (he : Exact x (mask σ d (unpack k))) : p (normSum x) :=
  Nine.signed (h k hk) σ d hc he

theorem signed_ratio (h : Remaining p) (hk : k ∈ keyList)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) (hx : x ≠ 0)
    (he : AtMax x (mask σ d (unpack k))) : p (normSum x / maxSignedSum x) :=
  Nine.signed_ratio (h k hk) σ d hx he

/-- A nonempty exact contact set forces saturation, even with zero columns. -/
theorem cap_one (hc : maxSignedSum x ≤ 1) (he : Exact x S) (hn : S.Nonempty) :
    maxSignedSum x = 1 := by
  obtain ⟨t,ht⟩ := hn
  have hm : t ∈ contacts x := (exact_contacts x t).mp ((he t).mpr ht)
  have ht' : ‖∑ i, Slack.word t i • x i‖ = 1 := (Finset.mem_filter.mp hm).2
  exact le_antisymm hc (ht'.symm.trans_le
    (maxSignedSum_le_iff.mp (le_refl (maxSignedSum x)) (Slack.word t)))

/-- Return to the bounded 22-bit convention by encoding the retained subset.
This avoids any additional width assumption about a stored record. -/
theorem from_chambers (hp : ∀ r, r ≤ R 6 → p r) (h : Nine.Twelve p) :
    Remaining p := by
  refine (native_iff (p := p)).mpr ?_
  rintro ⟨k,a,m⟩ ht y hc he
  change Exact y (kept a m) at he
  have hn : (kept a m).card = 12 := (address ht).2.1
  rcases le_or_gt (normSum y) (R 6) with hg|hg
  · exact hp _ hg
  have hf := (gap_filters hc hg he hn.ge).1
  have hu := cap_one hc he (Finset.card_pos.mp (by rw [hn]; decide))
  obtain ⟨n,hn',heq⟩ := Arrangement.retain_subset _ (subset a m)
  rw [Interpolation.template_size] at hn'
  change kept a n = kept a m at heq
  exact h a n hn' (heq.symm ▸ hf) (heq.symm ▸ hn) y hu (heq.symm ▸ he)

end QubitSettings.Seven.Census.Deletion.Ten
