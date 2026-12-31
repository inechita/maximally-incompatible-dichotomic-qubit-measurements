import QubitMeasurements.Seven.CensusWalkTree

/-! A single decision applies uniformly to every passing subset of a chamber with the declared lower cardinality bound. Deletion masks use the original positional convention. The traversal has no trusted leaf. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

open ContactRank (Passes)
open Transport (mask)

def Covers (a : Fin 11) (n : ℕ) (P : Finset W → Prop) : Prop :=
  ∀ S : Finset W, S ⊆ (template a).toFinset → Passes S → 22 ≤ S.card + n → P S

theorem traversal {a : Fin 11} {n w : ℕ} {b : Bank} {accept : Matcher}
    {P : Finset W → Prop} (hb : b.Valid a)
    (ha : ∀ t z, accept t z = true → P (unpack t))
    (hw : walk b accept 22 n 0 (pack (template a)) w = true) : Covers a n P := by
  intro S hs hp hc
  exact walk_sound (Bank.hit hb hp hs) ha (begin_bounds hs hc) hw

def kept (a : Fin 11) (m : ℕ) : Finset W := (retain m (template a)).toFinset

theorem subset (a : Fin 11) (m : ℕ) : kept a m ⊆ (template a).toFinset := by
  intro t ht
  obtain ⟨⟨u,i⟩,hu,he⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp ht)
  have hi : (template a)[i]? = some u := List.mem_zipIdx_iff_getElem?.mp hu
  split at he
  · contradiction
  · have e : u = t := Option.some.inj he
    exact List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨i,e ▸ hi⟩)

theorem small {S : Finset W} (h : S.card ≤ 11) : ¬ Passes S := fun hp => by
  have := hp.1
  omega

def Orbit (k : ℕ) (S : Finset W) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ), mask σ d (unpack k) = S

theorem orbit_card {S : Finset W} {k : ℕ} (h : Orbit k S) : S.card = (unpack k).card := by
  obtain ⟨σ,d,rfl⟩ := h
  exact Transport.card_mask σ d _

theorem orbit_pull {S : Finset W} {k : ℕ} {σ : Equiv.Perm (Fin 7)} {d : Fin 7 → ℤˣ}
    (h : Orbit k (mask σ d S)) : Orbit k S := by
  obtain ⟨τ,e,he⟩ := h
  let f := fun j => (d (σ.symm j))⁻¹
  have undo : mask σ.symm f (mask σ d S) = S := by
    ext u
    have r : Transport.perm σ.symm f (Transport.perm σ d u) = u :=
      Transport.move_back σ d u
    have h0 := Transport.mem_mask σ.symm f (mask σ d S) (Transport.perm σ d u)
    rw [r] at h0
    exact h0.trans (Transport.mem_mask σ d S u)
  rw [← he,Arrangement.mask_comp] at undo
  exact ⟨_,_,undo⟩

end QubitSettings.Seven.Census.Deletion
