import QubitMeasurements.Seven.CensusWalkIndex

/-! Exact table and deletion addresses for the largest passing sets. Six addresses encode three distinct literal masks in one signed orbit. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

open ContactRank (Passes)

def addresses : List (Fin 11 × ℕ) :=
  [(6,1253664),(6,665857),(7,338177),(8,1245984),(8,660225),(10,410178)]

theorem six_addresses : addresses.Nodup ∧ addresses.length = 6 := by decide +kernel

def found (a : Fin 11) (t : ℕ) : Bool :=
  addresses.any fun p => decide (p.1 = a ∧ p.2 < 2^22 ∧ kept a p.2 = unpack t)

set_option maxHeartbeats 6000000 in
theorem lookup : ∀ a : Fin 11,
    (unpack 12696070262102196363 ⊆ (template a).toFinset → found a 12696070262102196363 = true) ∧
    (unpack 15037801332993982602 ⊆ (template a).toFinset → found a 15037801332993982602 = true) ∧
    (unpack 15010920616599519373 ⊆ (template a).toFinset → found a 15010920616599519373 = true) := by
  decide +kernel

theorem listed_masks : addresses.all (fun p =>
    decide (p.2 < 2^22 ∧ (kept p.1 p.2 = unpack 12696070262102196363 ∨
      kept p.1 p.2 = unpack 15037801332993982602 ∨
      kept p.1 p.2 = unpack 15010920616599519373))) = true := by
  decide +kernel

theorem located {a : Fin 11} {m : ℕ} (hm : m < 2^22)
    (h : Shown (kept a m)) : (a,m) ∈ addresses := by
  obtain ⟨t,ht,he⟩ := h
  have hs := subset a m
  rw [he] at hs
  have h0 : found a t = true := by
    simp only [high,decide_eq_true_eq] at ht
    rcases ht with rfl | rfl | rfl
    · exact (lookup a).1 hs
    · exact (lookup a).2.1 hs
    · exact (lookup a).2.2 hs
  obtain ⟨⟨u,n⟩,hu,eq⟩ := List.any_eq_true.mp h0
  simp only [decide_eq_true_eq] at eq
  obtain ⟨rfl,hn,he'⟩ := eq
  have e := unique_mask hm hn (he.trans he'.symm)
  exact e.symm ▸ hu

theorem positive_address {a : Fin 11} {m : ℕ} (h : (a,m) ∈ addresses) :
    m < 2^22 ∧ Orbit CubeWinner.key (kept a m) := by
  have ht := List.all_eq_true.mp listed_masks _ h
  simp only [decide_eq_true_eq] at ht
  refine ⟨ht.1,Shown.orbit ?_⟩
  rcases ht.2 with hf | hf | hf
  · exact ⟨12696070262102196363,by decide +kernel,hf⟩
  · exact ⟨15037801332993982602,by decide +kernel,hf⟩
  · exact ⟨15010920616599519373,by decide +kernel,hf⟩

theorem exact_upper (a : Fin 11) (m : ℕ) :
    (m < 2^22 ∧ Passes (kept a m) ∧ 16 ≤ (kept a m).card) ↔ (a,m) ∈ addresses := by
  constructor
  · rintro ⟨hm,hp,hc⟩
    exact located hm (shown_of_large (subset a m) hp hc)
  · intro h
    obtain ⟨hm,ho⟩ := positive_address h
    exact ⟨hm,ho.tests.1,ho.sixteen.ge⟩

end QubitSettings.Seven.Census.Deletion
