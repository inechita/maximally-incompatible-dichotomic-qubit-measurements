import QubitMeasurements.Seven.MinorFilter
import QubitMeasurements.Seven.MinorMixed

/-!
# Exact high-contact reduction by ordinary and mixed minors

All conclusions concern the supplied inventory. Neither realizability
of the three remaining lists nor coverage of all maximizers is needed.
-/

namespace QubitSettings.Seven.Census.Minor

open Cone Interpolation
local notation "V3" => EuclideanSpace ℝ (Fin 3)

def mixedKeys : List ℕ := [121232169757, 351861439979637]

def lastThree : List ℕ := [613053263964668179, 615305063778353427, 5478633404872283159]

theorem Mixed.Valid.no_orbit (p : High.Packet) {z : Fin p.n → ℕ}
    (hz : ∀ r, Cone.Normal.Fits p.chamber (p.chart.weights r) (z r))
    {s : Mixed} (h : s.Valid (decode z))
    (hp : (p.key, p.chamber, p.deleted) ∈ High.high)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack p.key)) := by
  intro he
  have hy := (Transport.realizable_iff σ d (unpack p.key)).mpr ⟨x, hc, he⟩
  rw [← High.high_eq] at hp
  obtain ⟨e, hm, hb⟩ := List.mem_map.mp hp
  obtain ⟨τ, b, ht, _⟩ := record_coverage (List.mem_filter.mp hm).1
  simp only [High.triple, Prod.mk.injEq] at hb
  rw [hb.1, hb.2.1, hb.2.2] at ht
  rw [← ht, ← Transport.realizable_iff] at hy
  obtain ⟨y, hyc, hye⟩ := hy
  obtain ⟨_, hc', hg⟩ := packet_represents p hz hyc hye
  exact h.exclude hg hc'

theorem no_mixed_orbit {k : ℕ} (hk : k ∈ mixedKeys)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (Transport.mask σ d (unpack k)) := by
  simp only [mixedKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact Mixed.Valid.no_orbit
      ⟨121232169757, 1, 606309, _, _, High.chart00, High.good00⟩
      High.fits00 valid00 (by decide +kernel) σ d hc
  · exact Mixed.Valid.no_orbit
      ⟨351861439979637, 2, 791573, _, _, High.chart09, High.good09⟩
      High.fits09 valid09 (by decide +kernel) σ d hc

theorem mixed_subset : mixedKeys.toFinset ⊆ survivors := by
  have h : ∀ k ∈ mixedKeys, k ∈ remaining := by decide +kernel
  intro k hk
  have hm := h k (List.mem_toFinset.mp hk)
  rw [← leftover] at hm
  obtain ⟨hh, hn⟩ := List.mem_filter.mp hm
  refine Finset.mem_sdiff.mpr ⟨?_, by simpa using hn⟩
  rw [← High.high_eq] at hh
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hh
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, (List.mem_filter.mp he).1, rfl⟩)

def afterMixed := survivors \ mixedKeys.toFinset

theorem afterMixed_card : afterMixed.card = 5911 := by
  rw [afterMixed, Finset.card_sdiff_of_subset mixed_subset, survivors_card,
    List.toFinset_card_of_nodup (show mixedKeys.Nodup by decide +kernel)]
  rfl

theorem filter_mixed (k : ℕ) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    (k ∈ Positive.inventory ∧ Transport.Exact x (Transport.mask σ d (unpack k))) ↔
    (k ∈ afterMixed ∧ Transport.Exact x (Transport.mask σ d (unpack k))) := by
  rw [filter_exact k σ d hc]
  exact ⟨fun ⟨hk, he⟩ => ⟨Finset.mem_sdiff.mpr ⟨hk, fun hn =>
    no_mixed_orbit (List.mem_toFinset.mp hn) σ d hc he⟩, he⟩,
    fun ⟨hk, he⟩ => ⟨(Finset.mem_sdiff.mp hk).1, he⟩⟩

theorem lastThree_card : lastThree.toFinset.card = 3 := by
  rw [List.toFinset_card_of_nodup (show lastThree.Nodup by decide +kernel)]
  rfl

/-- For a supplied key, exactness in any signed orientation and at
least fifteen tight pairs force membership in the three-element list. -/
theorem high_only_three {k : ℕ} (hk : k ∈ Positive.inventory)
    (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ) {x : Fin 7 → V3}
    (hc : maxSignedSum x ≤ 1) (he : Transport.Exact x (Transport.mask σ d (unpack k)))
    (hn : 15 ≤ (unpack k).card) : k ∈ lastThree := by
  have h : remaining.filter (fun k => !mixedKeys.contains k) = lastThree := by decide +kernel
  rw [← h]
  refine List.mem_filter.mpr ⟨high_only_five hk σ d hc he hn, ?_⟩
  have hh : k ∉ mixedKeys := fun e => no_mixed_orbit e σ d hc he
  simpa using hh

end QubitSettings.Seven.Census.Minor
