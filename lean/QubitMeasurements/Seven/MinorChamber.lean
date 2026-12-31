import QubitMeasurements.Seven.MinorModel

/-!
# From contact sets to exact Gram minors

The order of the two indices of a Gram entry is immaterial. The sign
is the signed Gram coordinate from the chamber, without the negation
used for a frame inequality. Exactness fixes the full list of tight words.
-/

namespace QubitSettings.Seven.Census.Minor

open Cone Interpolation

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- Index zero is reserved for the constant character. -/
def index (i j : Fin 7) : Fin 22 :=
  let a := min i.val j.val
  if i = j then 0 else Fin.ofNat 22 (a * (11 - a) / 2 + max i.val j.val)

theorem index_spec : ∀ i j, i ≠ j → index i j ≠ 0 ∧
    (pairs (index i j) = (i, j) ∨ pairs (index i j) = (j, i)) := by
  decide +kernel

def decode {n : ℕ} (z : Fin n → ℕ) : Directions n :=
  fun r i j => Cone.Normal.direction (z r) (index i j)

theorem packet_represents (p : High.Packet) {z : Fin p.n → ℕ}
    (hz : ∀ r, Cone.Normal.Fits p.chamber (p.chart.weights r) (z r))
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1)
    (he : Transport.Exact x (retained p.chamber p.deleted)) :
    ∃ c : Fin p.n → ℝ, (∀ r, 0 < c r) ∧
      Represents (decode z) (fun i j => inner ℝ (x i) (x j)) c (fun i => ‖x i‖ ^ 2) := by
  obtain ⟨c, hp, hg⟩ := p.gram hc he
  refine ⟨fun i => c (p.chart.points p.chamber i) / 8,
    fun i => div_pos (hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (by norm_num), ?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    simp
  simp only [if_neg h]
  obtain ⟨hk, hor⟩ := index_spec i j h
  have hi : inner ℝ (x i) (x j) =
      inner ℝ (x (pairs (index i j)).1) (x (pairs (index i j)).2) := by
    rcases hor with h' | h' <;> rw [h']
    exact real_inner_comm _ _
  have hn : (pairs (index i j)).1 ≠ (pairs (index i j)).2 := by
    rcases hor with h' | h' <;> rw [h']
    · exact h
    · exact Ne.symm h
  rw [hi, hg.gram _ _ hn, High.Packet.family, Chart.family,
    Finset.sum_image p.check.injective.injOn]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold Chart.points
  rw [((hz r).gram _ hk).1]
  unfold decode
  ring

/-- A certificate contains both a complete chamber family and a signed
minor calculation on its exact direction codes. Its key is bound separately. -/
structure Certificate where
  packet : High.Packet
  codes : Fin packet.n → ℕ
  fits : ∀ r, Cone.Normal.Fits packet.chamber (packet.chart.weights r) (codes r)
  test : Test packet.n
  primes : (labels packet.n).Good
  verified : test.check (labels packet.n) (decode codes) = true

theorem Certificate.excludes_literal (a : Certificate)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (retained a.packet.chamber a.packet.deleted) := by
  intro he
  obtain ⟨_, hp, hg⟩ := packet_represents a.packet a.fits hc he
  exact Test.exclude a.primes a.verified hg hp

def Certificate.triple (a : Certificate) :=
  (a.packet.key, a.packet.chamber, a.packet.deleted)

/-- The key is checked against the literal chamber via the previous
strict-slack record and its signed change of coordinates. -/
theorem Certificate.excludes_key (a : Certificate) (ha : a.triple ∈ High.high)
    {x : Fin 7 → V3} (hc : maxSignedSum x ≤ 1) :
    ¬ Transport.Exact x (unpack a.packet.key) := by
  rw [← High.high_eq] at ha
  obtain ⟨e, he, h⟩ := List.mem_map.mp ha
  obtain ⟨he', _⟩ := List.mem_filter.mp he
  obtain ⟨σ, d, hb, _⟩ := record_coverage he'
  simp only [High.triple, triple, Prod.mk.injEq] at h
  rw [h.1, h.2.1, h.2.2] at hb
  intro hx
  apply a.excludes_literal (x := Transport.switch σ d x)
  · rw [(Transport.switch_related σ d x).cap]
    exact hc
  · rw [Transport.exact_switch_iff, hb]
    exact hx

end QubitSettings.Seven.Census.Minor
