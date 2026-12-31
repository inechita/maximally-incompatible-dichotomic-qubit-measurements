import QubitMeasurements.Seven.Orbit
import QubitMeasurements.Seven.Slack

/-!
# Signed transport of complete contact lists

A sign word and its opposite have the same squared norm. A column
permutation can move a minus to the first slot, so a signed permutation
must be followed by normalization before looking up a word in a mask.
The action below follows the convention O xᵢ = dᵢ y_{σ(i)} of `Related`.
-/

namespace QubitSettings.Seven.Transport

open Slack (word deficit)

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Word" => Fin 7 → ℤˣ

/-- The whole tight set, including contacts of price zero. -/
def Exact (x : Fin 7 → V) (A : Finset (Fin 64)) : Prop :=
  ∀ t : Fin 64, deficit x t = 0 ↔ t ∈ A

/-- Store the six signs relative to the first, in most-significant-bit order. -/
def encode (s : Word) : Fin 64 :=
  let b : Fin 7 → ℕ := fun i => if s i = s 0 then 0 else 1
  Fin.ofNat 64 (32 * b 1 + 16 * b 2 + 8 * b 3 + 4 * b 4 + 2 * b 5 + b 6)

theorem encode_word : ∀ t, encode (word t) = t := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem word_encode : ∀ s i, word (encode s) i = (s 0)⁻¹ * s i := by
  decide +kernel

theorem encode_scale (c : ℤˣ) (s : Word) :
    encode (fun i => c * s i) = encode s := by
  simp [encode]

/-- Reindex the signs into the target coordinates, before normalization. -/
def raw (σ : Equiv.Perm (Fin 7)) (d : Word) (t : Fin 64) : Word :=
  fun j => word t (σ.symm j) * d (σ.symm j)

def move (σ : Equiv.Perm (Fin 7)) (d : Word) (t : Fin 64) : Fin 64 :=
  encode (raw σ d t)

theorem word_move (σ : Equiv.Perm (Fin 7)) (d : Word) (t : Fin 64) (i : Fin 7) :
    word (move σ d t) (σ i) = (raw σ d t 0)⁻¹ * (word t i * d i) := by
  simp only [move, word_encode, raw, σ.symm_apply_apply]

theorem move_back (σ : Equiv.Perm (Fin 7)) (d : Word) (t : Fin 64) :
    move σ.symm (fun j => (d (σ.symm j))⁻¹) (move σ d t) = t := by
  have h : raw σ.symm (fun j => (d (σ.symm j))⁻¹) (move σ d t) =
      fun i => (raw σ d t 0)⁻¹ * word t i := by
    funext i
    change word (move σ d t) (σ i) * (d (σ.symm (σ i)))⁻¹ = _
    rw [word_move, σ.symm_apply_apply, mul_assoc, mul_inv_cancel_right]
  change encode _ = _
  rw [h, encode_scale, encode_word]

/-- The induced permutation of the 64 antipodal pairs, with explicit inverse. -/
def perm (σ : Equiv.Perm (Fin 7)) (d : Word) : Equiv.Perm (Fin 64) where
  toFun := move σ d
  invFun := move σ.symm (fun j => (d (σ.symm j))⁻¹)
  left_inv := move_back σ d
  right_inv := by
    intro t
    simpa only [Equiv.symm_symm, σ.symm_apply_apply, inv_inv] using
      move_back σ.symm (fun j => (d (σ.symm j))⁻¹) t

def mask (σ : Equiv.Perm (Fin 7)) (d : Word) (A : Finset (Fin 64)) : Finset (Fin 64) :=
  A.map (perm σ d).toEmbedding

theorem mem_mask (σ : Equiv.Perm (Fin 7)) (d : Word) (A : Finset (Fin 64)) (t : Fin 64) :
    perm σ d t ∈ mask σ d A ↔ t ∈ A := by
  simp [mask]

theorem card_mask (σ : Equiv.Perm (Fin 7)) (d : Word) (A : Finset (Fin 64)) :
    (mask σ d A).card = A.card := Finset.card_map _

noncomputable def switch (σ : Equiv.Perm (Fin 7)) (d : Word) (y : Fin 7 → V) (i : Fin 7) : V :=
  d i • y (σ i)

variable {x y : Fin 7 → V} {σ : Equiv.Perm (Fin 7)} {d : Word} {O : V ≃ₗᵢ[ℝ] V}

theorem deficit_eq (h : ∀ i, O (x i) = d i • y (σ i)) (t : Fin 64) :
    deficit x t = deficit y (perm σ d t) := by
  have he : O (∑ i, word t i • x i) = ∑ j, raw σ d t j • y j := by
    rw [map_sum, ← Equiv.sum_comp σ (fun j => raw σ d t j • y j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [raw, σ.symm_apply_apply, mul_smul, Units.smul_def, map_zsmul, h]
  have hn : (∑ j, word (perm σ d t) j • y j) =
      (raw σ d t 0)⁻¹ • ∑ j, raw σ d t j • y j := by
    change (∑ j, word (encode (raw σ d t)) j • y j) = _
    simp only [word_encode, mul_smul, Finset.smul_sum]
  unfold deficit
  rw [← O.norm_map (∑ i, word t i • x i), he, hn, norm_units_zsmul]

theorem strict_iff (h : ∀ i, O (x i) = d i • y (σ i)) (t : Fin 64) :
    0 < deficit x t ↔ 0 < deficit y (perm σ d t) := by
  rw [deficit_eq h]

theorem exact_iff (h : ∀ i, O (x i) = d i • y (σ i)) (A : Finset (Fin 64)) :
    Exact x A ↔ Exact y (mask σ d A) := by
  constructor
  · intro hx u
    obtain ⟨t, rfl⟩ := (perm σ d).surjective u
    rw [← deficit_eq h t, mem_mask]
    exact hx t
  · intro hy t
    rw [deficit_eq h t, ← mem_mask σ d A t]
    exact hy _

theorem exact_switch_iff (σ : Equiv.Perm (Fin 7)) (d : Word) (y : Fin 7 → V)
    (A : Finset (Fin 64)) :
    Exact (switch σ d y) A ↔ Exact y (mask σ d A) :=
  exact_iff (O := LinearIsometryEquiv.refl ℝ _) (fun _ => rfl) A

/-- On a capped tuple exactness gives strict positive slack at every
unlisted representative. Conversely, the strict rows rule out all extra ties. -/
theorem exact_iff_strict (hx : maxSignedSum x ≤ 1) (A : Finset (Fin 64)) :
    Exact x A ↔ (∀ t ∈ A, deficit x t = 0) ∧ (∀ t ∉ A, 0 < deficit x t) := by
  constructor
  · intro h
    refine ⟨fun t ht => (h t).mpr ht, fun t ht => ?_⟩
    have hu := maxSignedSum_le_iff.mp hx (word t)
    have hn : 0 ≤ deficit x t := by
      unfold deficit
      nlinarith [norm_nonneg (∑ i, word t i • x i)]
    exact lt_of_le_of_ne hn (fun e => ht ((h t).mp e.symm))
  · rintro ⟨hz, hp⟩ t
    refine ⟨fun h => ?_, hz t⟩
    by_contra ht
    exact (hp t ht).ne' h

/-- The same prescribed signed permutation may be supplied by Gram data.
Neither the spanning rank nor nonzero columns are needed. -/
theorem gram_iff (hg : ∀ i j, inner ℝ (x i) (x j) =
    inner ℝ (d i • y (σ i)) (d j • y (σ j))) (A : Finset (Fin 64)) :
    Exact x A ↔ Exact y (mask σ d A) := by
  obtain ⟨O, h⟩ := isometry_of_gram (y := fun i => d i • y (σ i)) hg
  exact exact_iff (O := O) (σ := σ) (d := d) (y := y) h A

theorem switch_related (σ : Equiv.Perm (Fin 7)) (d : Word) (y : Fin 7 → V) :
    Related (switch σ d y) y :=
  ⟨LinearIsometryEquiv.refl ℝ _, σ, d, fun _ => rfl⟩

/-- The reindexing is onto even for repeated or vanishing columns. -/
theorem switch_surjective (σ : Equiv.Perm (Fin 7)) (d : Word) :
    Function.Surjective (switch σ d) := by
  intro x
  refine ⟨fun j => (d (σ.symm j))⁻¹ • x (σ.symm j), ?_⟩
  funext i
  simp only [switch, σ.symm_apply_apply, smul_inv_smul]

/-- Transport any condition on the cap and length together with the complete
mask. In particular a reduction may retain global optimality and equality. -/
theorem inputs_iff (σ : Equiv.Perm (Fin 7)) (d : Word) (A : Finset (Fin 64))
    (P : ℝ → ℝ → Prop) :
    (∃ x, P (maxSignedSum x) (normSum x) ∧ Exact x A) ↔
    (∃ y, P (maxSignedSum y) (normSum y) ∧ Exact y (mask σ d A)) := by
  have aux (y : Fin 7 → V) : P (maxSignedSum (switch σ d y)) (normSum (switch σ d y)) ↔
      P (maxSignedSum y) (normSum y) := by
    rw [(switch_related σ d y).cap, (switch_related σ d y).length]
  constructor
  · rintro ⟨x, hp, ha⟩
    obtain ⟨y, rfl⟩ := switch_surjective σ d x
    exact ⟨y, (aux y).mp hp, (exact_switch_iff σ d y A).mp ha⟩
  · rintro ⟨y, hp, ha⟩
    exact ⟨switch σ d y, (aux y).mpr hp, (exact_switch_iff σ d y A).mpr ha⟩

theorem realizable_iff (σ : Equiv.Perm (Fin 7)) (d : Word) (A : Finset (Fin 64)) :
    (∃ x, maxSignedSum x ≤ 1 ∧ Exact x A) ↔
    (∃ y, maxSignedSum y ≤ 1 ∧ Exact y (mask σ d A)) :=
  inputs_iff σ d A (fun c _ => c ≤ 1)

theorem optimal_iff (σ : Equiv.Perm (Fin 7)) (d : Word) (A : Finset (Fin 64)) :
    (∃ x, (maxSignedSum x ≤ 1 ∧ normSum x = R 7) ∧ Exact x A) ↔
    (∃ y, (maxSignedSum y ≤ 1 ∧ normSum y = R 7) ∧ Exact y (mask σ d A)) :=
  inputs_iff σ d A (fun c l => c ≤ 1 ∧ l = R 7)

end QubitSettings.Seven.Transport
