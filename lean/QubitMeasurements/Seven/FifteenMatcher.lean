import QubitMeasurements.Seven.CensusWalkEndpoint
import QubitMeasurements.Seven.MinorHigh

/-!
# Signed placement certificates for the fifteen-contact partition

A leaf either violates a necessary filter or gives a full signed bijection
to a key of the inventory. The deletion bits refer to chamber positions.
The key uses absolute word indices.
-/

namespace QubitSettings.Seven.Census.Deletion.Fifteen

open ContactRank (Passes SquareOn)
open Arrangement (digit)
open Transport (mask)

local notation "W" => Fin 64

/-- The default key has the strict-slack obstruction of Appendix I.
The full mask must agree even for the default. -/
def lookup (i : ℕ) : ℕ := ((Cone.High.high.map Prod.fst)[i]?).getD 391682001673

theorem lookup_mem (i : ℕ) : lookup i ∈ Positive.inventory := by
  apply Finset.mem_union.mpr
  unfold lookup
  cases h : (Cone.High.high.map Prod.fst)[i]? with
  | none =>
    right
    exact List.mem_toFinset.mpr (show 391682001673 ∈ keys by decide +kernel)
  | some k =>
    left
    have hm := List.mem_of_getElem? h
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
    rw [← Cone.High.high_eq] at hl
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hl
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,(List.mem_filter.mp he).1,rfl⟩)

theorem placed {S : Finset W} {k : ℕ} (hk : k ∈ Positive.inventory)
    {σ : Equiv.Perm (Fin 7)} {d : Fin 7 → ℤˣ} (he : mask σ d S = unpack k) : Listed S := by
  let f := fun j => (d (σ.symm j))⁻¹
  refine ⟨k,hk,σ.symm,f,?_⟩
  rw [← he]
  ext u
  have r : Transport.perm σ.symm f (Transport.perm σ d u) = u := Transport.move_back σ d u
  have h := Transport.mem_mask σ.symm f (mask σ d S) (Transport.perm σ d u)
  rw [r] at h
  exact h.trans (Transport.mem_mask σ d S u)

def bindLeaf (a : Fin 11) (t z : ℕ) : Bool :=
  let m := (z >>> 2) % 4194304
  (pack (retain m (template a)) == t) &&
    Positive.bind (lookup ((z >>> 24) % 32)) a m (Fin.ofNat 64 (z >>> 29))
      ((z >>> 35) % 2097152) ((z >>> 56) % 2097152)

theorem bindLeaf_sound {a : Fin 11} {t z : ℕ} (h : bindLeaf a t z = true) :
    Listed (unpack t) := by
  simp only [bindLeaf,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨σ,d,he⟩ := Positive.bind_sound h.2
  rw [← h.1,unpack_pack]
  exact placed (lookup_mem _) he

def rectangle (S : Finset W) (i j u v : Fin 7) : Prop :=
  i ≠ j ∧ u ≠ v ∧ SquareOn S i u ∧ SquareOn S i v ∧ SquareOn S j u ∧ SquareOn S j v

instance (S : Finset W) (i j u v : Fin 7) : Decidable (rectangle S i j u v) := by
  unfold rectangle
  infer_instance

def leaf (a : Fin 11) : Matcher := fun t z =>
  if z.testBit 0 then
    decide (rectangle (unpack t) (digit z 2) (digit z 5) (digit z 8) (digit z 11))
  else if z.testBit 1 then
    decide (Star t (Fin.ofNat 64 (z >>> 14)) (digit z 2) (digit z 5) (digit z 8) (digit z 11))
  else bindLeaf a t z

def Routed (S : Finset W) : Prop := Passes S → Listed S

theorem leaf_sound (a : Fin 11) (t z : ℕ) (h : leaf a t z = true) : Routed (unpack t) := by
  intro hp
  unfold leaf at h
  split at h
  · obtain ⟨hij,huv,h1,h2,h3,h4⟩ := of_decide_eq_true h
    exact (hp.2.2.1 _ _ _ _ hij huv h1 h2 h3 h4).elim
  split at h
  · exact (star_hit hp (of_decide_eq_true h) (Finset.Subset.refl _)).elim
  exact bindLeaf_sound h

/-- An extra clause may be an entire known sixteen-word mask. Such a set
cannot be a subset of the exact fifteen-word set under examination. -/
def ExtendsBank (b c : Bank) : Prop :=
  ∀ i : Fin c.count, if i.val < b.count then c.bits i.val = b.bits i.val
    else high (c.bits i.val) 0 = true

instance (b c : Bank) : Decidable (ExtendsBank b c) := by
  unfold ExtendsBank
  infer_instance

def Covered (a : Fin 11) : Prop :=
  ∀ S : Finset W, S ⊆ (template a).toFinset → Passes S → S.card = 15 → Listed S

theorem certified {a : Fin 11} {b c : Bank} {w : ℕ} (hb : b.Valid a)
    (hc : ExtendsBank b c) (h : walk c (leaf a) 22 7 0 (pack (template a)) w = true) :
    Covered a := by
  intro S hs hp hn
  have hit (j : ℕ) (hj : j < c.count) : Hit S (c.bits j) := by
    have eq := hc ⟨j,hj⟩
    change (if j < b.count then c.bits j = b.bits j else high (c.bits j) 0 = true) at eq
    by_cases he : j < b.count
    · rw [if_pos he] at eq
      rw [eq]
      exact Bank.hit hb hp hs j he
    · have hi : high (c.bits j) 0 = true := by simpa only [if_neg he] using eq
      intro sub
      have h16 := (high_sound _ _ hi).sixteen
      have := Finset.card_le_card sub
      omega
  exact walk_sound hit (leaf_sound a) (begin_bounds hs (by omega : 22 ≤ S.card + 7)) h hp

end QubitSettings.Seven.Census.Deletion.Fifteen
