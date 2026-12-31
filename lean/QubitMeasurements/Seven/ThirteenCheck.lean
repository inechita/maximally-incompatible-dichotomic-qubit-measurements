import QubitMeasurements.Seven.ThirteenSound
import QubitMeasurements.Seven.ThirteenSupport
import QubitMeasurements.Seven.ThirteenFamily

/-!
# From integer checks to a complete family

A recipe references globally verified rays, checks their support masks, and provides a pivot tree for its nine omitted samples.
-/

namespace QubitSettings.Seven.Census.Thirteen

open Cone Interpolation

structure Recipe (n : ℕ) where
  seeds : Fin n → Seed
  tree : Plan n 9

def fork {n d : ℕ} (i : Fin n) (bs : List (Word × Plan n d)) : Plan n (d+1) := (i, bs)

def leaf {n : ℕ} : Plan n 0 := ()

namespace Recipe

variable {n : ℕ} (r : Recipe n)

def slack (i : Fin n) := (r.seeds i).slack

def support (i : Fin n) := (r.seeds i).support

def distinct (i j : Fin n) : Bool :=
  i == j || (r.support j &&& r.support i) != r.support j

def localCheck (a : Fin 11) (m : ℕ) : Bool :=
  let z := marks a m (List.finRange 22)
  (List.finRange n).all fun i =>
    ((r.support i &&& z) == 0 && r.support i != 0) &&
      (List.finRange n).all (r.distinct i)

def Good (a : Fin 11) (m : ℕ) : Prop :=
  (∑ k : Fin 22, if m.testBit k.val then 1 else 0) = (9 : ℕ) ∧
  r.localCheck a m = true ∧
  verify r.slack 9 r.tree [] (fun _ => true) = true

instance (a : Fin 11) (m : ℕ) : Decidable (r.Good a m) := by
  unfold Good
  infer_instance

variable {r} {a : Fin 11} {m : ℕ}

theorem Good.row (h : r.Good a m) (i : Fin n) :
    (r.support i &&& marks a m (List.finRange 22) = 0 ∧ r.support i ≠ 0) ∧
      ∀ j : Fin n, i = j ∨ r.support j &&& r.support i ≠ r.support j := by
  have hi := List.all_eq_true.mp h.2.1 i (List.mem_finRange i)
  simpa only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true,
    List.mem_finRange, true_implies, distinct, Bool.or_eq_true] using hi

theorem Good.feasible (h : r.Good a m) (i : Fin n) :
    Feasible (sectionSpace a m) Finset.univ (point (r.slack i)) := by
  refine ⟨mem_section.mpr ⟨(r.seeds i).fits.extend a, ?_⟩, fun t _ => Nat.cast_nonneg _⟩
  intro t ht
  obtain ⟨k, hk, rfl⟩ := mem_retained.mp ht
  have hz := Seed.vanishes (s := r.seeds i) (h.row i).1.1 hk
  simp [point, slack, hz]

theorem Good.spans (h : r.Good a m) :
    Spans (sectionSpace a m) Finset.univ (Finset.univ.image fun i => point (r.slack i)) := by
  have hb := bound (d := 9) a m (by simpa [Finset.sum_boole] using h.1)
  intro x hx
  exact verify_sound r.slack _ (fun i => Finset.mem_image_of_mem (fun j => point (r.slack j)) (Finset.mem_univ i))
    9 r.tree [] (fun _ => true) h.2.2 _ hb
    (fun i _ => (h.feasible i).1) x hx.1 (fun t _ => hx.2 t (Finset.mem_univ _))

def Good.family (h : r.Good a m) : Family n a m where
  slack := r.slack
  codes i := (r.seeds i).code
  fits i := (r.seeds i).fits
  feasible := h.feasible
  sep i j := by
    by_cases he : i = j
    · have hn : (r.seeds j).support &&& 0 ≠ (r.seeds j).support := by
        rw [Nat.and_zero]
        exact (h.row j).1.2.symm
      obtain ⟨t, ht, _⟩ := Seed.witness hn
      exact ⟨t, ht, fun hne => (hne he).elim⟩
    · obtain ⟨t, ht, hb⟩ := Seed.witness (s := r.seeds j) (((h.row i).2 j).resolve_left he)
      have hz : digit (r.seeds i).slack t = 0 := by
        change (r.seeds i).support.testBit t.val = false at hb
        simpa [(r.seeds i).test] using hb
      exact ⟨t, ht, fun _ => by simp [point, slack, hz]⟩
  spans := h.spans

end Recipe

structure Packet where
  key : ℕ
  chamber : Fin 11
  deleted : ℕ
  n : ℕ
  data : Recipe n
  check : data.Good chamber deleted

def Packet.triple (p : Packet) := (p.key, p.chamber, p.deleted)

def Packet.family (p : Packet) : Family p.n p.chamber p.deleted := p.check.family

end QubitSettings.Seven.Census.Thirteen
