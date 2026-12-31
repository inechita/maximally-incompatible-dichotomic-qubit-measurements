import QubitMeasurements.Seven.FourteenSound
import QubitMeasurements.Seven.FourteenSeeds1
import QubitMeasurements.Seven.FourteenFamily

/-!
# From integer checks to a complete family

A recipe references globally verified rays, designates words separating
each ordered pair, and provides a pivot tree for its eight omitted samples.
-/

namespace QubitSettings.Seven.Census.Fourteen

open Cone Interpolation

structure Recipe (n : ℕ) where
  seeds : Fin n → Seed
  separators : ℕ
  tree : Plan n 8

def fork {n d : ℕ} (i : Fin n) (bs : List (Word × Plan n d)) : Plan n (d+1) := (i, bs)

def leaf {n : ℕ} : Plan n 0 := ()

namespace Recipe

variable {n : ℕ} (r : Recipe n)

def slack (i : Fin n) := (r.seeds i).slack

def witness (i j : Fin n) : Word :=
  Fin.ofNat 64 ((r.separators >>> (6 * (n * i.val + j.val))) % 64)

def Good (a : Fin 11) (m : ℕ) : Prop :=
  (∑ k : Fin 22, if m.testBit k.val then 1 else 0) = (8 : ℕ) ∧
  (∀ i, ∀ k : Fin 22, m.testBit k.val = false → digit (r.slack i) (tope a k) = 0) ∧
  (∀ i j, 0 < digit (r.slack j) (r.witness i j) ∧
    (i ≠ j → digit (r.slack i) (r.witness i j) = 0)) ∧
  verify r.slack 8 r.tree [] (fun _ => true) = true

instance (a : Fin 11) (m : ℕ) : Decidable (r.Good a m) := by
  unfold Good
  infer_instance

variable {r} {a : Fin 11} {m : ℕ}

theorem Good.feasible (h : r.Good a m) (i : Fin n) :
    Feasible (sectionSpace a m) Finset.univ (point (r.slack i)) := by
  refine ⟨mem_section.mpr ⟨(r.seeds i).fits.extend a, ?_⟩, fun t _ => Nat.cast_nonneg _⟩
  intro t ht
  obtain ⟨k, hk, rfl⟩ := mem_retained.mp ht
  simp [point, h.2.1 i k hk]

theorem Good.spans (h : r.Good a m) :
    Spans (sectionSpace a m) Finset.univ (Finset.univ.image fun i => point (r.slack i)) := by
  have hb := bound a m (by simpa [Finset.sum_boole] using h.1)
  intro x hx
  exact verify_sound r.slack _ (fun i => Finset.mem_image_of_mem (fun j => point (r.slack j)) (Finset.mem_univ i))
    8 r.tree [] (fun _ => true) h.2.2.2 _ hb
    (fun i _ => (h.feasible i).1) x hx.1 (fun t _ => hx.2 t (Finset.mem_univ _))

def Good.family (h : r.Good a m) : Family n a m where
  slack := r.slack
  codes i := (r.seeds i).code
  fits i := (r.seeds i).fits
  feasible := h.feasible
  sep i j := by
    obtain ⟨hp, hz⟩ := h.2.2.1 i j
    refine ⟨r.witness i j, ?_, fun hn => ?_⟩
    · exact Nat.cast_pos.mpr hp
    · simp [point, hz hn]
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

end QubitSettings.Seven.Census.Fourteen
