import QubitMeasurements.Seven.TenComparison
import QubitMeasurements.Seven.SixOrient
import QubitMeasurements.Seven.TwinFrame

/-! Retain the full squared frame error in the mixed-slack comparison.
The signs for the exceptional rows and the native chamber are transported
separately. No strict inequality on a column length or on a frame payment
is required. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Four

open Thirteen.SixContacts
open Thirteen.A4 (Directions errorSq)

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "W" => Fin 64

def FourMarks (S : Finset W) (d : W) : Prop :=
  0 ∈ S ∧ d ∈ S ∧ d ≠ 0 ∧ ∀ t ∈ S,
    ((Slack.word t 0 : ℤ) + (Slack.word t 1 : ℤ) +
      (Slack.word t 2 : ℤ) - (Slack.word t 3 : ℤ)) =
      if t = 0 ∨ t = d then 2 else 0

instance (S : Finset W) (d : W) : Decidable (FourMarks S d) := by
  unfold FourMarks
  infer_instance

abbrev Core : Prop :=
  ∀ (x : Fin 7 → V3) (S : Finset W) (d : W),
    maxSignedSum x ≤ 1 → Transport.Exact x S →
    (∀ u, Directions x u → 2 * errorSq x u ≤ Thirteen.Twin.allowance x) →
    FourMarks S d → normSum x < R 7

section Frame

variable {n r : ℕ}
local notation "Signs" => Fin n → ℤˣ

theorem weighted_error (z : Fin n → V3) (A : Fin r → Form n) (w : Fin r → ℝ)
    (hw : ∀ a, 0 ≤ w a) (ht : ∀ a, cheap (A a).rows)
    (hplus : 1 - ‖∑ i, z i‖ ^ 2 = 0)
    (hoff : ∀ i j, i ≠ j → inner ℝ (z i) (z j) =
      -∑ a, w a * (entry (A a).rows i j : ℝ))
    (u : Fin n → V3) (hu : Directions z u) :
    2 * errorSq z u ≤ Thirteen.Twin.allowance z := by
  let C := fun i j => ∑ a, w a * (entry (A a).rows i j : ℝ)
  have hc : 3 * ((∑ i, ∑ j, C i j) - 0) ≤ ∑ i, C i i := by
    rw [sub_zero]
    unfold C
    have h (i : Fin n) : (∑ j, ∑ a, w a * (entry (A a).rows i j : ℝ)) =
        ∑ a, w a * ∑ j, (entry (A a).rows i j : ℝ) := by
      rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    simp_rw [h]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin n)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hw a)
    unfold cheap at ht
    exact_mod_cast ht a
  have hp : 0 ≤ ∑ i, ∑ j, C i j * inner ℝ (u i) (u j) := by
    unfold C
    simp only [Finset.sum_mul, mul_assoc]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin n)) (t := Finset.univ (α := Fin r))]
    exact Finset.sum_nonneg fun a _ => by
      simpa only [Finset.mul_sum] using mul_nonneg (hw a) (entry_nonneg (A a).rows u)
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hp))
    (Thirteen.Twin.trace_bound hu C 0 hplus hoff hc)

theorem error_from_slack (z : Fin n → V3) (A : Fin r → Form n)
    (q : Fin r → (Fin n → ℤˣ) → ℤ) (c : Fin r → ℝ)
    (ha : ∀ a, Fits (A a) (q a)) (hc : ∀ a, 0 ≤ c a)
    (hs : ∀ s : Signs, 1 - ‖∑ i, s i • z i‖ ^ 2 = ∑ a, c a * (q a s : ℝ)) :
    ∀ u, Directions z u → 2 * errorSq z u ≤ Thirteen.Twin.allowance z := by
  let w := fun a => c a / (8 * (A a).den)
  refine weighted_error z A w (fun a => div_nonneg (hc a) (by positivity))
    (fun a => (ha a).2.1) ?_ ?_
  · have hp := hs 1
    have hq (a) := (ha a).2.2.1
    simp only [hq, Int.cast_zero, mul_zero, Finset.sum_const_zero, Pi.one_apply, one_smul] at hp
    exact hp
  · intro i j hij
    have hm : (∑ a, c a * (q a 1 : ℝ)) - (∑ a, c a * (q a (Thirteen.SixContacts.flip 1 i) : ℝ)) -
        (∑ a, c a * (q a (Thirteen.SixContacts.flip 1 j) : ℝ)) +
        (∑ a, c a * (q a (Thirteen.SixContacts.flip (Thirteen.SixContacts.flip 1 i) j) : ℝ)) =
        8 * ∑ a, w a * (entry (A a).rows i j : ℝ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hd : (0 : ℝ) < (A a).den := by exact_mod_cast (ha a).1
      rw [← (ha a).2.2.2 i j hij]
      unfold w Thirteen.SixContacts.mixed
      push_cast
      field_simp
    rw [← hs, ← hs, ← hs, ← hs] at hm
    linarith only [hm, Thirteen.SixContacts.square_diff z hij]

end Frame

theorem four_compare (core : Core) {k m n : ℕ} {a : Fin 11}
    (f : Thirteen.Family n a m) (key p : Place) (S : Finset W) (d : W)
    (A : Fin n → Form 7)
    (hk : Transport.mask key.σ key.d (Interpolation.retained a m) = unpack k)
    (hp : Transport.mask p.σ p.d S = Interpolation.retained a m)
    (hm : FourMarks S d)
    (ha : ∀ i, Fits (A i) (ray f p i)) :
    Nine.Canonical (· < R 7) k := by
  intro x hc he
  rw [← hk] at he
  let y := Transport.switch key.σ key.d x
  have h := Transport.switch_related key.σ key.d x
  have hy : Transport.Exact y (Interpolation.retained a m) :=
    (Transport.exact_switch_iff key.σ key.d x _).mpr he
  have hf : maxSignedSum y ≤ 1 := h.cap.trans_le hc
  obtain ⟨c,hn,hs⟩ := on_face f p hf (fun t ht => (hy t).mpr ht)
  have hz : Transport.Exact (Transport.switch p.σ p.d y) S := by
    rw [Transport.exact_switch_iff, hp]
    exact hy
  have g := Transport.switch_related p.σ p.d y
  change normSum x < R 7
  rw [← h.length]
  change normSum y < R 7
  rw [← g.length]
  exact core _ S d (g.cap.trans_le hf) hz (error_from_slack _ A _ c ha hn hs) hm

end QubitSettings.Seven.Census.Deletion.Ten.Four
