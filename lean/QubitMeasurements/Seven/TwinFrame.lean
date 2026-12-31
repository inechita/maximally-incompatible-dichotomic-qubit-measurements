import QubitMeasurements.Seven.TwinForms

/-! The frame correction uses mixed differences of slack and its value at the all-plus sign. -/

namespace QubitSettings.Seven.Census.Thirteen.Twin

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open Interpolation A4

noncomputable section

variable {n r : ℕ}
local notation "Signs" => Fin n → ℤˣ

def allowance (z : Fin n → V3) := 3 - (∑ i, ‖z i‖ ^ 2) - 2 / 3 * (normSum z) ^ 2

theorem trace_bound {z u : Fin n → V3} (hu : Directions z u) (C : Fin n → Fin n → ℝ)
    (e : ℝ) (hplus : 1 - ‖∑ i, z i‖ ^ 2 = e)
    (hoff : ∀ i j, i ≠ j → inner ℝ (z i) (z j) = -C i j)
    (hcost : 3 * ((∑ i, ∑ j, C i j) - e) ≤ ∑ i, C i i) :
    2 * errorSq z u + 2 * (∑ i, ∑ j, C i j * inner ℝ (u i) (u j)) ≤ allowance z := by
  have aux (H : Fin n → Fin n → ℝ) (h : ∀ i, H i i = 1) :
      (∑ i, ∑ j, inner ℝ (z i) (z j) * H i j) + (∑ i, ∑ j, C i j * H i j) =
        (∑ i, ‖z i‖ ^ 2) + ∑ i, C i i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · simp [h]
    · intro j _ hj
      simp [hoff _ _ hj.symm]
    · simp
  have ht := aux (fun _ _ => 1) (fun _ => rfl)
  rw [← real_inner_self_eq_norm_sq, sum_inner] at hplus
  simp only [inner_sum] at hplus
  simp only [mul_one] at ht
  have hf := aux (fun i j => inner ℝ (u i) (u j)) (fun i => by
    rw [real_inner_self_eq_norm_sq, hu.unit, one_pow])
  rw [frame_square hu] at hf
  rw [trace_free hu,allowance]
  linarith only [ht,hf,hcost,hplus]

theorem frame_bound {z u : Fin n → V3} (hu : Directions z u)
    (A : Fin r → Fin n → ℤ) (q : Fin r → Signs → ℤ) (w : Fin r → ℝ)
    (ha : FitsTable A q) (hw : ∀ a, 0 ≤ w a)
    (hs : ∀ s : Signs, 1 - ‖∑ i, s i • z i‖ ^ 2 = 8 * ∑ a, w a * (q a s : ℝ))
    (b : Fin r) :
    2 * errorSq z u + 2 * w b * ‖image (A b) u‖^2 ≤ allowance z := by
  rw [mul_assoc (2 : ℝ) (w b)]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (retain A w u hw b)
    (by norm_num))) (trace_bound hu _ _ ?_ ?_ (book A q w ha hw))
  · simpa only [Pi.one_apply,one_smul] using hs 1
  intro i j hij
  have hm : (∑ a, w a * (q a 1 : ℝ)) - (∑ a, w a * (q a (SixContacts.flip 1 i) : ℝ)) -
      (∑ a, w a * (q a (SixContacts.flip 1 j) : ℝ)) +
      (∑ a, w a * (q a (SixContacts.flip (SixContacts.flip 1 i) j) : ℝ)) = corr A w i j := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ht := congrArg (fun a : ℤ => (a : ℝ)) ((ha a).2 i j hij)
    unfold SixContacts.mixed at ht
    push_cast at ht
    linarith only [congrArg (fun t => w a * t) ht]
  linarith only [hm,SixContacts.square_diff z hij,hs 1,hs (SixContacts.flip 1 i),
    hs (SixContacts.flip 1 j),hs (SixContacts.flip (SixContacts.flip 1 i) j)]

end

end QubitSettings.Seven.Census.Thirteen.Twin
