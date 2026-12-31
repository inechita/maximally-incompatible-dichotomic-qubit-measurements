import QubitMeasurements.Seven.SixForms

/-!
# From signed slack data to the frame estimate

Only the all-plus word and the first two layers of the sign cube
are needed. The mixed second difference is eight times an entry of
the Gram matrix, with a minus sign for the slack.
-/

namespace QubitSettings.Seven.Census.Thirteen.SixContacts

local notation "V3" => EuclideanSpace ℝ (Fin 3)

variable {n r : ℕ}
local notation "Signs" => Fin n → ℤˣ

def flip (s : Signs) (i : Fin n) : Signs := Function.update s i (-s i)

def mixed (q : Signs → ℤ) (i j : Fin n) :=
  q 1 - q (flip 1 i) - q (flip 1 j) + q (flip (flip 1 i) j)

def Fits (a : Form n) (q : Signs → ℤ) : Prop :=
  0 < a.den ∧ cheap a.rows ∧ q 1 = 0 ∧
    ∀ i j : Fin n, i ≠ j → (a.den : ℤ) * mixed q i j = entry a.rows i j

instance (a : Form n) (q : Signs → ℤ) : Decidable (Fits a q) := by
  unfold Fits; infer_instance

theorem change_sum (z : Fin n → V3) (s : Signs) (i : Fin n) :
    (∑ j, flip s i j • z j) = (∑ j, s j • z j) - 2 • (s i • z i) := by
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · simp [flip, Units.smul_def, two_smul, sub_eq_add_neg]
  · intro j _ hj
    simp [flip, Function.update_of_ne hj]
  · simp

theorem square_diff (z : Fin n → V3) {i j : Fin n} (hij : i ≠ j) :
    ‖∑ l, (1 : Signs) l • z l‖ ^ 2 - ‖∑ l, flip 1 i l • z l‖ ^ 2 -
      ‖∑ l, flip 1 j l • z l‖ ^ 2 + ‖∑ l, flip (flip 1 i) j l • z l‖ ^ 2 =
      8 * inner ℝ (z i) (z j) := by
  have e : flip 1 i j = 1 := Function.update_of_ne hij.symm _ _
  rw [change_sum z (flip 1 i), change_sum z 1 i, change_sum z 1 j, e]
  simp only [Pi.one_apply, one_smul, two_smul, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_comm (z i) (z j)]
  ring

theorem from_slack (z : Fin n → V3) (A : Fin r → Form n)
    (q : Fin r → (Fin n → ℤˣ) → ℤ) (c : Fin r → ℝ)
    (ha : ∀ a, Fits (A a) (q a)) (hc : ∀ a, 0 ≤ c a)
    (hs : ∀ s : Signs, 1 - ‖∑ i, s i • z i‖ ^ 2 = ∑ a, c a * (q a s : ℝ)) : Bound z := by
  let w := fun a => c a / (8 * (A a).den)
  refine weighted z A w (fun a => div_nonneg (hc a) (by positivity))
    (fun a => (ha a).2.1) ?_ ?_
  · have hp := hs 1
    have hq (a) := (ha a).2.2.1
    simp only [hq, Int.cast_zero, mul_zero, Finset.sum_const_zero, Pi.one_apply, one_smul] at hp
    exact sub_eq_zero.mp hp |>.symm
  · intro i j hij
    have hm : (∑ a, c a * (q a 1 : ℝ)) - (∑ a, c a * (q a (flip 1 i) : ℝ)) -
        (∑ a, c a * (q a (flip 1 j) : ℝ)) +
        (∑ a, c a * (q a (flip (flip 1 i) j) : ℝ)) =
        8 * ∑ a, w a * (entry (A a).rows i j : ℝ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hd : (0 : ℝ) < (A a).den := by exact_mod_cast (ha a).1
      rw [← (ha a).2.2.2 i j hij]
      unfold w mixed
      push_cast
      field_simp
    rw [← hs, ← hs, ← hs, ← hs] at hm
    linarith only [hm, square_diff z hij]

end QubitSettings.Seven.Census.Thirteen.SixContacts
