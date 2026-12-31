import QubitMeasurements.Seven.RectanglePull

/-! Mixed differences recover every off-diagonal entry. Retain all the squared errors simultaneously in each frame budget. -/

namespace QubitSettings.Seven.Census.Thirteen.Rectangle

local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SixContacts

noncomputable section

open A4 Twin

variable {n r : ℕ}

theorem off_diagonal (z : Fin n → V3)
    (A : Fin r → Fin n → ℤ) (q : Fin r → (Fin n → ℤˣ) → ℤ) (w : Fin r → ℝ)
    (ha : FitsTable A q)
    (hs : ∀ s : (Fin n → ℤˣ), 1 - ‖∑ i, s i • z i‖ ^ 2 = 8 * ∑ a, w a * (q a s : ℝ))
    {i j : Fin n} (hij : i ≠ j) :
    inner ℝ (z i) (z j) = -corr A w i j := by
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

theorem full_charge {z u : Fin n → V3} (hu : Directions z u)
    (A : Fin r → Fin n → ℤ) (q : Fin r → (Fin n → ℤˣ) → ℤ) (w : Fin r → ℝ)
    (ha : FitsTable A q) (hw : ∀ a, 0 ≤ w a)
    (hs : ∀ s : (Fin n → ℤˣ), 1 - ‖∑ i, s i • z i‖ ^ 2 = 8 * ∑ a, w a * (q a s : ℝ)) :
    2 * errorSq z u + 2 * ∑ a, w a * ‖image (A a) u‖^2 ≤ allowance z := by
  have hb := trace_bound hu (corr A w) (8 * ∑ a, w a * (q a 1 : ℝ))
    (by simpa only [Pi.one_apply,one_smul] using hs 1)
    (fun _ _ hij => off_diagonal z A q w ha hs hij) (book A q w ha hw)
  apply le_trans _ hb
  apply le_of_eq
  congr 2
  simp only [corr,Finset.sum_mul,mul_assoc]
  simp_rw [Finset.sum_comm (s:=Finset.univ (α:=Fin n)) (t:=Finset.univ (α:=Fin r))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← real_inner_self_eq_norm_sq,image,sum_inner]
  simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum,mul_left_comm]

variable {x : Fin 7 → V3} {w : Fin 10 → ℝ}

theorem Input.off (h : Input x w) {i j : Fin 7} (hij : i ≠ j) :
    inner ℝ (x i) (x j) = -corr full59 w i j :=
  off_diagonal x full59 rows59 w full_fits59 h.slack hij

theorem Input.charged (h : Input x w) {u : Fin 6 → V3}
    (hu : Directions (merge x) u) :
    2 * errorSq (merge x) u + 2 * ∑ a, w a * ‖image (merged59 a) u‖^2 ≤
      allowance (merge x) :=
  full_charge hu merged59 _ w merged_fits59 h.pos h.restrict

end

end QubitSettings.Seven.Census.Thirteen.Rectangle
