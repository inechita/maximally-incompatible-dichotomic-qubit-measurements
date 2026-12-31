import QubitMeasurements.Seven.LossMix

/-! A checked list of generator images sends a saturated expansion to
one of the full nonnegative cones. Index maps may have repeated values. -/

namespace QubitSettings.Seven.Census.Thirteen.Loss

open SixContacts A4 Interpolation NineGroups
noncomputable section
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "J" => Fin 7
variable {n N : ℕ} {x : J → V3} {w : Fin n → ℝ}
open MarkedPair (scaled size scaled_norm scale_sq scaled_unit ax body axSq bodySq scaled_sum
  eta eta_range length_bound)
variable {B : Data n} {C D E : Finset (Fin n)}
set_option maxHeartbeats 1500000

variable {d : ℕ} {A : Data N}

def deposit (r : Fin n → Fin d) (w : Fin n → ℝ) (z : ℕ) (i : Fin d) : ℝ :=
  ∑ j, if i = r j then w j / z else 0

theorem deposit_nonneg {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (r : Fin n → Fin d) (z : ℕ) (i : Fin d) : 0 ≤ deposit r u z i :=
  Finset.sum_nonneg fun j _ => ite_nonneg (div_nonneg (hu j) (Nat.cast_nonneg _)) le_rfl

theorem deposit_sum {u : Fin n → ℝ} (hs : Supported u E)
    (r : Fin n → Fin d) {z : ℕ} (hz : 0 < z) (f : Fin n → ℤ) (F : Fin d → ℤ)
    (hm : ∀ j ∈ E, F (r j) = (z : ℤ) * f j) :
    ∑ i, deposit r u z i * (F i : ℝ) = ∑ j, u j * (f j : ℝ) := by
  simp only [deposit,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases e : j ∈ E
  · rw [hm j e,Int.cast_mul,Int.cast_natCast,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  simp [hs j e]

theorem carry {B' : Data d} {v : Fin d → ℝ} (h : Expansion B x w)
    (hp : ∀ j, 0 ≤ v j) (hd : ∀ j a, B'.form j a a = 0)
    (he : ∀ a b, ∑ j, v j * (component B' a b j : ℝ) =
      ∑ j, w j * (component B a b j : ℝ)) :
    Expansion B' x v := by
  refine ⟨hp,hd,?_,?_⟩
  · have ht : NineGroups.total B' v = NineGroups.total B w := by
      simpa [component,NineGroups.total] using he 0 0
    rw [ht]
    exact h.trace
  · intro i j hij
    rw [h.offdiag hij]
    simpa [component,hij] using congrArg Neg.neg (he i j).symm

structure MapOK (B : Data n) (C D E : Finset (Fin n)) (i : Fin n)
    (A' : Data d) (s t : Fin n → Fin d) (y z : ℕ) : Prop where
  ypos : 0 < y
  zpos : 0 < z
  diag : ∀ j a, A'.form j a a = 0
  first : ∀ j ∈ E.erase i, ∀ a b,
    component A' a b (s j) = (y : ℤ) * component B a b j
  second : ∀ j ∈ D, ∀ a b,
    component A' a b (t j) = (z : ℤ) * packRow C (component B a b) j

def Ready (B : Data n) (E : Finset (Fin n)) : Prop :=
  ∀ {x : J → V3} {w : Fin n → ℝ}, Expansion B x w → fees B w < NineGroups.total B w →
    Supported w E → normSum x < benchmark

def Scarce (B : Data n) (C D E : Finset (Fin n)) (i : Fin n) : Prop :=
  ∀ {x : J → V3} {w u v : Fin n → ℝ}, Expansion B x w → Blend w C D E i u v →
    normSum x < benchmark

theorem use_cone {r : Fin d → Fin N} {i : Fin n} {s t : Fin n → Fin d} {y z : ℕ}
    (hm : MapOK B C D E i (select A r) s t y z) (pa : Payable A) (pr : Proves A r) :
    Scarce B C D E i := by
  intro x w u v h hb
  apply pr pa (w := fun j => deposit s u y j + deposit t v z j)
  refine carry h (fun j => add_nonneg (deposit_nonneg hb.first _ _ j)
    (deposit_nonneg hb.second _ _ j)) hm.diag ?_
  intro a b
  simp only [add_mul,Finset.sum_add_distrib]
  rw [deposit_sum hb.left s hm.ypos (component B a b) _ (fun j hj => hm.first j hj a b),
    deposit_sum hb.right t hm.zpos (packRow C (component B a b)) _ (fun j hj => hm.second j hj a b)]
  exact (hb.combine _).symm

end

end QubitSettings.Seven.Census.Thirteen.Loss
