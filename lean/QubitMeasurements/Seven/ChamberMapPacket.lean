import QubitMeasurements.Seven.ChamberMapOrder

/-! Normalize a strict realization using only signed permutations after perturbation. No constraint on the original determinant signs is required. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

open Transport (mask)

theorem normal_form {S : Finset (Fin 64)} (h : ContactRank.Realized S) :
    ∃ (z : Cols) (σ : Equiv.Perm (Fin 7)) (d : Fin 7 → ℤˣ),
      Generic z ∧ Normal z ∧ Holds z (mask σ d S) := by
  obtain ⟨x,hx,hs⟩ := generic_realization h
  obtain ⟨y,d,hr,hpos⟩ := orient_tail hx
  have hy := hr.generic hx
  obtain ⟨p,hp⟩ := sorted_tail hy hpos
  let q := lift (lift p)
  let z : Cols := fun i => y (q i)
  have hz : Relabel y z q.symm (fun _ => 1) := fun i => by simp [z]
  have hm := hz.holds (hr.holds hs)
  rw [mask_comp] at hm
  refine ⟨z,_,_,hz.generic hy,?_,hm⟩
  have key : ∀ i j : Fin 7, 0 < i → i < j →
      (i = 1 ∧ ∃ b, j = tail b) ∨ (∃ a b, i = tail a ∧ j = tail b ∧ a < b) := by
    decide +kernel
  intro i j h0 hij
  rcases key i j h0 hij with ⟨rfl,b,rfl⟩ | ⟨a,b,rfl,rfl,hab⟩
  · exact hpos (p b)
  · exact hp a b hab

def sign (x : Cols) (i j k : Fin 7) : Prop := 0 < det (x i) (x j) (x k)

def Between (a b c : Prop) : Prop := (a ↔ c) → (a ↔ b)

def Packets (t : Fin 7 → Fin 7 → Fin 7 → Prop) : Prop :=
  ∀ a b c d, 0 < a → a < b → b < c → c < d →
    Between (t a b c) (t a b d) (t a c d) ∧ Between (t a b c) (t a b d) (t b c d) ∧
    Between (t a b c) (t a c d) (t b c d) ∧ Between (t a b d) (t a c d) (t b c d)

theorem between_of_pos {u v w a b c : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (he : v * b = u * a + w * c) : Between (0 < a) (0 < b) (0 < c) := by
  intro hac
  constructor
  · intro ha
    by_contra! hb
    linarith only [he,mul_pos hu ha,mul_pos hw (hac.mp ha),mul_nonpos_of_nonneg_of_nonpos hv.le hb]
  · intro hb
    by_contra! ha
    have hc := le_of_not_gt (mt hac.mpr (not_lt_of_ge ha))
    linarith only [he,mul_pos hv hb,mul_nonpos_of_nonneg_of_nonpos hu.le ha,
      mul_nonpos_of_nonneg_of_nonpos hw.le hc]

end QubitSettings.Seven.Census.Arrangement
