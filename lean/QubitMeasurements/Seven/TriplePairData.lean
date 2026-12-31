import QubitMeasurements.Seven.MarkedPairTest
import QubitMeasurements.Seven.ThirteenNext0520
import QubitMeasurements.Seven.ThirteenNext0670

/-! Consecutive contacts in Appendix E.6. The two lists have a common eleven-form envelope. -/

namespace QubitSettings.Seven.Census.Thirteen.TriplePair

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts A4 Interpolation
noncomputable section

variable {x : Fin 7 → V3} {w : Fin 11 → ℝ}

def factors : Fin 11 → Fin 7 → ℤ := ![
  ![0,1,1,-1,0,0,0],
  ![1,0,-1,1,0,0,0],
  ![0,0,1,0,-1,0,1],
  ![0,0,0,1,-1,0,1],
  ![1,0,0,0,0,-1,1],
  ![0,1,0,0,-1,1,0],
  ![0,0,1,0,0,-1,1],
  ![1,1,0,0,-1,0,0],
  ![1,1,0,-1,0,0,0],
  ![1,1,-1,0,0,0,0],
  ![0,0,0,1,-1,1,0]]

def gram (w : Fin 11 → ℝ) := Twin.corr factors w

structure Expansion (x : Fin 7 → V3) (w : Fin 11 → ℝ) : Prop where
  pos : ∀ a, 0 ≤ w a
  tight : ‖∑ i, x i‖^2 = 1
  entries : ∀ i j, i ≠ j → inner ℝ (x i) (x j) = -gram w i j

/-- Push the ten native coefficients to their actual positions. Absent forms
receive zero. No strict positivity or uniqueness of the coordinates is used. -/
def push (p : Fin 10 → Fin 11) (v : Fin 10 → ℝ) (j : Fin 11) :=
  ∑ i, if p i = j then v i else 0

theorem push_sum (p : Fin 10 → Fin 11) (v : Fin 10 → ℝ) (g : Fin 11 → ℝ) :
    ∑ j, push p v j * g j = ∑ i, v i * g (p i) := by
  simp only [push,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

theorem place_expansion (p : Fin 10 → Fin 11) (v : Fin 10 → ℝ)
    (q : Fin 10 → (Fin 7 → ℤˣ) → ℤ)
    (fit : Twin.FitsTable (factors ∘ p) q) (ht : ‖∑ i, x i‖^2 = 1)
    (hp : ∀ a, 0 ≤ v a) (hs : ∀ s : Fin 7 → ℤˣ, 1 - ‖∑ i, s i • x i‖^2 =
      8 * ∑ a, v a * (q a s : ℝ)) : Expansion x (push p v) := by
  refine ⟨fun j => Finset.sum_nonneg fun i _ => ?_,ht,?_⟩
  · split_ifs
    · exact hp _
    · exact le_rfl
  intro i j hij
  rw [Rectangle.off_diagonal x _ _ v fit hs hij]
  unfold gram Twin.corr
  rw [push_sum p v (fun a => (factors a i : ℝ) * factors a j)]
  rfl

def key538 : Place :=
  ⟨⟨![3,0,1,5,6,2,4], ![1,2,5,0,6,3,4], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![-1,1,1,1,-1,1,1]⟩

def place538 : Place :=
  ⟨⟨![0,6,1,2,3,5,4], ![0,2,3,4,6,5,1], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![1,1,-1,-1,-1,-1,-1]⟩

def native538 : Finset (Fin 64) := {1,7,15,33,35,47,49,51,56,58,59,62,63}

def words538 : Finset (Fin 64) := {0,1,3,32,33,37,39,40,45,47,56,60,63}

def slot538 : Fin 10 → Fin 11 := ![0,1,2,3,4,5,6,7,8,9]

def rows538 := SixContacts.ray checked0538.family place538

theorem chamber538 : native538 = retained 1 608869 := by decide +kernel

theorem binding538 :
    Transport.mask key538.σ key538.d (retained 1 608869) = unpack 1125927020142647 := by
  decide +kernel

theorem anchor538 :
    Transport.mask place538.σ place538.d words538 = retained 1 608869 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
theorem fit538 : Twin.FitsTable (factors ∘ slot538) rows538 := by decide +kernel

def key675 : Place :=
  ⟨⟨![2,0,3,6,1,4,5], ![1,4,0,2,5,6,3], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![-1,1,1,1,-1,1,1]⟩

def place675 : Place :=
  ⟨⟨![3,4,2,1,0,5,6], ![4,3,2,0,1,5,6], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩, ![1,-1,1,1,-1,1,1]⟩

def native675 : Finset (Fin 64) := {3,15,31,33,35,48,49,51,56,58,59,62,63}

def words675 : Finset (Fin 64) := {0,1,3,32,33,39,40,45,47,56,60,61,63}

def slot675 : Fin 10 → Fin 11 := ![0,1,8,9,5,7,4,2,3,10]

def rows675 := SixContacts.ray checked0675.family place675

theorem chamber675 : native675 = retained 1 607819 := by decide +kernel

theorem binding675 :
    Transport.mask key675.σ key675.d (retained 1 607819) = unpack 18014422140199655 := by
  decide +kernel

theorem anchor675 :
    Transport.mask place675.σ place675.d words675 = retained 1 607819 := by
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
theorem fit675 : Twin.FitsTable (factors ∘ slot675) rows675 := by decide +kernel

end

end QubitSettings.Seven.Census.Thirteen.TriplePair
