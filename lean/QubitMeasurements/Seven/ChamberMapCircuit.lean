import QubitMeasurements.Seven.ChamberMapOrient

/-! Four columns have an alternating linear dependence. If all four signed coefficients align with one strict probe, the inner product of that dependence has impossible sign. -/

open scoped RealInnerProductSpace
open Filter Topology

namespace QubitSettings.Seven.Census.Arrangement

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Cols" => Fin 7 → E

open Slack (word)

abbrev Signs := Fin 7 → Fin 7 → Fin 7 → ℤ

def Fits (x : Cols) (f : Signs) : Prop :=
  ∀ i j k, i < j → j < k → 0 < (f i j k : ℝ) * det (x i) (x j) (x k)

def Blocks (f : Signs) (t : Fin 64) (i j k l : Fin 7) (e : ℤ) : Prop :=
  i < j ∧ j < k ∧ k < l ∧ f j k l = e * (word t i : ℤ) ∧
  f i k l = -(e * (word t j : ℤ)) ∧ f i j l = e * (word t k : ℤ) ∧
  f i j k = -(e * (word t l : ℤ))

instance (f : Signs) (t : Fin 64) (i j k l : Fin 7) (e : ℤ) :
    Decidable (Blocks f t i j k l e) := by unfold Blocks; infer_instance

theorem dependence (a b c d : E) :
    det b c d • a - det a c d • b + det a b d • c - det a b c • d = 0 := by
  ext i
  fin_cases i <;> simp [det] <;> ring

theorem aligned {a b e : ℝ} {s : ℤˣ} (ha : 0 < e * ((s : ℤ) : ℝ) * a)
    (hb : 0 < ((s : ℤ) : ℝ) * b) : 0 < e * (a * b) := by
  have h := mul_pos ha hb
  rcases Int.units_eq_one_or s with rfl | rfl <;> simpa [mul_assoc] using h

theorem excludes_word {x : Cols} {S : Finset (Fin 64)} {f : Signs} {t : Fin 64}
    {i j k l : Fin 7} {e : ℤ} (hx : Fits x f) (hs : Holds x S)
    (hb : Blocks f t i j k l e) : t ∉ S := by
  intro ht
  obtain ⟨u,hu⟩ := hs t ht
  simp only [Units.smul_def,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left] at hu
  obtain ⟨hij,hjk,hkl,hi,hj,hk,hl⟩ := hb
  have a := hx j k l hjk hkl
  have b := hx i k l (hij.trans hjk) hkl
  have c := hx i j l hij (hjk.trans hkl)
  have d := hx i j k hij hjk
  rw [hi,Int.cast_mul] at a
  rw [hj,Int.cast_neg,Int.cast_mul,← neg_mul (e : ℝ)] at b
  rw [hk,Int.cast_mul] at c
  rw [hl,Int.cast_neg,Int.cast_mul,← neg_mul (e : ℝ)] at d
  have he := congrArg (fun v : E => ⟪v,u⟫) (dependence (x i) (x j) (x k) (x l))
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left,inner_zero_left] at he
  linarith only [congrArg (fun z : ℝ => (e : ℝ) * z) he,
    aligned a (hu i),aligned b (hu j),aligned c (hu k),aligned d (hu l)]

end QubitSettings.Seven.Census.Arrangement
