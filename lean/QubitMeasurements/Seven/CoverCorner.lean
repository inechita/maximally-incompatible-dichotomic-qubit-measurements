import QubitMeasurements.Seven.CoverIntegers

/-! One corner of a cell. The strict comparison is checked after multiplying by grid cubed. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

structure Support where
  rule : Rule
  r : ℕ
  s : ℕ
  p : ℕ
  q : ℕ

def beats (w : Weights) (v : Support) (a d n : ℕ) (j : Sample) : Prop :=
  2*v.r*(w.f*j.f + w.g*j.g + w.h*j.h + w.e*a)*grid + w.m*(v.r^2+grid^2+v.s^2)*grid <
    2*v.r*(w.b*(v.p*grid+v.q*a) + w.z*(d+n)*grid) + w.m*2*v.s*(v.r*d+n*grid)

instance (w : Weights) (v : Support) (a d n : ℕ) (j : Sample) : Decidable (beats w v a d n j) := by
  unfold beats; infer_instance

def cornerOK (v : Support) (a d n : ℕ) (j : Sample) : Bool :=
  sampleOK a d n j && decide (beats (weights v.rule) v a d n j)

def Pass (v : Support) (a d n : ℝ) : Prop :=
  Below (weights v.rule) (val v.r) (val v.s) (val v.p) (val v.q) a d n

set_option maxHeartbeats 800000 in
theorem cast_beats {w : Weights} {v : Support} {a d n : ℕ} {j : Sample} (h : beats w v a d n j) :
    2*val v.r*(w.f*val j.f + w.g*val j.g + w.h*val j.h + w.e*val a) +
      w.m*(val v.r ^ 2+1+val v.s ^ 2) <
    2*val v.r*(w.b*(val v.p+val v.q*val a) + w.z*(val d+val n)) +
      w.m*2*val v.s*(val v.r*val d+val n) := by
  have h0 : (0:ℝ) < grid := by unfold grid; norm_num
  unfold beats at h
  have he : 2*(v.r:ℝ)*((w.f:ℝ)*j.f + (w.g:ℝ)*j.g + (w.h:ℝ)*j.h + (w.e:ℝ)*a)*grid +
      (w.m:ℝ)*((v.r:ℝ)^2+(grid:ℝ)^2+(v.s:ℝ)^2)*grid <
      2*(v.r:ℝ)*((w.b:ℝ)*((v.p:ℝ)*grid+(v.q:ℝ)*a) + (w.z:ℝ)*((d:ℝ)+n)*grid) +
      (w.m:ℝ)*2*v.s*((v.r:ℝ)*d+(n:ℝ)*grid) := by exact_mod_cast h
  unfold val
  field_simp
  linarith only [he]

theorem corner_sound {v : Support} {a d n : ℕ} {j : Sample}
    (h : cornerOK v a d n j = true) : Pass v (val a) (val d) (val n) := by
  simp only [cornerOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hf,hg,hh⟩ := sample_sound h.1
  have hi := cast_beats h.2
  let w := weights v.rule
  unfold Pass Below
  apply lt_of_le_of_lt _ hi
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (val_nn _))
  exact add_le_add_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg w.f))
      (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg w.g)))
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg w.h))) _

end

end QubitSettings.Seven.Census.Thirteen.Doubled
