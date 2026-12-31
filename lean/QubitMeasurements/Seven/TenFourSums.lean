import QubitMeasurements.Seven.TenTangent

/-! Four moving columns and their largest length. Pay for the largest
column exactly, then use a tangent at the remaining three's mean.
The third estimate retains their squared deviations. -/

open scoped RealInnerProductSpace
namespace QubitSettings.Seven.Census.Deletion.Ten.Four

local notation "I" => Fin 4

theorem tangent_inv {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    2/c - a/c^2 ≤ 1/a := by
  field_simp
  nlinarith only [sq_nonneg (a-c)]

theorem three (l : I → ℝ) (hl : ∀ i, 0 < l i) :
    ∃ m p e : ℝ, 0 < p ∧ p ≤ m ∧ 0 ≤ e ∧ (∀ i, l i ≤ m) ∧
      (∑ i, l i) = m + 3*p ∧ (∑ i, l i^2) = m^2 + 3*p^2 + e ∧
      1/m + 3/p ≤ (∑ i, 1/l i) ∧
      (∑ i, l i^3) ≤ m^3 + 3*p^3 + (m+2*p)*e := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ l Finset.univ_nonempty
  let s := Finset.univ.erase j
  let m := l j
  let p := (∑ i ∈ s, l i)/3
  let e := ∑ i ∈ s, (l i-p)^2
  have hmax (i) : l i ≤ m := hj _ (Finset.mem_univ i)
  have hc : s.card = 3 := by simp [s]
  have hs : (∑ i ∈ s, l i) = 3*p := by unfold p; ring
  have hpos : 0 < ∑ i ∈ s, l i :=
    Finset.sum_pos (fun i _ => hl i) (Finset.card_pos.mp (by omega))
  have hp : 0 < p := by linarith only [hpos,hs]
  have hpm : p ≤ m := by
    have h := Finset.sum_le_sum (s := s) (fun i _ => hmax i)
    rw [Finset.sum_const,hc,nsmul_eq_mul] at h
    push_cast at h
    linarith only [hs,h]
  have split (f : I → ℝ) : (∑ i, f i) = f j + ∑ i ∈ s, f i :=
    (Finset.add_sum_erase _ f (Finset.mem_univ j)).symm
  refine ⟨m,p,e,hp,hpm,Finset.sum_nonneg fun _ _ => sq_nonneg _,hmax,?_,?_,?_,?_⟩
  · rw [split,hs]
  · rw [split]
    have h : e = ∑ i ∈ s, (l i ^ 2 - 2*p*l i + p^2) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hs,
      Finset.sum_const,hc,nsmul_eq_mul] at h
    push_cast at h
    change m ^ 2 + _ = _
    linarith only [h]
  · rw [split]
    apply add_le_add le_rfl
    have h := Finset.sum_le_sum (s := s) (fun i _ => tangent_inv (hl i) hp)
    rw [Finset.sum_sub_distrib,Finset.sum_const,hc,nsmul_eq_mul,← Finset.sum_div,hs] at h
    convert h using 1
    push_cast
    field_simp
    ring
  · have h := Finset.sum_le_sum (s := s) (fun i _ => show
        l i^3 ≤ 3*p^2*l i - 2*p^3 + (m+2*p)*(l i-p)^2 by
          linarith only [mul_nonneg (sub_nonneg.mpr (hmax i)) (sq_nonneg (l i-p))])
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,hc,nsmul_eq_mul,
      ← Finset.mul_sum,← Finset.mul_sum,hs] at h
    push_cast at h
    rw [split]
    change m ^ 3 + _ ≤ _
    unfold e
    linarith only [h]

theorem payments {l z : I → ℝ} {m t x : ℝ} (hl : ∀ i, 0 < l i)
    (hm : ∀ i, l i ≤ m) (hz : ∀ i, l i ^ 2 ≤ 1-z i)
    (hy : ∀ i, z i ≤ x) (ht : (∑ i, l i * z i) ≤ t) :
    let H := ∑ i, (1-z i) / l i
    let C := ∑ i, 1 / l i
    let r := ∑ i, l i
    (1-x)*C ≤ H ∧ (1-x)*C*m^2+r*x-t ≤ H*m^2 ∧
      r*m^2+r-t-(∑ i, l i^3) ≤ H*m^2 := by
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun i _ => show
      (1-x)*(1/l i) ≤ (1-z i)/l i by
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hy i) 1) (hl i).le)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => show
      (1-x)*(1/l i)*m^2+l i*x-l i*z i ≤ (1-z i)/l i*m^2 by
    have h := mul_nonneg (sub_nonneg.mpr (hy i))
      (sub_nonneg.mpr (pow_le_pow_left₀ (hl i).le (hm i) 2))
    have hp := hl i
    field_simp
    linarith only [h])
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun i _ => show
      l i*m^2+l i-l i*z i-l i^3 ≤ (1-z i)/l i*m^2 by
    have h := mul_nonneg (sub_nonneg.mpr (hz i))
      (sub_nonneg.mpr (pow_le_pow_left₀ (hl i).le (hm i) 2))
    have hp := hl i
    field_simp
    linarith only [h])
  rw [← Finset.mul_sum] at ha
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    ← Finset.mul_sum] at hb hc
  dsimp only
  exact ⟨ha,by linarith only [hb,ht],by linarith only [hc,ht]⟩

theorem harmonic {l : I → ℝ} {r : ℝ} (hl : ∀ i, 0 < l i)
    (hr : 0 < r) (he : (∑ i, l i) = r) : 16/r ≤ ∑ i, 1/l i := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => tangent_inv (hl i) (by
    positivity : 0 < r/4))
  rw [Finset.sum_sub_distrib,Finset.sum_const, Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.sum_div,he] at h
  push_cast at h
  have eq : (4:ℝ)*(2/(r/4)) - r/(r/4)^2 = 16/r := by field_simp; ring
  exact eq.symm.trans_le h

end QubitSettings.Seven.Census.Deletion.Ten.Four
