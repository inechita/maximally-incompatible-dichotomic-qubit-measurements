import QubitMeasurements.Seven.CensusWalkTransport

/-! The mask stores deleted positions in the original ordered table. Retention determines every bit below 22 and hence determines the bounded deletion mask. -/

namespace QubitSettings.Seven.Census.Deletion

local notation "W" => Fin 64

open Interpolation (tope template_size tope_eq)

theorem nodup : ∀ a : Fin 11, (template a).Nodup := by decide +kernel

theorem kept_bit (a : Fin 11) (m : ℕ) (i : Fin 22) :
    tope a i ∈ kept a m ↔ m.testBit i.val = false := by
  have hlt : i.val < (template a).length := by rw [template_size]; exact i.isLt
  rw [kept,List.mem_toFinset,retain,List.mem_filterMap,tope_eq]
  constructor
  · rintro ⟨⟨u,j⟩,hu,he⟩
    have hj : (template a)[j]? = some u := List.mem_zipIdx_iff_getElem?.mp hu
    obtain ⟨hj',hj''⟩ := List.getElem?_eq_some_iff.mp hj
    cases e : m.testBit j
    · have eq : u = (template a)[i.val] := by simpa [e] using he
      exact ((nodup a).getElem_inj_iff.mp (hj''.trans eq)) ▸ e
    · simp [e] at he
  · intro h
    refine ⟨((template a)[i.val],i.val),List.mem_zipIdx_iff_getElem?.mpr ?_,by simp [h]⟩
    exact List.getElem?_eq_some_iff.mpr ⟨hlt,rfl⟩

theorem unique_mask {a : Fin 11} {m n : ℕ} (hm : m < 2^22) (hn : n < 2^22)
    (h : kept a m = kept a n) : m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : i < 22
  · have he : (m.testBit i = false) ↔ (n.testBit i = false) := by
      exact (kept_bit a m ⟨i,e⟩).symm.trans (by rw [h]; exact kept_bit a n ⟨i,e⟩)
    exact Bool.eq_iff_iff.mpr (Bool.ne_false_iff.symm.trans ((not_congr he).trans Bool.ne_false_iff))
  · have hle : (2:ℕ)^22 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (hm.trans_le hle),Nat.testBit_lt_two_pow (hn.trans_le hle)]

end QubitSettings.Seven.Census.Deletion
