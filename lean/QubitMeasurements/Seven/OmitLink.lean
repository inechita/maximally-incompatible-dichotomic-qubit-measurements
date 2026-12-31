import QubitMeasurements.Seven.OmitChart

/-! Cyclic row reconstruction and both equations for each off-diagonal entry. -/

namespace QubitSettings.Seven.Census.Thirteen.Omissions

local notation "V3" => EuclideanSpace ℝ (Fin 3)

open SixContacts

noncomputable section

def Gram.u (g : Gram) (p : ℝ) : Row := ⟨g.a+p,g.d-g.f,g.d-g.e⟩

structure Link (g : Gram) (p q : Row) (v : ℝ) : Prop where
  paid : 0 < g.d
  sheet : Sheet g p.x
  pair : g.det*v = g.bilinear (g.turn.u p.y).turn.turn (g.turn.turn.u p.z).turn
  common : g.det*v = g.bilinear (g.u p.x) q

variable {A B C U V W H : V3}

theorem row_u (h : Face A B C U (-inner ℝ B C)) :
    dots A B C (A+U) = (record A B C).u (inner ℝ A U) := by
  simp only [dots,record,Gram.u,inner_add_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm U B,real_inner_comm U C,real_inner_comm A B,h.next,h.last]
  congr 1 <;> ring

theorem link (h : Face A B C U (-inner ℝ B C)) (k : Face B C A V (-inner ℝ C A))
    (j : Face C A B W (-inner ℝ A B))
    (he : inner ℝ (A+U) H = inner ℝ (B+V) (C+W)) :
    Link (record A B C) ⟨inner ℝ A U,inner ℝ B V,inner ℝ C W⟩
      (dots A B C H) (inner ℝ (A+U) H) := by
  refine ⟨h.paid,chart h k j,?_,?_⟩
  · have hv : dots A B C (B+V) = ((record B C A).u (inner ℝ B V)).turn.turn :=
      congrArg (fun r => r.turn.turn) (row_u k)
    have hw : dots A B C (C+W) = ((record C A B).u (inner ℝ C W)).turn :=
      congrArg Row.turn (row_u j)
    rw [he,mixed,hv,hw]
    rfl
  · rw [mixed,row_u h]

end

end QubitSettings.Seven.Census.Thirteen.Omissions
