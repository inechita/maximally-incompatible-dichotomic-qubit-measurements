import QubitMeasurements.Seven.TenQuintPilot

/-! Every split covers both closed children. The price may depend on
the box and is not part of the hypothesis on a physical tuple. -/
namespace QubitSettings.Seven.Census.Deletion.Ten.Quint
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Paid (c : Cell) : Prop := ∀ x p t q y, c.cover x p t q y →
    ∃ i j l : ℕ, 0 ≤ testAt x p t q y i j l

theorem leaf {c : Cell} (i j l : ℕ) (ok : pay c i j l = true) : Paid c :=
  fun _ _ _ _ _ h => ⟨i,j,l,valid h ok⟩

theorem split0 {c : Cell} (cut : ℚ)
    (h : Paid {c with X := cut}) (g : Paid {c with x := cut}) : Paid c := by
  intro x p t q y e
  obtain ⟨x0,x1,p0,p1,t0,t1,q0,q1,y0,y1⟩ := e
  rcases le_total x (↑cut : ℝ) with H | H
  · exact h x p t q y ⟨x0,H,p0,p1,t0,t1,q0,q1,y0,y1⟩
  · exact g x p t q y ⟨H,x1,p0,p1,t0,t1,q0,q1,y0,y1⟩

theorem split1 {c : Cell} (cut : ℚ)
    (h : Paid {c with U := cut}) (g : Paid {c with p := cut}) : Paid c := by
  intro x p t q y e
  obtain ⟨x0,x1,p0,p1,t0,t1,q0,q1,y0,y1⟩ := e
  rcases le_total p (↑cut : ℝ) with H | H
  · exact h x p t q y ⟨x0,x1,p0,H,t0,t1,q0,q1,y0,y1⟩
  · exact g x p t q y ⟨x0,x1,H,p1,t0,t1,q0,q1,y0,y1⟩

theorem split2 {c : Cell} (cut : ℚ)
    (h : Paid {c with T := cut}) (g : Paid {c with t := cut}) : Paid c := by
  intro x p t q y e
  obtain ⟨x0,x1,p0,p1,t0,t1,q0,q1,y0,y1⟩ := e
  rcases le_total t (↑cut : ℝ) with H | H
  · exact h x p t q y ⟨x0,x1,p0,p1,t0,H,q0,q1,y0,y1⟩
  · exact g x p t q y ⟨x0,x1,p0,p1,H,t1,q0,q1,y0,y1⟩

theorem split3 {c : Cell} (cut : ℚ)
    (h : Paid {c with Q := cut}) (g : Paid {c with q := cut}) : Paid c := by
  intro x p t q y e
  obtain ⟨x0,x1,p0,p1,t0,t1,q0,q1,y0,y1⟩ := e
  rcases le_total q (↑cut : ℝ) with H | H
  · exact h x p t q y ⟨x0,x1,p0,p1,t0,t1,q0,H,y0,y1⟩
  · exact g x p t q y ⟨x0,x1,p0,p1,t0,t1,H,q1,y0,y1⟩

theorem split4 {c : Cell} (cut : ℚ)
    (h : Paid {c with Y := cut}) (g : Paid {c with y := cut}) : Paid c := by
  intro x p t q y e
  obtain ⟨x0,x1,p0,p1,t0,t1,q0,q1,y0,y1⟩ := e
  rcases le_total y (↑cut : ℝ) with H | H
  · exact h x p t q y ⟨x0,x1,p0,p1,t0,t1,q0,q1,y0,H⟩
  · exact g x p t q y ⟨x0,x1,p0,p1,t0,t1,q0,q1,H,y1⟩

end QubitSettings.Seven.Census.Deletion.Ten.Quint
