import QubitMeasurements.Seven.ParallelIndependence

/-!
# Finite test of the contact witnesses

Flipping the first column changes the normalized representative by
complementing the six lower bits. All other flips change a single bit.
-/

namespace QubitSettings.Seven.Census.Parallel

def toggle (i : Fin 7) (t : Fin 64) : Fin 64 :=
  Fin.ofNat 64 (t.val ^^^ (if i.val == 0 then 63 else 1 <<< (6 - i.val)))

set_option maxHeartbeats 2000000 in
theorem toggle_eq : ∀ i t, toggle i t = flip i t := by decide +kernel

def bit (i : Fin 7) (t : Fin 64) := t.val.testBit (6 - i.val)

def screen (L : List (Fin 64)) : Bool :=
  (List.finRange 7).all fun i =>
    (L.any fun t => !L.contains (toggle i t)) &&
    (List.finRange 7).all fun j =>
      i == j || ((L.any fun t => bit j t == bit i t) &&
                 (L.any fun t => bit j t != bit i t))

theorem screen_sound {L : List (Fin 64)} (h : screen L = true) : Separates L := by
  have hh i := Bool.and_eq_true _ _ |>.mp
    (List.all_eq_true.mp h i (List.mem_finRange i))
  constructor
  · intro i
    obtain ⟨t, ht, hm⟩ := List.any_eq_true.mp (hh i).1
    refine ⟨t, ht, ?_⟩
    simpa [toggle_eq] using hm
  · intro i j hij
    have h' := List.all_eq_true.mp (hh i).2 j (List.mem_finRange j)
    simp only [Bool.or_eq_true, beq_iff_eq, hij, false_or, Bool.and_eq_true,
      List.any_eq_true, bne_iff_ne] at h'
    obtain ⟨⟨u, hu, eu⟩, ⟨v, hv, ev⟩⟩ := h'
    refine ⟨⟨u, hu, ?_⟩, ⟨v, hv, ?_⟩⟩
    · unfold bit at eu
      simp [Slack.word, eu]
    · unfold bit at ev
      unfold Slack.word
      split <;> split <;> simp_all

end QubitSettings.Seven.Census.Parallel
