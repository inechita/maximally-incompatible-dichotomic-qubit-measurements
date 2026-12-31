import QubitMeasurements.Seven.CoverData06

/-! Glue the checked subtrees with their actual endpoints. -/

namespace QubitSettings.Seven.Census.Thirteen.Doubled

theorem cover_all : Clear outer :=
  (stitch (b:=⟨200000,1340000,200000,1000000,200000,1000000⟩) .a 770000 770000 (by decide +kernel)
    (stitch (b:=⟨200000,770000,200000,1000000,200000,1000000⟩) .d 600000 600000 (by decide +kernel)
    (stitch (b:=⟨200000,770000,200000,600000,200000,1000000⟩) .n 600000 600000 (by decide +kernel)
    (stitch (b:=⟨200000,770000,200000,600000,200000,600000⟩) .a 485000 485000 (by decide +kernel)
    part00
    part01)
    (stitch (b:=⟨200000,770000,200000,600000,600000,1000000⟩) .a 485000 485000 (by decide +kernel)
    (stitch (b:=⟨200000,485000,200000,600000,600000,1000000⟩) .d 400000 400000 (by decide +kernel)
    part02
    (stitch (b:=⟨200000,485000,400000,600000,600000,1000000⟩) .n 800000 800000 (by decide +kernel)
    (stitch (b:=⟨200000,485000,400000,600000,600000,800000⟩) .a 342500 342500 (by decide +kernel)
    part03
    part04)
    part05))
    part06))
    (stitch (b:=⟨200000,770000,600000,1000000,200000,1000000⟩) .n 600000 600000 (by decide +kernel)
    (stitch (b:=⟨200000,770000,600000,1000000,200000,600000⟩) .a 485000 485000 (by decide +kernel)
    (stitch (b:=⟨200000,485000,600000,1000000,200000,600000⟩) .d 800000 800000 (by decide +kernel)
    (stitch (b:=⟨200000,485000,600000,800000,200000,600000⟩) .n 400000 400000 (by decide +kernel)
    part07
    (stitch (b:=⟨200000,485000,600000,800000,400000,600000⟩) .a 342500 342500 (by decide +kernel)
    (stitch (b:=⟨200000,342500,600000,800000,400000,600000⟩) .d 700000 700000 (by decide +kernel)
    part08
    part09)
    part10))
    part11)
    part12)
    (stitch (b:=⟨200000,770000,600000,1000000,600000,1000000⟩) .a 485000 485000 (by decide +kernel)
    (stitch (b:=⟨200000,485000,600000,1000000,600000,1000000⟩) .d 800000 800000 (by decide +kernel)
    (stitch (b:=⟨200000,485000,600000,800000,600000,1000000⟩) .n 800000 800000 (by decide +kernel)
    (stitch (b:=⟨200000,485000,600000,800000,600000,800000⟩) .a 342500 342500 (by decide +kernel)
    part13
    part14)
    part15)
    part16)
    part17)))
    (stitch (b:=⟨770000,1340000,200000,1000000,200000,1000000⟩) .d 600000 600000 (by decide +kernel)
    part18
    part19))

theorem no_trial (a d n : ℝ) : ¬ Trial a d n :=
  fun h => cover_all (outer_covers h) h

end QubitSettings.Seven.Census.Thirteen.Doubled
