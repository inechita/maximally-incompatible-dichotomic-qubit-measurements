import QubitMeasurements.Seven.TenPages
import QubitMeasurements.Seven.TenObtuse

/-! The kernel checks every nonempty certificate against the exact
key carried on its row. A zero code defers the key explicitly. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Book

def guarded (z : Entry) : Bool := z.2 == 0 || Obtuse.checks z.1 z.2

def passed (p : Page) : Bool := (pageData p).all guarded

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem valid0 : passed page0 = true := by decide +kernel
theorem valid1 : passed page1 = true := by decide +kernel
theorem valid2 : passed page2 = true := by decide +kernel
theorem valid3 : passed page3 = true := by decide +kernel
theorem valid4 : passed page4 = true := by decide +kernel
theorem valid5 : passed page5 = true := by decide +kernel
theorem valid6 : passed page6 = true := by decide +kernel
theorem valid7 : passed page7 = true := by decide +kernel
theorem valid8 : passed page8 = true := by decide +kernel
theorem valid9 : passed page9 = true := by decide +kernel
theorem valid10 : passed page10 = true := by decide +kernel
theorem valid11 : passed page11 = true := by decide +kernel
theorem valid12 : passed page12 = true := by decide +kernel
theorem valid13 : passed page13 = true := by decide +kernel
theorem valid14 : passed page14 = true := by decide +kernel
theorem valid15 : passed page15 = true := by decide +kernel
theorem valid16 : passed page16 = true := by decide +kernel
theorem valid17 : passed page17 = true := by decide +kernel
theorem valid18 : passed page18 = true := by decide +kernel
theorem valid19 : passed page19 = true := by decide +kernel
theorem valid20 : passed page20 = true := by decide +kernel
theorem valid21 : passed page21 = true := by decide +kernel
theorem valid22 : passed page22 = true := by decide +kernel
theorem valid23 : passed page23 = true := by decide +kernel
theorem valid24 : passed page24 = true := by decide +kernel
theorem valid25 : passed page25 = true := by decide +kernel
theorem valid26 : passed page26 = true := by decide +kernel
theorem valid27 : passed page27 = true := by decide +kernel
theorem valid28 : passed page28 = true := by decide +kernel
theorem valid29 : passed page29 = true := by decide +kernel
theorem valid30 : passed page30 = true := by decide +kernel
theorem valid31 : passed page31 = true := by decide +kernel
theorem valid32 : passed page32 = true := by decide +kernel
theorem valid33 : passed page33 = true := by decide +kernel
theorem valid34 : passed page34 = true := by decide +kernel
theorem valid35 : passed page35 = true := by decide +kernel
theorem valid36 : passed page36 = true := by decide +kernel
theorem valid37 : passed page37 = true := by decide +kernel
theorem valid38 : passed page38 = true := by decide +kernel
theorem valid39 : passed page39 = true := by decide +kernel
theorem valid40 : passed page40 = true := by decide +kernel
theorem valid41 : passed page41 = true := by decide +kernel
theorem valid42 : passed page42 = true := by decide +kernel
theorem valid43 : passed page43 = true := by decide +kernel
theorem valid44 : passed page44 = true := by decide +kernel
theorem valid45 : passed page45 = true := by decide +kernel
theorem valid46 : passed page46 = true := by decide +kernel
theorem valid47 : passed page47 = true := by decide +kernel
theorem valid48 : passed page48 = true := by decide +kernel
theorem valid49 : passed page49 = true := by decide +kernel
theorem valid50 : passed page50 = true := by decide +kernel
theorem valid51 : passed page51 = true := by decide +kernel
theorem valid52 : passed page52 = true := by decide +kernel

theorem valid : pages.all passed = true := by
  simp only [pages, List.all_cons, List.all_nil, Bool.and_true,
    valid0, valid1, valid2, valid3, valid4, valid5, valid6, valid7,
    valid8, valid9, valid10, valid11, valid12, valid13, valid14, valid15,
    valid16, valid17, valid18, valid19, valid20, valid21, valid22, valid23,
    valid24, valid25, valid26, valid27, valid28, valid29, valid30, valid31,
    valid32, valid33, valid34, valid35, valid36, valid37, valid38, valid39,
    valid40, valid41, valid42, valid43, valid44, valid45, valid46, valid47,
    valid48, valid49, valid50, valid51, valid52]

theorem obtain_check {k : ℕ} (hk : k ∈ keyList) (hr : k ∉ remaining) :
    ∃ w, Obtuse.checks k w = true := by
  rw [← key_sequence] at hk
  obtain ⟨⟨k,w⟩,h,rfl⟩ := List.mem_map.mp hk
  have hz : guarded (k,w) = true := by
    obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp h
    have ha : (pageData p).all guarded = true := List.all_eq_true.mp valid p hp
    exact List.all_eq_true.mp ha _ he
  rcases Bool.or_eq_true_iff.mp hz with hw | hw
  · exact (hr (List.mem_map.mpr ⟨(k,w),List.mem_filter.mpr ⟨h,hw⟩,rfl⟩)).elim
  · exact ⟨w,hw⟩

end QubitSettings.Seven.Census.Deletion.Ten.Book
