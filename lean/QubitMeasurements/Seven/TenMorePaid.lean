import QubitMeasurements.Seven.TenMorePages
import QubitMeasurements.Seven.TenObtuseMore

/-! The kernel checks every nonempty certificate against the exact
key carried on its row. A zero code defers the key explicitly. -/

namespace QubitSettings.Seven.Census.Deletion.Ten.Auxiliary

def guarded (z : Entry) : Bool := z.2 == 0 || Obtuse.More.checks z.1 z.2

def passed (p : Page) : Bool := (pageData p).all guarded

set_option maxRecDepth 8192
set_option maxHeartbeats 48000000

theorem valid0 : passed page0 = true := by decide +kernel
theorem valid1 : passed page1 = true := by decide +kernel
theorem valid2 : passed page2 = true := by decide +kernel
theorem valid3 : passed page3 = true := by decide +kernel
theorem valid4 : passed page4 = true := by decide +kernel
theorem valid5 : passed page5 = true := by decide +kernel
theorem valid6 : passed page6 = true := by decide +kernel

theorem valid : pages.all passed = true := by
  simp only [pages, List.all_cons, List.all_nil, Bool.and_true,
    valid0, valid1, valid2, valid3, valid4, valid5, valid6]

theorem obtain_check {k : ℕ} (hk : k ∈ Book.remaining) (hr : k ∉ remaining) :
    ∃ w, Obtuse.More.checks k w = true := by
  rw [← key_sequence] at hk
  obtain ⟨⟨k,w⟩,h,rfl⟩ := List.mem_map.mp hk
  have hz : guarded (k,w) = true := by
    obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp h
    have ha : (pageData p).all guarded = true := List.all_eq_true.mp valid p hp
    exact List.all_eq_true.mp ha _ he
  rcases Bool.or_eq_true_iff.mp hz with hw | hw
  · exact (hr (List.mem_map.mpr ⟨(k,w),List.mem_filter.mpr ⟨h,hw⟩,rfl⟩)).elim
  · exact ⟨w,hw⟩

end QubitSettings.Seven.Census.Deletion.Ten.Auxiliary
