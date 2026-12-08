import Std

namespace Qedh

theorem mem_eraseDups [BEq β] [LawfulBEq β] (x : β) (xs : List β) : x ∈ xs.eraseDups ↔ x ∈ xs := by
  suffices h : ∀ seen, x ∈ List.eraseDupsBy.loop (· == ·) xs seen ↔ x ∈ xs ∨ x ∈ seen by
    simpa [List.eraseDups, List.eraseDupsBy] using h []
  induction xs with
  | nil => simp [List.eraseDupsBy.loop]
  | cons a xs ih =>
    intro seen
    simp only [List.eraseDupsBy.loop]
    split
    · rename_i ha
      have mem : a ∈ seen := by simpa using ha
      rw [ih, List.mem_cons]
      grind
    · rw [ih, List.mem_cons, List.mem_cons]
      grind

end Qedh
