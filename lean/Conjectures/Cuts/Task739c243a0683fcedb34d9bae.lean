import Mathlib

theorem Conjectures.Cuts.Task739c243a0683fcedb34d9bae : (∀ x1 ≤ (20 : ℕ), ∃ (x3 : ℕ) (x4 : ℕ), x1 < x3 ∧ x3 < x4 ∧ x4 ≤ x3 + (4 : ℕ) ∧ Nat.Prime x3 ∧ Nat.Prime x4) := by
  intro n hn
  interval_cases n
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
