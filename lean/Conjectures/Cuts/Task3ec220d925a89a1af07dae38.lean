import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

theorem Conjectures.Cuts.Task3ec220d925a89a1af07dae38 :
    (∀ (x1 x2 x3 : ℕ) (x4 : ℕ → ℝ), (∑ x5 ∈ Finset.Icc x1 x2 with Even x5, if x5 ≤ x3 then x4 x5 else (0 : ℝ)) = ∑ x5 ∈ Finset.Icc ((x1 + (1 : ℕ)) / (2 : ℕ)) (Min.min x2 x3 / (2 : ℕ)), x4 ((2 : ℕ) * x5)) := by
  classical
  intro a b c f
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun h _ => h / 2)
  · intro h hh
    rcases Finset.mem_filter.mp hh with ⟨hh, hc⟩
    rcases Finset.mem_filter.mp hh with ⟨hab, he⟩
    rcases Finset.mem_Icc.mp hab with ⟨ha, hb⟩
    rcases he with ⟨t, ht⟩
    apply Finset.mem_Icc.mpr
    constructor <;> omega
  · intro h₁ hh₁ h₂ hh₂ heq
    have he₁ : Even h₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hh₁).1).2
    have he₂ : Even h₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hh₂).1).2
    rcases he₁ with ⟨t₁, ht₁⟩
    rcases he₂ with ⟨t₂, ht₂⟩
    omega
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨ha, hb⟩
    refine ⟨2 * k, ?_, by omega⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_Icc.mpr
        constructor <;> omega
      · exact ⟨k, by omega⟩
    · omega
  · intro h hh
    have he : Even h := (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2
    rcases he with ⟨t, ht⟩
    congr 1
    omega
