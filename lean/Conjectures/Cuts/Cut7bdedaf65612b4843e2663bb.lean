import Mathlib

-- child 1 zh: 只对偶数起点 X 的窗口给出同样的素数加二次幂表示密度下界。
-- child 1 en: The same representation density lower bound, restricted to windows whose start X is even.
-- child 2 zh: 只对奇数起点 X 的窗口给出同样的表示密度下界。
-- child 2 en: The same representation density lower bound, restricted to windows whose start X is odd.

theorem Conjectures.Cuts.Cut7bdedaf65612b4843e2663bb
  (h₁ : by
    classical
    exact let R := fun n : ℕ => ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card; ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X % 2 = 0 → X ≤ H^2 → H ≤ X → 13*H ≤ 100*((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ 0 < R n)).card)
  (h₂ : by
    classical
    exact let R := fun n : ℕ => ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card; ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X % 2 = 1 → X ≤ H^2 → H ≤ X → 13*H ≤ 100*((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ 0 < R n)).card) :
  (by
    classical
    exact let R := fun n : ℕ => ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n-2^e))).card; ∃ T : ℕ, ∀ X H : ℕ, T ≤ X → X ≤ H^2 → H ≤ X → 13*H ≤ 100*((Finset.Ico X (X+H)).filter (fun n => Odd n ∧ 0 < R n)).card) := by
  classical
  dsimp only
  obtain ⟨T₁, h₁'⟩ := h₁
  obtain ⟨T₂, h₂'⟩ := h₂
  refine ⟨max T₁ T₂, ?_⟩
  intro X H hT hXH hHX
  by_cases h : X % 2 = 0
  · exact h₁' X H ((le_max_left T₁ T₂).trans hT) h hXH hHX
  · exact h₂' X H ((le_max_right T₁ T₂).trans hT) (by omega) hXH hHX
