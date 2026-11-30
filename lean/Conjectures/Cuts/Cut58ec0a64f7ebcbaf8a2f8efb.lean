import Mathlib

-- child 1 zh: 小轮模 W ≤ N^(1/24) 时，双目标素数对下界以固定常数 1/1000 成立。
-- child 1 en: For small wheels W at most N to the 1/24, the two-target prime-pair floor holds with the fixed constant 1/1000.
-- child 2 zh: 大轮模 W ≥ N^(1/24) 时，双目标素数对下界以同一固定常数成立。
-- child 2 en: For large wheels W at least N to the 1/24, the same fixed constant gives the two-target prime-pair floor.

theorem Conjectures.Cuts.Cut58ec0a64f7ebcbaf8a2f8efb
    (h1 : (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0; let R := fun n : ℕ => Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)); let U := fun W n : ℕ => (Finset.range W).filter (fun a => Nat.Coprime a W ∧ Nat.Coprime (n + W - a) W); ∃ N₀ : ℕ, ∀ N W : ℕ, N₀ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W → W ^ 12 ≤ N → (W : ℝ) ≤ (N : ℝ)^(1/24:ℝ) → ((1:ℝ)/1000) * (N : ℝ) * W * ((U W N).card : ℝ) ≤ (Nat.totient W : ℝ) ^ 2 * (R N + R (N + W)))
    (h2 : (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0; let R := fun n : ℕ => Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)); let U := fun W n : ℕ => (Finset.range W).filter (fun a => Nat.Coprime a W ∧ Nat.Coprime (n + W - a) W); ∃ N₀ : ℕ, ∀ N W : ℕ, N₀ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W → W ^ 12 ≤ N → (N : ℝ)^(1/24:ℝ) ≤ (W : ℝ) → ((1:ℝ)/1000) * (N : ℝ) * W * ((U W N).card : ℝ) ≤ (Nat.totient W : ℝ) ^ 2 * (R N + R (N + W))) :
    ((∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0; let R := fun n : ℕ => Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p)); let U := fun W n : ℕ => (Finset.range W).filter (fun a => Nat.Coprime a W ∧ Nat.Coprime (n + W - a) W); ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N W : ℕ, N₀ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W → W ^ 12 ≤ N → c * (N : ℝ) * W * ((U W N).card : ℝ) ≤ (Nat.totient W : ℝ) ^ 2 * (R N + R (N + W))) := by
  intro hGRH
  intro w R U
  obtain ⟨N1, h1⟩ := h1 hGRH
  obtain ⟨N2, h2⟩ := h2 hGRH
  refine ⟨(1:ℝ)/1000, max N1 N2, by norm_num, ?_⟩
  intro N W hN hEven hW2 hWEven hSq hW12
  rcases le_total ((W : ℝ)) ((N : ℝ)^(1/24:ℝ)) with hcase | hcase
  · exact h1 N W ((le_max_left N1 N2).trans hN) hEven hW2 hWEven hSq hW12 hcase
  · exact h2 N W ((le_max_right N1 N2).trans hN) hEven hW2 hWEven hSq hW12 hcase
