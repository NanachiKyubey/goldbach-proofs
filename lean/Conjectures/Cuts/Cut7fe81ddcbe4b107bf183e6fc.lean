import Mathlib

/-!
Bridge for L-goldbach-cut-23f45784cd5bd1d5849dceef.

The frozen statement asks for a lower bound on the number of primes p in the central window whose
partner x2 - p is prime.  The bridge splits that set by whether p lies in the lower half
(2p <= x2) or the upper half of the window, asks for half of the frozen lower bound on each half,
and adds the two counts.
-/

-- child 1 zh: 下半窗（2p ≤ x2）的素数对计数至少是冻结下界的一半。
-- child 1 en: The count on the lower half of the window (2p <= x2) is at least half the frozen bound.

-- child 2 zh: 上半窗（2p > x2）的素数对计数至少是冻结下界的一半。
-- child 2 en: The count on the upper half of the window (2p > x2) is at least half the frozen bound.

theorem Conjectures.Cuts.Cut7fe81ddcbe4b107bf183e6fc
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (1 / 2 : ℝ) * (9 / 10 : ℝ) * (((∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x5 ∈ x2.primeFactors with (2 : ℕ) < x5, ((↑x5 : ℝ) - (1 : ℝ)) / ((↑x5 : ℝ) - (2 : ℝ))) * (↑x2 : ℝ) / Real.log (↑x2 : ℝ) ^ (2 : ℕ)) ≤ (↑(((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5) ∧ (2 : ℕ) * x5 ≤ x2))).card : ℝ))
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (1 / 2 : ℝ) * (9 / 10 : ℝ) * (((∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x5 ∈ x2.primeFactors with (2 : ℕ) < x5, ((↑x5 : ℝ) - (1 : ℝ)) / ((↑x5 : ℝ) - (2 : ℝ))) * (↑x2 : ℝ) / Real.log (↑x2 : ℝ) ^ (2 : ℕ)) ≤ (↑(((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5) ∧ ¬ ((2 : ℕ) * x5 ≤ x2)))).card : ℝ)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (9 / 10 : ℝ) * (((∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x5 ∈ x2.primeFactors with (2 : ℕ) < x5, ((↑x5 : ℝ) - (1 : ℝ)) / ((↑x5 : ℝ) - (2 : ℝ))) * (↑x2 : ℝ) / Real.log (↑x2 : ℝ) ^ (2 : ℕ)) ≤ (↑(((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5)))).card : ℝ)) := by
  obtain ⟨X₁, hX₁⟩ := h₁
  obtain ⟨X₂, hX₂⟩ := h₂
  refine ⟨max X₁ X₂, fun x2 hx he => ?_⟩
  have ha := hX₁ x2 (le_trans (le_max_left X₁ X₂) hx) he
  have hb := hX₂ x2 (le_trans (le_max_right X₁ X₂) hx) he
  have hunion : ((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5))) = ((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5) ∧ (2 : ℕ) * x5 ≤ x2)) ∪ ((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5) ∧ ¬ ((2 : ℕ) * x5 ≤ x2))) := by
    ext x5
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hdisj : Disjoint (((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5) ∧ (2 : ℕ) * x5 ≤ x2))) (((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5) ∧ ¬ ((2 : ℕ) * x5 ≤ x2)))) := by
    rw [Finset.disjoint_left]
    intro x5 hp1 hp2
    simp only [Finset.mem_filter] at hp1 hp2
    tauto
  have hcard : (((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5)))).card = (((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5) ∧ (2 : ℕ) * x5 ≤ x2))).card + (((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5) ∧ ¬ ((2 : ℕ) * x5 ≤ x2)))).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcardR : (↑((((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5)))).card) : ℝ) = (↑((((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5) ∧ (2 : ℕ) * x5 ≤ x2))).card) : ℝ) + (↑((((Finset.range (x2 + (1 : ℕ))).filter (fun x5 : ℕ => Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5) ∧ ¬ ((2 : ℕ) * x5 ≤ x2)))).card) : ℝ) := by
    exact_mod_cast hcard
  linarith
