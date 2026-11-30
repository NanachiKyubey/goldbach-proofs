import Mathlib

-- child 1 zh: 移动窗左半段中双因子陈氏表示的正比例下界。
-- child 1 en: Positive proportion of two-factor Chen representations on the left half of each moving window.
-- child 2 zh: 移动窗右半段中双因子陈氏表示的正比例下界。
-- child 2 en: Positive proportion of two-factor Chen representations on the right half of each moving window.

theorem Conjectures.Cuts.Cutea685f1585259a9050552fbe
    (h₁ : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N A H : ℕ, N₀ ≤ N → Even N → 2*A ≤ N → A+H ≤ N → (N : ℝ)^(817/1000 : ℝ) ≤ (H : ℝ) → (A=0 ∨ (N : ℝ)^(697/800 : ℝ) ≤ (H : ℝ)) → c*(∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1)*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2))*(H : ℝ)/(Real.log (N : ℝ))^2 ≤ (((Finset.Icc A (A + H/2)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))).card : ℝ))
    (h₂ : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N A H : ℕ, N₀ ≤ N → Even N → 2*A ≤ N → A+H ≤ N → (N : ℝ)^(817/1000 : ℝ) ≤ (H : ℝ) → (A=0 ∨ (N : ℝ)^(697/800 : ℝ) ≤ (H : ℝ)) → c*(∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1)*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2))*(H : ℝ)/(Real.log (N : ℝ))^2 ≤ (((Finset.Icc (A + H/2 + 1) (A+H)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))).card : ℝ)) :
    (let C₀ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1; ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N A H : ℕ, N₀ ≤ N → Even N → 2*A ≤ N → A+H ≤ N → (N : ℝ)^(817/1000 : ℝ) ≤ (H : ℝ) → (A=0 ∨ (N : ℝ)^(697/800 : ℝ) ≤ (H : ℝ)) → let S := (Finset.Icc A (A+H)).filter (fun p => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac)))); let D : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); c*C₀*D*(H : ℝ)/(Real.log (N : ℝ))^2 ≤ (S.card : ℝ)) := by
  classical
  intro C₀
  obtain ⟨c₁, hc₁, N₁, hT₁⟩ := h₁
  obtain ⟨c₂, hc₂, N₂, hT₂⟩ := h₂
  refine ⟨c₁ + c₂, by linarith, max N₁ N₂, ?_⟩
  intro N A H hN hEven h2A hAH hH1 hH2
  have hN1 : N₁ ≤ N := le_trans (le_max_left N₁ N₂) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_right N₁ N₂) hN
  have b1 := hT₁ N A H hN1 hEven h2A hAH hH1 hH2
  have b2 := hT₂ N A H hN2 hEven h2A hAH hH1 hH2
  dsimp only
  have hC : C₀ = (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1) := rfl
  simp only [hC]
  have hunion : Finset.Icc A (A+H) = Finset.Icc A (A + H/2) ∪ Finset.Icc (A + H/2 + 1) (A+H) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit : (Finset.Icc A (A+H)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac)))) = (Finset.Icc A (A + H/2)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac)))) ∪ (Finset.Icc (A + H/2 + 1) (A+H)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac)))) := by
    rw [hunion, Finset.filter_union]
  have hdisj : Disjoint ((Finset.Icc A (A + H/2)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))) ((Finset.Icc (A + H/2 + 1) (A+H)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
    omega
  have hcard : (((Finset.Icc A (A+H)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))).card : ℝ) = (((Finset.Icc A (A + H/2)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))).card : ℝ) + (((Finset.Icc (A + H/2 + 1) (A+H)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))).card : ℝ) := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    push_cast
    ring
  have hid : (c₁ + c₂)*(∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1)*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2))*(H : ℝ)/(Real.log (N : ℝ))^2
      = c₁*(∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1)*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2))*(H : ℝ)/(Real.log (N : ℝ))^2 + c₂*(∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1)*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2))*(H : ℝ)/(Real.log (N : ℝ))^2 := by ring
  linarith [hcard, b1, b2, hid]
