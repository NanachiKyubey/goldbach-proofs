import Mathlib

-- child 1 zh: 子命题①：移动窗右半段的左四分之一 Icc (A+H/2+1) (A+3H/4) 上，双因子陈氏表示的正比例下界成立；右四分之一 Icc (A+3H/4+1) (A+H) 上同样成立。
-- child 1 en: Child 1: the positive-proportion lower bound holds on Icc (A+H/2+1) (A+3H/4); likewise on Icc (A+3H/4+1) (A+H).
-- child 2 zh: 两段下界相加即得父命题在 Icc (A+H/2+1) (A+H) 上的正比例下界。
-- child 2 en: Adding the two bounds gives the parent bound on Icc (A+H/2+1) (A+H).

theorem Conjectures.Cuts.Cutd9ec4e2835d4cf52dd9174d8
    (h₁ : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N A H : ℕ, N₀ ≤ N → Even N → 2*A ≤ N → A+H ≤ N → (N : ℝ)^(817/1000 : ℝ) ≤ (H : ℝ) → (A=0 ∨ (N : ℝ)^(697/800 : ℝ) ≤ (H : ℝ)) → c*(∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1)*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2))*(H : ℝ)/(Real.log (N : ℝ))^2 ≤ (((Finset.Icc (A + H/2 + 1) (A + 3*H/4)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))).card : ℝ))
    (h₂ : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N A H : ℕ, N₀ ≤ N → Even N → 2*A ≤ N → A+H ≤ N → (N : ℝ)^(817/1000 : ℝ) ≤ (H : ℝ) → (A=0 ∨ (N : ℝ)^(697/800 : ℝ) ≤ (H : ℝ)) → c*(∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1)*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2))*(H : ℝ)/(Real.log (N : ℝ))^2 ≤ (((Finset.Icc (A + 3*H/4 + 1) (A+H)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))).card : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 x4 x5 : ℕ), x2 ≤ x3 → Even x3 → (2 : ℕ) * x4 ≤ x3 → x4 + x5 ≤ x3 → (↑x3 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x5 : ℝ) → x4 = (0 : ℕ) ∨ (↑x3 : ℝ) ^ (697 / 800 : ℝ) ≤ (↑x5 : ℝ) → ((x1 * ∏' (x12 : ℕ), if Nat.Prime x12 ∧ (2 : ℕ) < x12 then (1 : ℝ) - (1 : ℝ) / ((↑x12 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x12 ∈ x3.primeFactors with (2 : ℕ) < x12, ((↑x12 : ℝ) - (1 : ℝ)) / ((↑x12 : ℝ) - (2 : ℝ))) * (↑x5 : ℝ) / Real.log (↑x3 : ℝ) ^ (2 : ℕ) ≤ (↑{x12 ∈ Finset.Icc (x4 + x5 / (2 : ℕ) + (1 : ℕ)) (x4 + x5) | Nat.Prime x12 ∧ (Nat.Prime (x3 - x12) ∨ Nat.Prime (x3 - x12).minFac ∧ Nat.Prime ((x3 - x12) / (x3 - x12).minFac))}.card : ℝ)) := by
  classical
  obtain ⟨c₁, hc₁, N₁, hT₁⟩ := h₁
  obtain ⟨c₂, hc₂, N₂, hT₂⟩ := h₂
  refine ⟨c₁ + c₂, by linarith, max N₁ N₂, ?_⟩
  intro N A H hN hEven h2A hAH hH1 hH2
  have hN1 : N₁ ≤ N := le_trans (le_max_left N₁ N₂) hN
  have hN2 : N₂ ≤ N := le_trans (le_max_right N₁ N₂) hN
  have b1 := hT₁ N A H hN1 hEven h2A hAH hH1 hH2
  have b2 := hT₂ N A H hN2 hEven h2A hAH hH1 hH2
  have hunion : Finset.Icc (A + H/2 + 1) (A+H) = Finset.Icc (A + H/2 + 1) (A + 3*H/4) ∪ Finset.Icc (A + 3*H/4 + 1) (A+H) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit : (Finset.Icc (A + H/2 + 1) (A+H)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac)))) = (Finset.Icc (A + H/2 + 1) (A + 3*H/4)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac)))) ∪ (Finset.Icc (A + 3*H/4 + 1) (A+H)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac)))) := by
    rw [hunion, Finset.filter_union]
  have hdisj : Disjoint ((Finset.Icc (A + H/2 + 1) (A + 3*H/4)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))) ((Finset.Icc (A + 3*H/4 + 1) (A+H)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
    omega
  have hcard : (((Finset.Icc (A + H/2 + 1) (A+H)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))).card : ℝ) = (((Finset.Icc (A + H/2 + 1) (A + 3*H/4)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))).card : ℝ) + (((Finset.Icc (A + 3*H/4 + 1) (A+H)).filter (fun p : ℕ => Nat.Prime p ∧ (Nat.Prime (N-p) ∨ ((N-p).minFac.Prime ∧ Nat.Prime ((N-p)/(N-p).minFac))))).card : ℝ) := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    push_cast
    ring
  have hid : (c₁ + c₂)*(∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1)*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2))*(H : ℝ)/(Real.log (N : ℝ))^2
      = c₁*(∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1)*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2))*(H : ℝ)/(Real.log (N : ℝ))^2 + c₂*(∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1)*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2))*(H : ℝ)/(Real.log (N : ℝ))^2 := by ring
  linarith [hcard, b1, b2, hid]
