import Mathlib

-- child 1 zh: 多坏分子分母的贡献（可由加法大筛与已证点态界证明）：在坏分子数 B_q 至少为 N^(11/60) 的分母上，所选分子的振幅平方和不超过 N^(23/12+η)/2。
-- child 1 en: Contribution of denominators with many large numerators (tractable): on denominators whose bad-numerator count B_q is at least N^(11/60), the squared amplitudes of the chosen numerators sum to at most N^(23/12+η)/2; provable from the additive large sieve and the verified pointwise bound.
-- child 2 zh: 稀疏坏分子分母的贡献（硬核）：在坏分子数 B_q 小于 N^(11/60) 的分母上，所选分子的振幅平方和不超过 N^(23/12+η)/2。
-- child 2 en: Contribution of sparse denominators (hard core): on denominators whose bad-numerator count B_q is below N^(11/60), the squared amplitudes of the chosen numerators sum to at most N^(23/12+η)/2.

theorem Conjectures.Cuts.Cut4fce146a3213227db5bf5d60
    (h₁ :
      let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I);
      let B := fun (N q : ℕ) => ∑ r ∈ Finset.range q, (if Nat.Coprime r q ∧ (N : ℝ)^((3 : ℝ)/4) < ‖S N ((r : ℝ)/(q : ℝ))‖ then (1 : ℝ) else 0);
      ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ,
        (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) →
        (∑ q ∈ ((Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2)).filter
            (fun q => (N : ℝ)^((11 : ℝ)/60) ≤ B N q),
          ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)/2)
    (h₂ :
      let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I);
      let B := fun (N q : ℕ) => ∑ r ∈ Finset.range q, (if Nat.Coprime r q ∧ (N : ℝ)^((3 : ℝ)/4) < ‖S N ((r : ℝ)/(q : ℝ))‖ then (1 : ℝ) else 0);
      ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ,
        (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) →
        (∑ q ∈ ((Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2)).filter
            (fun q => ¬ ((N : ℝ)^((11 : ℝ)/60) ≤ B N q)),
          ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)/2) :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℕ → ℕ, (∀ q : ℕ, Nat.Prime q → a q < q ∧ Nat.Coprime (a q) q) → (∑ q ∈ (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2), ‖S N ((a q : ℝ)/(q : ℝ))‖^2) ≤ (N : ℝ)^((23 : ℝ)/12+η)) := by
  intro S η hη
  obtain ⟨N₁, hN₁⟩ := h₁ η hη
  obtain ⟨N₂, hP₂⟩ := h₂ η hη
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN hN2 a ha
  let x : ℝ := N
  let Q := (Finset.Icc 2 N.sqrt).filter (fun q => Nat.Prime q ∧ N ≤ 4*q^2)
  let F := fun q : ℕ => ‖S N ((a q : ℝ)/(q : ℝ))‖
  let B := fun q : ℕ => ∑ r ∈ Finset.range q, (if Nat.Coprime r q ∧ x^((3 : ℝ)/4) < ‖S N ((r : ℝ)/(q : ℝ))‖ then (1 : ℝ) else 0)
  let T : ℝ := x^((11 : ℝ)/60)
  let hi := Q.filter (fun q => T ≤ B q)
  let lo := Q.filter (fun q => ¬ T ≤ B q)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < N by omega)
  change (∑ q ∈ Q, (F q)^2) ≤ x^((23 : ℝ)/12+η)
  have hhi : (∑ q ∈ hi, (F q)^2) ≤ x^((23 : ℝ)/12+η)/2 := by
    have H := hN₁ N (by omega) hN2 a ha
    simpa only [hi, lo, Q, F, B, T, x, S] using H
  have hlo : (∑ q ∈ lo, (F q)^2) ≤ x^((23 : ℝ)/12+η)/2 := by
    have H := hP₂ N (by omega) hN2 a ha
    simpa only [hi, lo, Q, F, B, T, x, S, not_le] using H
  have hsplit : (∑ q ∈ hi, (F q)^2) + (∑ q ∈ lo, (F q)^2) = ∑ q ∈ Q, (F q)^2 := by
    have h := Finset.sum_filter_add_sum_filter_not Q (fun q => T ≤ B q) (fun q => (F q)^2)
    change (∑ q ∈ hi, (F q)^2) + (∑ q ∈ lo, (F q)^2) = ∑ q ∈ Q, (F q)^2 at h
    exact h
  calc
    (∑ q ∈ Q, (F q)^2) = (∑ q ∈ hi, (F q)^2) + (∑ q ∈ lo, (F q)^2) := hsplit.symm
    _ ≤ x^((23 : ℝ)/12+η)/2 + x^((23 : ℝ)/12+η)/2 := add_le_add hhi hlo
    _ = x^((23 : ℝ)/12+η) := by ring
