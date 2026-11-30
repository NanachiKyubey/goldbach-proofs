import Mathlib

-- child 1 zh: 矩形半素数配对的幂次节省均方误差：至多 C·X^(−δ)·|B X|。
-- child 1 en: A power-saving mean error for the rectangle semiprime pairing: at most C*X^(-delta)*|B X|.
-- child 2 zh: Archimedean 衰减：C·X^(−δ) 最终不超过任意 ε。
-- child 2 en: Archimedean decay: C*X^(-delta) is eventually at most any epsilon.
theorem Conjectures.Cuts.Cut89330e3e04f61dfdf43570bd
    (h₁ : (by
      classical
      exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let box := fun (n u : ℕ) (a b : ℝ) => u.primeFactorsList.length=2 ∧ (n:ℝ)^a < (u.minFac:ℝ) ∧ (u.minFac:ℝ) ≤ (n:ℝ)^b; let w := fun a b : ℝ => Real.log ((b*(1-a))/(a*(1-b))); ∃ C δ : ℝ, 0 < δ ∧ 0 < C ∧ ∃ T₀ : ℕ, ∀ a b c d : ℝ, 1/3 ≤ a → a < b → b ≤ 1/2 → 1/3 ≤ c → c < d → d ≤ 1/2 → ∀ X : ℕ, T₀ ≤ X → let R := fun n : ℕ => ((I n).filter (fun u => u.Coprime n ∧ box n u a b ∧ box n (n-u) c d)).card; let K := (Real.exp Real.eulerMascheroniConstant/3)^2*w a b*w c d; (∑ n ∈ B X, |(R n:ℝ)/V n (Z₁ n)-K|) ≤ C*(X:ℝ)^(-δ)*((B X).card:ℝ)))
    (h₂ : ∀ (x1 x2 x3 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x2 → (0 : ℝ) < x3 → ∃ (x7 : ℕ), ∀ (x8 : ℕ), x7 ≤ x8 → x1 * ↑x8 ^ (-x2) ≤ x3)
    : (by
      classical
      exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let box := fun (n u : ℕ) (a b : ℝ) => u.primeFactorsList.length=2 ∧ (n:ℝ)^a < (u.minFac:ℝ) ∧ (u.minFac:ℝ) ≤ (n:ℝ)^b; let w := fun a b : ℝ => Real.log ((b*(1-a))/(a*(1-b))); ∀ a b c d : ℝ, 1/3 ≤ a → a < b → b ≤ 1/2 → 1/3 ≤ c → c < d → d ≤ 1/2 → ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ X ≥ T, let R := fun n : ℕ => ((I n).filter (fun u => u.Coprime n ∧ box n u a b ∧ box n (n-u) c d)).card; let K := (Real.exp Real.eulerMascheroniConstant/3)^2*w a b*w c d; (∑ n ∈ B X, |(R n:ℝ)/V n (Z₁ n)-K|) ≤ ε*((B X).card:ℝ)) := by
  dsimp only at h₁ ⊢
  intro a b c d ha hab hb hc hcd hd ε hε
  obtain ⟨C, δ, hδ, hC, T₀, hT⟩ := h₁
  obtain ⟨X₀, hX₀⟩ := h₂ C δ ε hC hδ hε
  refine ⟨max T₀ X₀, fun X hX => ?_⟩
  have h1 : T₀ ≤ X := le_trans (le_max_left T₀ X₀) hX
  have h2 : X₀ ≤ X := le_trans (le_max_right T₀ X₀) hX
  exact le_trans (hT a b c d ha hab hb hc hcd hd X h1) (mul_le_mul_of_nonneg_right (hX₀ X h2) (by positivity))
