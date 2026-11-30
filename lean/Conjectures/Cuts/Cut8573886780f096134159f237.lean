import Mathlib

-- child 1 zh: 小分母段 D ≤ X^(3/16) 上，平移 Mangoldt 均方以常数 1 满足目标界。
-- child 1 en: On the small-denominator range D at most X to the 3/16, the shifted Mangoldt mean square meets the target bound with constant 1.
-- child 2 zh: 大分母段 D ≥ X^(3/16) 上，同一固定常数下目标界成立。
-- child 2 en: On the large-denominator range D at least X to the 3/16, the same fixed constant gives the target bound.

theorem Conjectures.Cuts.Cut8573886780f096134159f237
    (h1 : let S := fun (w : ℝ → ℝ) (X t : ℝ) => ∑ n ∈ Finset.range (⌊X⌋₊+1), (((ArithmeticFunction.vonMangoldt n : ℝ)*w ((n : ℝ)/X) : ℝ) : ℂ)*Complex.exp (((2*Real.pi*(n : ℝ)*t : ℝ) : ℂ)*Complex.I); ∀ w : ℝ → ℝ, ContDiff ℝ ⊤ w → Function.support w ⊆ Set.Icc 0 1 → ∀ ε : ℝ, 0 < ε → ∀ X D x : ℝ, 2 ≤ X → 1 ≤ D → D ≤ X → x ∈ Set.Icc 0 1 → ∀ q : ℕ, 0 < q → ∀ a : ℤ, Nat.Coprime a.natAbs q → |x-(a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2 → (D : ℝ) ≤ (X : ℝ)^(3/16 : ℝ) → (∑ d ∈ Finset.Icc ⌈D⌉₊ ⌊2*D⌋₊, ∑ b ∈ Finset.range d, ‖S w X (x+(b : ℝ)/(d : ℝ))‖^2) ≤ (1:ℝ)*X^(2+ε)*(D/(q : ℝ)+(q : ℝ)*D/X+D^2/X^(3/8 : ℝ)))
    (h2 : let S := fun (w : ℝ → ℝ) (X t : ℝ) => ∑ n ∈ Finset.range (⌊X⌋₊+1), (((ArithmeticFunction.vonMangoldt n : ℝ)*w ((n : ℝ)/X) : ℝ) : ℂ)*Complex.exp (((2*Real.pi*(n : ℝ)*t : ℝ) : ℂ)*Complex.I); ∀ w : ℝ → ℝ, ContDiff ℝ ⊤ w → Function.support w ⊆ Set.Icc 0 1 → ∀ ε : ℝ, 0 < ε → ∀ X D x : ℝ, 2 ≤ X → 1 ≤ D → D ≤ X → x ∈ Set.Icc 0 1 → ∀ q : ℕ, 0 < q → ∀ a : ℤ, Nat.Coprime a.natAbs q → |x-(a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2 → (X : ℝ)^(3/16 : ℝ) ≤ (D : ℝ) → (∑ d ∈ Finset.Icc ⌈D⌉₊ ⌊2*D⌋₊, ∑ b ∈ Finset.range d, ‖S w X (x+(b : ℝ)/(d : ℝ))‖^2) ≤ (1:ℝ)*X^(2+ε)*(D/(q : ℝ)+(q : ℝ)*D/X+D^2/X^(3/8 : ℝ))) :
    (let S := fun (w : ℝ → ℝ) (X t : ℝ) => ∑ n ∈ Finset.range (⌊X⌋₊+1), (((ArithmeticFunction.vonMangoldt n : ℝ)*w ((n : ℝ)/X) : ℝ) : ℂ)*Complex.exp (((2*Real.pi*(n : ℝ)*t : ℝ) : ℂ)*Complex.I); ∀ w : ℝ → ℝ, ContDiff ℝ ⊤ w → Function.support w ⊆ Set.Icc 0 1 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X D x : ℝ, 2 ≤ X → 1 ≤ D → D ≤ X → x ∈ Set.Icc 0 1 → ∀ q : ℕ, 0 < q → ∀ a : ℤ, Nat.Coprime a.natAbs q → |x-(a : ℝ)/(q : ℝ)| ≤ 1/(q : ℝ)^2 → (∑ d ∈ Finset.Icc ⌈D⌉₊ ⌊2*D⌋₊, ∑ b ∈ Finset.range d, ‖S w X (x+(b : ℝ)/(d : ℝ))‖^2) ≤ C*X^(2+ε)*(D/(q : ℝ)+(q : ℝ)*D/X+D^2/X^(3/8 : ℝ))) := by
  intro S w hw hsupp ε hε
  refine ⟨(1:ℝ), by norm_num, ?_⟩
  intro X D x hX hD hDX hx q hq a hcop hclose
  rcases le_total ((D : ℝ)) ((X : ℝ)^(3/16 : ℝ)) with hcase | hcase
  · exact h1 w hw hsupp ε hε X D x hX hD hDX hx q hq a hcop hclose hcase
  · exact h2 w hw hsupp ε hε X D x hX hD hDX hx q hq a hcop hclose hcase
