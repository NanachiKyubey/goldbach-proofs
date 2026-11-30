import Mathlib

open Finset

/- child 1 zh: 短窗段：小于 2N 的偶数目标上，一素数加两个二的幂与一素数加三个二的幂的支撑集之和超过该剩余类规模的固定正比例。
   child 1 en: Short range: on even targets below 2N the supports of one prime plus two powers of two and one prime plus three powers of two sum to more than a fixed positive proportion of that class.
   child 2 zh: 长尾段：不小于 2N 的偶数目标上，同样的支撑集比例下界成立。
   child 2 en: Long tail: the same support proportion bound holds on even targets at least 2N.
   Source: the target range bisection follows the short window and long tail split used by the Linnik support route in goldbach-proofs (LinnikAsymmetricSupportSurplus and its window refinements). -/

theorem Conjectures.Cuts.Cut734caef07daf457922a1f4b9
    (hA : let x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : Fin (x2 + (1 : ℕ))) (x4 : Fin x1 → Fin (x2 + (1 : ℕ))), Nat.Prime (↑x3 : ℕ) ∧ x2 = (↑x3 : ℕ) + ∑ x5 : Fin x1, (2 : ℕ) ^ ((↑(x4 x5) : ℕ) + (1 : ℕ)); ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (N : ℕ), (1 : ℕ) ≤ N → ∀ (x4 : ℕ), N ≤ x4 → x4 < 2 * N → Even x4 → have x7 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);           ((1 : ℝ) + x2) * (↑{x8 ∈ x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) ≤ (↑{x8 ∈ Finset.filter (x1 (2 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) + (↑{x8 ∈ Finset.filter (x1 (3 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ))
    (hB : let x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : Fin (x2 + (1 : ℕ))) (x4 : Fin x1 → Fin (x2 + (1 : ℕ))), Nat.Prime (↑x3 : ℕ) ∧ x2 = (↑x3 : ℕ) + ∑ x5 : Fin x1, (2 : ℕ) ^ ((↑(x4 x5) : ℕ) + (1 : ℕ)); ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (N : ℕ), (1 : ℕ) ≤ N → ∀ (x4 : ℕ), 2 * N ≤ x4 → Even x4 → have x7 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);           ((1 : ℝ) + x2) * (↑{x8 ∈ x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) ≤ (↑{x8 ∈ Finset.filter (x1 (2 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) + (↑{x8 ∈ Finset.filter (x1 (3 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ)) :
    (let x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : Fin (x2 + (1 : ℕ))) (x4 : Fin x1 → Fin (x2 + (1 : ℕ))), Nat.Prime (↑x3 : ℕ) ∧ x2 = (↑x3 : ℕ) + ∑ x5 : Fin x1, (2 : ℕ) ^ ((↑(x4 x5) : ℕ) + (1 : ℕ)); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           have x7 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);           ((1 : ℝ) + x2) * (↑{x8 ∈ x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) ≤ (↑{x8 ∈ Finset.filter (x1 (2 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) + (↑{x8 ∈ Finset.filter (x1 (3 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ)) := by
  intro x1
  have hA' : ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (N : ℕ), (1 : ℕ) ≤ N → ∀ (x4 : ℕ), N ≤ x4 → x4 < 2 * N → Even x4 → have x7 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);           ((1 : ℝ) + x2) * (↑{x8 ∈ x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) ≤ (↑{x8 ∈ Finset.filter (x1 (2 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) + (↑{x8 ∈ Finset.filter (x1 (3 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) := by
    intro x2 hx2 N hN x4 hx4 hlt hev
    exact hA x2 hx2 N hN x4 hx4 hlt hev
  have hB' : ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∀ (N : ℕ), (1 : ℕ) ≤ N → ∀ (x4 : ℕ), 2 * N ≤ x4 → Even x4 → have x7 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);           ((1 : ℝ) + x2) * (↑{x8 ∈ x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) ≤ (↑{x8 ∈ Finset.filter (x1 (2 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) + (↑{x8 ∈ Finset.filter (x1 (3 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) := by
    intro x2 hx2 N hN x4 hx4 hev
    exact hB x2 hx2 N hN x4 hx4 hev
  refine ⟨1, ⟨by norm_num, ⟨1, ?_⟩⟩⟩
  intro x4 hx4 hx4even
  by_cases hlt : x4 < 2 * 1
  · exact hA' 1 (by norm_num) 1 (by norm_num) x4 hx4 hlt hx4even
  · have h2 : (2 : ℕ) ≤ x4 := by omega
    exact hB' 1 (by norm_num) 1 (by norm_num) x4 h2 hx4even
