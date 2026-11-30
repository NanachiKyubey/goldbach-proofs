import Mathlib
import Conjectures.TwinPrimes.WindowBridge
import Conjectures.TwinPrimes.DivisorBridge
import Conjectures.TwinPrimes.EnergyBridgeV2

-- child 1 zh: 误差项一致上界：存在正实数 C，使每个不小于 2 的 X 满足窗口内非孪生素数点的 von Mangoldt 质量和除以 X 不超过 C 倍对数立方除平方根。
-- child 1 en: Uniform error bound: some positive real C bounds the von Mangoldt mass of non twin-prime window points by C times log cubed over square root for every X at least 2.
-- child 2 zh: 质量下界：对任意实数 K 和起点 B，存在 X 大于 B，使同一短窗上的 von Mangoldt 乘积质量和除以 X 大于 K 倍误差尺度。
-- child 2 en: Mass lower bound: for every real K and start B there is X above B whose short-window von Mangoldt product mass divided by X exceeds K times the error scale.

theorem Conjectures.Cuts.Cutc4b9fe6c5db9f87a472601bd
    (h₁ : (let w := fun (X : ℕ) => (Finset.range (2*X+1)).filter (fun n => X < n ∧ 50*n < 51*X);
      let v := fun (n : ℕ) => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+2);
      let E := fun (X : ℕ) => ((w X).filter (fun n => ¬ (n.Prime ∧ (n+2).Prime))).sum v / (X : ℝ);
      let e := fun (X : ℕ) => Real.log (2+(X:ℝ))^3 / Real.sqrt X;
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → E X ≤ C * e X))
    (h₂ : (let w := fun (X : ℕ) => (Finset.range (2*X+1)).filter (fun n => X < n ∧ 50*n < 51*X);
      let v := fun (n : ℕ) => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+2);
      let M := fun (X : ℕ) => (w X).sum v / (X : ℝ);
      let e := fun (X : ℕ) => Real.log (2+(X:ℝ))^3 / Real.sqrt X;
      ∀ (K : ℝ) (B : ℕ), ∃ X : ℕ, B < X ∧ K * e X < M X)) :
    (∀ (x1 : ℕ), (20 : ℕ) < x1 → ∃ (x3 : ℕ), x1 < x3 ∧ Nat.Prime x3 ∧ Nat.Prime (x3 + (2 : ℕ))) := by
  intro x1 hx1
  exact Conjectures.TwinPrimes.WindowBridge h₁ h₂ x1
