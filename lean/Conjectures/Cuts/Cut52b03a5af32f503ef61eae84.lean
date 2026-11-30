import Mathlib
import Conjectures.TwinPrimes.SiftedCorrelation
import Conjectures.TwinPrimes.CosinePlancherel
import Conjectures.TwinPrimes.ThetaErrorBudget
import Conjectures.TwinPrimes.WindowEndpointOverhang
import Conjectures.TwinPrimes.RoughWindowPrimeExtraction
import Conjectures.TwinPrimes.ShiftedCharacterJacobi
import Conjectures.TwinPrimes.PrimeWheelProgressionBudget
import Conjectures.TwinPrimes.WheelMarginalCounterexample

-- child 1 zh: 偶界情形。对每个偶数界 B，存在 X 大于 B，使指定差二测试的谱能量为正。
-- child 1 en: Even-bound case. For every even bound B there is X above B at which the spectral energy of the prescribed gap-two test is positive.
-- child 2 zh: 奇界情形。对每个奇数界 B，存在 X 大于 B，使同一谱能量为正。
-- child 2 en: Odd-bound case. For every odd bound B there is X above B at which the same spectral energy is positive.
-- 组合理由：两个前提按界 B 的奇偶划分，互斥且覆盖全部自然数，因此父题对每个界都成立。
-- Composition: the two premises split the bound by parity, are exclusive and cover every natural number, so the parent statement holds for every bound.

theorem Conjectures.Cuts.Cut52b03a5af32f503ef61eae84
    (h₁ : let w := fun (X : ℕ) => (Finset.range (2*X+1)).filter (fun n => X < n ∧ 50*n < 51*X); let N := fun (X : ℕ) => 2*X+5; let f := fun (X n : ℕ) => if n ∈ w X ∧ n.Prime then Real.log n else 0; let energy := fun (X : ℕ) => letI : NeZero (N X) := ⟨Nat.succ_ne_zero _⟩; ∑ k : ZMod (N X), (ZMod.stdAddChar (N:=N X) (2*k)).re * ‖ZMod.dft (fun j : ZMod (N X) => ((f X j.val:ℝ):ℂ)) k‖^2; ∀ B : ℕ, Even B → ∃ X : ℕ, B<X ∧ 0<energy X)
    (h₂ : let w := fun (X : ℕ) => (Finset.range (2*X+1)).filter (fun n => X < n ∧ 50*n < 51*X); let N := fun (X : ℕ) => 2*X+5; let f := fun (X n : ℕ) => if n ∈ w X ∧ n.Prime then Real.log n else 0; let energy := fun (X : ℕ) => letI : NeZero (N X) := ⟨Nat.succ_ne_zero _⟩; ∑ k : ZMod (N X), (ZMod.stdAddChar (N:=N X) (2*k)).re * ‖ZMod.dft (fun j : ZMod (N X) => ((f X j.val:ℝ):ℂ)) k‖^2; ∀ B : ℕ, Odd B → ∃ X : ℕ, B<X ∧ 0<energy X) :
    (let w := fun (X : ℕ) => (Finset.range (2*X+1)).filter (fun n => X < n ∧ 50*n < 51*X); let N := fun (X : ℕ) => 2*X+5; let f := fun (X n : ℕ) => if n ∈ w X ∧ n.Prime then Real.log n else 0; let energy := fun (X : ℕ) => letI : NeZero (N X) := ⟨Nat.succ_ne_zero _⟩; ∑ k : ZMod (N X), (ZMod.stdAddChar (N:=N X) (2*k)).re * ‖ZMod.dft (fun j : ZMod (N X) => ((f X j.val:ℝ):ℂ)) k‖^2; ∀ B : ℕ, ∃ X : ℕ, B<X ∧ 0<energy X) := by
  dsimp only at h₁ h₂ ⊢
  intro B
  rcases Nat.even_or_odd B with hB | hB
  · exact h₁ B hB
  · exact h₂ B hB
