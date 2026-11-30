import Mathlib

-- child 1 en: Express the real unit-interval minor-arc central prime-sum integral as twice the half-interval real integral via t to 1 - t reflection symmetry.
-- child 1 zh: 利用 t 到 1 - t 的反射对称性，将中心截断素数和在单位区间上的主弧补集积分实部化简为半区间积分实部的两倍。
-- child 2 en: Show that for every positive e and all sufficiently large dyadic scales 2^k, the half-interval [0, 1/2] minor-arc central prime-sum real integral is at least -e*2^k/2.
-- child 2 zh: 证明对任意正数 e 与充分大的二幂尺度 2^k，半区间 [0, 1/2] 上主弧补集中心截断素数和积分实部不低于 -e*2^k/2。

theorem Conjectures.Cuts.Cut24069a0aa4cc9941b86e29a7
    (h_refl : ∀ (n : ℕ), let w : ℕ → ℝ := fun k => if n ≤ (3 : ℕ) * k ∧ (3 : ℕ) * k ≤ (2 : ℕ) * n ∧ Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ); let phase : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I); let L : ℕ := Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ); let M : Set ℝ := {t : ℝ | ∃ (q a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ L ∧ a ≤ q ∧ a.Coprime q ∧ |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑L : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}; let F : ℝ → ℂ := fun t => (∑ k ∈ Finset.range (n + (1 : ℕ)), (↑(w k) : ℂ) * phase ((↑k : ℝ) * t)) ^ (2 : ℕ) * phase (-(↑n : ℝ) * t); (intervalIntegral (Mᶜ.indicator F) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re = (2 : ℝ) * (intervalIntegral (Mᶜ.indicator F) (0 : ℝ) (1 / 2 : ℝ) MeasureTheory.MeasureSpace.volume).re)
    (h_half : ∀ (ε : ℝ), (0 : ℝ) < ε → ∃ (K : ℕ), ∀ k ≥ K, let n : ℕ := (2 : ℕ) ^ k; let w : ℕ → ℝ := fun m => if n ≤ (3 : ℕ) * m ∧ (3 : ℕ) * m ≤ (2 : ℕ) * n ∧ Nat.Prime m then Real.log (↑m : ℝ) else (0 : ℝ); let phase : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I); let L : ℕ := Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ); let M : Set ℝ := {t : ℝ | ∃ (q a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ L ∧ a ≤ q ∧ a.Coprime q ∧ |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑L : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}; let F : ℝ → ℂ := fun t => (∑ m ∈ Finset.range (n + (1 : ℕ)), (↑(w m) : ℂ) * phase ((↑m : ℝ) * t)) ^ (2 : ℕ) * phase (-(↑n : ℝ) * t); -(ε * (↑n : ℝ) / (2 : ℝ)) ≤ (intervalIntegral (Mᶜ.indicator F) (0 : ℝ) (1 / 2 : ℝ) MeasureTheory.MeasureSpace.volume).re) :
    (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => if x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * x2 ∧ Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → Set ℝ := fun (x4 : ℕ) => {x5 : ℝ | ∃ (x6 : ℕ) (x7 : ℕ), (1 : ℕ) ≤ x6 ∧ x6 ≤ x3 x4 ∧ x7 ≤ x6 ∧ x7.Coprime x6 ∧ |x5 - ↑x7 / ↑x6| ≤ ↑(x3 x4) / (↑x6 * ↑x4)}; have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => (∑ x7 ∈ Finset.range (x5 + (1 : ℕ)), ↑(x2 x5 x7) * x1 (↑x7 * x6)) ^ (2 : ℕ) * x1 (-↑x5 * x6); ∀ (x6 : ℝ),   (0 : ℝ) < x6 →     ∃ (x8 : ℕ),       ∀ x9 ≥ x8,         have x11 : ℕ := (2 : ℕ) ^ x9;         -(x6 * ↑x11) ≤ (intervalIntegral ((x4 x11)ᶜ.indicator (x5 x11)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume).re) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨K, hK⟩ := h_half ε hε
  refine ⟨K, fun k hk => ?_⟩
  have hr := h_refl ((2 : ℕ) ^ k)
  have hh := hK k hk
  dsimp only at hr hh
  rw [hr]
  linarith
