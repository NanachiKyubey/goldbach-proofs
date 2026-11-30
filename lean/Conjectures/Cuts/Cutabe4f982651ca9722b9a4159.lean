import Mathlib

-- child 1 en: Express the real unit-interval diagonal prime-sum integral on the square-root arcs minus wide arcs as twice the half-interval real integral via t to 1 - t reflection symmetry.
-- child 1 zh: 利用 t 到 1 - t 的反射对称性，将平方根弧减去宽优弧上的单位区间素数和对角积分实部化简为半区间积分实部的两倍。
-- child 2 en: Prove a one-sided -e*n/2 lower bound on the half-interval [0, 1/2] real diagonal integral over the square-root arcs outside the original wide arcs.
-- child 2 zh: 证明在半区间 [0, 1/2] 上，平方根弧减去原宽优弧上的素数和对角积分实部对一切充分大的偶数 n 满足不低于 -e*n/2 的单侧下界。

theorem Conjectures.Cuts.Cutabe4f982651ca9722b9a4159
    (h_refl : ∀ (n : ℕ), let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ); let phase : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I); let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.range (n + (1 : ℕ)), (↑(w k) : ℂ) * phase ((↑k : ℝ) * t); let M : ℕ → Set ℝ := fun B => {t : ℝ | ∃ (q a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧ |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑((256 : ℕ) * B * Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}; let M6 : Set ℝ := M ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊; let M7 : Set ℝ := M ⌊√(↑n : ℝ) / (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊; (∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), (M7 \ M6).indicator (fun t => S t ^ (2 : ℕ) * phase (-(↑n : ℝ) * t)) t).re = (2 : ℝ) * (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), (M7 \ M6).indicator (fun t => S t ^ (2 : ℕ) * phase (-(↑n : ℝ) * t)) t).re)
    (h_half : ∀ (ε : ℝ), (0 : ℝ) < ε → ∃ (N : ℕ), ∀ n ≥ N, Even n → let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ); let phase : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I); let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.range (n + (1 : ℕ)), (↑(w k) : ℂ) * phase ((↑k : ℝ) * t); let M : ℕ → Set ℝ := fun B => {t : ℝ | ∃ (q a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧ |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑((256 : ℕ) * B * Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}; let M6 : Set ℝ := M ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊; let M7 : Set ℝ := M ⌊√(↑n : ℝ) / (↑(Nat.log (2 : ℕ) (n + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊; -(ε * (↑n : ℝ) / (2 : ℝ)) ≤ (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), (M7 \ M6).indicator (fun t => S t ^ (2 : ℕ) * phase (-(↑n : ℝ) * t)) t).re) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℝ) => ∑ x5 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x1 x5) : ℂ) * x2 ((↑x5 : ℝ) * x4); have x4 : ℕ → ℕ → ℝ → ℂ := fun (x4 x5 : ℕ) (x6 : ℝ) => x3 x4 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x5 : ℕ → ℕ → Set ℝ := fun (x5 x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x5 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑((256 : ℕ) * x5 * Nat.log (2 : ℕ) (x6 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => x5 ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊ x6; have x7 : ℕ → Set ℝ := fun (x7 : ℕ) => x5 ⌊√(↑x7 : ℝ) / (↑(Nat.log (2 : ℕ) (x7 + (2 : ℕ))) : ℝ) ^ (4 : ℕ)⌋₊ x7; have x8 : Set ℝ → ℕ → ℕ → ℂ := fun (x8 : Set ℝ) (x9 x10 : ℕ) => ∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), x8.indicator (x4 x9 x10) x11; ∀ (x9 : ℝ), (0 : ℝ) < x9 → ∃ (x11 : ℕ), ∀ x12 ≥ x11, Even x12 → -(x9 * (↑x12 : ℝ)) ≤ (x8 (x7 x12 \ x6 x12) x12 x12).re) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨N, hN⟩ := h_half ε hε
  refine ⟨N, fun n hn heven => ?_⟩
  have hr := h_refl n
  have hh := hN n hn heven
  dsimp only at hr hh
  rw [hr]
  linarith
