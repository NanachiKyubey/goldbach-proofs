import Mathlib

-- child 1 en: Express the real unit-interval deep-minor diagonal prime-sum integral as twice the half-interval real integral via t to 1 - t reflection symmetry.
-- child 1 zh: 利用 t 到 1 - t 的反射对称性，将单位区间上的深次弧素数和对角积分实部化简为半区间积分实部的两倍。
-- child 2 en: Show that on the half-interval [0, 1/2] the deep-minor diagonal prime-sum real integral is bounded below by -(e/4)*n for all sufficiently large even n.
-- child 2 zh: 证明在半区间 [0, 1/2] 上，深次弧素数和对角积分实部对一切充分大的偶数 n 满足不低于 -(e/4)*n 的下界。

theorem Conjectures.Cuts.Cut319b939e0e08757837cf2212
    (h_refl : ∀ (n : ℕ), let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ); let phase : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I); let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.range (n + (1 : ℕ)), (↑(w k) : ℂ) * phase ((↑k : ℝ) * t); let B : ℕ := ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊; let M : Set ℝ := {t : ℝ | ∃ (q a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧ |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑((256 : ℕ) * B * Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}; (∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), Mᶜ.indicator (fun t => S t ^ (2 : ℕ) * phase (-(↑n : ℝ) * t)) t).re = (2 : ℝ) * (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), Mᶜ.indicator (fun t => S t ^ (2 : ℕ) * phase (-(↑n : ℝ) * t)) t).re)
    (h_half : ∀ (ε : ℝ), (0 : ℝ) < ε → ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n → Even n → let w : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (↑k : ℝ) else (0 : ℝ); let phase : ℝ → ℂ := fun x => Complex.exp ((↑((2 : ℝ) * Real.pi * x) : ℂ) * Complex.I); let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.range (n + (1 : ℕ)), (↑(w k) : ℂ) * phase ((↑k : ℝ) * t); let B : ℕ := ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊; let M : Set ℝ := {t : ℝ | ∃ (q a : ℕ), (1 : ℕ) ≤ q ∧ q ≤ B ∧ a ≤ q ∧ a.Coprime q ∧ |t - (↑a : ℝ) / (↑q : ℝ)| ≤ (↑((256 : ℕ) * B * Nat.log (2 : ℕ) (n + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑q : ℝ) * (↑n : ℝ))}; -(ε / (4 : ℝ)) * (↑n : ℝ) ≤ (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), Mᶜ.indicator (fun t => S t ^ (2 : ℕ) * phase (-(↑n : ℝ) * t)) t).re) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℝ → ℂ := fun (x2 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x2) : ℂ) * Complex.I); have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => ∑ x6 ∈ Finset.range (x3 + (1 : ℕ)), (↑(x4 x6) : ℂ) * x2 ((↑x6 : ℝ) * x5); have x4 : ℕ → ℕ := fun (x4 : ℕ) => Nat.log (2 : ℕ) (x4 + (2 : ℕ)) ^ (2 : ℕ); have x5 : ℕ → ℝ → ℂ := fun (x5 : ℕ) (x6 : ℝ) => x3 x5 x1 x6 ^ (2 : ℕ) * x2 (-(↑x5 : ℝ) * x6); have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊(↑x6 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => (256 : ℕ) * x6 x7 * x4 x7; have x8 : ℕ → Set ℝ := fun (x8 : ℕ) => {x9 : ℝ | ∃ (x10 : ℕ) (x11 : ℕ), (1 : ℕ) ≤ x10 ∧ x10 ≤ x6 x8 ∧ x11 ≤ x10 ∧ x11.Coprime x10 ∧ |x9 - (↑x11 : ℝ) / (↑x10 : ℝ)| ≤ (↑(x7 x8) : ℝ) / ((↑x10 : ℝ) * (↑x8 : ℝ))}; have x9 : ℕ → ℂ := fun (x9 : ℕ) => ∫ (x10 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x9)ᶜ.indicator (x5 x9) x10; have x10 : ℕ → ℕ → ℂ := fun (x10 x11 : ℕ) => ∫ (x12 : ℝ) in (0 : ℝ)..(1 : ℝ), (x8 x10)ᶜ.indicator (fun (x13 : ℝ) => x3 x10 x1 x13 ^ (2 : ℕ) * x2 (-(↑x11 : ℝ) * x13)) x12; ∀ (x11 : ℝ), (0 : ℝ) < x11 → ∃ (x13 : ℝ) (x14 : ℕ), (0 : ℝ) < x13 ∧ ∀ (x15 : ℕ), x14 ≤ x15 → Even x15 → -(x11 / (2 : ℝ)) * (↑x15 : ℝ) ≤ (x9 x15).re) := by
  classical
  dsimp only
  intro ε hε
  obtain ⟨N, hN⟩ := h_half ε hε
  refine ⟨(1 : ℝ), N, by norm_num, fun n hn heven => ?_⟩
  have hr := h_refl n
  have hh := hN n hn heven
  dsimp only at hr hh
  rw [hr]
  linarith
