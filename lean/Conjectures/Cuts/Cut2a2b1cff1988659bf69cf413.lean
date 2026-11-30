import Mathlib

-- child 1 en: Express the real part of the major-arc Fourier coefficient of the squared smoothed prime sum as twice the half-interval [0, 1/2] real integral via t to 1 - t reflection symmetry.
-- child 1 zh: 利用 t 到 1 - t 的反射对称性，将平滑素数和平方在优弧上的傅里叶系数实部化简为半区间 [0, 1/2] 积分实部的两倍。
-- child 2 en: Establish a positive linear lower bound on the half-interval [0, 1/2] real major-arc integral for all even targets in each upper dyadic block.
-- child 2 zh: 对任意容许指数，证明上二进区间内一切偶数靶点在半区间 [0, 1/2] 上的优弧积分实部具有一致正常数线性下界。

theorem Conjectures.Cuts.Cut2a2b1cff1988659bf69cf413
    (h_refl : ∀ (α : ℝ) (n : ℕ) (m : ℤ), let S : ℝ → ℂ := fun t => ∑ p ∈ Finset.range (n + (1 : ℕ)) with Nat.Prime p, (↑(Real.log (↑p : ℝ) * (((16 : ℝ) * ((↑p : ℝ) / (↑n : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑p : ℝ) / (↑n : ℝ))).smoothTransition)) : ℂ) * (fourier (↑p : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); let M : Set ℝ := {t : ℝ | ∃ (q : ℕ) (a : ℤ), (1 : ℕ) ≤ q ∧ (↑q : ℝ) ≤ (↑n : ℝ) ^ α ∧ a.natAbs.Coprime q ∧ t ∈ Set.Icc ((↑a : ℝ) / (↑q : ℝ) - (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ))) ((↑a : ℝ) / (↑q : ℝ) + (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ)))}; (fourierCoeffOn zero_lt_one (M.indicator fun t => S t ^ (2 : ℕ)) m).re = (2 : ℝ) * (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), M.indicator (fun t => (fourier (-m) : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) * S t ^ (2 : ℕ)) t).re)
    (h_half : ∀ (α : ℝ), (4 / 9 : ℝ) < α → α < (9 / 20 : ℝ) → ∃ (c : ℝ), (0 : ℝ) < c ∧ ∃ (N : ℕ), ∀ X ≥ N, ∀ m ∈ Finset.Ioc (X / (2 : ℕ)) X, Even m → let S : ℝ → ℂ := fun t => ∑ p ∈ Finset.range (X + (1 : ℕ)) with Nat.Prime p, (↑(Real.log (↑p : ℝ) * (((16 : ℝ) * ((↑p : ℝ) / (↑X : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑p : ℝ) / (↑X : ℝ))).smoothTransition)) : ℂ) * (fourier (↑p : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); let M : Set ℝ := {t : ℝ | ∃ (q : ℕ) (a : ℤ), (1 : ℕ) ≤ q ∧ (↑q : ℝ) ≤ (↑X : ℝ) ^ α ∧ a.natAbs.Coprime q ∧ t ∈ Set.Icc ((↑a : ℝ) / (↑q : ℝ) - (↑X : ℝ) ^ α / ((↑q : ℝ) * (↑X : ℝ))) ((↑a : ℝ) / (↑q : ℝ) + (↑X : ℝ) ^ α / ((↑q : ℝ) * (↑X : ℝ)))}; c * (↑X : ℝ) ≤ (∫ (t : ℝ) in (0 : ℝ)..(1 / 2 : ℝ), M.indicator (fun t => (fourier (-(↑m : ℤ)) : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) * S t ^ (2 : ℕ)) t).re) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (↑(Real.log (↑x3 : ℝ) * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∀ (x3 : ℝ), (4 / 9 : ℝ) < x3 → x3 < (9 / 20 : ℝ) → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∃ (x7 : ℕ), ∀ x8 ≥ x7, ∀ x10 ∈ Finset.Ioc (x8 / (2 : ℕ)) x8, Even x10 → x6 * (↑x8 : ℝ) ≤ (fourierCoeffOn zero_lt_one ((x2 x3 x8).indicator fun (x13 : ℝ) => x1 x8 x13 ^ (2 : ℕ)) (↑x10 : ℤ)).re) := by
  classical
  dsimp only
  intro α hα1 hα2
  obtain ⟨c, hc, N, hN⟩ := h_half α hα1 hα2
  refine ⟨(2 : ℝ) * c, by positivity, N, fun X hX m hm heven => ?_⟩
  have hM_eq : (⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑X : ℝ) ^ α ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑X : ℝ) ^ α / ((↑x4 : ℝ) * (↑X : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑X : ℝ) ^ α / ((↑x4 : ℝ) * (↑X : ℝ))) else ∅) =
      {t : ℝ | ∃ (q : ℕ) (a : ℤ), (1 : ℕ) ≤ q ∧ (↑q : ℝ) ≤ (↑X : ℝ) ^ α ∧ a.natAbs.Coprime q ∧ t ∈ Set.Icc ((↑a : ℝ) / (↑q : ℝ) - (↑X : ℝ) ^ α / ((↑q : ℝ) * (↑X : ℝ))) ((↑a : ℝ) / (↑q : ℝ) + (↑X : ℝ) ^ α / ((↑q : ℝ) * (↑X : ℝ)))} := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, a, ht⟩
      split_ifs at ht with h
      · exact ⟨q, a, h.1, h.2.1, h.2.2, ht⟩
      · cases ht
    · rintro ⟨q, a, h1, h2, h3, ht⟩
      refine ⟨q, a, ?_⟩
      rw [if_pos ⟨h1, h2, h3⟩]
      exact ht
  have hr := h_refl α X (↑m : ℤ)
  have hh := hN X hX m hm heven
  dsimp only at hr hh
  rw [hM_eq, hr]
  linarith
