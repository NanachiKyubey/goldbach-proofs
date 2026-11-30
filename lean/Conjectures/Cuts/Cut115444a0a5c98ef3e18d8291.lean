import Mathlib

-- child 1 en: Rewrite the minor-arc fourth-moment integral of the smoothed prime Fourier polynomial on [0, 1] using a pure set comprehension and t to 1 - t reflection symmetry as twice the half-interval [0, 1/2] integral.
-- child 1 zh: 将平滑素数傅里叶多项式在优弧补集上的 [0, 1] 四阶矩积分化为纯集合描述，并利用 t 到 1 - t 的反射对称性化简为半区间 [0, 1/2] 积分的两倍。
-- child 2 en: Show that for some admissible exponent in (4/9, 9/20) the half-interval [0, 1/2] minor-arc fourth moment of the smoothed prime Fourier polynomial is bounded by C * X^(5/2) * log(X)^100.
-- child 2 zh: 证明存在区间 (4/9, 9/20) 内的容许分母指数，使得平滑素数傅里叶多项式在半区间 [0, 1/2] 优弧补集上的四阶矩不超过 C * X^(5/2) * log(X)^100。

theorem Conjectures.Cuts.Cut115444a0a5c98ef3e18d8291
    (h_refl : ∀ (α : ℝ) (n : ℕ), let S : ℝ → ℂ := fun t => ∑ p ∈ Finset.range (n + (1 : ℕ)) with Nat.Prime p, (↑(Real.log (↑p : ℝ) * (((16 : ℝ) * ((↑p : ℝ) / (↑n : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑p : ℝ) / (↑n : ℝ))).smoothTransition)) : ℂ) * (fourier (↑p : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); let M : Set ℝ := {t : ℝ | ∃ (q : ℕ) (a : ℤ), (1 : ℕ) ≤ q ∧ (↑q : ℝ) ≤ (↑n : ℝ) ^ α ∧ a.natAbs.Coprime q ∧ t ∈ Set.Icc ((↑a : ℝ) / (↑q : ℝ) - (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ))) ((↑a : ℝ) / (↑q : ℝ) + (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ)))}; intervalIntegral (Mᶜ.indicator fun t => ‖S t‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume = (2 : ℝ) * intervalIntegral (Mᶜ.indicator fun t => ‖S t‖ ^ (4 : ℕ)) (0 : ℝ) (1 / 2 : ℝ) MeasureTheory.MeasureSpace.volume)
    (h_half : ∃ (α : ℝ), (4 / 9 : ℝ) < α ∧ α < (9 / 20 : ℝ) ∧ ∃ (C : ℝ), (0 : ℝ) < C ∧ ∃ (N : ℕ), ∀ n ≥ N, let S : ℝ → ℂ := fun t => ∑ p ∈ Finset.range (n + (1 : ℕ)) with Nat.Prime p, (↑(Real.log (↑p : ℝ) * (((16 : ℝ) * ((↑p : ℝ) / (↑n : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑p : ℝ) / (↑n : ℝ))).smoothTransition)) : ℂ) * (fourier (↑p : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑t : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); let M : Set ℝ := {t : ℝ | ∃ (q : ℕ) (a : ℤ), (1 : ℕ) ≤ q ∧ (↑q : ℝ) ≤ (↑n : ℝ) ^ α ∧ a.natAbs.Coprime q ∧ t ∈ Set.Icc ((↑a : ℝ) / (↑q : ℝ) - (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ))) ((↑a : ℝ) / (↑q : ℝ) + (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ)))}; intervalIntegral (Mᶜ.indicator fun t => ‖S t‖ ^ (4 : ℕ)) (0 : ℝ) (1 / 2 : ℝ) MeasureTheory.MeasureSpace.volume ≤ C * (↑n : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑n : ℝ) ^ (100 : ℕ)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range (x1 + (1 : ℕ)) with Nat.Prime x3, (↑(Real.log (↑x3 : ℝ) * (((16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ)) - (1 : ℝ)).smoothTransition * ((15 : ℝ) - (16 : ℝ) * ((↑x3 : ℝ) / (↑x1 : ℝ))).smoothTransition)) : ℂ) * (fourier (↑x3 : ℤ) : AddCircle (1 : ℝ) → ℂ) (↑x2 : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)); have x2 : ℝ → ℕ → Set ℝ := fun (x2 : ℝ) (x3 : ℕ) => ⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑x3 : ℝ) ^ x2 ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑x3 : ℝ) ^ x2 / ((↑x4 : ℝ) * (↑x3 : ℝ))) else ∅; ∃ (x3 : ℝ), (4 / 9 : ℝ) < x3 ∧ x3 < (9 / 20 : ℝ) ∧ ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ x6 ≥ x5, intervalIntegral ((x2 x3 x6)ᶜ.indicator fun (x8 : ℝ) => ‖x1 x6 x8‖ ^ (4 : ℕ)) (0 : ℝ) (1 : ℝ) MeasureTheory.MeasureSpace.volume ≤ x4 * (↑x6 : ℝ) ^ (5 / 2 : ℝ) * Real.log (↑x6 : ℝ) ^ (100 : ℕ)) := by
  classical
  dsimp only
  obtain ⟨α, hα1, hα2, C, hC, N, hN⟩ := h_half
  refine ⟨α, hα1, hα2, (2 : ℝ) * C, by positivity, N, fun n hn => ?_⟩
  have hM_eq : (⋃ (x4 : ℕ), ⋃ (x5 : ℤ), if (1 : ℕ) ≤ x4 ∧ (↑x4 : ℝ) ≤ (↑n : ℝ) ^ α ∧ x5.natAbs.Coprime x4 then Set.Icc ((↑x5 : ℝ) / (↑x4 : ℝ) - (↑n : ℝ) ^ α / ((↑x4 : ℝ) * (↑n : ℝ))) ((↑x5 : ℝ) / (↑x4 : ℝ) + (↑n : ℝ) ^ α / ((↑x4 : ℝ) * (↑n : ℝ))) else ∅) =
      {t : ℝ | ∃ (q : ℕ) (a : ℤ), (1 : ℕ) ≤ q ∧ (↑q : ℝ) ≤ (↑n : ℝ) ^ α ∧ a.natAbs.Coprime q ∧ t ∈ Set.Icc ((↑a : ℝ) / (↑q : ℝ) - (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ))) ((↑a : ℝ) / (↑q : ℝ) + (↑n : ℝ) ^ α / ((↑q : ℝ) * (↑n : ℝ)))} := by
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
  have hr := h_refl α n
  have hh := hN n hn
  dsimp only at hr hh
  rw [hM_eq, hr]
  linarith
