import Mathlib

/-!
Cut of L-goldbach-cut-6ceeae9c4cdc2d772ab2396b (twelve-power Linnik route,
GRH: for every even N above the bridge threshold some degree d in 7..10 has
von Mangoldt weighted sum W greater than N/500).

Notation: W is the finite sum of the parent (binomial coefficients c_r, tuples
of exponents with Fejer-3 weights, and the weighted convolution of Lambda with
itself). S, G, I_d and h = 1/(8N) are as in L-goldbach-cut-6a8d082f4b2ef19ba4b06a38:
I_d(a) is the real part of S(a)^2 e(-N a) G(a)^(12-d) ((G(a) - 1/5)/(4/5))^d,
Full is its integral over [0, 1] and Central its integral over [-h, h].

Blocker addressed: the parent is stated as an arithmetic sum, while the two
analytic facts that bound it are stated as integrals and already exist as
separate tasks on this desk. Nothing connects the two forms. The missing link
is the orthogonality identity W = Full, which is exact and uses neither GRH
nor any estimate. Numerical check: W/N and Full/N agree to four digits at
(N, d) = (4000, 7), (4000, 10), (4002, 7), (6006, 10), with values 0.6115,
0.5902, 0.6177, 0.5771.

Three premises, none implying the parent alone:

* child 1 (exact identity, no GRH, all N and all d up to 12): W equals the
  integral of I_d over [0, 1].
  Expand ((G - 1/5)/(4/5))^d by the binomial theorem, expand S^2 G^(12-r) into
  exponentials, and integrate: only the terms with n_1 + n_2 + sum of powers
  equal to N survive.
* child 2 (centred arc, under GRH): Central >= N/17 for each d in 7..10. This
  is word for word child 3 of the cut of L-goldbach-cut-6a8d082f4b2ef19ba4b06a38.
* child 3 (off-centre part, under GRH): some d in 7..10 has
  Full - Central > -N/3000. This is word for word the statement of
  L-goldbach-cut-6a8d082f4b2ef19ba4b06a38 itself.

Combination proved here: W = Full = Central + (Full - Central)
> N/17 - N/3000 > N/500.

The parent asks for N/500 while the two integral facts give about N/17, so
the route has a factor of nearly thirty in hand at this step; the identity of
child 1 is what makes that visible.
-/

-- child 1 zh: 正交恒等式（无 GRH，对一切 N 与 d ≤ 12）：加权和 W 等于 I_d 在 [0,1] 上的积分（二项式展开后逐项积分，只有指数和为 N 的项留下）。
-- child 1 en: Orthogonality identity (no GRH, all N and all d <= 12): the weighted sum W equals the integral of I_d over [0, 1] (binomial expansion, then termwise integration keeps only the terms whose frequencies add up to N).
-- child 2 zh: 中心弧下界（GRH 下）：对 7 ≤ d ≤ 10，中心弧积分至少为 N/17；与 L-goldbach-cut-6a8d082f4b2ef19ba4b06a38 拆法的前提 3 逐字相同。
-- child 2 en: Centred-arc lower bound (under GRH): for 7 <= d <= 10 Central is at least N/17; word for word child 3 of the cut of L-goldbach-cut-6a8d082f4b2ef19ba4b06a38.
-- child 3 zh: 离心部分（GRH 下）：存在 7 ≤ d ≤ 10 使全圆积分减中心弧积分大于 −N/3000；与任务 L-goldbach-cut-6a8d082f4b2ef19ba4b06a38 的命题逐字相同。
-- child 3 en: Off-centre part (under GRH): some 7 <= d <= 10 has Full minus Central greater than -N/3000; word for word the statement of L-goldbach-cut-6a8d082f4b2ef19ba4b06a38.

theorem Conjectures.Cuts.Cut9bd75efb49b5a9fea944556f
    (h₁ : (∀ (x2 x5 : ℕ), x5 ≤ (12 : ℕ) →
        have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)); have x7 : ℝ := ↑(x6 - (2 : ℕ)); have x8 : ℕ → ℝ := fun (x8 : ℕ) => if x8 = (1 : ℕ) ∨ x8 = x6 then (1 / 3 : ℝ) else if x8 = (2 : ℕ) ∨ x8 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ); have x9 : ℕ → ℝ := fun (x9 : ℕ) => ArithmeticFunction.vonMangoldt x9; have x10 : ℕ → ℝ := fun (x10 : ℕ) => Real.sin (Real.pi * ↑x10 / ↑x2) ^ (2 : ℕ); have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.Ico (1 : ℕ) x11, x9 x12 * x9 (x11 - x12) * x10 x12 * x10 (x11 - x12); have x12 : ℕ → ℝ := fun (x12 : ℕ) => ↑(x5.choose x12) * (-1 / 5 : ℝ) ^ x12 / (4 / 5 : ℝ) ^ x5; have x13 : ℝ := ∑ x13 ∈ Finset.range (x5 + (1 : ℕ)), x12 x13 * ∑ x14 : Fin ((12 : ℕ) - x13) → Fin x6, (∏ x15 : Fin ((12 : ℕ) - x13), x8 (↑(x14 x15) + (1 : ℕ)) / x7) * if ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ)) < x2 then x11 (x2 - ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ))) else (0 : ℝ);
        have y8 : ℝ → ℂ := fun (y8 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑y8); have y9 : ℝ → ℂ := fun (y9 : ℝ) => ∑ y10 ∈ Finset.Icc (1 : ℕ) x2, ↑(x9 y10 * x10 y10) * y8 (↑y10 * y9); have y10 : ℝ → ℂ := fun (y10 : ℝ) => ∑ y11 : Fin x6, ↑(x8 (↑y11 + (1 : ℕ)) / x7) * y8 (↑((2 : ℕ) ^ (↑y11 + (1 : ℕ))) * y10);
        x13 = ∫ (y14 : ℝ) in (0 : ℝ)..(1 : ℝ), (y9 y14 ^ (2 : ℕ) * y8 (-(↑x2 * y14)) * (y10 y14 ^ ((12 : ℕ) - x5) * ((y10 y14 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x5)).re))
    (h₂ : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 →
        have x5 : ℕ → ℝ := fun (x5 : ℕ) => ArithmeticFunction.vonMangoldt x5 * Real.sin (Real.pi * ↑x5 / ↑x2) ^ (2 : ℕ); have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)); have x7 : ℕ → ℝ := fun (x7 : ℕ) => if x7 = (1 : ℕ) ∨ x7 = x6 then (1 / 3 : ℝ) else if x7 = (2 : ℕ) ∨ x7 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ); have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x8); have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 ∈ Finset.Icc (1 : ℕ) x2, ↑(x5 x10) * x8 (↑x10 * x9); have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 : Fin x6, ↑(x7 (↑x11 + (1 : ℕ)) / ↑(x6 - (2 : ℕ))) * x8 (↑((2 : ℕ) ^ (↑x11 + (1 : ℕ))) * x10); have x11 : ℕ → ℝ → ℝ := fun (x11 : ℕ) (x12 : ℝ) => (x9 x12 ^ (2 : ℕ) * x8 (-(↑x2 * x12)) * (x10 x12 ^ ((12 : ℕ) - x11) * ((x10 x12 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x11)).re; have x12 : ℝ := (1 : ℝ) / ((8 : ℝ) * ↑x2);
        ∀ (x13 : ℕ), (7 : ℕ) ≤ x13 → x13 ≤ (10 : ℕ) → ↑x2 / (17 : ℝ) ≤ ∫ (x14 : ℝ) in -x12..x12, x11 x13 x14))
    (h₃ : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         have x5 : ℕ → ℝ := fun (x5 : ℕ) => ArithmeticFunction.vonMangoldt x5 * Real.sin (Real.pi * ↑x5 / ↑x2) ^ (2 : ℕ);         have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));         have x7 : ℕ → ℝ := fun (x7 : ℕ) => if x7 = (1 : ℕ) ∨ x7 = x6 then (1 / 3 : ℝ) else if x7 = (2 : ℕ) ∨ x7 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);         have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x8);         have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 ∈ Finset.Icc (1 : ℕ) x2, ↑(x5 x10) * x8 (↑x10 * x9);         have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 : Fin x6, ↑(x7 (↑x11 + (1 : ℕ)) / ↑(x6 - (2 : ℕ))) * x8 (↑((2 : ℕ) ^ (↑x11 + (1 : ℕ))) * x10);         have x11 : ℕ → ℝ → ℝ := fun (x11 : ℕ) (x12 : ℝ) => (x9 x12 ^ (2 : ℕ) * x8 (-(↑x2 * x12)) * (x10 x12 ^ ((12 : ℕ) - x11) * ((x10 x12 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x11)).re;         have x12 : ℝ := (1 : ℝ) / ((8 : ℝ) * ↑x2);         ∃ (x13 : ℕ), (7 : ℕ) ≤ x13 ∧ x13 ≤ (10 : ℕ) ∧ -↑x2 / (3000 : ℝ) < (∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), x11 x13 x14) - ∫ (x14 : ℝ) in -x12..x12, x11 x13 x14)) : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         ∃ (x5 : ℕ),           (7 : ℕ) ≤ x5 ∧             x5 ≤ (10 : ℕ) ∧               have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));               have x7 : ℝ := ↑(x6 - (2 : ℕ));               have x8 : ℕ → ℝ := fun (x8 : ℕ) => if x8 = (1 : ℕ) ∨ x8 = x6 then (1 / 3 : ℝ) else if x8 = (2 : ℕ) ∨ x8 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);               have x9 : ℕ → ℝ := fun (x9 : ℕ) => ArithmeticFunction.vonMangoldt x9;               have x10 : ℕ → ℝ := fun (x10 : ℕ) => Real.sin (Real.pi * ↑x10 / ↑x2) ^ (2 : ℕ);               have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.Ico (1 : ℕ) x11, x9 x12 * x9 (x11 - x12) * x10 x12 * x10 (x11 - x12);               have x12 : ℕ → ℝ := fun (x12 : ℕ) => ↑(x5.choose x12) * (-1 / 5 : ℝ) ^ x12 / (4 / 5 : ℝ) ^ x5;               have x13 : ℝ := ∑ x13 ∈ Finset.range (x5 + (1 : ℕ)), x12 x13 * ∑ x14 : Fin ((12 : ℕ) - x13) → Fin x6, (∏ x15 : Fin ((12 : ℕ) - x13), x8 (↑(x14 x15) + (1 : ℕ)) / x7) * if ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ)) < x2 then x11 (x2 - ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ))) else (0 : ℝ);               ↑x2 / (500 : ℝ) < x13) := by
  intro grh N hN hev
  dsimp only at h₁ h₂ h₃ ⊢
  obtain ⟨d, h7, h10, hoff⟩ := h₃ grh N hN hev
  have cen := h₂ grh N hN hev d h7 h10
  have idn := h₁ N d (by omega)
  refine ⟨d, h7, h10, ?_⟩
  have hNpos : (0 : ℝ) ≤ (↑N : ℝ) := Nat.cast_nonneg N
  rw [idn]
  linarith
