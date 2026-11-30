import Mathlib

/-!
Cut of L-goldbach-cut-6a8d082f4b2ef19ba4b06a38 (twelve-power Linnik route,
GRH: for every even N above the bridge threshold some degree d in 7..10 has
full integral minus centred-arc integral greater than -N/3000).

Notation of the parent: S(a) is the exponential sum of Lambda(n) sin^2(pi n/N)
over n up to N, G(a) the Fejer-3 weighted sum over 2^1..2^L divided by L - 2,
I_d(a) the real part of S(a)^2 e(-N a) G(a)^(12-d) ((G(a) - 1/5)/(4/5))^d, and
h = 1/(8N). Full is the integral of I_d over [0, 1], Central over [-h, h].

Blocker addressed: the parent hides a second major arc. Because every
frequency of G is an even integer, G(1/2 + b) = G(b); because N is even,
e(-N(1/2 + b)) = e(-N b); and S(1/2 + b) = -S(b) up to the powers of two.
So the arc at 1/2 repeats the centred arc, and the budget -N/3000 of the
parent is in fact a budget of about -N/17 for the region that is genuinely
away from both arcs. Read as it stands, the parent looks 180 times tighter
than it is. Numerical check at N = 4000, 4002, 6006 and d = 7, 10: Central/N
is 0.0618, the half arc at 1/2 gives 0.0308 N, and the remaining half-circle
integral is between 0.22 N and 0.25 N.

Four premises, none implying the parent alone:

* child 1 (exact identity, no primes, no GRH): Full - Central equals twice
  the integral of I_d over [h, 1/2 - h] plus twice the integral over
  [1/2 - h, 1/2]. Inputs: period 1, and I_d(-a) = I_d(a) since all
  coefficients are real.
* child 2 (elementary transfer, no GRH): the integral of I_d over
  [1/2 - h, 1/2] is at least half of Central minus N/24000. The defect comes
  only from the terms n = 2^k of S and is O(1), against N/24000 > 10^17.
* child 3 (centred arc, prime number theorem strength): under GRH,
  Central >= N/17 for each d in 7..10. The limiting constant is the integral
  of s(b)^2 e(-b) over |b| <= 1/8 with s the transform of sin^2(pi u) on
  [0, 1], numerically 0.06208, against 1/17 = 0.05882.
* child 4 (the real minor-arc content): under GRH some d in 7..10 has the
  integral of I_d over [h, 1/2 - h] greater than -(N/34 + N/12000).

Combination proved here: Full - Central = 2 J1 + 2 J2 with
2 J2 >= Central - N/12000 >= N/17 - N/12000 and 2 J1 > -N/17 - N/6000, so
Full - Central > -N/4000 > -N/3000.

Children 1 to 3 are meant to be closed without any circle-method machinery;
child 4 keeps the difficulty but with its true budget visible.
-/

-- child 1 zh: 恒等式（无素数、无 GRH）：全圆积分减中心弧积分，等于 [h, 1/2−h] 与 [1/2−h, 1/2] 上两段积分之和的两倍（周期性与共轭对称）。
-- child 1 en: Identity (no primes, no GRH): Full minus Central equals twice the sum of the integrals of I_d over [h, 1/2 - h] and over [1/2 - h, 1/2] (periodicity and conjugate symmetry).
-- child 2 zh: 半弧转移（初等、无 GRH）：[1/2−h, 1/2] 上的积分至少为中心弧积分的一半减 N/24000；偏差只来自 n 为二的幂的项。
-- child 2 en: Half-arc transfer (elementary, no GRH): the integral of I_d over [1/2 - h, 1/2] is at least half of Central minus N/24000; the defect comes only from the powers of two.
-- child 3 zh: 中心弧下界（GRH 下，素数定理强度）：对 7 ≤ d ≤ 10，中心弧积分至少为 N/17（极限常数约 0.0621）。
-- child 3 en: Centred-arc lower bound (under GRH, prime number theorem strength): for 7 <= d <= 10 Central is at least N/17 (limiting constant about 0.0621).
-- child 4 zh: 真正的小弧内容（GRH 下）：存在 7 ≤ d ≤ 10，使 [h, 1/2−h] 上的积分大于 −(N/34 + N/12000)。
-- child 4 en: The genuine minor-arc content (under GRH): some 7 <= d <= 10 has the integral of I_d over [h, 1/2 - h] greater than -(N/34 + N/12000).

theorem Conjectures.Cuts.Cutab4be3907c805832d7466f94
    (h₁ : (∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 →
        have x5 : ℕ → ℝ := fun (x5 : ℕ) => ArithmeticFunction.vonMangoldt x5 * Real.sin (Real.pi * ↑x5 / ↑x2) ^ (2 : ℕ); have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)); have x7 : ℕ → ℝ := fun (x7 : ℕ) => if x7 = (1 : ℕ) ∨ x7 = x6 then (1 / 3 : ℝ) else if x7 = (2 : ℕ) ∨ x7 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ); have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x8); have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 ∈ Finset.Icc (1 : ℕ) x2, ↑(x5 x10) * x8 (↑x10 * x9); have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 : Fin x6, ↑(x7 (↑x11 + (1 : ℕ)) / ↑(x6 - (2 : ℕ))) * x8 (↑((2 : ℕ) ^ (↑x11 + (1 : ℕ))) * x10); have x11 : ℕ → ℝ → ℝ := fun (x11 : ℕ) (x12 : ℝ) => (x9 x12 ^ (2 : ℕ) * x8 (-(↑x2 * x12)) * (x10 x12 ^ ((12 : ℕ) - x11) * ((x10 x12 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x11)).re; have x12 : ℝ := (1 : ℝ) / ((8 : ℝ) * ↑x2);
        ∀ (x13 : ℕ), (7 : ℕ) ≤ x13 → x13 ≤ (10 : ℕ) → (∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), x11 x13 x14) - (∫ (x14 : ℝ) in -x12..x12, x11 x13 x14) = (2 : ℝ) * ((∫ (x14 : ℝ) in x12..((1 / 2 : ℝ) - x12), x11 x13 x14) + ∫ (x14 : ℝ) in ((1 / 2 : ℝ) - x12)..(1 / 2 : ℝ), x11 x13 x14)))
    (h₂ : (∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 →
        have x5 : ℕ → ℝ := fun (x5 : ℕ) => ArithmeticFunction.vonMangoldt x5 * Real.sin (Real.pi * ↑x5 / ↑x2) ^ (2 : ℕ); have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)); have x7 : ℕ → ℝ := fun (x7 : ℕ) => if x7 = (1 : ℕ) ∨ x7 = x6 then (1 / 3 : ℝ) else if x7 = (2 : ℕ) ∨ x7 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ); have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x8); have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 ∈ Finset.Icc (1 : ℕ) x2, ↑(x5 x10) * x8 (↑x10 * x9); have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 : Fin x6, ↑(x7 (↑x11 + (1 : ℕ)) / ↑(x6 - (2 : ℕ))) * x8 (↑((2 : ℕ) ^ (↑x11 + (1 : ℕ))) * x10); have x11 : ℕ → ℝ → ℝ := fun (x11 : ℕ) (x12 : ℝ) => (x9 x12 ^ (2 : ℕ) * x8 (-(↑x2 * x12)) * (x10 x12 ^ ((12 : ℕ) - x11) * ((x10 x12 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x11)).re; have x12 : ℝ := (1 : ℝ) / ((8 : ℝ) * ↑x2);
        ∀ (x13 : ℕ), (7 : ℕ) ≤ x13 → x13 ≤ (10 : ℕ) → (1 / 2 : ℝ) * (∫ (x14 : ℝ) in -x12..x12, x11 x13 x14) - ↑x2 / (24000 : ℝ) ≤ ∫ (x14 : ℝ) in ((1 / 2 : ℝ) - x12)..(1 / 2 : ℝ), x11 x13 x14))
    (h₃ : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 →
        have x5 : ℕ → ℝ := fun (x5 : ℕ) => ArithmeticFunction.vonMangoldt x5 * Real.sin (Real.pi * ↑x5 / ↑x2) ^ (2 : ℕ); have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)); have x7 : ℕ → ℝ := fun (x7 : ℕ) => if x7 = (1 : ℕ) ∨ x7 = x6 then (1 / 3 : ℝ) else if x7 = (2 : ℕ) ∨ x7 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ); have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x8); have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 ∈ Finset.Icc (1 : ℕ) x2, ↑(x5 x10) * x8 (↑x10 * x9); have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 : Fin x6, ↑(x7 (↑x11 + (1 : ℕ)) / ↑(x6 - (2 : ℕ))) * x8 (↑((2 : ℕ) ^ (↑x11 + (1 : ℕ))) * x10); have x11 : ℕ → ℝ → ℝ := fun (x11 : ℕ) (x12 : ℝ) => (x9 x12 ^ (2 : ℕ) * x8 (-(↑x2 * x12)) * (x10 x12 ^ ((12 : ℕ) - x11) * ((x10 x12 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x11)).re; have x12 : ℝ := (1 : ℝ) / ((8 : ℝ) * ↑x2);
        ∀ (x13 : ℕ), (7 : ℕ) ≤ x13 → x13 ≤ (10 : ℕ) → ↑x2 / (17 : ℝ) ≤ ∫ (x14 : ℝ) in -x12..x12, x11 x13 x14))
    (h₄ : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 →
        have x5 : ℕ → ℝ := fun (x5 : ℕ) => ArithmeticFunction.vonMangoldt x5 * Real.sin (Real.pi * ↑x5 / ↑x2) ^ (2 : ℕ); have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)); have x7 : ℕ → ℝ := fun (x7 : ℕ) => if x7 = (1 : ℕ) ∨ x7 = x6 then (1 / 3 : ℝ) else if x7 = (2 : ℕ) ∨ x7 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ); have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x8); have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 ∈ Finset.Icc (1 : ℕ) x2, ↑(x5 x10) * x8 (↑x10 * x9); have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 : Fin x6, ↑(x7 (↑x11 + (1 : ℕ)) / ↑(x6 - (2 : ℕ))) * x8 (↑((2 : ℕ) ^ (↑x11 + (1 : ℕ))) * x10); have x11 : ℕ → ℝ → ℝ := fun (x11 : ℕ) (x12 : ℝ) => (x9 x12 ^ (2 : ℕ) * x8 (-(↑x2 * x12)) * (x10 x12 ^ ((12 : ℕ) - x11) * ((x10 x12 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x11)).re; have x12 : ℝ := (1 : ℝ) / ((8 : ℝ) * ↑x2);
        ∃ (x13 : ℕ), (7 : ℕ) ≤ x13 ∧ x13 ≤ (10 : ℕ) ∧ -(↑x2 / (34 : ℝ) + ↑x2 / (12000 : ℝ)) < ∫ (x14 : ℝ) in x12..((1 / 2 : ℝ) - x12), x11 x13 x14)) : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         have x5 : ℕ → ℝ := fun (x5 : ℕ) => ArithmeticFunction.vonMangoldt x5 * Real.sin (Real.pi * ↑x5 / ↑x2) ^ (2 : ℕ);         have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));         have x7 : ℕ → ℝ := fun (x7 : ℕ) => if x7 = (1 : ℕ) ∨ x7 = x6 then (1 / 3 : ℝ) else if x7 = (2 : ℕ) ∨ x7 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);         have x8 : ℝ → ℂ := fun (x8 : ℝ) => Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * ↑x8);         have x9 : ℝ → ℂ := fun (x9 : ℝ) => ∑ x10 ∈ Finset.Icc (1 : ℕ) x2, ↑(x5 x10) * x8 (↑x10 * x9);         have x10 : ℝ → ℂ := fun (x10 : ℝ) => ∑ x11 : Fin x6, ↑(x7 (↑x11 + (1 : ℕ)) / ↑(x6 - (2 : ℕ))) * x8 (↑((2 : ℕ) ^ (↑x11 + (1 : ℕ))) * x10);         have x11 : ℕ → ℝ → ℝ := fun (x11 : ℕ) (x12 : ℝ) => (x9 x12 ^ (2 : ℕ) * x8 (-(↑x2 * x12)) * (x10 x12 ^ ((12 : ℕ) - x11) * ((x10 x12 - (1 / 5 : ℂ)) / (4 / 5 : ℂ)) ^ x11)).re;         have x12 : ℝ := (1 : ℝ) / ((8 : ℝ) * ↑x2);         ∃ (x13 : ℕ), (7 : ℕ) ≤ x13 ∧ x13 ≤ (10 : ℕ) ∧ -↑x2 / (3000 : ℝ) < (∫ (x14 : ℝ) in (0 : ℝ)..(1 : ℝ), x11 x13 x14) - ∫ (x14 : ℝ) in -x12..x12, x11 x13 x14) := by
  intro grh N hN hev
  dsimp only at h₁ h₂ h₃ h₄ ⊢
  obtain ⟨d, h7, h10, hD⟩ := h₄ grh N hN hev
  have a := h₁ N hN hev d h7 h10
  have b := h₂ N hN hev d h7 h10
  have c := h₃ grh N hN hev d h7 h10
  refine ⟨d, h7, h10, ?_⟩
  have hNpos : (0 : ℝ) ≤ (↑N : ℝ) := Nat.cast_nonneg N
  rw [a]
  linarith
