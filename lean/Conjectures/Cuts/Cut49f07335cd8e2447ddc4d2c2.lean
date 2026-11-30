import Mathlib

open Filter

-- child 1 zh: 在原有狄利克雷近似下，存在约分有理数 r，满足 B ≤ 2 den(r)、B den(r) ≤ 3N 和 N|x-r| ≤ 1。
-- child 1 en: Given the original Dirichlet approximation, find a reduced rational r with B at most twice its denominator, B times its denominator at most 3N, and N times the phase error at most one.
-- child 2 zh: 对任意复权重，若 y 处的所有前缀和范数至多为 M，且 N|x-y| ≤ 1，则 x 处长度 N 的和范数至多为 8M。
-- child 2 en: For arbitrary complex weights, bounds M on all prefixes at y transfer to a bound 8M at x whenever N times the phase difference is at most one.
-- child 3 zh: 只在精确有理频率 r 上，将所有长度 m ≤ N 的冯·曼戈尔特和控制在 N^ε 乘以 N/√den(r)+√(N den(r)) 之内。
-- child 3 en: At exact rational frequencies r, bound the Mangoldt sums of all lengths up to N by N to epsilon times the sum of N over the square root of the denominator and the square root of N times the denominator.

theorem Conjectures.Cuts.Cut49f07335cd8e2447ddc4d2c2
    (h₁ : ∀ (N q : ℕ) (a : ℤ) (x : ℝ), 2 ≤ N → 0 < q → q ^ 2 ≤ N → a.natAbs.Coprime q →
      |x - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * Real.sqrt N) →
      let B := max (q : ℝ) ((q : ℝ) * N * |x - (a : ℝ) / q|)
      ∃ r : ℚ, B ≤ 2 * r.den ∧ B * r.den ≤ 3 * N ∧ (N : ℝ) * |x - (r : ℝ)| ≤ 1)
    (h₂ : ∀ (w : ℕ → ℂ) (N : ℕ) (x y M : ℝ), 0 ≤ M → (N : ℝ) * |x - y| ≤ 1 →
      (∀ m ≤ N, ‖∑ j ∈ Finset.range m, w j * Complex.exp (((2 * Real.pi * (j : ℝ) * y : ℝ) : ℂ) * Complex.I)‖ ≤ M) →
      ‖∑ j ∈ Finset.range N, w j * Complex.exp (((2 * Real.pi * (j : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ ≤ 8 * M)
    (h₃ : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ r : ℚ, ∀ m ≤ N,
      ‖∑ j ∈ Finset.range m, ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (j : ℝ) * (r : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
        (N : ℝ) ^ ε * ((N : ℝ) / Real.sqrt r.den + Real.sqrt ((N : ℝ) * r.den))) :
    (let S := fun (N : ℕ) (x : ℝ) => ∑ m ∈ Finset.range N, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Complex.exp (((2*Real.pi*(m : ℝ)*x : ℝ) : ℂ)*Complex.I); ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N q : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a : ℤ, ∀ x : ℝ, 0 < q → q^2 ≤ N → Nat.Coprime a.natAbs q → let e := |x - (a : ℝ)/(q : ℝ)|; e ≤ 1/((q : ℝ)*Real.sqrt (N : ℝ)) → let B := max (q : ℝ) ((q : ℝ)*(N : ℝ)*e); ‖S N x‖ ≤ (N : ℝ)^η * (N : ℝ)/Real.sqrt B) := by
  dsimp only
  intro η hη
  have hh : 0 < η / 2 := by linarith
  obtain ⟨K, hK⟩ := h₃ _ hh
  obtain ⟨L, hL⟩ := tendsto_atTop_atTop.mp
    ((tendsto_rpow_atTop hh).comp tendsto_natCast_atTop_atTop) 32
  refine ⟨max K L, ?_⟩
  intro N q hN hN2 a x hq hq2 hcop he
  let B := max (q : ℝ) ((q : ℝ) * N * |x - (a : ℝ) / q|)
  obtain ⟨r, hlo, hhi, hnear⟩ := h₁ N q a x hN2 hq hq2 hcop he
  change B ≤ 2 * (r.den : ℝ) at hlo
  change B * (r.den : ℝ) ≤ 3 * (N : ℝ) at hhi
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hB : 0 < B := lt_of_lt_of_le (by exact_mod_cast hq) (le_max_left ..)
  have hdroot := Real.sqrt_pos.mpr hd
  have hBroot := Real.sqrt_pos.mpr hB
  have hrat := h₂ (fun j => ((ArithmeticFunction.vonMangoldt j : ℝ) : ℂ)) N x r
    ((N : ℝ) ^ (η / 2) * ((N : ℝ) / Real.sqrt r.den + Real.sqrt ((N : ℝ) * r.den)))
    (by positivity) hnear (hK N (by omega) hN2 r)
  have hroot : Real.sqrt B ≤ 2 * Real.sqrt r.den := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hB.le, Real.sq_sqrt hd.le]
    nlinarith
  have hleft : ((N : ℝ) / Real.sqrt r.den) * Real.sqrt B ≤ 2 * N := by
    calc
      _ ≤ ((N : ℝ) / Real.sqrt r.den) * (2 * Real.sqrt r.den) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = _ := by field_simp
  have hright : Real.sqrt ((N : ℝ) * r.den) * Real.sqrt B ≤ 2 * N := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hB.le, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hhi hn.le, sq_nonneg (N : ℝ)]
  have h32 : (32 : ℝ) ≤ (N : ℝ) ^ (η / 2) := hL N (by omega)
  have hscale : (N : ℝ) ^ η = (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) := by
    rw [← Real.rpow_add hn, add_halves]
  apply (le_div_iff₀ hBroot).mpr
  calc
    _ ≤ (8 * ((N : ℝ) ^ (η / 2) * ((N : ℝ) / Real.sqrt r.den +
        Real.sqrt ((N : ℝ) * r.den)))) * Real.sqrt B := mul_le_mul_of_nonneg_right hrat hBroot.le
    _ = (N : ℝ) ^ (η / 2) * (8 * (((N : ℝ) / Real.sqrt r.den) * Real.sqrt B +
        Real.sqrt ((N : ℝ) * r.den) * Real.sqrt B)) := by ring
    _ ≤ (N : ℝ) ^ (η / 2) * (32 * N) :=
      mul_le_mul_of_nonneg_left (by linarith only [hleft, hright]) (by positivity)
    _ ≤ _ := by rw [hscale, mul_assoc]; gcongr
