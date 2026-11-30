import Mathlib

/-!
Cut of L-goldbach-cut-10b86040b7f5796cc8c8e536 (twelve-power Linnik route,
GRH weighted lower bound U < W on the tail L >= 140, where
L = floor(log_2(101 N / 800))).

Notation of the parent: W is the signed weighted count of representations
N = p + q + twelve powers of two, with weights log p log q on primes, the
sin^2 window and the Fejer-3 weights; U is the unsplittable bound, a sum over
r = 1..d of |c_r| bad(12 - r) N (log N)^2 / (L - 2)^(12 - r).

Blocker addressed: the parent compares two quantities that are both written
with prime weights, while the analytic lower bound available on this desk is
for the von Mangoldt weights: L-goldbach-cut-6ceeae9c4cdc2d772ab2396b says
that under GRH some d in 7..10 has the von Mangoldt weighted sum above N/500.
Two elementary facts are missing between that statement and the parent, and
neither needs GRH or the circle method.

Three premises, none implying the parent alone:

* child 1 (the analytic input, existing task): under GRH some d in 7..10 has
  the von Mangoldt weighted sum above N/500. Word for word the statement of
  L-goldbach-cut-6ceeae9c4cdc2d772ab2396b.
* child 2 (prime powers, no GRH): for each d in 7..10 the von Mangoldt
  weighted sum exceeds the prime weighted sum by at most N/1000. The two
  differ only through proper prime powers; each convolution changes by at
  most about 3 sqrt(N) (log N)^2 and the coefficients have total mass below
  70, so the true difference is of order sqrt(N) (log N)^2.
* child 3 (unsplittable bound on the tail, no GRH, no primes): for L >= 140
  and each d in 7..10, U <= N/1000. With bad(2..11) = 13, 35, 70, 117, 159,
  148, 101, 46, 11, 1 and log N <= (L + 4) log 2, U/N is at most 1.6 * 10^(-5)
  at L = 140 and decreases with L.

Combination proved here: with the d of child 1,
W >= (von Mangoldt sum) - N/1000 > N/500 - N/1000 = N/1000 >= U.

The route notes say that the prime-power difference must be absorbed in the
lower-bound task; child 2 is that absorption, isolated.
-/

-- child 1 zh: 解析输入（已有任务）：GRH 下存在 7 ≤ d ≤ 10 使冯·曼戈尔特加权和大于 N/500；与 L-goldbach-cut-6ceeae9c4cdc2d772ab2396b 的命题逐字相同。
-- child 1 en: Analytic input (existing task): under GRH some 7 <= d <= 10 has the von Mangoldt weighted sum above N/500; word for word the statement of L-goldbach-cut-6ceeae9c4cdc2d772ab2396b.
-- child 2 zh: 素数幂修正（无 GRH）：对 7 ≤ d ≤ 10，冯·曼戈尔特加权和至多比素数加权和大 N/1000（实际差约为 √N·(log N)² 量级）。
-- child 2 en: Prime-power correction (no GRH): for 7 <= d <= 10 the von Mangoldt weighted sum exceeds the prime weighted sum by at most N/1000 (the true difference is of order sqrt(N) (log N)^2).
-- child 3 zh: 尾段上的不可拆分界（无 GRH、不涉及素数）：L ≥ 140 且 7 ≤ d ≤ 10 时 U ≤ N/1000（实际不超过约 1.6×10⁻⁵·N）。
-- child 3 en: Unsplittable bound on the tail (no GRH, no primes): for L >= 140 and 7 <= d <= 10, U <= N/1000 (in fact at most about 1.6 * 10^(-5) N).

theorem Conjectures.Cuts.Cut38cc3a009f2a8cc700398494
    (h₁ : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 → ∃ (x5 : ℕ), (7 : ℕ) ≤ x5 ∧ x5 ≤ (10 : ℕ) ∧ have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)); have x7 : ℝ := ↑(x6 - (2 : ℕ)); have x8 : ℕ → ℝ := fun (x8 : ℕ) => if x8 = (1 : ℕ) ∨ x8 = x6 then (1 / 3 : ℝ) else if x8 = (2 : ℕ) ∨ x8 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ); have x9 : ℕ → ℝ := fun (x9 : ℕ) => ArithmeticFunction.vonMangoldt x9; have x10 : ℕ → ℝ := fun (x10 : ℕ) => Real.sin (Real.pi * ↑x10 / ↑x2) ^ (2 : ℕ); have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.Ico (1 : ℕ) x11, x9 x12 * x9 (x11 - x12) * x10 x12 * x10 (x11 - x12); have x12 : ℕ → ℝ := fun (x12 : ℕ) => ↑(x5.choose x12) * (-1 / 5 : ℝ) ^ x12 / (4 / 5 : ℝ) ^ x5; have x13 : ℝ := ∑ x13 ∈ Finset.range (x5 + (1 : ℕ)), x12 x13 * ∑ x14 : Fin ((12 : ℕ) - x13) → Fin x6, (∏ x15 : Fin ((12 : ℕ) - x13), x8 (↑(x14 x15) + (1 : ℕ)) / x7) * if ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ)) < x2 then x11 (x2 - ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ))) else (0 : ℝ); ↑x2 / (500 : ℝ) < x13))
    (h₂ : (∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 → ∀ (x6 : ℕ), (7 : ℕ) ≤ x6 → x6 ≤ (10 : ℕ) → have x7 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)); have x8 : ℝ := ↑(x7 - (2 : ℕ)); have x9 : ℕ → ℝ := fun (x9 : ℕ) => if x9 = (1 : ℕ) ∨ x9 = x7 then (1 / 3 : ℝ) else if x9 = (2 : ℕ) ∨ x9 + (1 : ℕ) = x7 then (2 / 3 : ℝ) else (1 : ℝ); have x11 : ℕ → ℝ := fun (x11 : ℕ) => Real.sin (Real.pi * ↑x11 / ↑x2) ^ (2 : ℕ); have y12 : (ℕ → ℝ) → ℕ → ℝ := fun (y10 : ℕ → ℝ) (x12 : ℕ) => ∑ x13 ∈ Finset.Ico (1 : ℕ) x12, y10 x13 * y10 (x12 - x13) * x11 x13 * x11 (x12 - x13); have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑(x6.choose x13) * (-1 / 5 : ℝ) ^ x13 / (4 / 5 : ℝ) ^ x6; have y14 : (ℕ → ℝ) → ℝ := fun (y10 : ℕ → ℝ) => ∑ x14 ∈ Finset.range (x6 + (1 : ℕ)), x13 x14 * ∑ x15 : Fin ((12 : ℕ) - x14) → Fin x7, (∏ x16 : Fin ((12 : ℕ) - x14), x9 (↑(x15 x16) + (1 : ℕ)) / x8) * if ∑ x16 : Fin ((12 : ℕ) - x14), (2 : ℕ) ^ (↑(x15 x16) + (1 : ℕ)) < x2 then y12 y10 (x2 - ∑ x16 : Fin ((12 : ℕ) - x14), (2 : ℕ) ^ (↑(x15 x16) + (1 : ℕ))) else (0 : ℝ); y14 (fun (y10 : ℕ) => ArithmeticFunction.vonMangoldt y10) - y14 (fun (y10 : ℕ) => if Nat.Prime y10 then Real.log ↑y10 else (0 : ℝ)) ≤ ↑x2 / (1000 : ℝ)))
    (h₃ : (∀ (x2 : ℕ), ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 → Even x2 → (140 : ℕ) ≤ Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)) → ∀ (x6 : ℕ), (7 : ℕ) ≤ x6 → x6 ≤ (10 : ℕ) → have x7 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)); have x8 : ℝ := ↑(x7 - (2 : ℕ)); have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑(x6.choose x13) * (-1 / 5 : ℝ) ^ x13 / (4 / 5 : ℝ) ^ x6; have x15 : ℕ → ℕ := fun (x15 : ℕ) => ∑ x16 : Fin x15 → Fin (4 : ℕ), if ∑ x17 : Fin x15, (2 : ℕ) ^ (↑(x16 x17) + (1 : ℕ)) < (24 : ℕ) then (1 : ℕ) else (0 : ℕ); have x16 : ℝ := ∑ x16 ∈ Finset.Icc (1 : ℕ) x6, |x13 x16| * ↑(x15 ((12 : ℕ) - x16)) * ↑x2 * Real.log ↑x2 ^ (2 : ℕ) / x8 ^ ((12 : ℕ) - x16); x16 ≤ ↑x2 / (1000 : ℝ))) : ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         (140 : ℕ) ≤ Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ)) →           ∃ (x6 : ℕ),             (7 : ℕ) ≤ x6 ∧               x6 ≤ (10 : ℕ) ∧                 have x7 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));                 have x8 : ℝ := ↑(x7 - (2 : ℕ));                 have x9 : ℕ → ℝ := fun (x9 : ℕ) => if x9 = (1 : ℕ) ∨ x9 = x7 then (1 / 3 : ℝ) else if x9 = (2 : ℕ) ∨ x9 + (1 : ℕ) = x7 then (2 / 3 : ℝ) else (1 : ℝ);                 have x10 : ℕ → ℝ := fun (x10 : ℕ) => if Nat.Prime x10 then Real.log ↑x10 else (0 : ℝ);                 have x11 : ℕ → ℝ := fun (x11 : ℕ) => Real.sin (Real.pi * ↑x11 / ↑x2) ^ (2 : ℕ);                 have x12 : ℕ → ℝ := fun (x12 : ℕ) => ∑ x13 ∈ Finset.Ico (1 : ℕ) x12, x10 x13 * x10 (x12 - x13) * x11 x13 * x11 (x12 - x13);                 have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑(x6.choose x13) * (-1 / 5 : ℝ) ^ x13 / (4 / 5 : ℝ) ^ x6;                 have x14 : ℝ := ∑ x14 ∈ Finset.range (x6 + (1 : ℕ)), x13 x14 * ∑ x15 : Fin ((12 : ℕ) - x14) → Fin x7, (∏ x16 : Fin ((12 : ℕ) - x14), x9 (↑(x15 x16) + (1 : ℕ)) / x8) * if ∑ x16 : Fin ((12 : ℕ) - x14), (2 : ℕ) ^ (↑(x15 x16) + (1 : ℕ)) < x2 then x12 (x2 - ∑ x16 : Fin ((12 : ℕ) - x14), (2 : ℕ) ^ (↑(x15 x16) + (1 : ℕ))) else (0 : ℝ);                 have x15 : ℕ → ℕ := fun (x15 : ℕ) => ∑ x16 : Fin x15 → Fin (4 : ℕ), if ∑ x17 : Fin x15, (2 : ℕ) ^ (↑(x16 x17) + (1 : ℕ)) < (24 : ℕ) then (1 : ℕ) else (0 : ℕ);                 have x16 : ℝ := ∑ x16 ∈ Finset.Icc (1 : ℕ) x6, |x13 x16| * ↑(x15 ((12 : ℕ) - x16)) * ↑x2 * Real.log ↑x2 ^ (2 : ℕ) / x8 ^ ((12 : ℕ) - x16);                 x16 < x14) := by
  intro grh N hN hev hK
  dsimp only at h₁ h₂ h₃ ⊢
  obtain ⟨d, h7, h10, hW⟩ := h₁ grh N hN hev
  have t := h₂ N hN hev d h7 h10
  have u := h₃ N hN hev hK d h7 h10
  refine ⟨d, h7, h10, ?_⟩
  linarith
