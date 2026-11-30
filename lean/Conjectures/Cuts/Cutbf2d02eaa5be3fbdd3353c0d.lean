import Mathlib

/-!
Cut of L-goldbach-cut-3966b605fc7764281ed8e287 (fixed-105 arcs on the slice
10^18 < n <= 10^19 of D*: the real integral of S(a)^2 e(-n a) over the
complement of the arcs in [0, 1] is at least -(9/5) n).

Notation: S(a) is the sum of Lambda(k) e(k a) over k <= n, the arcs have
denominators q <= 105 and half-width 105/(q n), r(n) is the sum over k of
Lambda(k) Lambda(n - k), Major is the real integral over the arcs inside
[0, 1], and Model is the signed Moebius model of
L-goldbach-cut-ecc49321b47da9fbbe2a2b95.

Blocker addressed: the existing cuts of this floor only split the range of n.
They leave the statement as an integral over a complement, where nothing can
be estimated directly. The integral over the whole period is exactly the
weighted Goldbach count r(n), so the floor says r(n) >= Major - (9/5) n, and
Major already has an upper-bound task on this desk. What remains is a purely
arithmetic lower bound for r(n).

Three premises, none implying the parent alone:

* child 1 (exact identity, all n, no estimate): the complement integral equals
  r(n) minus Major. Orthogonality of the exponentials over one period, plus
  additivity of the integral over the arcs and their complement.
* child 2 (existing task): Major <= Model + (33/20) n on D*. Word for word the
  statement of L-goldbach-cut-ecc49321b47da9fbbe2a2b95.
* child 3 (arithmetic content): on the slice, r(n) >= Model - (3/20) n. Since
  Model is about the singular series truncated at q <= 105 times n, this is a
  quantitative Goldbach lower bound with a loss of at most 0.15 n.

Combination proved here:
complement = r(n) - Major >= r(n) - Model - (33/20) n >= -(3/20) n - (33/20) n
= -(9/5) n.

Child 3 is the honest form of the difficulty: it is a statement about
representations of n as a sum of two prime powers, with no integral left.
-/

-- child 1 zh: 精确恒等式（对一切 n）：[0,1] 内主弧之外的积分实部，等于加权哥德巴赫表示数 r(n) 减去主弧上的积分实部。
-- child 1 en: Exact identity (all n): the real integral over the complement of the arcs in [0, 1] equals the weighted Goldbach count r(n) minus the real integral over the arcs.
-- child 2 zh: 已有任务：D* 上主弧积分实部至多为莫比乌斯模型加 33n/20；与 L-goldbach-cut-ecc49321b47da9fbbe2a2b95 的命题逐字相同。
-- child 2 en: Existing task: on D* the real major-arc integral is at most the Moebius model plus 33n/20; word for word the statement of L-goldbach-cut-ecc49321b47da9fbbe2a2b95.
-- child 3 zh: 算术内容：在该段上 r(n) 至少为莫比乌斯模型减 3n/20（定量哥德巴赫下界，不再含积分）。
-- child 3 en: Arithmetic content: on the slice r(n) is at least the Moebius model minus 3n/20 (a quantitative Goldbach lower bound with no integral left).

theorem Conjectures.Cuts.Cutbf2d02eaa5be3fbdd3353c0d
    (h₁ : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (∫ (x10 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4, x2 x4 x10 ^ (2 : ℕ) * x1 (-↑x4 * x10)).re = (∑ y1 ∈ Finset.Icc (1 : ℕ) x4, ArithmeticFunction.vonMangoldt y1 * ArithmeticFunction.vonMangoldt (x4 - y1)) - (∫ (x10 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ x3 x4, x2 x4 x10 ^ (2 : ℕ) * x1 (-↑x4 * x10)).re))
    (h₂ : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ x6 ∈ Finset.range x5 with x6.Coprime x5, have x7 : ℝ := (105 : ℝ) / (↑x5 * ↑x4); (∫ (x8 : ℝ) in -x7..x7, (↑(ArithmeticFunction.moebius x5) / ↑x5.totient * ∑ x9 ∈ Finset.Icc (1 : ℕ) x4, x1 (↑x9 * x8)) ^ (2 : ℕ) * x1 (-↑x4 * (↑x6 / ↑x5 + x8))).re; ∀ (x5 : ℕ), (4000000000000000000 : ℕ) < x5 → (30 : ℕ) ∣ x5 → ↑x5 < Real.exp (Real.exp (19 / 5 : ℝ)) → (∫ (x9 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) ∩ x3 x5, x2 x5 x9 ^ (2 : ℕ) * x1 (-↑x5 * x9)).re ≤ x4 x5 + (33 / 20 : ℝ) * ↑x5))
    (h₃ : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x4 : ℕ → ℝ := fun (x4 : ℕ) => ∑ x5 ∈ Finset.Icc (1 : ℕ) (105 : ℕ), ∑ x6 ∈ Finset.range x5 with x6.Coprime x5, have x7 : ℝ := (105 : ℝ) / (↑x5 * ↑x4); (∫ (x8 : ℝ) in -x7..x7, (↑(ArithmeticFunction.moebius x5) / ↑x5.totient * ∑ x9 ∈ Finset.Icc (1 : ℕ) x4, x1 (↑x9 * x8)) ^ (2 : ℕ) * x1 (-↑x4 * (↑x6 / ↑x5 + x8))).re; ∀ (x5 : ℕ), (4000000000000000000 : ℕ) < x5 → (30 : ℕ) ∣ x5 → ↑x5 < Real.exp (Real.exp (19 / 5 : ℝ)) → x5 ≤ (10 : ℕ) ^ (19 : ℕ) → (10 : ℕ) ^ (18 : ℕ) < x5 → x4 x5 - (3 / 20 : ℝ) * ↑x5 ≤ ∑ y1 ∈ Finset.Icc (1 : ℕ) x5, ArithmeticFunction.vonMangoldt y1 * ArithmeticFunction.vonMangoldt (x5 - y1))) : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp (↑((2 : ℝ) * Real.pi * x1) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) x2, ↑(ArithmeticFunction.vonMangoldt x4) * x1 (↑x4 * x3); have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ) (x7 : ℤ), (1 : ℕ) ≤ x5 ∧ x5 ≤ (105 : ℕ) ∧ x6 < x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 / ↑x5 + ↑x7)| ≤ (105 : ℝ) / (↑x5 * ↑x3)}; ∀ (x4 : ℕ), (4000000000000000000 : ℕ) < x4 → (30 : ℕ) ∣ x4 → ↑x4 < Real.exp (Real.exp (19 / 5 : ℝ)) → x4 ≤ (10 : ℕ) ^ (19 : ℕ) → (10 : ℕ) ^ (18 : ℕ) < x4 → -(9 / 5 : ℝ) * ↑x4 ≤ (∫ (x10 : ℝ) in Set.Icc (0 : ℝ) (1 : ℝ) \ x3 x4, x2 x4 x10 ^ (2 : ℕ) * x1 (-↑x4 * x10)).re) := by
  dsimp only at h₁ h₂ h₃ ⊢
  intro n h1 h2 h3 h4 h5
  have a := h₁ n
  have b := h₂ n h1 h2 h3
  have c := h₃ n h1 h2 h3 h4 h5
  rw [a]
  linarith
