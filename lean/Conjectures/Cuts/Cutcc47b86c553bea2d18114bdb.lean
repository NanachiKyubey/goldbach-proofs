import Mathlib

/-!
# Cut of `L-goldbach-cut-b12df3b123a2259a582bc35f`

The frozen statement asks: for every exponent `x4`, there is a small exponent `x5` in `(0, 1)` and a
threshold `x6` beyond which the count of the admissible shifts left over on the compressed interval
is at most `(x7 / x9)^(1 - x5)`.

The outer exponent is split by parity.  Every exponent is even or odd, and each parity carries its
own choice of `x5` and `x6`, so an estimate for the even exponents together with an estimate for the
odd exponents covers all exponents.  The two premises do not mention each other.

Note the shape that makes this work: `x5` is *inside* the existential, so each exponent gets its own
witness and the two halves can be dispatched one at a time.  Splitting the inner index instead would
not combine, because the two premises would be about different witnesses.

* `h₁` (even exponents): for every even exponent the estimate holds with some `x5` and `x6`.
* `h₂` (odd exponents): the same for every odd exponent.

Sources: the task statement and the plain statement of the task.  No outside proof modules are
imported; the assembly is a case split on the parity of the exponent.
-/

-- child 1 zh: 对每个偶指数，存在 x5 ∈ (0,1) 与阈值 x6，使得压缩区间上剩余可行移位的计数不超过 (x7/x9)^(1-x5)。
-- child 1 en: For every even exponent there is an x5 in (0,1) and a threshold x6 such that the count of admissible shifts left on the compressed interval is at most (x7/x9)^(1-x5).
-- child 2 zh: 同一下界对每个奇指数成立。
-- child 2 en: The same bound holds for every odd exponent.

theorem Conjectures.Cuts.Cutcc47b86c553bea2d18114bdb
    (h₁ : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → ℕ → ℕ → ℕ → Prop := fun (x2 x3 x4 x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x6 + (x3 + x4) / x2 ≤ x5 ∧ x1 (x2 * x6 + x3) ∧ x1 (x2 * (x5 - x6 - (x3 + x4) / x2) + x4)}.Nonempty; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => if x3 % (6 : ℕ) = (1 : ℕ) then ((10 : ℕ) - x4 % (6 : ℕ)) % (6 : ℕ) else (x4 % (6 : ℕ) + (2 : ℕ)) % (6 : ℕ); ∀ (x4 : ℕ), Even x4 →   ∃ (x5 : ℝ),     (0 : ℝ) < x5 ∧       x5 < (1 : ℝ) ∧         ∃ (x6 : ℕ),           ∀ x7 ≥ x6,             ∀ (x9 x10 x11 : ℕ),               (1 : ℕ) ≤ x9 →                 x9.Coprime (6 : ℕ) →                   (↑x9 : ℝ) ≤ Real.log (↑x7 : ℝ) ^ x4 →                     x10 < x9 →                       x11 < x9 →                         (x10 * (x10 + (2 : ℕ)) * x11 * (x11 + (2 : ℕ))).Coprime x9 →                           have x18 : ℕ := (x10 + x11) % x9;                           (↑{x19 ∈ Finset.Ico ((x7 - x18) ⌈/⌉ x9) (((2 : ℕ) * x7 + (1 : ℕ) - x18) ⌈/⌉ x9) | x19 % (6 : ℕ) = x3 x9 x18 ∧ ¬x2 x9 x10 x11 x19}.card : ℝ) ≤ ((↑x7 : ℝ) / (↑x9 : ℝ)) ^ ((1 : ℝ) - x5))
    (h₂ : let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → ℕ → ℕ → ℕ → Prop := fun (x2 x3 x4 x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x6 + (x3 + x4) / x2 ≤ x5 ∧ x1 (x2 * x6 + x3) ∧ x1 (x2 * (x5 - x6 - (x3 + x4) / x2) + x4)}.Nonempty; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => if x3 % (6 : ℕ) = (1 : ℕ) then ((10 : ℕ) - x4 % (6 : ℕ)) % (6 : ℕ) else (x4 % (6 : ℕ) + (2 : ℕ)) % (6 : ℕ); ∀ (x4 : ℕ), Odd x4 →   ∃ (x5 : ℝ),     (0 : ℝ) < x5 ∧       x5 < (1 : ℝ) ∧         ∃ (x6 : ℕ),           ∀ x7 ≥ x6,             ∀ (x9 x10 x11 : ℕ),               (1 : ℕ) ≤ x9 →                 x9.Coprime (6 : ℕ) →                   (↑x9 : ℝ) ≤ Real.log (↑x7 : ℝ) ^ x4 →                     x10 < x9 →                       x11 < x9 →                         (x10 * (x10 + (2 : ℕ)) * x11 * (x11 + (2 : ℕ))).Coprime x9 →                           have x18 : ℕ := (x10 + x11) % x9;                           (↑{x19 ∈ Finset.Ico ((x7 - x18) ⌈/⌉ x9) (((2 : ℕ) * x7 + (1 : ℕ) - x18) ⌈/⌉ x9) | x19 % (6 : ℕ) = x3 x9 x18 ∧ ¬x2 x9 x10 x11 x19}.card : ℝ) ≤ ((↑x7 : ℝ) / (↑x9 : ℝ)) ^ ((1 : ℝ) - x5)) :
    (let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); let x2 : ℕ → ℕ → ℕ → ℕ → Prop := fun (x2 x3 x4 x5 : ℕ) => {x6 ∈ Finset.range (x5 + (1 : ℕ)) | x6 + (x3 + x4) / x2 ≤ x5 ∧ x1 (x2 * x6 + x3) ∧ x1 (x2 * (x5 - x6 - (x3 + x4) / x2) + x4)}.Nonempty; have x3 : ℕ → ℕ → ℕ := fun (x3 x4 : ℕ) => if x3 % (6 : ℕ) = (1 : ℕ) then ((10 : ℕ) - x4 % (6 : ℕ)) % (6 : ℕ) else (x4 % (6 : ℕ) + (2 : ℕ)) % (6 : ℕ); ∀ (x4 : ℕ),   ∃ (x5 : ℝ),     (0 : ℝ) < x5 ∧       x5 < (1 : ℝ) ∧         ∃ (x6 : ℕ),           ∀ x7 ≥ x6,             ∀ (x9 x10 x11 : ℕ),               (1 : ℕ) ≤ x9 →                 x9.Coprime (6 : ℕ) →                   (↑x9 : ℝ) ≤ Real.log (↑x7 : ℝ) ^ x4 →                     x10 < x9 →                       x11 < x9 →                         (x10 * (x10 + (2 : ℕ)) * x11 * (x11 + (2 : ℕ))).Coprime x9 →                           have x18 : ℕ := (x10 + x11) % x9;                           (↑{x19 ∈ Finset.Ico ((x7 - x18) ⌈/⌉ x9) (((2 : ℕ) * x7 + (1 : ℕ) - x18) ⌈/⌉ x9) | x19 % (6 : ℕ) = x3 x9 x18 ∧ ¬x2 x9 x10 x11 x19}.card : ℝ) ≤ ((↑x7 : ℝ) / (↑x9 : ℝ)) ^ ((1 : ℝ) - x5)) := by
  intro x1 x2 x3
  intro x4
  rcases Nat.even_or_odd x4 with hev | hodd
  · obtain ⟨x5, hx5pos, hx5lt, x6, hx6⟩ := h₁ x4 hev
    exact ⟨x5, hx5pos, hx5lt, x6, hx6⟩
  · obtain ⟨x5, hx5pos, hx5lt, x6, hx6⟩ := h₂ x4 hodd
    exact ⟨x5, hx5pos, hx5lt, x6, hx6⟩
