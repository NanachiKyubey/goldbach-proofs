import Mathlib

namespace Conjectures.Cuts.Task8827a011205cf13b4a981c5b_aux

/-- Directional symmetrization of one tile: given a unit frame `(a, b)`, produce a unit frame
`(a', b')` which spans the same axis-parallel unit square (so the `inside` predicate is unchanged),
whose cosine component dominates the sine component, and with the same `|a| + |b|`.
Adapted from the accepted `Conjectures.Cuts.Task0e351905d434608b1bb68038`. -/
lemma frame (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ a' b' : ℝ, a' ^ 2 + b' ^ 2 = 1 ∧ a' ≥ |b'| ∧ |a'| + |b'| = |a| + |b| ∧
      ∀ p q : ℝ, (|a' * p + b' * q| < (1/2 : ℝ) ∧ |-b' * p + a' * q| < (1/2 : ℝ)) ↔
        (|a * p + b * q| < (1/2 : ℝ) ∧ |-b * p + a * q| < (1/2 : ℝ)) := by
  by_cases h1 : |b| ≤ |a|
  · by_cases h2 : 0 ≤ a
    · refine ⟨a, b, hab, ?_, rfl, ?_⟩
      · rw [abs_of_nonneg h2] at h1; exact h1
      · intro p q; rfl
    · refine ⟨-a, -b, ?_, ?_, ?_, ?_⟩
      · linear_combination hab
      · rw [abs_neg]
        have h3 : |a| = -a := abs_of_neg (by linarith)
        rw [← h3]; exact h1
      · rw [abs_neg, abs_neg]
      · intro p q
        have e1 : -a * p + -b * q = -(a * p + b * q) := by ring
        have e2 : -(-b) * p + -a * q = -(-b * p + a * q) := by ring
        rw [e1, e2, abs_neg, abs_neg]
  · have h1' : |a| < |b| := by linarith
    by_cases h2 : 0 ≤ b
    · refine ⟨b, -a, ?_, ?_, ?_, ?_⟩
      · linear_combination hab
      · rw [abs_neg]; rw [abs_of_nonneg h2] at h1'; exact le_of_lt h1'
      · rw [abs_neg]; ring
      · intro p q
        have e1 : b * p + -a * q = -(-b * p + a * q) := by ring
        have e2 : -(-a) * p + b * q = a * p + b * q := by ring
        rw [e1, e2, abs_neg]
        constructor <;> rintro ⟨u, v⟩ <;> exact ⟨v, u⟩
    · refine ⟨-b, a, ?_, ?_, ?_, ?_⟩
      · linear_combination hab
      · have h3 : |b| = -b := abs_of_neg (by linarith)
        rw [← h3]; exact le_of_lt h1'
      · rw [abs_neg]; ring
      · intro p q
        have e2 : -a * p + -b * q = -(a * p + b * q) := by ring
        rw [e2, abs_neg]
        constructor <;> rintro ⟨u, v⟩ <;> exact ⟨v, u⟩

end Conjectures.Cuts.Task8827a011205cf13b4a981c5b_aux

theorem Conjectures.Cuts.Task8827a011205cf13b4a981c5b :
    (∃ (x1 : Fin (17 : ℕ) → ℝ) (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ), (x1 (0 : Fin (17 : ℕ)) ≤ x2 (0 : Fin (17 : ℕ)) ∧ (2 : ℝ) * x2 (0 : Fin (17 : ℕ)) ≤ (467553 / 100000 : ℝ)) ∧ (∀ (x5 : Fin (17 : ℕ)), x3 x5 ^ (2 : ℕ) + x4 x5 ^ (2 : ℕ) = (1 : ℝ) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x1 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x1 x5) ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * x2 x5 ∧ |x3 x5| + |x4 x5| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x5)) ∧ ∀ (x5 x6 : Fin (17 : ℕ)), x5 ≠ x6 → ∀ (x8 x9 : ℝ), |x3 x5 * (x8 - x1 x5) + x4 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) ∧ |-x4 x5 * (x8 - x1 x5) + x3 x5 * (x9 - x2 x5)| < (1 / 2 : ℝ) → ¬(|x3 x6 * (x8 - x1 x6) + x4 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ) ∧ |-x4 x6 * (x8 - x1 x6) + x3 x6 * (x9 - x2 x6)| < (1 / 2 : ℝ))) → ∃ (x2 : Fin (17 : ℕ) → ℝ) (x3 : Fin (17 : ℕ) → ℝ) (x4 : Fin (17 : ℕ) → ℝ) (x5 : Fin (17 : ℕ) → ℝ), (∀ (x6 : Fin (17 : ℕ)), x4 x6 ≥ |x5 x6|) ∧ (x2 (0 : Fin (17 : ℕ)) ≤ x3 (0 : Fin (17 : ℕ)) ∧ (2 : ℝ) * x3 (0 : Fin (17 : ℕ)) ≤ (467553 / 100000 : ℝ)) ∧ (∀ (x6 : Fin (17 : ℕ)), x4 x6 ^ (2 : ℕ) + x5 x6 ^ (2 : ℕ) = (1 : ℝ) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x2 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x2 x6) ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * x3 x6 ∧ |x4 x6| + |x5 x6| ≤ (2 : ℝ) * ((467553 / 100000 : ℝ) - x3 x6)) ∧ ∀ (x6 x7 : Fin (17 : ℕ)), x6 ≠ x7 → ∀ (x9 x10 : ℝ), |x4 x6 * (x9 - x2 x6) + x5 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) ∧ |-x5 x6 * (x9 - x2 x6) + x4 x6 * (x10 - x3 x6)| < (1 / 2 : ℝ) → ¬(|x4 x7 * (x9 - x2 x7) + x5 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ) ∧ |-x5 x7 * (x9 - x2 x7) + x4 x7 * (x10 - x3 x7)| < (1 / 2 : ℝ)) := by
  rintro ⟨x1, x2, x3, x4, h0, hbox, hdisj⟩
  have hfr : ∀ i : Fin 17, ∃ a' b' : ℝ, a' ^ 2 + b' ^ 2 = 1 ∧ a' ≥ |b'| ∧
      |a'| + |b'| = |x3 i| + |x4 i| ∧
      ∀ p q : ℝ, (|a' * p + b' * q| < (1/2 : ℝ) ∧ |-b' * p + a' * q| < (1/2 : ℝ)) ↔
        (|x3 i * p + x4 i * q| < (1/2 : ℝ) ∧ |-x4 i * p + x3 i * q| < (1/2 : ℝ)) :=
    fun i => Conjectures.Cuts.Task8827a011205cf13b4a981c5b_aux.frame (x3 i) (x4 i) (hbox i).1
  choose A B hA hAB hAsum hAeq using hfr
  refine ⟨x1, x2, A, B, fun i => hAB i, h0, ?_, ?_⟩
  · intro i
    obtain ⟨hu, hv1, hv2, hv3, hv4⟩ := hbox i
    refine ⟨hA i, ?_, ?_, ?_, ?_⟩
    · rw [hAsum i]; exact hv1
    · rw [hAsum i]; exact hv2
    · rw [hAsum i]; exact hv3
    · rw [hAsum i]; exact hv4
  · intro i j hij X Y hXY
    intro hZ
    exact hdisj i j hij X Y ((hAeq i (X - x1 i) (Y - x2 i)).mp hXY)
      ((hAeq j (X - x1 j) (Y - x2 j)).mp hZ)
