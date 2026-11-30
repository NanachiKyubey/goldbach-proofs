import Mathlib

/-!
Refutation of `L-goldbach-cut-925ce94bfea569188e8371f4`.

The cut places the side condition `x6 ≤ x4 + x4 / 4` **inside** the body of the existential
`∃ x7 ∈ Finset.range (x6 + 1), ...`.  Hence for every `x6` with `x6 > x4 + x4 / 4` no witness `x7`
can exist, so `x6` automatically satisfies `¬∃ x7, ...` and belongs to the filtered set, whatever
the Chen-type conditions say.  The interval `(x4 + x4/4, x4 + x4/3]` has length `x4/12`, and the
residue condition `x6 % 6 = 4` keeps one element out of six, so the set has at least `x4/72 - 1`
elements: it grows linearly in `x4`, while the required bound `x2 * x4 ^ (1 - x1)` with `0 < x1`
is sublinear.  So the statement is false.

The counterexample family used below is `x4 = 72 * n`: the elements `90 n + 4 + 6 i`
(`i < n`) all lie in `[84 n + 1, 96 n]`, are `4 mod 6` and exceed `90 n = x4 + x4 / 4`.
-/

namespace Refutation925ce94bfea569188e8371f4

/-- For `x4 = 72 * n` the filtered set of the cut has at least `n` elements. -/
lemma card_lower (n : ℕ) (hn : 1 ≤ n) :
    n ≤ {x6 ∈ Finset.Icc ((72 * n) + (72 * n) / (6 : ℕ) + (1 : ℕ)) ((72 * n) + (72 * n) / (3 : ℕ)) |
      x6 % (6 : ℕ) = (4 : ℕ) ∧
      ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)),
        (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
        (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
        Nat.Prime (x7 + (2 : ℕ)) ∧ x6 ≤ (72 * n) + (72 * n) / (4 : ℕ)}.card := by
  have hd6 : (72 * n) / 6 = 12 * n := by omega
  have hd3 : (72 * n) / 3 = 24 * n := by omega
  have hd4 : (72 * n) / 4 = 18 * n := by omega
  refine Finset.le_card_of_inj_on_range (fun i => 90 * n + 4 + 6 * i) ?_ ?_
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · omega
    · omega
    · have hmod : 90 * n + 4 + 6 * i = 4 + 6 * (15 * n + i) := by ring
      rw [hmod, Nat.add_mul_mod_self_left]
    · intro hex
      have hle : 90 * n + 4 + 6 * i ≤ 72 * n + 72 * n / 4 := by
        obtain ⟨x7, _, hbody⟩ := hex
        exact hbody.2.2.2
      omega
  · intro i _ j _ hij
    omega

/-- The real endgame: for `0 < x1 < 1` and `x2 > 0`, taking `n` large makes
`x2 * (72 n) ^ (1 - x1) < n`. -/
lemma rhs_lt (x1 x2 : ℝ) (x3 : ℕ) (hx1a : 0 < x1) (hx1b : x1 < 1) (hx2 : 0 < x2) :
    ∃ n : ℕ, 1 ≤ n ∧ x3 ≤ n ∧ x2 * ((72 * n : ℕ) : ℝ) ^ ((1 : ℝ) - x1) < (n : ℝ) := by
  have hB : 0 ≤ 72 * x2 := by positivity
  have hB' : (0 : ℝ) ≤ (72 * x2) ^ (1 / x1) := Real.rpow_nonneg hB _
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((x3 : ℝ)) ((72 * x2) ^ (1 / x1)))
  have hnB : (72 * x2) ^ (1 / x1) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hnx3 : ((x3 : ℕ) : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by
    have hpos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_trans hB' (le_max_right _ _)) hn
    exact_mod_cast hpos
  have hn3 : x3 ≤ n := by
    have : ((x3 : ℕ) : ℝ) ≤ (n : ℝ) := hnx3.le
    exact_mod_cast this
  refine ⟨n, hn1, hn3, ?_⟩
  have hrw : ((72 * x2) ^ (1 / x1)) ^ x1 = 72 * x2 := by
    rw [← Real.rpow_mul hB]
    have h1 : (1 / x1) * x1 = 1 := one_div_mul_cancel hx1a.ne'
    rw [h1, Real.rpow_one]
  have hbig : 72 * x2 < (n : ℝ) ^ x1 := by
    rw [← hrw]
    exact Real.rpow_lt_rpow hB' hnB hx1a
  have h72 : (72 : ℝ) ^ ((1 : ℝ) - x1) ≤ 72 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
  have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsplit : (n : ℝ) ^ x1 * (n : ℝ) ^ ((1 : ℝ) - x1) = (n : ℝ) := by
    rw [← Real.rpow_add (by positivity)]
    have : x1 + ((1 : ℝ) - x1) = 1 := by ring
    rw [this, Real.rpow_one]
  have hcast : ((72 * n : ℕ) : ℝ) = 72 * (n : ℝ) := by push_cast; ring
  have hprod : x2 * (72 * (n : ℝ)) ^ ((1 : ℝ) - x1) =
      x2 * (72 : ℝ) ^ ((1 : ℝ) - x1) * (n : ℝ) ^ ((1 : ℝ) - x1) := by
    rw [Real.mul_rpow (by norm_num) hnnonneg]; ring
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - x1) := Real.rpow_nonneg hnnonneg _
  calc x2 * ((72 * n : ℕ) : ℝ) ^ ((1 : ℝ) - x1)
      = x2 * (72 * (n : ℝ)) ^ ((1 : ℝ) - x1) := by rw [hcast]
    _ = x2 * (72 : ℝ) ^ ((1 : ℝ) - x1) * (n : ℝ) ^ ((1 : ℝ) - x1) := hprod
    _ ≤ x2 * 72 * (n : ℝ) ^ ((1 : ℝ) - x1) := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h72 hx2.le) hnn
        linarith
    _ < (n : ℝ) ^ x1 * (n : ℝ) ^ ((1 : ℝ) - x1) := by
        have := mul_lt_mul_of_pos_right hbig (by positivity : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) - x1))
        linarith
    _ = (n : ℝ) := hsplit

end Refutation925ce94bfea569188e8371f4

theorem not_task925ce94bfea569188e8371f4 :
    ¬ ∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ)) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ x6 ≤ x4 + x4 / (4 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1) := by
  rintro ⟨x1, x2, hx1a, hx1b, hx2, x3, h⟩
  obtain ⟨n, hn1, hnx3, hrhs⟩ :=
    Refutation925ce94bfea569188e8371f4.rhs_lt x1 x2 x3 hx1a hx1b hx2
  have hn3 : x3 ≤ 72 * n := le_trans hnx3 (Nat.le_mul_of_pos_left n (by norm_num))
  have hle := h (72 * n) hn3
  have hcard := Refutation925ce94bfea569188e8371f4.card_lower n hn1
  have hcardR : ((n : ℕ) : ℝ) ≤
      ((↑{x6 ∈ Finset.Icc ((72 * n) + (72 * n) / (6 : ℕ) + (1 : ℕ)) ((72 * n) + (72 * n) / (3 : ℕ)) |
        x6 % (6 : ℕ) = (4 : ℕ) ∧
        ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)),
          (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
          (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
          Nat.Prime (x7 + (2 : ℕ)) ∧
          x6 ≤ (72 * n) + (72 * n) / (4 : ℕ)}.card : ℕ) : ℝ) := by exact_mod_cast hcard
  linarith

open Refutation925ce94bfea569188e8371f4 in
theorem Conjectures.Cuts.Refutece9269bc4cd88750361bd4ec : ¬ (∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ)) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ x6 ≤ x4 + x4 / (4 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1)) := by
  first
  | exact not_task925ce94bfea569188e8371f4
  | exact Refutation925ce94bfea569188e8371f4.rhs_lt
  | exact Refutation925ce94bfea569188e8371f4.card_lower
