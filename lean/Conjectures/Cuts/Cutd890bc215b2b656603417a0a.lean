import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

-- child 1 en: Bound targets having no prime sum with the prescribed factor window on the first shifted prime.
-- child 1 zh: 控制第一侧移位素数满足因子窗口时仍无素数和表示的目标数。
-- child 2 en: Bound targets with a one-sided representation but lose every representation when the second shifted prime must also satisfy the factor window.
-- child 2 zh: 控制已有单侧表示、加上第二侧因子窗口后失去全部表示的目标数。

theorem Conjectures.Cuts.Cutd890bc215b2b656603417a0a
    (hSingle : let A : ℕ → Finset (ℕ × ℕ) := fun N : ℕ =>
      ((Finset.range (N + 3)).product (Finset.range (N + 3))).filter fun t =>
        Nat.Prime t.1 ∧ Nat.Prime t.2 ∧ t.1 ^ 4 ≤ t.2 ∧ t.2 ≤ t.1 ^ 5 ∧
        t.1 * t.2 ≤ N + 2 ∧ Nat.Prime (t.1 * t.2 - 2)
      let mixed : ℕ → ℕ → Prop := fun X n : ℕ =>
      ((A (2 * X)).filter fun t =>
        t.1 * t.2 ≤ n + 2 ∧ Nat.Prime (n + 2 - t.1 * t.2)).Nonempty
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → 3 ≤ X →
        (((Finset.Icc X (2 * X)).filter fun (n : ℕ) =>
          Nat.mod n (6 : ℕ) = 4 ∧ ¬ mixed X n).card : ℝ) ≤ (X : ℝ) ^ (1 - δ) / 2)
    (hLoss : let A : ℕ → Finset (ℕ × ℕ) := fun N : ℕ =>
      ((Finset.range (N + 3)).product (Finset.range (N + 3))).filter fun t =>
        Nat.Prime t.1 ∧ Nat.Prime t.2 ∧ t.1 ^ 4 ≤ t.2 ∧ t.2 ≤ t.1 ^ 5 ∧
        t.1 * t.2 ≤ N + 2 ∧ Nat.Prime (t.1 * t.2 - 2)
      let P : ℕ → Polynomial ℕ := fun N : ℕ =>
      ∑ t ∈ A N, Polynomial.monomial (t.1 * t.2) (1 : ℕ)
      let mixed : ℕ → ℕ → Prop := fun X n : ℕ =>
      ((A (2 * X)).filter fun t =>
        t.1 * t.2 ≤ n + 2 ∧ Nat.Prime (n + 2 - t.1 * t.2)).Nonempty
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → 3 ≤ X →
        (((Finset.Icc X (2 * X)).filter fun (n : ℕ) =>
          Nat.mod n (6 : ℕ) = 4 ∧ mixed X n ∧ ((P (2 * X)) ^ 2).coeff (n + 4) = 0).card : ℝ) ≤ (X : ℝ) ^ (1 - δ) / 2) :
    (have x1 : ℕ → Finset (ℕ × ℕ) := fun (x1 : ℕ) => {x2 ∈ (Finset.range (x1 + (3 : ℕ))).product (Finset.range (x1 + (3 : ℕ))) | Nat.Prime x2.1 ∧ Nat.Prime x2.2 ∧ x2.1 ^ (4 : ℕ) ≤ x2.2 ∧ x2.2 ≤ x2.1 ^ (5 : ℕ) ∧ x2.1 * x2.2 ≤ x1 + (2 : ℕ) ∧ Nat.Prime (x2.1 * x2.2 - (2 : ℕ))}; have x2 : ℕ → Polynomial ℕ := fun (x2 : ℕ) => ∑ x3 ∈ x1 x2, (Polynomial.monomial (x3.1 * x3.2) : ℕ → Polynomial ℕ) (1 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, (3 : ℕ) ≤ x5 → (↑{x8 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x8 % (6 : ℕ) = (4 : ℕ) ∧ ((x2 ((2 : ℕ) * x5) ^ (2 : ℕ)).coeff : ℕ → ℕ) (x8 + (4 : ℕ)) = (0 : ℕ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) := by
  classical
  let A : ℕ → Finset (ℕ × ℕ) := fun N : ℕ =>
      ((Finset.range (N + 3)).product (Finset.range (N + 3))).filter fun t =>
        Nat.Prime t.1 ∧ Nat.Prime t.2 ∧ t.1 ^ 4 ≤ t.2 ∧ t.2 ≤ t.1 ^ 5 ∧
        t.1 * t.2 ≤ N + 2 ∧ Nat.Prime (t.1 * t.2 - 2)
  let P : ℕ → Polynomial ℕ := fun N : ℕ =>
      ∑ t ∈ A N, Polynomial.monomial (t.1 * t.2) (1 : ℕ)
  let mixed : ℕ → ℕ → Prop := fun X n : ℕ =>
      ((A (2 * X)).filter fun t =>
        t.1 * t.2 ≤ n + 2 ∧ Nat.Prime (n + 2 - t.1 * t.2)).Nonempty
  obtain ⟨d, hd, hd1, T, hT⟩ := hSingle
  obtain ⟨e, he, he1, U, hU⟩ := hLoss
  refine ⟨min d e, lt_min hd he, (min_le_left d e).trans_lt hd1, max T U, ?_⟩
  intro X hX h3
  let I := Finset.Icc X (2 * X)
  let B := I.filter fun (n : ℕ) => Nat.mod n (6 : ℕ) = 4 ∧ ((P (2 * X)) ^ 2).coeff (n + 4) = 0
  let S := I.filter fun (n : ℕ) => Nat.mod n (6 : ℕ) = 4 ∧ ¬ mixed X n
  let L := I.filter fun (n : ℕ) => Nat.mod n (6 : ℕ) = 4 ∧ mixed X n ∧ ((P (2 * X)) ^ 2).coeff (n + 4) = 0
  have sub : B ⊆ S ∪ L := by
    intro n hn
    obtain ⟨hi, hr, hz⟩ := Finset.mem_filter.mp hn
    by_cases hm : mixed X n
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hr, hm, hz⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hr, hm⟩)
  have hc : B.card ≤ S.card + L.card :=
    (Finset.card_le_card sub).trans (Finset.card_union_le S L)
  have hs : (S.card : ℝ) ≤ (X : ℝ) ^ (1 - d) / 2 :=
    hT X ((le_max_left T U).trans hX) h3
  have hl : (L.card : ℝ) ≤ (X : ℝ) ^ (1 - e) / 2 :=
    hU X ((le_max_right T U).trans hX) h3
  have hbase : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hpow₁ := Real.rpow_le_rpow_of_exponent_le hbase
    (sub_le_sub_left (min_le_left d e) (1 : ℝ))
  have hpow₂ := Real.rpow_le_rpow_of_exponent_le hbase
    (sub_le_sub_left (min_le_right d e) (1 : ℝ))
  change (B.card : ℝ) ≤ (X : ℝ) ^ (1 - min d e)
  have hcast : (B.card : ℝ) ≤ (S.card : ℝ) + (L.card : ℝ) := by exact_mod_cast hc
  linarith
