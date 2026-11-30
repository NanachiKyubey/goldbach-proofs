import Mathlib

open scoped BigOperators

-- child 1 zh: 除去任意对数幂节省的例外，六的倍数满足 Goldbach 素数对下界 X 除以 log X 的三次幂，且在不超过 X 的四次方根、与 6 互素的无平方因子模数上二次式同余计数的总余项和不超过总素数对数的 log X 负三次幂倍。
-- child 1 en: Outside an arbitrary log-saving exceptional set, multiples of six have at least X over log cubed Goldbach prime pairs, and the total remainder of the shifted-product congruence counts over squarefree moduli coprime to six up to the fourth root of X is at most total pairs over log cubed.
-- child 2 zh: 对充分大的 X 与其中任一 6 的倍数 n，若 Goldbach 素数对数及对不超过 X 四次方根的无平方因子模数的等差数列总余项和满足上述界，则 X 的二十四次方根粗糙素数对数至少为 X 除以 log X 的六次幂。
-- child 2 en: For all sufficiently large X and any multiple of six n in (X/2, X], if the Goldbach pair count and the total congruence remainder over squarefree moduli up to the fourth root of X satisfy those bounds, then at least X over log to the sixth rough prime pairs at the twenty-fourth root of X survive.

theorem Conjectures.Cuts.Cut0c5557d99d1ffe00065c00a2
    (hAnalytic : ∀ A : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      let P := fun n : ℕ => (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))
      let Q := fun n p : ℕ => 2 * p * (n - p) + 1
      let D := (Finset.Icc 1 X).filter (fun d =>
        d ^ 4 ≤ X ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors, 5 ≤ r ∧ r ^ 24 < X)
      let rho := fun n r : ℕ =>
        ((Finset.range r).filter (fun a => Nat.ModEq r (2 * a * n + 1) (2 * a * a))).card
      let nu := fun n r : ℕ =>
        if r ∣ n then (rho n r : ℝ) / ((r : ℝ) - 1) else (rho n r : ℝ) / ((r : ℝ) - 2)
      let g := fun n d : ℕ => ∏ r ∈ d.primeFactors, nu n r
      let A_nd := fun n d : ℕ => (P n).filter (fun p => d ∣ Q n p)
      (((Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n ∧
        (((P n).card : ℝ) < (X : ℝ) / Real.log (X : ℝ) ^ 3 ∨
          ((P n).card : ℝ) / Real.log (X : ℝ) ^ 3 <
            ∑ d ∈ D, |((A_nd n d).card : ℝ) - g n d * ((P n).card : ℝ)|))).card : ℝ) *
        Real.log (X : ℝ) ^ A ≤ (X : ℝ) / 3)
    (hSieve : ∃ N : ℕ, ∀ X ≥ N,
      let P := fun n : ℕ => (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))
      let Q := fun n p : ℕ => 2 * p * (n - p) + 1
      let R := fun n : ℕ => (P n).filter (fun p =>
        ((Q n p).primeFactorsList.all fun r : ℕ => Decidable.decide (X ≤ r ^ 24)) = Bool.true)
      let D := (Finset.Icc 1 X).filter (fun d =>
        d ^ 4 ≤ X ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors, 5 ≤ r ∧ r ^ 24 < X)
      let rho := fun n r : ℕ =>
        ((Finset.range r).filter (fun a => Nat.ModEq r (2 * a * n + 1) (2 * a * a))).card
      let nu := fun n r : ℕ =>
        if r ∣ n then (rho n r : ℝ) / ((r : ℝ) - 1) else (rho n r : ℝ) / ((r : ℝ) - 2)
      let g := fun n d : ℕ => ∏ r ∈ d.primeFactors, nu n r
      let A_nd := fun n d : ℕ => (P n).filter (fun p => d ∣ Q n p)
      ∀ n ∈ Finset.Ioc (X / 2) X, 6 ∣ n →
        (X : ℝ) / Real.log (X : ℝ) ^ 3 ≤ ((P n).card : ℝ) →
        ∑ d ∈ D, |((A_nd n d).card : ℝ) - g n d * ((P n).card : ℝ)| ≤
          ((P n).card : ℝ) / Real.log (X : ℝ) ^ 3 →
        (X : ℝ) / Real.log (X : ℝ) ^ 6 ≤ ((R n).card : ℝ)) :
    (∀ (x1 : ℕ), ∃ (x2 : ℕ), ∀ x3 ≥ x2,
      have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) =>
        {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x5 - x6)}
      have x6 : ℕ → ℕ → ℕ := fun (x6 x7 : ℕ) => (2 : ℕ) * x7 * (x6 - x7) + (1 : ℕ)
      have x7 : ℕ → Finset ℕ := fun (x7 : ℕ) =>
        {x8 ∈ x5 x7 | ((x6 x7 x8).primeFactorsList.all fun (x9 : ℕ) =>
          Decidable.decide (x3 ≤ x9 ^ (24 : ℕ))) = Bool.true}
      ↑{x8 ∈ Finset.Ioc (x3 / (2 : ℕ)) x3 |
        (6 : ℕ) ∣ x8 ∧ ↑x3 / Real.log ↑x3 ^ (6 : ℕ) > ↑(x7 x8).card}.card *
        Real.log ↑x3 ^ x1 ≤ ↑x3 / (3 : ℝ)) := by
  intro A
  obtain ⟨N₁, h₁⟩ := hAnalytic A
  obtain ⟨N₂, h₂⟩ := hSieve
  refine ⟨max 2 (max N₁ N₂), fun X hX => ?_⟩
  have hTwo : 2 ≤ X := (le_max_left _ _).trans hX
  have hN₁ : N₁ ≤ X := (le_max_left _ _).trans ((le_max_right _ _) |>.trans hX)
  have hN₂ : N₂ ≤ X := (le_max_right _ _).trans ((le_max_right _ _) |>.trans hX)
  have hLog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  let P := fun n : ℕ => (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n - p))
  let Q := fun n p : ℕ => 2 * p * (n - p) + 1
  let R := fun n : ℕ => (P n).filter (fun p =>
    ((Q n p).primeFactorsList.all fun r : ℕ => Decidable.decide (X ≤ r ^ 24)) = Bool.true)
  let D := (Finset.Icc 1 X).filter (fun d =>
    d ^ 4 ≤ X ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors, 5 ≤ r ∧ r ^ 24 < X)
  let rho := fun n r : ℕ =>
    ((Finset.range r).filter (fun a => Nat.ModEq r (2 * a * n + 1) (2 * a * a))).card
  let nu := fun n r : ℕ =>
    if r ∣ n then (rho n r : ℝ) / ((r : ℝ) - 1) else (rho n r : ℝ) / ((r : ℝ) - 2)
  let g := fun n d : ℕ => ∏ r ∈ d.primeFactors, nu n r
  let A_nd := fun n d : ℕ => (P n).filter (fun p => d ∣ Q n p)
  have hsub :
      {x8 ∈ Finset.Ioc (X / (2 : ℕ)) X |
        (6 : ℕ) ∣ x8 ∧ ↑X / Real.log ↑X ^ (6 : ℕ) > ↑(R x8).card} ⊆
      (Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n ∧
        (((P n).card : ℝ) < (X : ℝ) / Real.log (X : ℝ) ^ 3 ∨
          ((P n).card : ℝ) / Real.log (X : ℝ) ^ 3 <
            ∑ d ∈ D, |((A_nd n d).card : ℝ) - g n d * ((P n).card : ℝ)|)) := by
    intro n hn
    obtain ⟨hnI, hn6, hnBad⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hnI, hn6, ?_⟩
    by_contra hNot
    push Not at hNot
    have hGood := h₂ X hN₂ n hnI hn6 hNot.1 hNot.2
    linarith only [hnBad, hGood]
  have hcard : ({x8 ∈ Finset.Ioc (X / (2 : ℕ)) X |
      (6 : ℕ) ∣ x8 ∧ ↑X / Real.log ↑X ^ (6 : ℕ) > ↑(R x8).card}.card : ℝ) ≤
      (((Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n ∧
        (((P n).card : ℝ) < (X : ℝ) / Real.log (X : ℝ) ^ 3 ∨
          ((P n).card : ℝ) / Real.log (X : ℝ) ^ 3 <
            ∑ d ∈ D, |((A_nd n d).card : ℝ) - g n d * ((P n).card : ℝ)|))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hmul := mul_le_mul_of_nonneg_right hcard (pow_nonneg hLog A)
  exact hmul.trans (h₁ X hN₁)
