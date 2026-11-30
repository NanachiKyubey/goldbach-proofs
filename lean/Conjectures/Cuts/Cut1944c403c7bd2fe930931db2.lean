import Mathlib

-- child 1 zh: 把两个平移素数条件放宽为素数幂。在容许目标上，系数至多为 X 的三分之二次幂的例外数具有幂节省。
-- child 1 en: After admitting prime powers at the two shifted products, bound the number of admissible targets of coefficient at most X to the two-thirds by a power saving.
-- child 2 zh: 对倍增区间逐点控制真素数幂引起的系数增量，使其至多为 X 的三分之二次幂。
-- child 2 en: Uniformly bound the excess coefficient from proper prime powers in the dyadic interval by X to the two-thirds.

theorem Conjectures.Cuts.Cut1944c403c7bd2fe930931db2
    (abundance : let R := fun (N n : ℕ) =>
        let F := ((Finset.range (N+3)).product (Finset.range (N+3))).filter fun z =>
          Nat.Prime z.1 ∧ Nat.Prime z.2 ∧ z.1^4 ≤ z.2 ∧ z.2 ≤ z.1^5 ∧ z.1*z.2 ≤ N+2 ∧
            IsPrimePow (z.1*z.2-2)
        let P : Polynomial ℕ := ∑ z ∈ F, Polynomial.monomial (z.1*z.2) 1
        (P^2).coeff (n+4)
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T,
        (((Finset.Icc X (2*X)).filter (fun n => n % 6 = 4 ∧
          (R (2*X) n : ℝ) ≤ (X : ℝ) ^ (2/3 : ℝ))).card : ℝ) ≤ (X : ℝ) ^ (1-δ))
    (excess : let R := fun (loose : Bool) (N n : ℕ) =>
        let F := ((Finset.range (N+3)).product (Finset.range (N+3))).filter fun z =>
          Nat.Prime z.1 ∧ Nat.Prime z.2 ∧ z.1^4 ≤ z.2 ∧ z.2 ≤ z.1^5 ∧ z.1*z.2 ≤ N+2 ∧
            (if loose then IsPrimePow (z.1*z.2-2) else Nat.Prime (z.1*z.2-2))
        let P : Polynomial ℕ := ∑ z ∈ F, Polynomial.monomial (z.1*z.2) 1
        (P^2).coeff (n+4)
      ∃ T : ℕ, ∀ X ≥ T, ∀ n ∈ Finset.Icc X (2*X),
        (R true (2*X) n : ℝ) ≤ (R false (2*X) n : ℝ) + (X : ℝ) ^ (2/3 : ℝ)) :
    (let x1 : ℕ → Finset (ℕ × ℕ) := fun (x1 : ℕ) => {x2 ∈ (Finset.range (x1 + (3 : ℕ))).product (Finset.range (x1 + (3 : ℕ))) | Nat.Prime x2.1 ∧ Nat.Prime x2.2 ∧ x2.1 ^ (4 : ℕ) ≤ x2.2 ∧ x2.2 ≤ x2.1 ^ (5 : ℕ) ∧ x2.1 * x2.2 ≤ x1 + (2 : ℕ) ∧ Nat.Prime (x2.1 * x2.2 - (2 : ℕ))}; let x2 : ℕ → Polynomial ℕ := fun (x2 : ℕ) => ∑ x3 ∈ x1 x2, (Polynomial.monomial (x3.1 * x3.2) : ℕ → Polynomial ℕ) (1 : ℕ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, (↑{x7 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x7 % (6 : ℕ) = (4 : ℕ) ∧ ((x2 ((2 : ℕ) * x5) ^ (2 : ℕ)).coeff : ℕ → ℕ) (x7 + (4 : ℕ)) = (0 : ℕ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((1 : ℝ) - x3)) := by
  intro factors poly
  let R := fun (loose : Bool) (N n : ℕ) =>
        let F := ((Finset.range (N+3)).product (Finset.range (N+3))).filter fun z =>
          Nat.Prime z.1 ∧ Nat.Prime z.2 ∧ z.1^4 ≤ z.2 ∧ z.2 ≤ z.1^5 ∧ z.1*z.2 ≤ N+2 ∧
            (if loose then IsPrimePow (z.1*z.2-2) else Nat.Prime (z.1*z.2-2))
        let P : Polynomial ℕ := ∑ z ∈ F, Polynomial.monomial (z.1*z.2) 1
        (P^2).coeff (n+4)
  change ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T,
    (((Finset.Icc X (2*X)).filter (fun n => n % 6 = 4 ∧
      (R true (2*X) n : ℝ) ≤ (X : ℝ) ^ (2/3 : ℝ))).card : ℝ) ≤ (X : ℝ) ^ (1-δ) at abundance
  obtain ⟨δ, hδ, hδ1, T, hT⟩ := abundance
  obtain ⟨U, hU⟩ := excess
  refine ⟨δ, hδ, hδ1, max T U, ?_⟩
  intro X hX
  apply le_trans _ (hT X ((le_max_left T U).trans hX))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hnI, hmod, hz⟩ := Finset.mem_filter.mp hn
  apply Finset.mem_filter.mpr
  refine ⟨hnI, hmod, ?_⟩
  change R false (2*X) n = 0 at hz
  have bound : (R true (2*X) n : ℝ) ≤ (R false (2*X) n : ℝ) + (X : ℝ) ^ (2/3 : ℝ) :=
    hU X ((le_max_right T U).trans hX) n hnI
  simpa [hz] using bound
