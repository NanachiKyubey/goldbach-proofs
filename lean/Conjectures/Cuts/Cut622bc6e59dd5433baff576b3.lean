import Mathlib

-- child 1 en: Disjointness cardinality inequality bounding the sum of middle-band and z-rough counts on the dyadic interval by the total z0-rough count.
-- child 1 zh: 将二进区间上中段最小素因子个数与 z-粗糙值个数之和控制在 z0-粗糙值总数以内的不交剖分不等式。
-- child 2 en: Eventual positive-fraction lower bound for z-rough values of 4k^2+1 relative to z0-rough values across the dyadic interval.
-- child 2 zh: 二进区间上多项式 4k^2+1 的 z-粗糙值个数相对于 z0-粗糙值总数具有固定正比例下界。

theorem Conjectures.Cuts.Cut622bc6e59dd5433baff576b3
    (h_disj : ∀ (x z : ℕ),
      let F := fun k : ℕ => (4 : ℕ) * k ^ (2 : ℕ) + (1 : ℕ);
      let z₀ := Nat.nthRoot (5 : ℕ) (x ^ (2 : ℕ));
      let K := Finset.Ioc (x / (2 : ℕ)) x;
      ((K.filter fun k => (2 : ℕ) * z₀ < (F k).minFac ∧ (F k).minFac ≤ z).card : ℝ) +
        ((K.filter fun k => z₀ < (F k).minFac ∧ z < (F k).minFac).card : ℝ) ≤
        ((K.filter fun k => z₀ < (F k).minFac).card : ℝ))
    (h_rough : ∃ (δ : ℝ), (0 : ℝ) < δ ∧ δ ≤ (1 : ℝ) ∧ ∃ (N : ℕ), ∀ (x z : ℕ),
      N ≤ x → (4 : ℕ) * x ^ (2 : ℕ) + (1 : ℕ) ≤ z ^ (3 : ℕ) → (z - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x ^ (2 : ℕ) + (1 : ℕ) →
      let F := fun k : ℕ => (4 : ℕ) * k ^ (2 : ℕ) + (1 : ℕ);
      let z₀ := Nat.nthRoot (5 : ℕ) (x ^ (2 : ℕ));
      let K := Finset.Ioc (x / (2 : ℕ)) x;
      δ * ((K.filter fun k => z₀ < (F k).minFac).card : ℝ) ≤
        ((K.filter fun k => z₀ < (F k).minFac ∧ z < (F k).minFac).card : ℝ)) :
    (∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∃ N : ℕ, ∀ x z : ℕ, N ≤ x → 4 * x ^ 2 + 1 ≤ z ^ 3 → (z - 1) ^ 3 < 4 * x ^ 2 + 1 →
      let F := fun k : ℕ => 4 * k ^ 2 + 1;
      let z₀ := Nat.nthRoot 5 (x ^ 2);
      let H := x / (Nat.log 2 (2 + x)) ^ 2;
      let K := Finset.Ioc (x / 2) x;
      let R := (K.filter fun k => z₀ < (F k).minFac).card;
      ((K.filter fun k => 2 * z₀ < (F k).minFac ∧ (F k).minFac ≤ z).card : ℝ) ≤ a * R) := by
  obtain ⟨δ, hδ0, hδ1, N, h2⟩ := h_rough
  refine ⟨1 - δ, by linarith, by linarith, N, fun x z hx hz1 hz2 => ?_⟩
  have h1_xz := h_disj x z
  have h2_xz := h2 x z hx hz1 hz2
  dsimp only at h1_xz h2_xz ⊢
  linarith
