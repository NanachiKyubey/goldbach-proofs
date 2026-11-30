import Mathlib

-- child 1 zh: 任意平移可落入一个周期中的等分网格区间，并写出相应的整数周期偏移。
-- child 1 en: Cover each real translate by one uniform grid cell modulo the slope.
-- child 2 zh: 在有限的网格区间上寻找同一对素数，对整个区间保留取整余量，并控制失败目标数。
-- child 2 en: Bound failures simultaneously on a finite grid using prime pairs robust over each cell.

theorem Conjectures.Cuts.Cut12f06790b5457fe5ffb30571
    (cover : ∀ (α : ℝ), 0 < α → ∀ (k : ℕ), 0 < k → ∀ β : ℝ,
      ∃ (z : ℤ) (r : ℕ), r < k ∧
        α * (z : ℝ) + α * (r : ℝ) / (k : ℝ) ≤ β ∧
        β ≤ α * (z : ℝ) + α * (r : ℝ) / (k : ℝ) + α / (k : ℝ))
    (gridBound : ∀ α : ℝ, 1 < α → α < 2 → Irrational α →
      (∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ q : ℕ, 0 < q →
        ∀ a : ℤ, c / (q : ℝ) ^ τ ≤ |α - (a : ℝ) / (q : ℝ)|) →
      ∃ (k : ℕ), 0 < k ∧ 2 * (α / (k : ℝ)) < 2 - α ∧
        ∃ (C : ℝ), 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          let robust := fun (r p : ℕ) =>
            ∃ u : ℤ,
              (p : ℝ) ≤ α * (u : ℝ) + α * (r : ℝ) / (k : ℝ) ∧
              α * (u : ℝ) + α * (r : ℝ) / (k : ℝ) + α / (k : ℝ) < (p : ℝ) + 1
          let bad := fun n : ℕ => Even n ∧ ∃ r < k, ¬ ∃ p q : ℕ,
            Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ robust r p ∧ robust r q
          ∀ S : Finset ℕ, (∀ n ∈ S, n ∈ Finset.Icc 4 X ∧ bad n) →
            (S.card : ℝ) ≤ C * Real.sqrt (X : ℝ)) :
    (let bt := fun (u v : ℝ) (p : ℕ) => ∃ j : ℤ, ⌊u*(j : ℝ)+v⌋ = (p : ℤ); ∀ α : ℝ, 1 < α → α < 2 → Irrational α → (∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ q : ℕ, 0 < q → ∀ a : ℤ, c/(q : ℝ)^τ ≤ |α-(a : ℝ)/(q : ℝ)|) → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → let bad := fun n : ℕ => Even n ∧ ∃ β : ℝ, ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ bt α β p ∧ bt α β q; ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ C*Real.sqrt (X : ℝ)) := by
  classical
  dsimp only
  intro α ha₁ ha₂ hα ht
  obtain ⟨k, hk, _, C, hC, X₀, hgrid⟩ := gridBound α ha₁ ha₂ hα ht
  refine ⟨C, hC, X₀, ?_⟩
  intro X hX
  apply hgrid X hX
  intro n hn
  obtain ⟨hnX, hnEven, β, hbad⟩ :=
    (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hn
  obtain ⟨z, r, hr, hlo, hhi⟩ := cover α (by linarith) k hk β
  refine ⟨hnX, hnEven, r, hr, ?_⟩
  rintro ⟨p, q, hp, hq, heq, ⟨u, hpu₁, hpu₂⟩, ⟨v, hqv₁, hqv₂⟩⟩
  have shiftFloor (w : ℤ) (s : ℕ)
      (hl : (s : ℝ) ≤ α * (w : ℝ) + α * (r : ℝ) / (k : ℝ))
      (hu : α * (w : ℝ) + α * (r : ℝ) / (k : ℝ) + α / (k : ℝ) < (s : ℝ) + 1) :
      ⌊α * ((w - z : ℤ) : ℝ) + β⌋ = (s : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    rw [mul_sub]
    exact ⟨by linarith only [hl, hlo], by linarith only [hu, hhi]⟩
  exact hbad ⟨p, q, hp, hq, heq, ⟨u - z, shiftFloor u p hpu₁ hpu₂⟩,
    ⟨v - z, shiftFloor v q hqv₁ hqv₂⟩⟩
