import Mathlib

/-!
Cut of L-goldbach-cut-1a4f0528ab7da705f3aa3906.

The parent bounds the number of quadruple pairs with equal P-sum, outside the
excluded configurations, by C * M^eps * |A|^5 for a cubic P.  This cut isolates
the local input (the fiber bound: every value of the P-sum is taken at most
C * M^eps * |A| times) and derives the global pair bound from it by counting.

Child 1 zh: 三次多项式的值纤维界：每个取值的四元组不超过 C·M^ε·|A|。
Child 1 en: Cubic fiber bound: every value of the P-sum is taken at most C·M^eps·|A| times.
-/

open Finset
open scoped BigOperators

namespace Conjectures.Cuts

theorem Cutcb678695ff120a42465d139b
    (h1 : ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ), 2 ≤ M → ∀ A ⊆ Finset.Icc (1 : ℕ) M, ∀ s : ℤ,
        ((Fintype.piFinset (fun _ : Fin 4 => A)).filter
          (fun u : Fin 4 → ℕ => (∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) = s)).card
          ≤ C * (M : ℝ) ^ ε * (A.card : ℝ))
    (h2 : ∀ (S : Finset (Fin 4 → ℕ)) (f : (Fin 4 → ℕ) → ℤ) (K : ℕ),
      (∀ s : ℤ, (S.filter fun u => f u = s).card ≤ K) →
      ((S.product S).filter (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => f p.1 = f p.2)).card ≤ K * S.card)
    : ((∀ (x1 : Polynomial ℤ),   x1.natDegree = (3 : ℕ) →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   let x10 : ℕ → ℤ := fun (x10 : ℕ) => Polynomial.eval (↑x10 : ℤ) x1;                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   let x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), x10 (x12 x13);                   have x13 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Fin (4 : ℕ) × Fin (4 : ℕ)), x13.1 x14.1 ≠ x13.2 x14.2};                   have x14 : Finset ((Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x13 | ∀ (x15 x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x15.1 ≠ x15.2 → x16.1 ≠ x16.2 → x14.1 x15.1 + x14.1 x15.2 ≠ x14.2 x16.1 + x14.2 x16.2 ∧ x14.1 x15.1 ^ (2 : ℕ) + x14.1 x15.2 ^ (2 : ℕ) ≠ x14.2 x16.1 ^ (2 : ℕ) + x14.2 x16.2 ^ (2 : ℕ)};                   let x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x15 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x16 : Fin (4 : ℕ) × Fin (4 : ℕ)), x10 (x15.1 x16.1) = x10 (x15.2 x16.2);                   let x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ) → Prop := fun (x16 : (Fin (4 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) => ∃ (x17 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x18 : Fin (4 : ℕ) × Fin (4 : ℕ)), x17.1 ≠ x17.2 ∧ x18.1 ≠ x18.2 ∧ x10 (x16.1 x17.1) + x10 (x16.1 x17.2) = x10 (x16.2 x18.1) + x10 (x16.2 x18.2);                   (↑{x17 ∈ x14 | ¬x15 x17 ∧ ¬x16 x17}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (5 : ℕ))) := by
  intro P hdeg ε hε
  obtain ⟨C, hCpos, hC⟩ := h1 P hdeg ε hε
  refine ⟨C + 1, by linarith, ?_⟩
  intro M hM2 A hA
  dsimp only
  set T : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => A) with hT
  set K : ℕ := ⌈C * (M : ℝ) ^ ε * (A.card : ℝ)⌉₊ with hK
  have hfib : ∀ s : ℤ, (T.filter fun u => (∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) = s).card ≤ K := by
    intro s
    have hb : ((T.filter fun u => (∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) = s).card : ℝ)
        ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) := by
      rw [hT]
      exact hC M hM2 A hA s
    have hbK : ((T.filter fun u => (∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) = s).card : ℝ) ≤ (K : ℝ) :=
      le_trans hb (Nat.le_ceil _)
    exact_mod_cast hbK
  have hpair : ((T.product T).filter
      (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
        (∑ i : Fin 4, Polynomial.eval (p.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (p.2 i : ℤ) P))).card
      ≤ K * T.card := h2 T _ K hfib
  have hTcard : (T.card : ℝ) = (A.card : ℝ) ^ 4 := by
    simp [T, hT]
  have hKbound : (K : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) + 1 := by
    have := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ))
    simp only [hK]
    linarith
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ ε := by
    have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    calc (1 : ℝ) = (1 : ℝ) ^ ε := by simp
      _ ≤ (M : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hM1' hε.le
  refine le_trans (b := (((T.product T).filter (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
      (∑ i : Fin 4, Polynomial.eval (p.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (p.2 i : ℤ) P))).card : ℝ)) ?_ ?_
  · exact_mod_cast (Finset.card_le_card (by
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1.1.1, hx.1.1.2.1⟩))
  · refine le_trans (b := ((K * T.card : ℕ) : ℝ)) ?_ ?_
    · exact_mod_cast hpair
    · rw [Nat.cast_mul, hTcard]
      rcases Nat.eq_zero_or_pos A.card with hzero | hpos
      · have hA0 : (A.card : ℝ) = 0 := by simp [hzero]
        rw [hA0]
        simp
      · have hA1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hpos
        have hpow : (A.card : ℝ) ^ 4 ≤ (A.card : ℝ) ^ 5 := by
          calc (A.card : ℝ) ^ 4 = (A.card : ℝ) ^ 4 * 1 := by ring
            _ ≤ (A.card : ℝ) ^ 4 * (A.card : ℝ) := by
                exact mul_le_mul_of_nonneg_left hA1 (by positivity)
            _ = (A.card : ℝ) ^ 5 := by ring
        have hmε : (0 : ℝ) ≤ C * (M : ℝ) ^ ε := by positivity
        calc (K : ℝ) * (A.card : ℝ) ^ 4
            ≤ (C * (M : ℝ) ^ ε * (A.card : ℝ) + 1) * (A.card : ℝ) ^ 4 := by
                apply mul_le_mul_of_nonneg_right hKbound (by positivity)
          _ ≤ (C + 1) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
                nlinarith [hpow, hmε, hA1, hM1, hCpos.le,
                  pow_pos (by linarith : (0:ℝ) < (A.card:ℝ)) 4]

end Conjectures.Cuts
