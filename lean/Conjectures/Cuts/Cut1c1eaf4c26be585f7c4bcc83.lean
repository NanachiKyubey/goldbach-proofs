import Mathlib

/-!
Cut of `L-goldbach-cut-3f153d6d2ee00a2de9073927`.

The parent asks for a bound on the number of ordered pairs of digit quadruples
with equal `P`-sum that are not permutations of each other:

  #{(u,v) : sum P(u_i) = sum P(v_i), v not a permutation of u}
      <= C * M^eps * |A|^k,   k = 5 for deg P = 3, k = 4 otherwise.

The cut isolates the local input: how many quadruples take one fixed value of
the sum.  Once every fiber has at most `C M^eps |A|` (cubic) or `C M^eps`
(higher degree) elements, the global pair count follows by pure counting,
because the equal-value pairs are covered by the fibers and

  #{(u,v) : f u = f v} <= (max fiber size) * |A|^4.

That local statement is exactly the analytic content, while the passage from
fibers to pairs is elementary.

Child 1 zh: 三次多项式的值纤维界：每个取值的四元组不超过 C·M^ε·|A|。
Child 1 en: Cubic fiber bound: every value of the P-sum is taken at most C·M^eps·|A| times.
Child 2 zh: 四次及以上多项式的值纤维界：每个取值的四元组不超过 C·M^ε。
Child 2 en: Higher-degree fiber bound: every value of the P-sum is taken at most C·M^eps times.
-/

open Finset
open scoped BigOperators

namespace Conjectures.Cuts

/-- The cut: a fiber bound implies the frozen collision bound. -/
theorem Cut1c1eaf4c26be585f7c4bcc83
    (h1 : ∀ (P : Polynomial ℤ), P.natDegree = 3 → ∀ (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ), 3 ≤ M → ∀ A ⊆ Finset.Icc (1 : ℕ) M, ∀ s : ℤ,
        ((Fintype.piFinset (fun _ : Fin 4 => A)).filter
          (fun u : Fin 4 → ℕ => (∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) = s)).card
          ≤ C * (M : ℝ) ^ ε * (A.card : ℝ))
    (h2 : ∀ (P : Polynomial ℤ), 4 ≤ P.natDegree → ∀ (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ), 3 ≤ M → ∀ A ⊆ Finset.Icc (1 : ℕ) M, ∀ s : ℤ,
        ((Fintype.piFinset (fun _ : Fin 4 => A)).filter
          (fun u : Fin 4 → ℕ => (∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) = s)).card
          ≤ C * (M : ℝ) ^ ε)
    : (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 (2 : ℕ) + (1 : ℕ) ≤ x6 →                   ∀ x9 ⊆ Finset.Icc (1 : ℕ) x6,                     have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x9;                     have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                     ↑{x13 ∈ x11.product x11 | x12 x13.1 = x12 x13.2 ∧ ∀ (x14 : Equiv.Perm (Fin (4 : ℕ))), x13.2 ≠ x13.1 ∘ ⇑x14}.card ≤ x5 * ↑x6 ^ x3 * ↑x9.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) := by
  intro P hdeg ε hε
  have pairs_le_of_fiber : ∀ (T : Finset (Fin 4 → ℕ)) (f : (Fin 4 → ℕ) → ℤ) (K : ℕ),
      (∀ s : ℤ, (T.filter fun u => f u = s).card ≤ K) →
      ((T.product T).filter (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => f p.1 = f p.2)).card
        ≤ K * T.card := by
    intro T f K hfib
    classical
    have hsub :
        ((T.product T).filter (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => f p.1 = f p.2))
          ⊆ (T.image f).biUnion
              (fun s => (T.filter fun u => f u = s).product (T.filter fun u => f u = s)) := by
      intro p hp
      obtain ⟨hprod, heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
      refine Finset.mem_biUnion.mpr ⟨f p.1, Finset.mem_image_of_mem f h1, ?_⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨h1, rfl⟩, Finset.mem_filter.mpr ⟨h2, heq.symm⟩⟩
    have hmaps : Set.MapsTo f ↑T ↑(T.image f) := by
      rw [Finset.coe_image]
      exact Set.mapsTo_image f ↑T
    have hsum : (∑ s ∈ T.image f, (T.filter fun u => f u = s).card) = T.card :=
      (Finset.card_eq_sum_card_fiberwise hmaps).symm
    calc ((T.product T).filter (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) => f p.1 = f p.2)).card
        ≤ ((T.image f).biUnion
            (fun s => (T.filter fun u => f u = s).product (T.filter fun u => f u = s))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ s ∈ T.image f,
            ((T.filter fun u => f u = s).product (T.filter fun u => f u = s)).card :=
          Finset.card_biUnion_le
      _ = ∑ s ∈ T.image f,
            (T.filter fun u => f u = s).card * (T.filter fun u => f u = s).card := by
          refine Finset.sum_congr rfl ?_
          intro s _
          exact Finset.card_product _ _
      _ ≤ ∑ s ∈ T.image f, K * (T.filter fun u => f u = s).card := by
          refine Finset.sum_le_sum ?_
          intro s _
          exact Nat.mul_le_mul_right _ (hfib s)
      _ = K * ∑ s ∈ T.image f, (T.filter fun u => f u = s).card := by
          rw [Finset.mul_sum]
      _ = K * T.card := by rw [hsum]
  rcases eq_or_ne P.natDegree 3 with h3 | h3
  · -- cubic case: the fiber bound has the extra factor `|A|`
    obtain ⟨C, hCpos, hC⟩ := h1 P h3 ε hε
    refine ⟨C + 1, by linarith, ?_⟩
    intro M hM2 hM3 A hA
    dsimp only
    set T : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => A) with hT
    set K : ℕ := ⌈C * (M : ℝ) ^ ε * (A.card : ℝ)⌉₊ with hK
    have hfib : ∀ s : ℤ, (T.filter fun u => (∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) = s).card ≤ K := by
      intro s
      have hb : ((T.filter fun u => (∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) = s).card : ℝ)
          ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) := by
        rw [hT]
        exact hC M hM3 A hA s
      have hbK : ((T.filter fun u => (∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) = s).card : ℝ) ≤ (K : ℝ) :=
        le_trans hb (Nat.le_ceil _)
      exact_mod_cast hbK
    have hkey : ((T.product T).filter
        (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
          (∑ i : Fin 4, Polynomial.eval (p.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (p.2 i : ℤ) P))).card
        ≤ K * T.card := pairs_le_of_fiber T (fun u => ∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) K hfib
    have hsub : {x13 ∈ T.product T |
        (∑ i : Fin 4, Polynomial.eval (x13.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (x13.2 i : ℤ) P) ∧
        ∀ (x14 : Equiv.Perm (Fin 4)), x13.2 ≠ x13.1 ∘ ⇑x14}
        ⊆ (T.product T).filter
          (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
            (∑ i : Fin 4, Polynomial.eval (p.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (p.2 i : ℤ) P)) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    have hcard : ({x13 ∈ T.product T |
        (∑ i : Fin 4, Polynomial.eval (x13.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (x13.2 i : ℤ) P) ∧
        ∀ (x14 : Equiv.Perm (Fin 4)), x13.2 ≠ x13.1 ∘ ⇑x14}).card ≤ K * T.card :=
      le_trans (Finset.card_le_card hsub) hkey
    have hreal : (({x13 ∈ T.product T |
        (∑ i : Fin 4, Polynomial.eval (x13.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (x13.2 i : ℤ) P) ∧
        ∀ (x14 : Equiv.Perm (Fin 4)), x13.2 ≠ x13.1 ∘ ⇑x14}).card : ℝ)
        ≤ (K : ℝ) * (T.card : ℝ) := by
      exact_mod_cast hcard
    have hKbound : (K : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) + 1 := by
      have := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ))
      simp only [hK]
      linarith
    have hTcard : (T.card : ℝ) = (A.card : ℝ) ^ 4 := by
      simp [T, hT]
    have hA1 : (1 : ℝ) ≤ (A.card : ℝ) ∨ (A.card : ℝ) = 0 := by
      have h0 : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
      rcases Nat.eq_zero_or_pos A.card with hzero | hpos
      · right; simp [hzero]
      · left; exact_mod_cast hpos
    have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ ε := by
      have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      calc (1 : ℝ) = (1 : ℝ) ^ ε := by simp
        _ ≤ (M : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hM1' hε.le
    have hk5 : (if P.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) = 5 := if_pos h3
    rw [hk5]
    rcases hA1 with hA1 | hA0
    · have hpow : (A.card : ℝ) ^ 4 ≤ (A.card : ℝ) ^ 5 := by
        have h1 : (1 : ℝ) ≤ (A.card : ℝ) := hA1
        calc (A.card : ℝ) ^ 4 = (A.card : ℝ) ^ 4 * 1 := by ring
          _ ≤ (A.card : ℝ) ^ 4 * (A.card : ℝ) := by
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (A.card : ℝ) ^ 5 := by ring
      have hmε : (0 : ℝ) ≤ C * (M : ℝ) ^ ε := by positivity
      have hstep : (C * (M : ℝ) ^ ε * (A.card : ℝ) + 1) * (A.card : ℝ) ^ 4
          ≤ (C + 1) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := by
        have h1 : (1 : ℝ) ≤ (A.card : ℝ) := hA1
        have h2 : (1 : ℝ) ≤ (M : ℝ) ^ ε := hM1
        nlinarith [hpow, hmε, h1, h2, hCpos.le,
          pow_pos (by linarith : (0:ℝ) < (A.card:ℝ)) 4]
      calc (({x13 ∈ T.product T |
            (∑ i : Fin 4, Polynomial.eval (x13.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (x13.2 i : ℤ) P) ∧
            ∀ (x14 : Equiv.Perm (Fin 4)), x13.2 ≠ x13.1 ∘ ⇑x14}).card : ℝ)
          ≤ (K : ℝ) * (T.card : ℝ) := hreal
        _ = (K : ℝ) * (A.card : ℝ) ^ 4 := by rw [hTcard]
        _ ≤ (C * (M : ℝ) ^ ε * (A.card : ℝ) + 1) * (A.card : ℝ) ^ 4 := by
            apply mul_le_mul_of_nonneg_right hKbound (by positivity)
        _ ≤ (C + 1) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 5 := hstep
    · have hAcard0 : A.card = 0 := by exact_mod_cast hA0
      have hAe : A = ∅ := Finset.card_eq_zero.mp hAcard0
      subst hAe
      simp [T, hT]
  · -- higher degree: no extra factor
    obtain ⟨C, hCpos, hC⟩ := h2 P (by omega) ε hε
    refine ⟨C + 1, by linarith, ?_⟩
    intro M hM2 hM3 A hA
    dsimp only
    set T : Finset (Fin 4 → ℕ) := Fintype.piFinset (fun _ : Fin 4 => A) with hT
    set K : ℕ := ⌈C * (M : ℝ) ^ ε⌉₊ with hK
    have hfib : ∀ s : ℤ, (T.filter fun u => (∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) = s).card ≤ K := by
      intro s
      have hb : ((T.filter fun u => (∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) = s).card : ℝ)
          ≤ C * (M : ℝ) ^ ε := by
        rw [hT]
        exact hC M hM3 A hA s
      have hbK : ((T.filter fun u => (∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) = s).card : ℝ) ≤ (K : ℝ) :=
        le_trans hb (Nat.le_ceil _)
      exact_mod_cast hbK
    have hkey : ((T.product T).filter
        (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
          (∑ i : Fin 4, Polynomial.eval (p.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (p.2 i : ℤ) P))).card
        ≤ K * T.card := pairs_le_of_fiber T (fun u => ∑ i : Fin 4, Polynomial.eval (u i : ℤ) P) K hfib
    have hsub : {x13 ∈ T.product T |
        (∑ i : Fin 4, Polynomial.eval (x13.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (x13.2 i : ℤ) P) ∧
        ∀ (x14 : Equiv.Perm (Fin 4)), x13.2 ≠ x13.1 ∘ ⇑x14}
        ⊆ (T.product T).filter
          (fun p : (Fin 4 → ℕ) × (Fin 4 → ℕ) =>
            (∑ i : Fin 4, Polynomial.eval (p.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (p.2 i : ℤ) P)) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    have hcard : ({x13 ∈ T.product T |
        (∑ i : Fin 4, Polynomial.eval (x13.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (x13.2 i : ℤ) P) ∧
        ∀ (x14 : Equiv.Perm (Fin 4)), x13.2 ≠ x13.1 ∘ ⇑x14}).card ≤ K * T.card :=
      le_trans (Finset.card_le_card hsub) hkey
    have hreal : (({x13 ∈ T.product T |
        (∑ i : Fin 4, Polynomial.eval (x13.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (x13.2 i : ℤ) P) ∧
        ∀ (x14 : Equiv.Perm (Fin 4)), x13.2 ≠ x13.1 ∘ ⇑x14}).card : ℝ)
        ≤ (K : ℝ) * (T.card : ℝ) := by
      exact_mod_cast hcard
    have hKbound : (K : ℝ) ≤ C * (M : ℝ) ^ ε + 1 := by
      have := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ C * (M : ℝ) ^ ε)
      simp only [hK]
      linarith
    have hTcard : (T.card : ℝ) = (A.card : ℝ) ^ 4 := by
      simp [T, hT]
    have hmε1 : (1 : ℝ) ≤ (M : ℝ) ^ ε := by
      have hM1' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
      calc (1 : ℝ) = (1 : ℝ) ^ ε := by simp
        _ ≤ (M : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hM1' hε.le
    have hk4 : (if P.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) = 4 := if_neg h3
    rw [hk4]
    have hstep : (C * (M : ℝ) ^ ε + 1) * (A.card : ℝ) ^ 4
        ≤ (C + 1) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) ^ ε := hmε1
      have h2 : (0 : ℝ) ≤ (A.card : ℝ) ^ 4 := by positivity
      nlinarith [h1, h2, hCpos.le]
    calc (({x13 ∈ T.product T |
          (∑ i : Fin 4, Polynomial.eval (x13.1 i : ℤ) P) = (∑ i : Fin 4, Polynomial.eval (x13.2 i : ℤ) P) ∧
          ∀ (x14 : Equiv.Perm (Fin 4)), x13.2 ≠ x13.1 ∘ ⇑x14}).card : ℝ)
        ≤ (K : ℝ) * (T.card : ℝ) := hreal
      _ = (K : ℝ) * (A.card : ℝ) ^ 4 := by rw [hTcard]
      _ ≤ (C * (M : ℝ) ^ ε + 1) * (A.card : ℝ) ^ 4 := by
          apply mul_le_mul_of_nonneg_right hKbound (by positivity)
      _ ≤ (C + 1) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := hstep

end Conjectures.Cuts
