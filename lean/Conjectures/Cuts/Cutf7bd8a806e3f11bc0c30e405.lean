import Mathlib

/-! Long-window Goldbach exceptions, settled by two published power-saving theorems.

Child 1 is the main theorem of A. Languasco, On the exceptional set of Goldbach's
problem in short intervals, Monatsh. Math. 141 (2004), 147-169: there is an effectively
computable delta > 0 such that, for X^(7/24 + 7 delta) <= H <= X, the number of even
n in [X, X + H] that are not sums of two primes is O(H^(1 - delta/600)).  The proof
localises one prime at size Y = X^(7/8 + 7 delta + eps) <= X, so the delta it produces
satisfies 7 delta < 1/8, which is recorded as delta < 1/56.  Then 7/24 + 7 delta < 1/2,
so every window with H >= sqrt X is covered.

Child 2 is the main theorem of H. L. Montgomery and R. C. Vaughan, The exceptional set
in Goldbach's problem, Acta Arith. 27 (1975), 353-370: E(X) = O(X^(1 - delta)) for an
effective delta > 0 (decreasing delta only weakens the bound, so delta < 1 is harmless).

Windows with 2H <= x are the Languasco interval [x - H, x].  Longer windows are split at
x - floor(x/2): the lower part lies in [1, ceil(x/2)] and is bounded by Montgomery-Vaughan,
the upper part is a Languasco window of length floor(x/2).  The exponent 7/120 + eps of
the parent is not used, because the condition H >= sqrt x is stronger. -/

-- child 1 zh: Languasco (2004, Monatsh. Math. 141, 147-169) 主定理：存在 0 < δ < 1/56，使对充分大的 X 与 X^(7/24+7δ) ≤ H ≤ X，区间 [X, X+H] 中不是两素数之和的偶数个数不超过 C·H^(1-δ/600)。
-- child 1 en: Languasco (2004, Monatsh. Math. 141, 147-169), main theorem: for some 0 < delta < 1/56, all large X and X^(7/24+7 delta) <= H <= X, at most C H^(1-delta/600) even n in [X, X+H] fail to be sums of two primes.
-- child 2 zh: Montgomery–Vaughan (1975, Acta Arith. 27, 353-370) 主定理：存在 0 < δ < 1，使对充分大的 X，不超过 X 的哥德巴赫例外偶数个数至多为 C·X^(1-δ)。
-- child 2 en: Montgomery-Vaughan (1975, Acta Arith. 27, 353-370), main theorem: for some 0 < delta < 1 and all large X, at most C X^(1-delta) even n <= X fail to be sums of two primes.

theorem Conjectures.Cuts.Cutf7bd8a806e3f11bc0c30e405
    (hLang : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 56 ∧ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X H : ℕ,
      X₀ ≤ X → H ≤ X → (0 : ℝ) ≤ (H : ℝ) - (X : ℝ) ^ ((7 / 24 : ℝ) + 7 * δ) →
      (((Finset.Icc X (X + H)).filter (fun n => 4 ≤ n ∧ Even n ∧
        ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p)))).card : ℝ) ≤
        C * (H : ℝ) ^ (1 - δ / 600))
    (hMV : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Icc 1 X).filter (fun n => 4 ≤ n ∧ Even n ∧
        ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p)))).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ)) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ (x7 x8 : ℕ), x6 ≤ x7 → x8 ≤ x7 → (↑x7 : ℝ) ^ ((7 / 120 : ℝ) + x1) < (↑x8 : ℝ) → (↑x7 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x8 : ℝ) → (↑{x13 ∈ Finset.Icc (x7 - x8) x7 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}.card : ℝ) ≤ x5 * (↑x8 : ℝ) ^ ((1 : ℝ) - x4)) := by
  obtain ⟨δ, hδ0, hδ56, C, hC, X₀, hL⟩ := hLang
  obtain ⟨η, hη0, hη1, D, hD, Y₀, hM⟩ := hMV
  intro ε _ _
  have ha0 : 0 < min (δ / 600) η := lt_min (by positivity) hη0
  have haδ : min (δ / 600) η ≤ δ / 600 := min_le_left _ _
  have haη : min (δ / 600) η ≤ η := min_le_right _ _
  refine ⟨min (δ / 600) η, C + D, ha0, lt_of_le_of_lt haη hη1, by positivity,
    2 * X₀ + 2 * Y₀ + 16, ?_⟩
  intro x H hx hHx _ hsqrt
  have hx16 : 16 ≤ x := by omega
  have hxR : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx16
  have hsq : Real.sqrt (x : ℝ) ≤ (H : ℝ) := by rwa [Real.sqrt_eq_rpow]
  have h4 : (4 : ℝ) ≤ Real.sqrt (x : ℝ) := by
    have h := Real.sqrt_le_sqrt hxR
    have e : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by linarith
  have hexp : (7 / 24 : ℝ) + 7 * δ ≤ 1 / 2 := by linarith
  have hexp0 : (0 : ℝ) ≤ (7 / 24 : ℝ) + 7 * δ := by positivity
  have key : ∀ X : ℕ, X ≤ x → (X : ℝ) ^ ((7 / 24 : ℝ) + 7 * δ) ≤ Real.sqrt (x : ℝ) := by
    intro X hX
    calc (X : ℝ) ^ ((7 / 24 : ℝ) + 7 * δ) ≤ (x : ℝ) ^ ((7 / 24 : ℝ) + 7 * δ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hX) hexp0
      _ ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      _ = Real.sqrt (x : ℝ) := (Real.sqrt_eq_rpow _).symm
  have hbL : (0 : ℝ) ≤ 1 - δ / 600 := by linarith
  have hbM : (0 : ℝ) ≤ 1 - η := by linarith
  have hHL : (H : ℝ) ^ (1 - δ / 600) ≤ (H : ℝ) ^ ((1 : ℝ) - min (δ / 600) η) :=
    Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have hHM : (H : ℝ) ^ (1 - η) ≤ (H : ℝ) ^ ((1 : ℝ) - min (δ / 600) η) :=
    Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have hHa0 : (0 : ℝ) ≤ (H : ℝ) ^ ((1 : ℝ) - min (δ / 600) η) := Real.rpow_nonneg (by positivity) _
  by_cases hcase : 2 * H ≤ x
  · have hXH : x - H + H = x := Nat.sub_add_cancel hHx
    have hIcc : Finset.Icc (x - H) x = Finset.Icc (x - H) (x - H + H) := by rw [hXH]
    rw [hIcc]
    have h1 := hL (x - H) H (by omega) (by omega) (sub_nonneg.mpr ((key (x - H) (by omega)).trans hsq))
    have h2 : C * (H : ℝ) ^ (1 - δ / 600) ≤ C * (H : ℝ) ^ ((1 : ℝ) - min (δ / 600) η) :=
      mul_le_mul_of_nonneg_left hHL hC.le
    have h3 : C * (H : ℝ) ^ ((1 : ℝ) - min (δ / 600) η) ≤
        (C + D) * (H : ℝ) ^ ((1 : ℝ) - min (δ / 600) η) :=
      mul_le_mul_of_nonneg_right (by linarith) hHa0
    exact h1.trans (h2.trans h3)
  · push Not at hcase
    have hm8 : 8 ≤ x / 2 := by omega
    have h2m : x ≤ 2 * (x / 2) + 1 := by omega
    have hmm : x ≤ (x / 2) * (x / 2) := by nlinarith
    have hsqm : Real.sqrt (x : ℝ) ≤ ((x / 2 : ℕ) : ℝ) := by
      have hc : (x : ℝ) ≤ ((x / 2 : ℕ) : ℝ) * ((x / 2 : ℕ) : ℝ) := by exact_mod_cast hmm
      calc Real.sqrt (x : ℝ) ≤ Real.sqrt (((x / 2 : ℕ) : ℝ) * ((x / 2 : ℕ) : ℝ)) :=
            Real.sqrt_le_sqrt hc
        _ = ((x / 2 : ℕ) : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)
    have hsub : (Finset.Icc (x - H) x).filter (fun n => 4 ≤ n ∧ Even n ∧
        ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))) ⊆
        (Finset.Icc 1 (x - x / 2)).filter (fun n => 4 ≤ n ∧ Even n ∧
          ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))) ∪
        (Finset.Icc (x - x / 2) (x - x / 2 + x / 2)).filter (fun n => 4 ≤ n ∧ Even n ∧
          ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p))) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
      by_cases hle : n ≤ x - x / 2
      · exact Or.inl ⟨⟨by omega, hle⟩, hn.2⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hn.2⟩
    have hcardN := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard : (((Finset.Icc (x - H) x).filter (fun n => 4 ≤ n ∧ Even n ∧
        ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p)))).card : ℝ) ≤
        (((Finset.Icc 1 (x - x / 2)).filter (fun n => 4 ≤ n ∧ Even n ∧
          ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p)))).card : ℝ) +
        (((Finset.Icc (x - x / 2) (x - x / 2 + x / 2)).filter (fun n => 4 ≤ n ∧ Even n ∧
          ∀ p ∈ Finset.range (n + 1), ¬(Nat.Prime p ∧ Nat.Prime (n - p)))).card : ℝ) := by
      exact_mod_cast hcardN
    have hA := hM (x - x / 2) (by omega)
    have hB := hL (x - x / 2) (x / 2) (by omega) (by omega) (sub_nonneg.mpr ((key (x - x / 2) (by omega)).trans hsqm))
    have hXlo : ((x - x / 2 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show x - x / 2 ≤ H by omega)
    have hmlo : ((x / 2 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show x / 2 ≤ H by omega)
    have hA2 : D * ((x - x / 2 : ℕ) : ℝ) ^ (1 - η) ≤ D * (H : ℝ) ^ ((1 : ℝ) - min (δ / 600) η) :=
      mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (Nat.cast_nonneg _) hXlo hbM).trans hHM) hD.le
    have hB2 : C * ((x / 2 : ℕ) : ℝ) ^ (1 - δ / 600) ≤
        C * (H : ℝ) ^ ((1 : ℝ) - min (δ / 600) η) :=
      mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (Nat.cast_nonneg _) hmlo hbL).trans hHL) hC.le
    have hsum : D * (H : ℝ) ^ ((1 : ℝ) - min (δ / 600) η) +
        C * (H : ℝ) ^ ((1 : ℝ) - min (δ / 600) η) =
        (C + D) * (H : ℝ) ^ ((1 : ℝ) - min (δ / 600) η) := by ring
    linarith
