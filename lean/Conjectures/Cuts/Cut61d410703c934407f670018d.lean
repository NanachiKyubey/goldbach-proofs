import Mathlib

-- child 1 en: Construct unbounded three-color grid templates. Erasing any color leaves twice the side length with at most two points on each axis line. For the oblique triples, total plus monochromatic minus rainbow has a fixed linear saving below three halves of the side length.
-- child 1 zh: 构造无界三色方格模板，删去任一色后恰余两倍边长个点且每行每列至多两点。斜向三元组总数加单色数减三色数须比边长的二分之三倍少固定线性余量。
-- child 2 en: For every finite three-colored grid set, erasing one color leaves a number of oblique triples whose triple, plus the original rainbow count, is at most the original total plus its monochromatic count.
-- child 2 zh: 对任一有限三色格点集，可整色删去一类点，使保留下来的斜向三元组数的三倍加原三色三元组数，不超过原三元组总数加原单色三元组数。

theorem Conjectures.Cuts.Cut61d410703c934407f670018d
    (h₁ : let triples := fun S : Finset (ℕ × ℕ) =>
        ((S ×ˢ S) ×ˢ S).filter (fun t => t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
          t.1.1.2 ≠ t.1.2.2 ∧
          ((t.1.2.1 : ℤ) - t.1.1.1) * ((t.2.2 : ℤ) - t.1.1.2) =
          ((t.1.2.2 : ℤ) - t.1.1.2) * ((t.2.1 : ℤ) - t.1.1.1));
      ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧
        ∃ (U : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → Fin 3),
          (∀ p ∈ U, p.1 < n ∧ p.2 < n) ∧
          (∀ i : Fin 3, let V := U.filter (fun p => c p ≠ i);
            V.card = 2*n ∧ (∀ x : ℕ, (V.filter (fun p => p.1 = x)).card ≤ 2) ∧
              (∀ y : ℕ, (V.filter (fun p => p.2 = y)).card ≤ 2)) ∧
          (let T := triples U;
           let mono := T.filter (fun t => c t.1.1 = c t.1.2 ∧ c t.1.2 = c t.2);
           let rainbow := T.filter (fun t =>
             c t.1.1 ≠ c t.1.2 ∧ c t.1.1 ≠ c t.2 ∧ c t.1.2 ≠ c t.2);
           (T.card : ℝ) + mono.card + 3*δ*n ≤ (rainbow.card : ℝ) + (3/2:ℝ)*n))
    (h₂ : let triples := fun S : Finset (ℕ × ℕ) =>
        ((S ×ˢ S) ×ˢ S).filter (fun t => t.1.1.1 < t.1.2.1 ∧ t.1.2.1 < t.2.1 ∧
          t.1.1.2 ≠ t.1.2.2 ∧
          ((t.1.2.1 : ℤ) - t.1.1.1) * ((t.2.2 : ℤ) - t.1.1.2) =
          ((t.1.2.2 : ℤ) - t.1.1.2) * ((t.2.1 : ℤ) - t.1.1.1));
      ∀ (U : Finset (ℕ × ℕ)) (c : (ℕ × ℕ) → Fin 3),
      let T := triples U;
      let mono := T.filter (fun t => c t.1.1 = c t.1.2 ∧ c t.1.2 = c t.2);
      let rainbow := T.filter (fun t =>
        c t.1.1 ≠ c t.1.2 ∧ c t.1.1 ≠ c t.2 ∧ c t.1.2 ≠ c t.2);
      ∃ i : Fin 3, 3 * (triples (U.filter (fun p => c p ≠ i))).card + rainbow.card ≤
        T.card + mono.card) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ ∃ (x4 : Finset (ℕ × ℕ)), (∀ x5 ∈ x4, x5.1 < x3 ∧ x5.2 < x3) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) + (↑(∑ x5 ∈ Finset.range x3, ({x6 ∈ x4 | x6.1 = x5}.card - (2 : ℕ))) : ℝ) + (↑(∑ x5 ∈ Finset.range x3, ({x6 ∈ x4 | x6.2 = x5}.card - (2 : ℕ))) : ℝ) + (↑{x5 ∈ (x4 ×ˢ x4) ×ˢ x4 | x5.1.1.1 < x5.1.2.1 ∧ x5.1.2.1 < x5.2.1 ∧ x5.1.1.2 ≠ x5.1.2.2 ∧ ((↑x5.1.2.1 : ℤ) - (↑x5.1.1.1 : ℤ)) * ((↑x5.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) = ((↑x5.1.2.2 : ℤ) - (↑x5.1.1.2 : ℤ)) * ((↑x5.2.1 : ℤ) - (↑x5.1.1.1 : ℤ))}.card : ℝ) ≤ (↑x4.card : ℝ)) := by
  obtain ⟨δ, hδ, family⟩ := h₁
  refine ⟨δ, hδ, ?_⟩
  intro B
  obtain ⟨n, hn, U, c, hgrid, hcaps, hbudget⟩ := family B
  obtain ⟨i, hcut⟩ := h₂ U c
  let V := U.filter (fun p => c p ≠ i)
  obtain ⟨hcard, hcol, hrow⟩ := hcaps i
  refine ⟨n, hn, V, (fun p hp => hgrid p (Finset.mem_filter.mp hp).1), ?_⟩
  have hc : ∑ x ∈ Finset.range n, ((V.filter (fun p => p.1 = x)).card - 2) = 0 :=
    Finset.sum_eq_zero (fun x _ => Nat.sub_eq_zero_of_le (hcol x))
  have hr : ∑ y ∈ Finset.range n, ((V.filter (fun p => p.2 = y)).card - 2) = 0 :=
    Finset.sum_eq_zero (fun y _ => Nat.sub_eq_zero_of_le (hrow y))
  rw [hc, hr]
  have hv : (V.card : ℝ) = 2*(n:ℝ) := by exact_mod_cast hcard
  rw [hv]
  push_cast at *
  have hcutReal := Nat.cast_le (α := ℝ) |>.mpr hcut
  push_cast at hcutReal
  dsimp only [V]
  linarith only [hbudget, hcutReal]
