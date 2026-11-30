import Mathlib

-- child 1 zh: 删点引理：任意每列至多两点的四抛物线格点子集 T，都存在保持每列至多两点且无整数共线三元组的子集 S，满足 |T| ≤ |S| + 严格字典序共线三元组数。
-- child 1 en: Deletion lemma: every T ⊆ Fin p × Fin 4 with at most 2 points per column has a collinear-free subset S ⊆ T with |T| ≤ |S| + #(ordered collinear triples in T).
-- child 2 zh: 松弛抛物线构造：存在 d > 0 与无界素数 p 及四条平移抛物线上的每列至多两点集 T，满足 (3/2 + d)p + #(T 中严格字典序共线三元组) ≤ |T|。
-- child 2 en: Relaxed parabola construction: there exists d > 0 and unbounded primes p with 4 shifted parabolas and T (≤ 2 per column) satisfying (3/2 + d)p + #(ordered collinear triples in T) ≤ |T|.

theorem Conjectures.Cuts.Cut764c93c8758e707b0ce1e228
    (h₁ : ∀ (p : ℕ) (a b : ZMod p) (c : Fin 4 → ZMod p) (T : Finset (Fin p × Fin 4)),
      let phi : Fin p × Fin 4 → ℕ × ℕ := fun u =>
        (u.1.val, (a * (u.1.val : ZMod p) ^ 2 + b * (u.1.val : ZMod p) + c u.2).val)
      let triples := (T ×ˢ (T ×ˢ T)).filter (fun t =>
        (t.1.1 < t.2.1.1 ∨ t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2) ∧
        (t.2.1.1 < t.2.2.1 ∨ t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2) ∧
        ((phi t.2.1).1 - (phi t.1).1 : ℤ) * ((phi t.2.2).2 - (phi t.1).2 : ℤ) =
          ((phi t.2.1).2 - (phi t.1).2 : ℤ) * ((phi t.2.2).1 - (phi t.1).1 : ℤ))
      ∃ (S : Finset (Fin p × Fin 4)),
        S ⊆ T ∧
        (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
          u ≠ v → u ≠ w → v ≠ w →
          ((phi v).1 - (phi u).1 : ℤ) * ((phi w).2 - (phi u).2 : ℤ) ≠
            ((phi v).2 - (phi u).2 : ℤ) * ((phi w).1 - (phi u).1 : ℤ)) ∧
        T.card ≤ S.card + triples.card)
    (h₂ : ∃ (d : ℝ), 0 < d ∧ ∀ (B : ℕ), ∃ (p : ℕ),
      B < p ∧ Nat.Prime p ∧
      ∃ (a b : ZMod p), a ≠ 0 ∧ ∃ (c : Fin 4 → ZMod p), Function.Injective c ∧
        let phi : Fin p × Fin 4 → ℕ × ℕ := fun u =>
          (u.1.val, (a * (u.1.val : ZMod p) ^ 2 + b * (u.1.val : ZMod p) + c u.2).val)
        ∃ (T : Finset (Fin p × Fin 4)),
          (∀ col : Fin p, {u ∈ T | u.1 = col}.card ≤ 2) ∧
          let triples := (T ×ˢ (T ×ˢ T)).filter (fun t =>
            (t.1.1 < t.2.1.1 ∨ t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2) ∧
            (t.2.1.1 < t.2.2.1 ∨ t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2) ∧
            ((phi t.2.1).1 - (phi t.1).1 : ℤ) * ((phi t.2.2).2 - (phi t.1).2 : ℤ) =
              ((phi t.2.1).2 - (phi t.1).2 : ℤ) * ((phi t.2.2).1 - (phi t.1).1 : ℤ))
          ((3 / 2 : ℝ) + d) * (p : ℝ) + (triples.card : ℝ) ≤ (T.card : ℝ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧
      ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ Nat.Prime x3 ∧
        ∃ (x4 : ZMod x3) (x5 : ZMod x3), x4 ≠ (0 : ZMod x3) ∧
          ∃ (x6 : Fin (4 : ℕ) → ZMod x3), Function.Injective x6 ∧
            have x7 : Fin x3 × Fin (4 : ℕ) → ℕ × ℕ := fun (x7 : Fin x3 × Fin (4 : ℕ)) =>
              ((↑x7.1 : ℕ), (x4 * (↑(↑x7.1 : ℕ) : ZMod x3) ^ (2 : ℕ) + x5 * (↑(↑x7.1 : ℕ) : ZMod x3) + x6 x7.2).val);
            ∃ (x8 : Finset (Fin x3 × Fin (4 : ℕ))),
              (∀ (x9 : Fin x3), {x10 ∈ x8 | x10.1 = x9}.card ≤ (2 : ℕ)) ∧
              ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) ≤ (↑x8.card : ℝ) ∧
              ∀ x9 ∈ x8, ∀ x11 ∈ x8, ∀ x13 ∈ x8,
                x9 ≠ x11 → x9 ≠ x13 → x11 ≠ x13 →
                ((↑(x7 x11).1 : ℤ) - (↑(x7 x9).1 : ℤ)) * ((↑(x7 x13).2 : ℤ) - (↑(x7 x9).2 : ℤ)) ≠
                  ((↑(x7 x11).2 : ℤ) - (↑(x7 x9).2 : ℤ)) * ((↑(x7 x13).1 : ℤ) - (↑(x7 x9).1 : ℤ))) := by
  obtain ⟨d, hd, h₂'⟩ := h₂
  refine ⟨d, hd, fun B => ?_⟩
  obtain ⟨p, hpB, hp, a, b, ha, c, hc, T, hTcol, hTcard⟩ := h₂' B
  obtain ⟨S, hST, hSno3, hScard⟩ := h₁ p a b c T
  refine ⟨p, hpB, hp, a, b, ha, c, hc, S, ?_, ?_, hSno3⟩
  · intro col
    exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hST)) (hTcol col)
  · dsimp only at hScard hTcard
    have hScardR : (T.card : ℝ) ≤ (S.card : ℝ) + (((T ×ˢ (T ×ˢ T)).filter (fun t =>
      (t.1.1 < t.2.1.1 ∨ t.1.1 = t.2.1.1 ∧ t.1.2 < t.2.1.2) ∧
      (t.2.1.1 < t.2.2.1 ∨ t.2.1.1 = t.2.2.1 ∧ t.2.1.2 < t.2.2.2) ∧
      (((t.2.1.1.val : ℕ) : ℤ) - ((t.1.1.val : ℕ) : ℤ)) *
        ((((a * (t.2.2.1.val : ZMod p) ^ 2 + b * (t.2.2.1.val : ZMod p) + c t.2.2.2).val : ℕ) : ℤ) -
          (((a * (t.1.1.val : ZMod p) ^ 2 + b * (t.1.1.val : ZMod p) + c t.1.2).val : ℕ) : ℤ)) =
      ((((a * (t.2.1.1.val : ZMod p) ^ 2 + b * (t.2.1.1.val : ZMod p) + c t.2.1.2).val : ℕ) : ℤ) -
        (((a * (t.1.1.val : ZMod p) ^ 2 + b * (t.1.1.val : ZMod p) + c t.1.2).val : ℕ) : ℤ)) *
        (((t.2.2.1.val : ℕ) : ℤ) - ((t.1.1.val : ℕ) : ℤ)))).card : ℝ) := by
      exact_mod_cast hScard
    linarith
