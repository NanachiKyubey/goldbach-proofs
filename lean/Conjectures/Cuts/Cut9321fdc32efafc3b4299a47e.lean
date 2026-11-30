import Mathlib

-- child 1 zh: 对任意素数 p、非零二次系数 A、一次系数 b、单射平移族 L 与候选点 u，若存在不同于 u 的候选点 v 与 u 满足非竖直直线方程 a * (y v - y u) = s * (x v - x u)（a ≠ 0），则可将该直线方程等价约化为满足 1 ≤ a' < p、|s'| < p 且 a' 与 |s'| 互素的整数斜率参数 (a', s')。
-- child 1 en: For any prime p, nonzero quadratic coefficient A, linear coefficient b, injective shift family L, and candidate point u, if some candidate point v distinct from u satisfies a nonvertical line equation a * (y v - y u) = s * (x v - x u) with a nonzero, then the line equation is equivalent on all candidate points to one with coprime integer slope parameters 1 <= a' < p and |s'| < p.
-- child 2 zh: 在无界素数边长的四条平移抛物线上，每列选两点并给全部候选点排定次序；除去少于半个边长且留有固定比例余量的例外点，每个候选点在每条由满足 1 ≤ a' < p、|s'| < p 且 gcd(a', |s'|) = 1 的有界互素斜率确定的非竖直直线上至多有一个后继。
-- child 2 en: Choose two points per column on four translated parabolas at unbounded primes and rank them; outside an exceptional set smaller than (1/2 - d) * p, each point has at most one later candidate on every nonvertical line given by bounded coprime slope parameters 1 <= a' < p and |s'| < p.

theorem Conjectures.Cuts.Cut9321fdc32efafc3b4299a47e
  (h1 :
    ∀ (p : ℕ), Nat.Prime p →
      ∀ (A b : ZMod p), A ≠ (0 : ZMod p) →
        ∀ (L : Fin (4 : ℕ) → ZMod p), Function.Injective L →
          let x : Fin p × Fin (4 : ℕ) → ℤ := fun u => ↑↑u.1
          let y : Fin p × Fin (4 : ℕ) → ℤ := fun u => ↑(A * ↑↑u.1 ^ (2 : ℕ) + b * ↑↑u.1 + L u.2).val
          ∀ (u : Fin p × Fin (4 : ℕ)) (a s : ℤ), a ≠ (0 : ℤ) →
            (∃ (v : Fin p × Fin (4 : ℕ)), v ≠ u ∧ a * (y v - y u) = s * (x v - x u)) →
            ∃ (a' : ℕ) (s' : ℤ),
              (1 : ℕ) ≤ a' ∧ a' < p ∧ |s'| < (p : ℤ) ∧ Nat.Coprime a' s'.natAbs ∧
              ∀ (w : Fin p × Fin (4 : ℕ)), a * (y w - y u) = s * (x w - x u) ↔ (a' : ℤ) * (y w - y u) = s' * (x w - x u))
  (h2 :
    ∃ (δ : ℝ), (0 : ℝ) < δ ∧
      ∀ (B : ℕ), ∃ (p : ℕ), B < p ∧ Nat.Prime p ∧
        ∃ (A b : ZMod p), A ≠ (0 : ZMod p) ∧
          ∃ (L : Fin (4 : ℕ) → ZMod p), Function.Injective L ∧
            let x : Fin p × Fin (4 : ℕ) → ℤ := fun u => ↑↑u.1
            let y : Fin p × Fin (4 : ℕ) → ℤ := fun u => ↑(A * ↑↑u.1 ^ (2 : ℕ) + b * ↑↑u.1 + L u.2).val
            ∃ (T E : Finset (Fin p × Fin (4 : ℕ))) (r : Fin p × Fin (4 : ℕ) → ℕ),
              Function.Injective r ∧
              T.card = (2 : ℕ) * p ∧
              (∀ (c : Fin p), {u ∈ T | u.1 = c}.card ≤ (2 : ℕ)) ∧
              (E.card : ℝ) ≤ ((1 / 2 : ℝ) - δ) * (p : ℝ) ∧
              ∀ u ∈ T \ E, ∀ (a' : ℕ) (s' : ℤ),
                (1 : ℕ) ≤ a' → a' < p → |s'| < (p : ℤ) → Nat.Coprime a' s'.natAbs →
                {v ∈ T | r u < r v ∧ (a' : ℤ) * (y v - y u) = s' * (x v - x u)}.card ≤ (1 : ℕ)) :
  (∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     ∀ (x2 : ℕ),       ∃ (x3 : ℕ),         x2 < x3 ∧           Nat.Prime x3 ∧             ∃ (x4 : ZMod x3) (x5 : ZMod x3),               x4 ≠ (0 : ZMod x3) ∧                 ∃ (x6 : Fin (4 : ℕ) → ZMod x3),                   Function.Injective x6 ∧                     have x7 : Fin x3 × Fin (4 : ℕ) → ℤ := fun (x7 : Fin x3 × Fin (4 : ℕ)) => ↑↑x7.1;                     have x8 : Fin x3 × Fin (4 : ℕ) → ℤ := fun (x8 : Fin x3 × Fin (4 : ℕ)) => ↑(x4 * ↑↑x8.1 ^ (2 : ℕ) + x5 * ↑↑x8.1 + x6 x8.2).val;                     ∃ (x9 : Finset (Fin x3 × Fin (4 : ℕ))) (x10 : Finset (Fin x3 × Fin (4 : ℕ))) (x11 : Fin x3 × Fin (4 : ℕ) → ℕ), Function.Injective x11 ∧ x9.card = (2 : ℕ) * x3 ∧ (∀ (x12 : Fin x3), {x13 ∈ x9 | x13.1 = x12}.card ≤ (2 : ℕ)) ∧ ↑x10.card ≤ ((1 / 2 : ℝ) - x1) * ↑x3 ∧ ∀ x12 ∈ x9 \ x10, ∀ (x14 x15 : ℤ), x14 ≠ (0 : ℤ) → {x17 ∈ x9 | x11 x12 < x11 x17 ∧ x14 * (x8 x17 - x8 x12) = x15 * (x7 x17 - x7 x12)}.card ≤ (1 : ℕ)) := by
  rcases h2 with ⟨δ, hδ, hmain⟩
  refine ⟨δ, hδ, fun B => ?_⟩
  rcases hmain B with ⟨p, hBp, hp, A, b, hA, L, hL, T, E, r, hr, hTcard, hcol, hEcard, hlines⟩
  refine ⟨p, hBp, hp, A, b, hA, L, hL, T, E, r, hr, hTcard, hcol, hEcard, ?_⟩
  intro u hu a s ha
  set S : Finset (Fin p × Fin 4) :=
    {v ∈ T | r u < r v ∧
      a * (↑(A * ↑↑v.1 ^ (2 : ℕ) + b * ↑↑v.1 + L v.2).val -
           ↑(A * ↑↑u.1 ^ (2 : ℕ) + b * ↑↑u.1 + L u.2).val) =
      s * (↑↑v.1 - ↑↑u.1)}
  by_cases hS : S.Nonempty
  · rcases hS with ⟨v, hv⟩
    have hv' := (Finset.mem_filter.mp hv).2
    have hne : v ≠ u := by
      intro hvu
      subst hvu
      exact lt_irrefl (r v) hv'.1
    rcases h1 p hp A b hA L hL u a s ha ⟨v, hne, hv'.2⟩ with
      ⟨a', s', ha1, hap, hs, hcop, hiff⟩
    have hSeq : S =
        {w ∈ T | r u < r w ∧
          (a' : ℤ) * (↑(A * ↑↑w.1 ^ (2 : ℕ) + b * ↑↑w.1 + L w.2).val -
                      ↑(A * ↑↑u.1 ^ (2 : ℕ) + b * ↑↑u.1 + L u.2).val) =
          s' * (↑↑w.1 - ↑↑u.1)} := by
      refine Finset.filter_congr fun w _ => ?_
      exact and_congr_right fun _ => hiff w
    rw [hSeq]
    exact hlines u hu a' s' ha1 hap hs hcop
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp
