import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.Cuts.Cut61f8e8be44c87433ee8258fe :
  (∀ n : ℕ, (10 ^ 9 : ℕ) ≤ n → n ≤ (10 ^ 10 : ℕ) → (n = (10 ^ 9 : ℕ) ∨ IsPrimePow n) → Chebyshev.psi (n : ℝ) ≤ (n : ℝ) + 0.94 * √(n : ℝ)) →
  (∀ n : ℕ, (10 ^ 9 : ℕ) < n → n ≤ (10 ^ 10 : ℕ) → (n = (10 ^ 10 : ℕ) ∨ IsPrimePow n) → (n : ℝ) - 0.94 * √(n : ℝ) ≤ Chebyshev.psi ((n - 1 : ℕ) : ℝ)) →
  ∀ (x1 : ℝ), (10 : ℝ) ^ (9 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1 := by
  have psiStable (k : ℕ) (h : ¬IsPrimePow (k + 1)) :
      Chebyshev.psi ((k + 1 : ℕ) : ℝ) = Chebyshev.psi (k : ℝ) := by
    simp only [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    rw [Finset.sum_Icc_succ_top (Nat.zero_le (k + 1))]
    simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]

  have lowerMono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
      x - 0.94 * √x ≤ y - 0.94 * √y := by
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hy0 := hx0.trans hxy
    have hs : (1 : ℝ) ≤ √x := by simpa using Real.sqrt_le_sqrt hx
    have hd := sub_nonneg.mpr (Real.sqrt_le_sqrt hxy)
    have hp : 0 ≤ √y + √x - 0.94 := by linarith [Real.sqrt_nonneg y]
    nlinarith only [mul_nonneg hd hp, Real.sq_sqrt hx0, Real.sq_sqrt hy0]

  have fromJumpChecks (a b : ℕ) (ha : 1 ≤ a) (hab : a < b)
      (up : ∀ n : ℕ, a ≤ n → n ≤ b → (n = a ∨ IsPrimePow n) →
        Chebyshev.psi (n : ℝ) ≤ (n : ℝ) + 0.94 * √(n : ℝ))
      (lo : ∀ n : ℕ, a < n → n ≤ b → (n = b ∨ IsPrimePow n) →
        (n : ℝ) - 0.94 * √(n : ℝ) ≤ Chebyshev.psi ((n - 1 : ℕ) : ℝ))
      (x : ℝ) (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
      |Chebyshev.psi x - x| ≤ 0.94 * √x := by
    have upper (n : ℕ) (han : a ≤ n) : n ≤ b →
        Chebyshev.psi (n : ℝ) ≤ (n : ℝ) + 0.94 * √(n : ℝ) := by
      induction n, han using Nat.le_induction with
      | base => exact fun h => up a le_rfl h (Or.inl rfl)
      | succ k hak ih =>
        intro hkb
        by_cases hp : IsPrimePow (k + 1)
        · exact up (k + 1) (by omega) hkb (Or.inr hp)
        · rw [psiStable k hp]
          have hstep : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          exact (ih (by omega)).trans (add_le_add hstep
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hstep) (by norm_num)))
    have lower (n : ℕ) (han : a < n) (hnb : n ≤ b) :
        (n : ℝ) - 0.94 * √(n : ℝ) ≤ Chebyshev.psi ((n - 1 : ℕ) : ℝ) := by
      refine Nat.decreasingInduction' (m := n) (n := b) (motive := fun k : ℕ =>
        (k : ℝ) - 0.94 * √(k : ℝ) ≤ Chebyshev.psi ((k - 1 : ℕ) : ℝ))
        ?_ hnb (lo b hab le_rfl (Or.inl rfl))
      intro k hkb hnk ih
      by_cases hp : IsPrimePow k
      · exact lo k (by omega) (by omega) (Or.inr hp)
      · have hk : k - 1 + 1 = k := by omega
        have flat : Chebyshev.psi (k : ℝ) = Chebyshev.psi ((k - 1 : ℕ) : ℝ) := by
          simpa only [hk] using psiStable (k - 1) (by simpa only [hk] using hp)
        have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
        have step : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        have nextBound : ((k + 1 : ℕ) : ℝ) - 0.94 * √((k + 1 : ℕ) : ℝ) ≤ Chebyshev.psi (k : ℝ) := by
          simpa using ih
        exact (lowerMono h1 step).trans (nextBound.trans flat.le)
    have h1a : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have h1x := h1a.trans hax
    have hx0 : 0 ≤ x := zero_le_one.trans h1x
    let k := ⌊x⌋₊
    have hka : a ≤ k := Nat.le_floor hax
    have hkx : (k : ℝ) ≤ x := Nat.floor_le hx0
    have hkn : x < ((k + 1 : ℕ) : ℝ) := by simpa [k] using Nat.lt_floor_add_one x
    have hkb : k ≤ b := by exact_mod_cast (hkx.trans hxb)
    apply abs_le.mpr
    constructor
    · by_cases he : k = b
      · have heq : x = (b : ℝ) := le_antisymm hxb (by simpa only [he] using hkx)
        have hpre : ((b - 1 : ℕ) : ℝ) ≤ x := by rw [heq]; exact_mod_cast Nat.sub_le b 1
        have lowerAtX := (lower b hab le_rfl).trans (Chebyshev.psi_mono hpre)
        rw [← heq] at lowerAtX
        linarith only [lowerAtX]
      · have before : ((k + 1 : ℕ) : ℝ) - 0.94 * √((k + 1 : ℕ) : ℝ) ≤ Chebyshev.psi (k : ℝ) := by
          simpa using lower (k + 1) (by omega) (by omega)
        have lx := (lowerMono h1x hkn.le).trans (before.trans (Chebyshev.psi_mono hkx))
        linarith only [lx]
    · have px : Chebyshev.psi x = Chebyshev.psi (k : ℝ) := Chebyshev.psi_eq_psi_coe_floor x
      have ux := (upper k hka hkb).trans (add_le_add hkx
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hkx) (by norm_num : (0 : ℝ) ≤ 0.94)))
      rw [← px] at ux
      linarith only [ux]
  intro up lo x hx hy
  apply fromJumpChecks (10 ^ 9 : ℕ) (10 ^ 10 : ℕ) (by norm_num) (by norm_num) up lo x
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hx
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hy
