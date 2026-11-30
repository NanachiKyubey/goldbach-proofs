import Mathlib

open Finset

-- child 1 zh: 正整数是两个平方数之和，当且仅当其正因子的模四特征和为正。
-- child 1 en: A positive integer is a sum of two squares exactly when the mod-four character sum over its divisors is positive.
-- child 2 zh: 实权有限指数和平方的第 n 个傅里叶系数等于其加法卷积的第 n 项，包括两个端点。
-- child 2 en: The nth Fourier coefficient of the square of a finite exponential sum with real weights equals its additive convolution, including both endpoints.
-- child 3 zh: 以模四除数和的正部为移位素数的权，证明可容许偶数中逆傅里叶系数不超过平方根的目标个数有幂节省。
-- child 3 en: Prove a power-saving count of admissible even targets whose inverse Fourier coefficient with positive-part shifted prime divisor weights is at most the square root of the target.

theorem Conjectures.Cuts.Cutccea3fbb20f14e7d8ef23283
    (hJacobi : ∀ m : ℕ, 0 < m → ((∃ a b : ℕ, m = a^2+b^2) ↔ (0 : ℤ) < ∑ d ∈ m.divisors, (if d % 4 = 1 then (1 : ℤ) else if d % 4 = 3 then -1 else 0)))
    (hFourier : ∀ (w : ℕ → ℝ) (n : ℕ), (fun (w : ℕ → ℝ) (n : ℕ) => (∫ t : ℝ in 0..1, ((∑ j ∈ Finset.range (n+1), (w j : ℂ) * Complex.exp (2*(Real.pi:ℂ)*Complex.I*(j:ℂ)*(t:ℂ)))^2 * Complex.exp (-(2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(t:ℂ))))).re) w n = ∑ j ∈ Finset.range (n+1), w j * w (n-j))
    (hTail : let D := fun m : ℕ => ∑ d ∈ m.divisors, (if d % 4 = 1 then (1 : ℤ) else if d % 4 = 3 then -1 else 0)
      let w := fun p : ℕ => if p.Prime then (((D (p-1)).toNat : ℕ) : ℝ) else 0
      let coeff := fun (w : ℕ → ℝ) (n : ℕ) => (∫ t : ℝ in 0..1, ((∑ j ∈ Finset.range (n+1), (w j : ℂ) * Complex.exp (2*(Real.pi:ℂ)*Complex.I*(j:ℂ)*(t:ℂ)))^2 * Complex.exp (-(2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(t:ℂ))))).re
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ A : Finset ℕ,
        A ⊆ Finset.Icc 2 X → (∀ n ∈ A, Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ coeff w n ≤ Real.sqrt n) →
        (A.card : ℝ) ≤ (X : ℝ)^(1-δ)) : (let lp := fun p : ℕ => Nat.Prime p ∧ ∃ a b : ℕ, p=a^2+b^2+1; let bad := fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ ∃ p q : ℕ, lp p ∧ lp q ∧ p+q=n; ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 2 X)).card : ℝ) ≤ (X : ℝ)^(1-δ)) := by
  classical
  intro lp bad
  let D := fun m : ℕ => ∑ d ∈ m.divisors, (if d % 4 = 1 then (1 : ℤ) else if d % 4 = 3 then -1 else 0)
  let w := fun p : ℕ => if p.Prime then (((D (p-1)).toNat : ℕ) : ℝ) else 0
  obtain ⟨δ,hδ,hδ',X₀,hT⟩ := hTail
  refine ⟨δ,hδ,hδ',X₀,?_⟩
  intro X hX
  let E := @Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 2 X)
  have support (p : ℕ) (hw : w p ≠ 0) : lp p := by
    by_cases hp : p.Prime
    · have hpos : 0 < D (p-1) := by
        by_contra! hz
        exact hw (by simp [w,hp,Int.toNat_eq_zero.mpr hz])
      have hp2 := hp.two_le
      obtain ⟨a,b,hab⟩ := (hJacobi (p-1) (by omega)).mpr hpos
      exact ⟨hp,a,b,by omega⟩
    · exact (hw (by simp [w,hp])).elim
  have inc : E ⊆ Finset.Icc 2 X := by
    intro n hn
    simp only [E,Finset.mem_filter] at hn
    exact hn.1
  apply hT X hX E inc
  intro n hn
  simp only [E,Finset.mem_filter] at hn
  obtain ⟨he,h5,h8,hbad⟩ := hn.2
  refine ⟨he,h5,h8,?_⟩
  have hz : (∑ j ∈ Finset.range (n+1), w j * w (n-j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hw : w j = 0
    · rw [hw,zero_mul]
    · by_cases hv : w (n-j) = 0
      · rw [hv,mul_zero]
      · have hjn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (hbad ⟨j,n-j,support j hw,support (n-j) hv,by omega⟩).elim
  exact ((hFourier w n).trans hz).le.trans (Real.sqrt_nonneg _)
