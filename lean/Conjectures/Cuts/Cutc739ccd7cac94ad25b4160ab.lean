import Mathlib

-- child 1 zh: 对每个大于三的素数 p，在 p 乘 p 网格中构造无三点共线集，使点数严格大于 3p/2。裕量可以依赖于 p。
-- child 1 en: At each prime p greater than three, construct a no-three-in-line subset of the p by p grid with more than 3p/2 points. The margin may depend on p.
-- child 2 zh: 对所有充分大的模四余一素数 q，在 q 乘 q 网格中构造点数至少为 (3/2+d)q 的无三点共线集，其中 d 是同一个正数。
-- child 2 en: For all sufficiently large primes q congruent to one modulo four, construct a no-three-in-line subset of the q by q grid of size at least (3/2+d)q for one fixed positive d.
-- child 3 zh: 对每个相对误差 η∈(0,1)，每个充分大的整数 n 都有一个模四余一素数 q，满足 (1−η)n ≤ q ≤ n。
-- child 3 en: For each relative tolerance η in (0,1), every sufficiently large integer n admits a prime q congruent to one modulo four with (1−η)n ≤ q ≤ n.

set_option maxHeartbeats 500000 in
theorem Conjectures.Cuts.Cutc739ccd7cac94ad25b4160ab
    (hPointwise : ∀ p : ℕ, 3 < p → Nat.Prime p → ∃ S : Finset (ℕ × ℕ),
      ((∀ z ∈ S, z.1 < p ∧ z.2 < p) ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((↑b.1 : ℤ) - ↑a.1) * ((↑c.2 : ℤ) - ↑a.2) ≠
          ((↑b.2 : ℤ) - ↑a.2) * ((↑c.1 : ℤ) - ↑a.1)) ∧ 3 * p < 2 * S.card)
    (hClass : ∃ d : ℝ, 0 < d ∧ ∃ M : ℕ, ∀ q : ℕ, M ≤ q → Nat.Prime q →
      (∃ k : ℕ, q = 4 * k + 1) →
      ∃ S : Finset (ℕ × ℕ), ((∀ z ∈ S, z.1 < q ∧ z.2 < q) ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((↑b.1 : ℤ) - ↑a.1) * ((↑c.2 : ℤ) - ↑a.2) ≠
          ((↑b.2 : ℤ) - ↑a.2) * ((↑c.1 : ℤ) - ↑a.1)) ∧ (3 / 2 + d) * (q : ℝ) ≤ S.card)
    (hNearby : ∀ η : ℝ, 0 < η → η < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ q : ℕ, Nat.Prime q ∧ (∃ k : ℕ, q = 4 * k + 1) ∧ q ≤ n ∧ (1 - η) * (n : ℝ) ≤ q) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∀ (x2 x3 : ℕ), x2 < x3 → (3 : ℕ) < x3 → Nat.Prime x3 → ∃ (x7 : Finset (ℕ × ℕ)), ((∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ ∀ x8 ∈ x7, ∀ x10 ∈ x7, ∀ x12 ∈ x7, x8 ≠ x10 → x8 ≠ x12 → x10 ≠ x12 → ((↑x10.1 : ℤ) - (↑x8.1 : ℤ)) * ((↑x12.2 : ℤ) - (↑x8.2 : ℤ)) ≠ ((↑x10.2 : ℤ) - (↑x8.2 : ℤ)) * ((↑x12.1 : ℤ) - (↑x8.1 : ℤ))) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) ≤ (↑x7.card : ℝ)) := by
  obtain ⟨d, hd, M, hclass⟩ := hClass
  let η : ℝ := d / (2 * (3 / 2 + d))
  have hden : (0 : ℝ) < 2 * (3 / 2 + d) := by positivity
  have hη : 0 < η := div_pos hd hden
  have hηhalf : η < 1 / 2 := by
    dsimp [η]
    apply (div_lt_iff₀ hden).mpr
    linarith
  obtain ⟨N, hnear⟩ := hNearby η hη (by linarith)
  let K : ℕ := max N (2 * M)
  let smallMargin : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hsmallMargin : 0 < smallMargin := by dsimp [smallMargin]; positivity
  let margin : ℝ := min (d / 2) smallMargin
  have hmargin : 0 < margin := lt_min (by positivity) hsmallMargin
  refine ⟨margin, hmargin, fun _ p _ hp3 hp => ?_⟩
  have hp₀ : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rcases le_or_gt K p with hpK | hpK
  · obtain ⟨q, hqPrime, hqClass, hqp, hqNear⟩ := hnear p ((le_max_left _ _).trans hpK)
    have hMp : 2 * M ≤ p := (le_max_right _ _).trans hpK
    have hMpR : 2 * (M : ℝ) ≤ p := by exact_mod_cast hMp
    have hqHalf : (p : ℝ) / 2 ≤ q := by
      linarith [mul_nonneg (show 0 ≤ 1 / 2 - η by linarith) hp₀]
    have hMqR : (M : ℝ) ≤ q := by linarith
    have hMq : M ≤ q := by exact_mod_cast hMqR
    obtain ⟨S, ⟨hGrid, hNoncollinear⟩, hSize⟩ := hclass q hMq hqPrime hqClass
    refine ⟨S, ⟨?_, hNoncollinear⟩, ?_⟩
    · intro z hz
      exact ⟨(hGrid z hz).1.trans_le hqp, (hGrid z hz).2.trans_le hqp⟩
    have hcost : (3 / 2 + d) * (1 - η) = 3 / 2 + d / 2 := by
      dsimp [η]
      field_simp
      <;> ring
    have hmarginD : margin ≤ d / 2 := min_le_left (d / 2) smallMargin
    have hstart : (3 / 2 + margin) * (p : ℝ) ≤ (3 / 2 + d / 2) * (p : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hmarginD]) hp₀
    calc
      _ ≤ (3 / 2 + d / 2) * (p : ℝ) := hstart
      _ = (3 / 2 + d) * ((1 - η) * (p : ℝ)) := by rw [← mul_assoc, hcost]
      _ ≤ (3 / 2 + d) * (q : ℝ) := mul_le_mul_of_nonneg_left hqNear (by positivity)
      _ ≤ S.card := hSize
  · obtain ⟨S, hValid, hSize⟩ := hPointwise p hp3 hp
    refine ⟨S, hValid, ?_⟩
    have hSizeN : 3 * p + 1 ≤ 2 * S.card := by omega
    have hSizeR : 3 * (p : ℝ) + 1 ≤ 2 * (S.card : ℝ) := by exact_mod_cast hSizeN
    have hpK1 : (p : ℝ) ≤ (K : ℝ) + 1 := by
      exact_mod_cast (show p ≤ K + 1 by omega)
    have hmarginBound : margin * (p : ℝ) ≤ 1 / 2 := calc
      _ ≤ smallMargin * (p : ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) hp₀
      _ ≤ smallMargin * ((K : ℝ) + 1) := mul_le_mul_of_nonneg_left hpK1 hsmallMargin.le
      _ = _ := by dsimp [smallMargin]; field_simp
    linarith
