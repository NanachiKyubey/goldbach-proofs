import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- child 1 zh: 在充分大的两倍素数边长 2q 上构造无三点共线集，超过三半密度一个固定正裕量。
-- child 1 en: Construct caps at sides 2q for all sufficiently large primes q with a fixed positive density gain above three halves.
-- child 2 zh: 把边长 m 的无三点共线集裁剪到 n 时，损失至多四倍边长之差。
-- child 2 en: Crop a cap from side m to side n, losing at most four points per unit decrease in side length.

theorem Conjectures.Cuts.Cut006faebced18ffea927439c6
    (hEven : ∃ e : ℝ, 0 < e ∧ ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → Nat.Prime q →
      ∃ S : Finset (ℕ × ℕ), (∀ z ∈ S, z.1 < 2*q ∧ z.2 < 2*q) ∧
        (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
          ((↑b.1 : ℤ)-↑a.1)*((↑c.2 : ℤ)-↑a.2) ≠
          ((↑b.2 : ℤ)-↑a.2)*((↑c.1 : ℤ)-↑a.1)) ∧
        (3/2+e) * ((2*q : ℕ) : ℝ) ≤ (S.card : ℝ))
    (hCrop : ∀ (n m : ℕ) (S : Finset (ℕ × ℕ)), n ≤ m →
      (∀ z ∈ S, z.1 < m ∧ z.2 < m) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
        ((↑b.1 : ℤ)-↑a.1)*((↑c.2 : ℤ)-↑a.2) ≠
        ((↑b.2 : ℤ)-↑a.2)*((↑c.1 : ℤ)-↑a.1)) →
      ∃ T : Finset (ℕ × ℕ), T ⊆ S ∧ (∀ z ∈ T, z.1 < n ∧ z.2 < n) ∧
        S.card ≤ T.card + 4*(m-n)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → Nat.Prime x3 → (∃ (x6 : ℕ), x3 = (4 : ℕ) * x6 + (1 : ℕ)) → ∃ (x7 : Finset (ℕ × ℕ)), ((∀ x8 ∈ x7, x8.1 < x3 ∧ x8.2 < x3) ∧ ∀ x8 ∈ x7, ∀ x10 ∈ x7, ∀ x12 ∈ x7, x8 ≠ x10 → x8 ≠ x12 → x10 ≠ x12 → ((↑x10.1 : ℤ) - (↑x8.1 : ℤ)) * ((↑x12.2 : ℤ) - (↑x8.2 : ℤ)) ≠ ((↑x10.2 : ℤ) - (↑x8.2 : ℤ)) * ((↑x12.1 : ℤ) - (↑x8.1 : ℤ))) ∧ ((3 / 2 : ℝ) + x1) * (↑x3 : ℝ) ≤ (↑x7.card : ℝ)) := by
  obtain ⟨e, he, Q, hQ⟩ := hEven
  let η : ℝ := e/8
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨x, hx⟩ := Filter.eventually_atTop.mp (Nat.eventually_exists_prime_mem_Ioc hη)
  obtain ⟨M, hM⟩ := exists_nat_gt (2*x)
  refine ⟨e/2, by positivity, max M (2*Q), ?_⟩
  intro n hn _ _
  have hMn : M ≤ n := (le_max_left _ _).trans hn
  have hMnR : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hMn
  obtain ⟨q, hPrime, hlo, hhi⟩ := hx ((n : ℝ)/2) (by linarith only [hM, hMnR])
  have hnq : n ≤ 2*q := by
    exact_mod_cast (show (n : ℝ) ≤ 2*(q : ℝ) by linarith only [hlo])
  have hClose : ((2*q : ℕ) : ℝ) ≤ (1+η)*(n : ℝ) := by
    push_cast
    nlinarith only [hhi]
  have hqQ : Q ≤ q := by
    have hQn : 2*Q ≤ n := (le_max_right _ _).trans hn
    omega
  obtain ⟨S, hSB, hSN, hSize⟩ := hQ q hqQ hPrime
  obtain ⟨T, hTS, hTB, hCost⟩ := hCrop n (2*q) S hnq hSB hSN
  refine ⟨T, ⟨hTB, ?_⟩, ?_⟩
  · intro a ha b hb c hc hab hac hbc
    exact hSN a (hTS ha) b (hTS hb) c (hTS hc) hab hac hbc
  · have hSizeN : (3/2+e)*(n : ℝ) ≤ (3/2+e) * ((2*q : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hnq) (by positivity)
    have hCostR : (S.card : ℝ) ≤ (T.card : ℝ) + ((4*(2*q-n) : ℕ) : ℝ) := by
      exact_mod_cast hCost
    have hCast : ((4*(2*q-n) : ℕ) : ℝ) = 4 * (((2*q : ℕ) : ℝ) - (n : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hnq]
      norm_num
    rw [hCast] at hCostR
    have hBound : 4 * (((2*q : ℕ) : ℝ) - (n : ℝ)) ≤ (e/2)*(n : ℝ) := by
      dsimp [η] at hClose
      nlinarith only [hClose]
    nlinarith only [hSizeN, hSize, hCostR, hBound]
