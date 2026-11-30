import Mathlib

-- The parent reduction is PR #4087. Discussion #5449 suggests the parity detector.
-- child 1 zh: 对充分大的偶数，中央窗口左侧为原来的粗半素数，右侧最小素因子超过 n 的八分之三次幂时，候选数至多为终筛体积的十分之九。
-- child 1 en: For all sufficiently large even targets the central rough semiprimes with a complement rough beyond the three-eighths power number at most nine tenths of the terminal sieve volume.
-- child 2 zh: 在同一个非对称粗筛集合上，充分大偶数的反射 Liouville 和不低于终筛体积的负五十分之十九。
-- child 2 en: On that same asymmetric rough set the reflected Liouville sum is eventually at least minus nineteen fiftieths of the terminal sieve volume along even targets.

theorem Conjectures.Cuts.Cut773622e29b7acddc3fa3491f
    (hCount :
      let I := fun n : ℕ => Finset.Icc ((n + 2) / 3) (2 * n / 3)
      let side := fun n : ℕ => (I n).filter (fun u =>
        ⌊(n : ℝ) ^ (1/3 : ℝ)⌋₊ < u.minFac ∧
          Nat.Prime u.minFac ∧ Nat.Prime (u / u.minFac))
      let A := fun n : ℕ => (side n).filter (fun u =>
        ⌊(n : ℝ) ^ (3/8 : ℝ)⌋₊ < (n-u).minFac)
      let V := fun n : ℕ => ((I n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
        ∏ q ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬ q ∣ n, (1 - 2 / (q : ℝ))
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ((A n).card : ℝ) ≤ (9/10 : ℝ) * V n)
    (hSigned :
      let I := fun n : ℕ => Finset.Icc ((n + 2) / 3) (2 * n / 3)
      let side := fun n : ℕ => (I n).filter (fun u =>
        ⌊(n : ℝ) ^ (1/3 : ℝ)⌋₊ < u.minFac ∧
          Nat.Prime u.minFac ∧ Nat.Prime (u / u.minFac))
      let A := fun n : ℕ => (side n).filter (fun u =>
        ⌊(n : ℝ) ^ (3/8 : ℝ)⌋₊ < (n-u).minFac)
      let V := fun n : ℕ => ((I n).card : ℝ) * (n.totient : ℝ) / (n : ℝ) *
        ∏ q ∈ (Finset.Icc 2 n.sqrt).filter Nat.Prime with ¬ q ∣ n, (1 - 2 / (q : ℝ))
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        -(19/50 : ℝ) * V n ≤ (A n).sum (fun u => (ArithmeticFunction.liouville (n-u) : ℝ))) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (↑{x9 ∈ x3 x6 | Nat.Prime (x6 - x9)}.card : ℝ) ≤ (16 / 25 : ℝ) * x4 x6) := by
  classical
  intro I cube side V
  obtain ⟨Nc, hc⟩ := hCount
  obtain ⟨Ns, hs⟩ := hSigned
  refine ⟨max 64 (max Nc Ns), ?_⟩
  intro n hn heven
  have hn64 : 64 ≤ n := by omega
  let A := (side n).filter fun u => ⌊(n : ℝ) ^ (3/8 : ℝ)⌋₊ < (n-u).minFac
  have hC : (A.card : ℝ) ≤ (9/10 : ℝ) * V n := hc n (by omega) heven
  have hS : -(19/50 : ℝ) * V n ≤ A.sum (fun u => (ArithmeticFunction.liouville (n-u) : ℝ)) :=
    hs n (by omega) heven
  have coarse (u : ℕ) (hu : u ≤ 2*n/3) (hp : (n-u).Prime) :
      ⌊(n : ℝ) ^ (3/8 : ℝ)⌋₊ < (n-u).minFac := by
    rw [hp.minFac_eq]
    apply (Nat.floor_lt (Real.rpow_nonneg (by positivity) _)).2
    have hx : (16 : ℝ) ≤ n := by exact_mod_cast (show 16 ≤ n by omega)
    have hc' : (n : ℝ) ≤ 3 * ((n-u : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 3*(n-u) by omega)
    have h4 : (4 : ℝ) ≤ Real.sqrt n :=
      (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
    calc
      (n : ℝ) ^ (3/8 : ℝ) ≤ Real.sqrt n := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ < ((n-u : ℕ) : ℝ) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity),
          mul_nonneg (sub_nonneg.mpr h4) (Real.sqrt_nonneg (n : ℝ))]
  have hP : A.filter (fun u => Nat.Prime (n-u)) =
      (side n).filter (fun u => Nat.Prime (n-u)) := by
    ext u
    constructor
    · intro h
      obtain ⟨ha, hp⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, hp⟩
    · intro h
      obtain ⟨hu, hp⟩ := Finset.mem_filter.mp h
      have hi : u ∈ I n := (Finset.mem_filter.mp hu).1
      have htop : u ≤ 2*n/3 := (Finset.mem_Icc.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu, coarse u htop hp⟩, hp⟩
  have sign_le (m : ℕ) : (ArithmeticFunction.liouville m : ℝ) ≤ 1 := by
    by_cases hm : m = 0
    · subst m
      norm_num
    rw [ArithmeticFunction.liouville_apply hm]
    have hsign : (-1 : ℤ) ^ ArithmeticFunction.cardFactors m ≤ 1 := calc
      _ ≤ |(-1 : ℤ) ^ ArithmeticFunction.cardFactors m| := le_abs_self _
      _ = 1 := by simp [abs_pow]
    exact_mod_cast hsign
  have detect (m : ℕ) :
      2 * (if m.Prime then (1 : ℝ) else 0) ≤ 1 - (ArithmeticFunction.liouville m : ℝ) := by
    by_cases hp : m.Prime
    · norm_num [hp, ArithmeticFunction.liouville_apply hp.ne_zero,
        ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hp]
    · simp only [ite_eq_right hp, mul_zero]
      linarith only [sign_le m]
  have hD : 2 * ((A.filter (fun u => Nat.Prime (n-u))).card : ℝ) ≤
      (A.card : ℝ) - A.sum (fun u => (ArithmeticFunction.liouville (n-u) : ℝ)) := calc
    _ = A.sum (fun u => 2 * (if (n-u).Prime then (1 : ℝ) else 0)) := by
      rw [Finset.natCast_card_filter, Finset.mul_sum]
    _ ≤ A.sum (fun u => 1 - (ArithmeticFunction.liouville (n-u) : ℝ)) :=
      Finset.sum_le_sum (fun u _ => detect (n-u))
    _ = _ := by simp [Finset.sum_sub_distrib]
  rw [hP] at hD
  linarith only [hD, hC, hS]
