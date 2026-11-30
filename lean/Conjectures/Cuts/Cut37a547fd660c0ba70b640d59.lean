import Mathlib

/- Parent: L-goldbach-cut-3f695e49556e5693ec83d50f (prime log-sum lower bound on 10^19 < n <= 10^20).
   The prime sum below n is theta(n - 1).  Write theta = psi - (psi - theta).
   The psi part is a published table: Broadbent, Kadiri, Lumley, Ng, Wilk, Sharper bounds for the
   Chebyshev function theta(x), Math. Comp. 90 (2021), Table 8, rows b = 40 and b = 45
   (|psi(x) - x| < eps(b,b') x for e^b <= x <= e^b', computed with the method of Buethe), of which
   only the lower side is used; [10^19, 10^20] lies inside [e^40, e^50].
   The prime power part psi - theta is elementary: Mathlib gives psi x - theta x <= 2 sqrt(x) log x
   (Chebyshev.psi_sub_theta_le), which is below 3e-8 x on this range, so child 2 is provable now.
   Glue (proved below): the prime sum equals theta(n - 1); e^40 < 10^19 and 10^20 < e^50; then
   theta(n - 1) >= (1 - 1.93378e-8 - 1e-7)(n - 1) >= (1 - 2e-7) n because n > 10^19. -/

-- child 1 zh: BKLNW 2021（Math. Comp. 90）表 8 的 b = 40、45 两行（下侧）：e^40 ≤ x ≤ e^45 时 x − ψ(x) < 1.93378e-8·x，e^45 ≤ x ≤ e^50 时 x − ψ(x) < 1.09073e-8·x。
-- child 1 en: Rows b = 40 and b = 45 of BKLNW 2021 (Math. Comp. 90) Table 8, lower side: x - psi(x) < 1.93378e-8 x for e^40 <= x <= e^45 and x - psi(x) < 1.09073e-8 x for e^45 <= x <= e^50.
-- child 2 zh: 素数幂部分（初等，现在可证）：10^19 ≤ x ≤ 10^20 时 ψ(x) − θ(x) ≤ 1e-7·x（由 Mathlib 的 ψ − θ ≤ 2√x·log x 得到）。
-- child 2 en: Prime power part (elementary, provable now): for 10^19 <= x <= 10^20, psi(x) - theta(x) <= 1e-7 x (from the Mathlib bound psi - theta <= 2 sqrt(x) log x).

theorem Conjectures.Cuts.Cut37a547fd660c0ba70b640d59
    (hTable : ∀ (x1 : ℝ),
      (Real.exp (40 : ℝ) ≤ x1 → x1 ≤ Real.exp (45 : ℝ) → x1 - Chebyshev.psi x1 < 1.93378e-8 * x1) ∧
      (Real.exp (45 : ℝ) ≤ x1 → x1 ≤ Real.exp (50 : ℝ) → x1 - Chebyshev.psi x1 < 1.09073e-8 * x1))
    (hPrimePowers : ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (20 : ℕ) →
      Chebyshev.psi x1 - Chebyshev.theta x1 ≤ 1e-7 * x1) :
    (∀ (x1 : ℕ), (10 : ℕ) ^ (19 : ℕ) < x1 → x1 ≤ (10 : ℕ) ^ (20 : ℕ) → ((1 : ℝ) - 2e-7) * ↑x1 ≤ ∑ x4 ∈ Finset.range x1 with Nat.Prime x4, Real.log ↑x4) := by
  intro n hn1 hn2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hfilt : (Finset.range (m + 1)).filter Nat.Prime = (Finset.Ioc 0 m).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2.pos, by omega⟩, h2⟩
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨by omega, h3⟩
  have hsum : (∑ x4 ∈ Finset.range (m + 1) with Nat.Prime x4, Real.log (x4 : ℝ))
      = Chebyshev.theta (m : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast, hfilt]
  rw [hsum]
  have hm1 : (10 : ℕ) ^ (19 : ℕ) ≤ m := by omega
  have hm2 : m + 1 ≤ (10 : ℕ) ^ (20 : ℕ) := hn2
  have hy1 : (10 : ℝ) ^ (19 : ℕ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hy2 : (m : ℝ) + 1 ≤ (10 : ℝ) ^ (20 : ℕ) := by exact_mod_cast hm2
  have he40 : Real.exp 40 ≤ (10 : ℝ) ^ (19 : ℕ) := by
    have h1 : Real.exp 40 = Real.exp 1 ^ (40 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have : Real.exp 1 ^ (40 : ℕ) < (2.7182818286 : ℝ) ^ (40 : ℕ) :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
    have h2 : (2.7182818286 : ℝ) ^ (40 : ℕ) < (10 : ℝ) ^ (19 : ℕ) := by norm_num
    linarith
  have he50 : (10 : ℝ) ^ (20 : ℕ) ≤ Real.exp 50 := by
    have h1 : Real.exp 50 = Real.exp 1 ^ (50 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have : (2.7182818283 : ℝ) ^ (50 : ℕ) < Real.exp 1 ^ (50 : ℕ) :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    have h2 : (10 : ℝ) ^ (20 : ℕ) < (2.7182818283 : ℝ) ^ (50 : ℕ) := by norm_num
    linarith
  have hlow : Real.exp 40 ≤ (m : ℝ) := le_trans he40 hy1
  have hhigh : (m : ℝ) ≤ Real.exp 50 := by linarith
  obtain ⟨r1, r2⟩ := hTable (m : ℝ)
  have hpsi : (m : ℝ) - Chebyshev.psi (m : ℝ) < 1.93378e-8 * (m : ℝ) := by
    by_cases h45 : (m : ℝ) ≤ Real.exp 45
    · exact r1 hlow h45
    · have h := r2 (le_of_lt (not_le.mp h45)) hhigh
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
      linarith
  have hpp := hPrimePowers (m : ℝ) hy1 (by linarith)
  have hy1' : (10000000000000000000 : ℝ) ≤ (m : ℝ) := by
    calc (10000000000000000000 : ℝ) = (10 : ℝ) ^ (19 : ℕ) := by norm_num
      _ ≤ (m : ℝ) := hy1
  have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hc]
  linarith only [hpsi, hpp, hy1']
