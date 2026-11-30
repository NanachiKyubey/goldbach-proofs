import Mathlib

/- Parent: L-goldbach-cut-1a5a2eb9a0aba45e92aea7ec (upper theta error bound on the tail x above 10^20).
   Split along the two kinds of explicit prime number theorem input that exist in the literature.
   Up to e^1000 the bound comes from the zero-based numerical method of Buethe, tabulated in
   Broadbent, Kadiri, Lumley, Ng, Wilk, Sharper bounds for the Chebyshev function theta(x),
   Math. Comp. 90 (2021), Table 8 (|psi(x) - x| < eps(b,b') x for e^b <= x <= e^b'; rows b = 45, 50
   and the rows b = 100, ..., 900, whose largest entry is the b = 100 value).  Beyond e^1000 it comes
   from the zero-free-region estimate of Dusart, Explicit estimates of some functions over primes,
   Ramanujan J. 45 (2018), Theorem 4.2 (row k = 4: |theta(x) - x| < 151.3 x / log^4 x for x >= 2;
   quoted as Lemma 1 in Axler, Integers 18 (2018), A52).  Neither input alone suffices: the Dusart
   bound is 3.4e-5 x at x = 10^20, far above the target 2.2e-8 x, and Table 8 stops at e^26000.
   Glue (proved below): theta <= psi; 10^20 > e^45; eps(b,b') log x <= 1e-6 on each row; and
   151.3 / log^3 x <= 1.6e-7 once log x >= 1000. -/

-- child 1 zh: BKLNW 2021（Math. Comp. 90）表 8 的 Büthe 方法行（上侧）：e^45..e^50、e^50..e^100、e^100..e^1000 上 ψ(x) − x 分别小于 1.09073e-8·x、1.11990e-9·x、2.45299e-12·x（后者是 b = 100 至 900 各行的最大值）。
-- child 1 en: Buethe-method rows of BKLNW 2021 (Math. Comp. 90) Table 8, upper side: on e^45..e^50, e^50..e^100 and e^100..e^1000, psi(x) - x is below 1.09073e-8 x, 1.11990e-9 x and 2.45299e-12 x respectively (the last is the largest entry of the rows b = 100 to 900).
-- child 2 zh: Dusart 2018（Ramanujan J. 45）定理 4.2 的 k = 4 行：对一切 x ≥ 2，|θ(x) − x| < 151.3·x/log⁴x（Axler 2018，Integers 18 A52，引理 1 照录此表）。
-- child 2 en: Dusart 2018 (Ramanujan J. 45), Theorem 4.2, row k = 4: for every x >= 2, |theta(x) - x| < 151.3 x / log^4 x (reproduced as Lemma 1 of Axler 2018, Integers 18 A52).

theorem Conjectures.Cuts.Cut167c0ec859a5eaa81d3a20ff
    (hTable : ∀ (x1 : ℝ),
      (Real.exp (45 : ℝ) ≤ x1 → x1 ≤ Real.exp (50 : ℝ) → Chebyshev.psi x1 - x1 < 1.09073e-8 * x1) ∧
      (Real.exp (50 : ℝ) ≤ x1 → x1 ≤ Real.exp (100 : ℝ) → Chebyshev.psi x1 - x1 < 1.11990e-9 * x1) ∧
      (Real.exp (100 : ℝ) ≤ x1 → x1 ≤ Real.exp (1000 : ℝ) → Chebyshev.psi x1 - x1 < 2.45299e-12 * x1))
    (hDusart : ∀ (x1 : ℝ), (2 : ℝ) ≤ x1 →
      |Chebyshev.theta x1 - x1| < 151.3 * x1 / Real.log x1 ^ (4 : ℕ)) :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (20 : ℕ) < x1 → Chebyshev.theta x1 - x1 ≤ 1e-6 * x1 / Real.log x1) := by
  intro x hx
  have he45 : Real.exp 45 < (10 : ℝ) ^ (20 : ℕ) := by
    have h1 : Real.exp 45 = Real.exp 1 ^ (45 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    calc Real.exp 1 ^ (45 : ℕ) < (2.7182818286 : ℝ) ^ (45 : ℕ) :=
          pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      _ < (10 : ℝ) ^ (20 : ℕ) := by norm_num
  have hxpos : 0 < x := lt_trans (by positivity) hx
  have hx45 : Real.exp 45 ≤ x := le_of_lt (lt_trans he45 hx)
  have hL45 : (45 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx45
  have hLpos : 0 < Real.log x := by linarith
  have htp : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
  rw [le_div_iff₀ hLpos]
  by_cases hbig : (1000 : ℝ) ≤ Real.log x
  · -- Dusart range
    have h2 : (2 : ℝ) ≤ x := by
      have : (2 : ℝ) ≤ Real.exp 45 := by
        have := Real.add_one_le_exp (45 : ℝ); linarith
      linarith
    have hD := (abs_lt.mp (hDusart x h2)).2
    have hL4pos : 0 < Real.log x ^ (4 : ℕ) := by positivity
    have hL3 : (1000000000 : ℝ) ≤ Real.log x ^ (3 : ℕ) := by
      have : (1000 : ℝ) ^ (3 : ℕ) ≤ Real.log x ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hbig 3
      norm_num at this; linarith
    -- 151.3 x / L^4 * L <= 1e-6 x
    have key : 151.3 * x / Real.log x ^ (4 : ℕ) * Real.log x ≤ 1e-6 * x := by
      have e : 151.3 * x / Real.log x ^ (4 : ℕ) * Real.log x
          = 151.3 * x / Real.log x ^ (3 : ℕ) := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith
    have hθ : (Chebyshev.theta x - x) * Real.log x ≤ 151.3 * x / Real.log x ^ (4 : ℕ) * Real.log x :=
      mul_le_mul_of_nonneg_right hD.le hLpos.le
    linarith
  · -- table range
    replace hbig := not_le.mp hbig
    have hx1000 : x ≤ Real.exp 1000 := (Real.log_le_iff_le_exp hxpos).mp hbig.le
    obtain ⟨r1, r2, r3⟩ := hTable x
    by_cases h50 : Real.log x ≤ 50
    · have hx50 : x ≤ Real.exp 50 := (Real.log_le_iff_le_exp hxpos).mp h50
      have hb := r1 hx45 hx50
      have : (Chebyshev.theta x - x) * Real.log x ≤ 1.09073e-8 * x * Real.log x :=
        mul_le_mul_of_nonneg_right (by linarith) hLpos.le
      have : 1.09073e-8 * x * Real.log x ≤ 1.09073e-8 * x * 50 :=
        mul_le_mul_of_nonneg_left h50 (by positivity)
      nlinarith
    · replace h50 := not_le.mp h50
      have hx50 : Real.exp 50 ≤ x := ((Real.le_log_iff_exp_le hxpos).mp h50.le)
      by_cases h100 : Real.log x ≤ 100
      · have hx100 : x ≤ Real.exp 100 := (Real.log_le_iff_le_exp hxpos).mp h100
        have hb := r2 hx50 hx100
        have : (Chebyshev.theta x - x) * Real.log x ≤ 1.11990e-9 * x * Real.log x :=
          mul_le_mul_of_nonneg_right (by linarith) hLpos.le
        have : 1.11990e-9 * x * Real.log x ≤ 1.11990e-9 * x * 100 :=
          mul_le_mul_of_nonneg_left h100 (by positivity)
        nlinarith
      · replace h100 := not_le.mp h100
        have hx100 : Real.exp 100 ≤ x := ((Real.le_log_iff_exp_le hxpos).mp h100.le)
        have hb := r3 hx100 hx1000
        have : (Chebyshev.theta x - x) * Real.log x ≤ 2.45299e-12 * x * Real.log x :=
          mul_le_mul_of_nonneg_right (by linarith) hLpos.le
        have : 2.45299e-12 * x * Real.log x ≤ 2.45299e-12 * x * 1000 :=
          mul_le_mul_of_nonneg_left hbig.le (by positivity)
        nlinarith
