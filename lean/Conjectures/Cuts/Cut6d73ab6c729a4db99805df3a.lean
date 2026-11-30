import Mathlib

-- child 1 en: Express the common-prime correction as the gcd divided by its Euler totient, for every positive modulus.
-- child 1 zh: 对每个正模数，将公素因子修正写成最大公因数除以它的欧拉函数。
-- child 2 en: Under the stated zero-free hypothesis, at least half the reduced classes modulo the common divisor carry the expected normalized prime-pair mass across the two targets combined. Both targets may contribute in the same class.
-- child 2 zh: 在原题的零点假设下，模最大公因数的既约剩余类中至少一半具有足够的双目标素数配对总权重。每个剩余类内可合计两个目标的贡献。

theorem Conjectures.Cuts.Cut6d73ab6c729a4db99805df3a
    (h₁ : ∀ (N W : ℕ), 0 < W →
    (∏ p ∈ W.primeFactors, if p ∣ N then (p : ℝ) / ((p : ℝ)-1) else 1) =
      (Nat.gcd N W : ℝ) / ((Nat.gcd N W).totient : ℝ))
    (h₂ : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2) →
    let w : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
    ∃ (c : ℝ) (K : ℕ), 0 < c ∧ ∀ (N W : ℕ), K ≤ N → Even N → 2 ≤ W → Even W →
      Squarefree W → W ^ 12 ≤ N →
      let d := Nat.gcd N W
      let F := fun t r : ℕ => ∑ p ∈ (Finset.range (t+1)).filter (fun p : ℕ => p % d = r), w p * w (t-p)
      d.totient ≤ 2 * (((Finset.range d).filter (fun r : ℕ => Nat.Coprime r d)).filter
        (fun r : ℕ => c*(N:ℝ)*(d:ℝ) ≤ (d.totient:ℝ)^2 * (F N r + F (N+W) r))).card) :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (0 : ℝ) < x4.re → x4.re < (1 : ℝ) → DirichletCharacter.LFunction x3 x4 = (0 : ℂ) → x4.re = (1 / 2 : ℝ)) →   have x2 : ℕ → ℝ := fun (x2 : ℕ) => if Nat.Prime x2 then Real.log ↑x2 else (0 : ℝ);   have x3 : ℕ → ℝ := fun (x3 : ℕ) => ∑ x4 ∈ Finset.range (x3 + (1 : ℕ)), x2 x4 * x2 (x3 - x4);   ∃ (x4 : ℝ) (x5 : ℕ), (0 : ℝ) < x4 ∧ ∀ (x6 x7 : ℕ), x5 ≤ x6 → Even x6 → (2 : ℕ) ≤ x7 → Even x7 → Squarefree x7 → x7 ^ (12 : ℕ) ≤ x6 → (x4 * ↑x6 * ∏ x14 ∈ x7.primeFactors, if x14 ∣ x6 then ↑x14 / (↑x14 - (1 : ℝ)) else (1 : ℝ)) ≤ x3 x6 + x3 (x6 + x7) := by
  intro hGRH
  classical
  let w : ℕ → ℝ := fun p => if Nat.Prime p then Real.log (p : ℝ) else 0
  let R := fun t : ℕ => ∑ p ∈ Finset.range (t+1), w p*w (t-p)
  obtain ⟨c,K,hc,hclasses⟩ := h₂ hGRH
  refine ⟨c/2,K,by positivity,?_⟩
  intro N W hN hEven hW hEvenW hSq hsize
  let d := Nat.gcd N W
  let φ : ℝ := d.totient
  let F := fun t r : ℕ => ∑ p ∈ (Finset.range (t+1)).filter (fun p : ℕ => p % d = r), w p*w (t-p)
  let A := ((Finset.range d).filter (fun r : ℕ => Nat.Coprime r d)).filter
    (fun r : ℕ => c*(N:ℝ)*(d:ℝ) ≤ φ^2 * (F N r + F (N+W) r))
  have hncard : d.totient ≤ 2*A.card := hclasses N W hN hEven hW hEvenW hSq hsize
  have hcard : φ ≤ 2*(A.card:ℝ) := by dsimp only [φ]; exact_mod_cast hncard
  have hd : 0 < d := Nat.gcd_pos_of_pos_right N (by omega)
  have hφ : 0 < φ := by
    dsimp only [φ]
    exact_mod_cast Nat.totient_pos.mpr hd
  have hw (p : ℕ) : 0 ≤ w p := by
    simp only [w]
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_le hp))
    · exact le_rfl
  have hF (t : ℕ) : (∑ r ∈ A, F t r) ≤ R t := by
    dsimp only [F, R]
    rw [Finset.sum_fiberwise_eq_sum_filter (Finset.range (t+1)) A (fun p : ℕ => p % d)
        (fun p : ℕ => w p*w (t-p))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => mul_nonneg (hw p) (hw (t-p)))
  have hs : (A.card:ℝ) * (c*(N:ℝ)*(d:ℝ)) ≤ φ^2 * (R N+R (N+W)) := calc
    _ = ∑ _r ∈ A, c*(N:ℝ)*(d:ℝ) := by simp
    _ ≤ ∑ r ∈ A, φ^2*(F N r+F (N+W) r) :=
      Finset.sum_le_sum (fun r hr => (Finset.mem_filter.mp hr).2)
    _ = φ^2*((∑ r ∈ A, F N r) + ∑ r ∈ A, F (N+W) r) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hF N) (hF (N+W))) (sq_nonneg _)
  have hterm : 0 ≤ c*(N:ℝ)*(d:ℝ) := by positivity
  have hscale : φ*(c*(N:ℝ)*(d:ℝ)) ≤ φ*(2*φ*(R N + R (N+W))) := calc
    _ ≤ (2*(A.card:ℝ))*(c*(N:ℝ)*(d:ℝ)) := mul_le_mul_of_nonneg_right hcard hterm
    _ = 2*((A.card:ℝ)*(c*(N:ℝ)*(d:ℝ))) := by ring
    _ ≤ 2*(φ^2*(R N+R (N+W))) := by linarith only [hs]
    _ = _ := by ring
  have hcancel : c*(N:ℝ)*(d:ℝ) ≤ 2*φ*(R N+R (N+W)) := by
    by_contra! h
    exact (not_lt_of_ge hscale) (mul_lt_mul_of_pos_left h hφ)
  rw [h₁ N W (by omega)]
  change (c/2)*(N:ℝ)*((d:ℝ)/φ) ≤ R N+R (N+W)
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hφ).mpr
  linarith only [hcancel]
