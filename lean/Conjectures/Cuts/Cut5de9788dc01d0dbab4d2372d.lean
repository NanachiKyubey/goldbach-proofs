import Mathlib

-- child 1 zh: 在 GRH 下，对 100 ≤ y、模数 3 ≤ d 且 d² < y 的任意非主特征 χ mod d，扭曲 von Mangoldt 和的范数不超过 √y(log²y/(8π) + log d·log y/(2π) + 3/4·log y + 1/2·log d)。
-- child 1 en: Under GRH, for 100 <= y, modulus 3 <= d with d^2 < y, and every non-principal character chi mod d, the twisted von Mangoldt sum satisfies the Grenie-Molteni bound.
-- child 2 zh: 在 GRH 下，对 100 ≤ y、模数 3 ≤ d 且 d² < y，主特征 χ₀ mod d 满足 ‖ψ(y,χ₀) − y‖ ≤ √y·log²y/(8π) + ω(d)·log y。
-- child 2 en: Under GRH, for 100 <= y, modulus 3 <= d with d^2 < y, the principal character mod d satisfies the Schoenfeld bound plus the imprimitive defect omega(d) log y.

theorem Conjectures.Cuts.Cut5de9788dc01d0dbab4d2372d
    (hNonPrin : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
        (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
          DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3] (x5 : DirichletCharacter ℂ x3),
        (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) ^ (2 : ℕ) < x2 →
        x5 ≠ (1 : DirichletCharacter ℂ x3) →
        ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊, ↑(ArithmeticFunction.vonMangoldt x9) * x5 ↑x9‖ ≤
          √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3))
    (hPrin : (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
        (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
          DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℝ) (x3 : ℕ) [x4 : NeZero x3],
        (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) ^ (2 : ℕ) < x2 →
        ‖(∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊,
            ↑(ArithmeticFunction.vonMangoldt x9) * (1 : DirichletCharacter ℂ x3) ↑x9) - (x2 : ℂ)‖ ≤
          √x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) +
            (x3.primeFactors.card : ℝ) * Real.log x2) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → ↑x3 ^ (2 : ℕ) < x2 → -(√x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) + Real.log ↑x3 * Real.log x2 / ((2 : ℝ) * Real.pi) + (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log ↑x3)) ≤ ∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x9 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x9 - x2 / ↑x3.totient) := by
  classical
  intro hGRH x d a hx hd ha hsq
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨hd0.ne'⟩
  have hphi : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hsx : 0 ≤ √x := Real.sqrt_nonneg x
  have hpow : 2 ^ d.primeFactors.card ≤ d := by
    have h1 : ∏ _p ∈ d.primeFactors, 2 ≤ ∏ p ∈ d.primeFactors, p :=
      Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    have h2 : ∏ p ∈ d.primeFactors, p ≤ d :=
      Nat.le_of_dvd hd0 (Nat.prod_primeFactors_dvd d)
    simpa [Finset.prod_const] using h1.trans h2
  have hlog2_le : (d.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (d : ℝ) := by
    have hpowR : ((2 : ℝ) ^ d.primeFactors.card) ≤ (d : ℝ) := by exact_mod_cast hpow
    calc
      (d.primeFactors.card : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ d.primeFactors.card) := by
        rw [Real.log_pow]
      _ ≤ Real.log (d : ℝ) := Real.log_le_log (pow_pos (by norm_num) _) hpowR
  have hsqrt10 : (10 : ℝ) ≤ √x := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcoef : (1 : ℝ) ≤ √x * Real.log 2 / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have homega : (d.primeFactors.card : ℝ) * Real.log x ≤
      √x * (Real.log (d : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) := by
    have h1 : (d.primeFactors.card : ℝ) * Real.log x ≤
        (d.primeFactors.card : ℝ) * (√x * Real.log 2 / (2 * Real.pi) * Real.log x) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hlogx hcoef) (Nat.cast_nonneg _)
    have h2 : (d.primeFactors.card : ℝ) * (√x * Real.log 2 / (2 * Real.pi) * Real.log x) =
        ((d.primeFactors.card : ℝ) * Real.log 2) * (√x * Real.log x / (2 * Real.pi)) := by
      ring
    have h3 : ((d.primeFactors.card : ℝ) * Real.log 2) * (√x * Real.log x / (2 * Real.pi)) ≤
        Real.log (d : ℝ) * (√x * Real.log x / (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_right hlog2_le (by positivity)
    have h4 : Real.log (d : ℝ) * (√x * Real.log x / (2 * Real.pi)) =
        √x * (Real.log (d : ℝ) * Real.log x / ((2 : ℝ) * Real.pi)) := by
      ring
    have h5 : (0 : ℝ) ≤ √x * ((3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) := by
      positivity
    linarith [h1.trans (h2 ▸ h3), h4]
  set B : ℝ := √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
      Real.log (d : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) with hB
  have hBsplit : B = √x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) +
      √x * (Real.log (d : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) := by
    rw [hB]
    ring
  have hpoint : ∀ χ : DirichletCharacter ℂ d,
      ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ ↑n) -
        (if χ = 1 then (x : ℂ) else 0)‖ ≤ B := by
    intro χ
    by_cases hχ : χ = 1
    · subst hχ
      simp only [↓reduceIte]
      have h1 := hPrin hGRH x d hx hd hsq
      rw [hBsplit]
      linarith
    · have h1 := hNonPrin hGRH x d χ hx hd hsq hχ
      simp only [hχ, ↓reduceIte, sub_zero]
      exact h1
  have from_character_mean : ∀ (I : Finset ℕ) (B' : ℝ),
      (∑ χ : DirichletCharacter ℂ d,
        ‖(∑ n ∈ I, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ ↑n) -
          (if χ = 1 then (x : ℂ) else 0)‖ ≤ (d.totient : ℝ) * B') →
      |(∑ n ∈ I.filter (fun n => Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n) -
        x / (d.totient : ℝ)| ≤ B' := by
    intro I B' H
    let A : ZMod d := (a : ZMod d)
    have hu : IsUnit A := (ZMod.isUnit_iff_coprime a d).mpr ha
    let coeff (χ : DirichletCharacter ℂ d) := χ A⁻¹
    let psi (χ : DirichletCharacter ℂ d) :=
      ∑ n ∈ I, (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ ↑n
    let mean (χ : DirichletCharacter ℂ d) : ℂ := if χ = 1 then x else 0
    let ap := ∑ n ∈ I.filter (fun n => Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n
    have hp : 0 < (d.totient : ℝ) := hphi
    have orth : ∑ χ : DirichletCharacter ℂ d, coeff χ * psi χ = (d.totient : ℂ) * (ap : ℂ) := by
      simp only [psi, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [ap, Complex.ofReal_sum, Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      have hr : ∑ χ : DirichletCharacter ℂ d, coeff χ * χ ↑n =
          if A = (n : ZMod d) then (d.totient : ℂ) else 0 :=
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu n
      calc
        (∑ χ : DirichletCharacter ℂ d,
            coeff χ * ((↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ ↑n)) =
            (∑ χ : DirichletCharacter ℂ d, coeff χ * χ ↑n) *
              (↑(ArithmeticFunction.vonMangoldt n) : ℂ) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = _ := by
          rw [hr]
          by_cases ha' : Nat.ModEq d n a
          · have e : A = (n : ZMod d) := ((ZMod.natCast_eq_natCast_iff ..).mpr ha').symm
            simp [ha', e]
          · have e : A ≠ (n : ZMod d) := fun h => ha' ((ZMod.natCast_eq_natCast_iff ..).mp h.symm)
            simp [ha', e]
    have principal : ∑ χ : DirichletCharacter ℂ d, coeff χ * mean χ = (x : ℂ) := by
      simp only [mean, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hui : IsUnit A⁻¹ := by
        rw [← hu.unit_spec, ZMod.inv_coe_unit]
        exact (hu.unit⁻¹).isUnit
      rw [show coeff 1 = 1 from MulChar.one_apply hui, one_mul]
    have eqn : ∑ χ : DirichletCharacter ℂ d, coeff χ * (psi χ - mean χ) =
        (d.totient : ℂ) * (ap : ℂ) - x := by
      simp only [mul_sub, Finset.sum_sub_distrib, orth, principal]
    have bound : ‖(d.totient : ℂ) * (ap : ℂ) - x‖ ≤ (d.totient : ℝ) * B' := by
      rw [← eqn]
      refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun χ _ => ?_)).trans H)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    have eqreal : (d.totient : ℂ) * (ap : ℂ) - x =
        (((d.totient : ℝ) * (ap - x / (d.totient : ℝ)) : ℝ) : ℂ) := by
      push_cast
      field_simp [show (d.totient : ℂ) ≠ 0 by exact_mod_cast hp.ne']
    rw [eqreal, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hp] at bound
    exact (mul_le_mul_iff_right₀ hp).mp bound
  have Hsum : ∑ χ : DirichletCharacter ℂ d,
      ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ ↑n) -
        (if χ = 1 then (x : ℂ) else 0)‖ ≤ (d.totient : ℝ) * B := by
    have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
      rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d]
    have hsum := Finset.sum_le_card_nsmul Finset.univ
      (f := fun χ : DirichletCharacter ℂ d =>
        ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            (↑(ArithmeticFunction.vonMangoldt n) : ℂ) * χ ↑n) -
          (if χ = 1 then (x : ℂ) else 0)‖)
      B
      (fun χ _ => hpoint χ)
    rw [Finset.card_univ, hcard, nsmul_eq_mul] at hsum
    exact hsum
  have hfin := from_character_mean (Finset.Icc (1 : ℕ) ⌊x⌋₊) B Hsum
  have hlb := (abs_le.mp hfin).1
  rw [hB] at hlb
  exact hlb
