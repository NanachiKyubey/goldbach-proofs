import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.GmPrimitiveEulerLoss

/-!
Cut of `L-goldbach-cut-492bd3e83eb9218b5d49eebd` (mean absolute error over Dirichlet characters
mod d for 3 ≤ d < √x and x ≥ 100 under Mathlib GRH).

This cut resolves two structural layers directly inside the reduction:
1. The principal character χ = 1 is bounded directly from `Conjectures.Goldbach.RhSchoenfeldPsi`
   together with `Conjectures.Goldbach.GmPrimitiveEulerLoss`, using ω(d) ≤ log d / log 2 and
   10 / (2π) > 1 / log 2 for x ≥ 100.
2. Every non-principal character χ mod d is reduced to its primitive character χ* mod q
   (q = χ.conductor ≥ 3, q ∣ d). The von Mangoldt discrepancy occurs only at prime powers p^k
   with p ∣ d and ¬(p ∣ q), hence p ∣ (d / q), contributing at most ω(d / q) log x, which is
   absorbed by B(x, d) - B(x, q) since 10 / (2π) > 1 / log 2.

The remaining pointwise primitive non-principal character bound is split at x = 10^8 into two
independent closed premises:
- child 1: the moderate range 100 ≤ x ≤ 10^8 (where the smoothed explicit formula constant
  16 (log(q x / δ) + 4)^2 does not yet fit inside (3/4) √x log x and needs sharper constants
  or finite verification);
- child 2: the asymptotic range 10^8 ≤ x (where `L-goldbach-gm-smoothed-explicit-formula` and
  `L-goldbach-gm-dirichlet-zero-count` close the bound analytically).
-/

-- child 1 zh: 在纯 Mathlib GRH 下，对 100 ≤ x ≤ 10^8、模数 3 ≤ q < √x 及任意本原非主特征 χ mod q，证明 |∑_{n≤x} Λ(n) χ(n)| ≤ √x (log²x/(8π) + log q log x/(2π) + 3/4 log x + 1/2 log q)。
-- child 1 en: Under Mathlib GRH, for 100 ≤ x ≤ 10^8, 3 ≤ q < √x, and any primitive non-principal Dirichlet character χ mod q, prove ‖∑_{n≤x} Λ(n) χ(n)‖ ≤ √x (log²x/(8π) + log q log x/(2π) + 3/4 log x + 1/2 log q).
-- child 2 zh: 在纯 Mathlib GRH 下，对 x ≥ 10^8、模数 3 ≤ q < √x 及任意本原非主特征 χ mod q，证明 |∑_{n≤x} Λ(n) χ(n)| ≤ √x (log²x/(8π) + log q log x/(2π) + 3/4 log x + 1/2 log q)。
-- child 2 en: Under Mathlib GRH, for x ≥ 10^8, 3 ≤ q < √x, and any primitive non-principal Dirichlet character χ mod q, prove ‖∑_{n≤x} Λ(n) χ(n)‖ ≤ √x (log²x/(8π) + log q log x/(2π) + 3/4 log x + 1/2 log q).

theorem Conjectures.Cuts.Cut260fd3fac85b955070ce01b8
    (hModerate :
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (100 : ℝ) ≤ x → x ≤ (10 : ℝ) ^ (8 : ℕ) → 3 ≤ q → (q : ℝ) < Real.sqrt x →
        χ.IsPrimitive → χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod q → ℂ) (↑n : ZMod q)‖ ≤
          Real.sqrt x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ)))
    (hLarge :
      (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        (1 / 2 : ℝ) < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        (10 : ℝ) ^ (8 : ℕ) ≤ x → 3 ≤ q → (q : ℝ) < Real.sqrt x →
        χ.IsPrimitive → χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod q → ℂ) (↑n : ZMod q)‖ ≤
          Real.sqrt x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log (q : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (q : ℝ))) :
    ((∀ (x1 : ℕ) [_x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ),
        (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) →
          DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →
      ∀ (x2 : ℝ) (x3 : ℕ) [_x4 : NeZero x3],
        (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → (↑x3 : ℝ) < √x2 →
        ∑ x8 : DirichletCharacter ℂ x3,
          ‖∑ x9 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊,
              (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x9) : ℂ) * (x8 : ZMod x3 → ℂ) (↑x9 : ZMod x3) -
            (↑x2 : ℂ) / (↑x3.totient : ℂ) * ∑ x9 : ZMod x3, (x8 : ZMod x3 → ℂ) x9‖ ≤
          (↑x3.totient : ℝ) * (√x2 * (Real.log x2 ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
            Real.log (↑x3 : ℝ) * Real.log x2 / ((2 : ℝ) * Real.pi) +
            (3 / 4 : ℝ) * Real.log x2 + (1 / 2 : ℝ) * Real.log (↑x3 : ℝ)))) := by
  intro hGRH x d _ hx hd hd_lt
  let gmBound : ℝ → ℕ → ℝ := fun y q =>
    Real.sqrt y * (Real.log y ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +
      Real.log (q : ℝ) * Real.log y / ((2 : ℝ) * Real.pi) +
      (3 / 4 : ℝ) * Real.log y + (1 / 2 : ℝ) * Real.log (q : ℝ))
  have primeFactors_mul_log_le_sqrt_term : ∀ (m : ℕ), 1 ≤ m →
      (m.primeFactors.card : ℝ) * Real.log x ≤
        Real.sqrt x * (Real.log (m : ℝ) * Real.log x / (2 * Real.pi)) := by
    intro m hm
    have h2pow : 2 ^ m.primeFactors.card ≤ m := by
      calc
        2 ^ m.primeFactors.card
            = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
    have hcard : (m.primeFactors.card : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog2]
      have hpow : ((2 : ℝ) ^ m.primeFactors.card) ≤ (m : ℝ) := by exact_mod_cast h2pow
      have hpos : (0 : ℝ) < (2 : ℝ) ^ m.primeFactors.card := by positivity
      simpa [Real.log_pow] using Real.log_le_log hpos hpow
    have hconst : (1 : ℝ) / Real.log 2 ≤ 10 / (2 * Real.pi) := by
      have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hpi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
      have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
      have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
      rw [div_le_div_iff₀ hlog2_pos (by positivity)]
      nlinarith
    have hsqrt : (10 : ℝ) ≤ Real.sqrt x := by
      have h100 : (10 : ℝ) ^ 2 ≤ x := by linarith
      calc
        (10 : ℝ) = Real.sqrt ((10 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt h100
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hstep : (m.primeFactors.card : ℝ) ≤ (10 / (2 * Real.pi)) * Real.log (m : ℝ) := by
      calc
        (m.primeFactors.card : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := hcard
        _ = (1 / Real.log 2) * Real.log (m : ℝ) := by ring
        _ ≤ (10 / (2 * Real.pi)) * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_right hconst hlogm
    calc
      (m.primeFactors.card : ℝ) * Real.log x
          ≤ ((10 / (2 * Real.pi)) * Real.log (m : ℝ)) * Real.log x :=
        mul_le_mul_of_nonneg_right hstep hlogx
      _ = 10 * (Real.log (m : ℝ) * Real.log x / (2 * Real.pi)) := by ring
      _ ≤ Real.sqrt x * (Real.log (m : ℝ) * Real.log x / (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_right hsqrt (by positivity)
  have hpoint : ∀ χ : DirichletCharacter ℂ d,
      ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod d → ℂ) (↑n : ZMod d) -
        (↑x : ℂ) / (↑d.totient : ℂ) * ∑ b : ZMod d, (χ : ZMod d → ℂ) b‖ ≤
      gmBound x d := by
    intro χ
    by_cases hχ : χ = 1
    · subst hχ
      have hd_pos : 0 < d := by omega
      have hphi_pos : 0 < d.totient := Nat.totient_pos.mpr hd_pos
      have hphi_ne : (d.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
      have hsum_one : ∑ b : ZMod d, ((1 : DirichletCharacter ℂ d) : ZMod d → ℂ) b = (d.totient : ℂ) := by
        rw [MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
      have hmain : (↑x : ℂ) / (↑d.totient : ℂ) *
          ∑ b : ZMod d, ((1 : DirichletCharacter ℂ d) : ZMod d → ℂ) b = (x : ℂ) := by
        rw [hsum_one, div_mul_cancel₀ _ hphi_ne]
      rw [hmain]
      have hmod1 : ∀ n : ℕ, ((1 : DirichletCharacter ℂ 1) : ZMod 1 → ℂ) (n : ZMod 1) = 1 := by
        intro n
        have hu : IsUnit (n : ZMod 1) := by
          rw [Subsingleton.elim (n : ZMod 1) 1]
          exact isUnit_one
        exact MulChar.one_apply hu
      have heuler := Conjectures.Goldbach.GmPrimitiveEulerLoss d 1 (1 : DirichletCharacter ℂ d)
        (1 : DirichletCharacter ℂ 1) (one_dvd d) (fun n hn => by
          have hu : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr hn
          rw [MulChar.one_apply hu, hmod1 n]) x (by linarith)
      have hpsi_eq : (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
          (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
            ((1 : DirichletCharacter ℂ 1) : ZMod 1 → ℂ) (↑n : ZMod 1)) =
          ((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) n : ℝ) : ℂ) := by
        simp [hmod1]
      rw [hpsi_eq] at heuler
      have hRH : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
        intro s hs hs1
        have h := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
        simpa [DirichletCharacter.LFunction_modOne_eq] using h
      have hrh := Conjectures.Goldbach.RhSchoenfeldPsi hRH x (by linarith)
      have hrhC : ‖((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) n : ℝ) : ℂ) -
          (x : ℂ)‖ ≤ Real.sqrt x * Real.log x ^ (2 : ℕ) / (8 * Real.pi) := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hrh
      have htri : ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
              ((1 : DirichletCharacter ℂ d) : ZMod d → ℂ) (↑n : ZMod d)) - (x : ℂ)‖ ≤
          (d.primeFactors.card : ℝ) * Real.log x + Real.sqrt x * Real.log x ^ (2 : ℕ) / (8 * Real.pi) := by
        have hsplit : (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
              (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
                ((1 : DirichletCharacter ℂ d) : ZMod d → ℂ) (↑n : ZMod d)) - (x : ℂ) =
            ((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
              (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
                ((1 : DirichletCharacter ℂ d) : ZMod d → ℂ) (↑n : ZMod d)) -
              ((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) n : ℝ) : ℂ)) +
            (((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, (ArithmeticFunction.vonMangoldt : ℕ → ℝ) n : ℝ) : ℂ) - (x : ℂ)) := by
          ring
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add heuler hrhC)
      have heuler_abs := primeFactors_mul_log_le_sqrt_term d (by omega)
      have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
      have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      have hrew : Real.sqrt x * Real.log x ^ (2 : ℕ) / (8 * Real.pi) =
          Real.sqrt x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) := by ring
      have htail : 0 ≤ Real.sqrt x * ((3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) := by
        positivity
      have hgm : gmBound x d =
          Real.sqrt x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) +
          Real.sqrt x * (Real.log (d : ℝ) * Real.log x / ((2 : ℝ) * Real.pi)) +
          Real.sqrt x * ((3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) := by
        dsimp only [gmBound]
        ring
      linarith
    · have hsum0 : ∑ b : ZMod d, (χ : ZMod d → ℂ) b = 0 :=
        MulChar.sum_eq_zero_of_ne_one hχ
      rw [hsum0, mul_zero, sub_zero]
      set q := χ.conductor
      have hq0 : q ≠ 0 := fun h0 =>
        NeZero.ne d (DirichletCharacter.conductor_eq_zero_iff_level_eq_zero.mp h0)
      have : NeZero q := ⟨hq0⟩
      have hq3 : 3 ≤ q := by
        have hne1 : q ≠ 1 := by
          intro h1
          apply hχ
          have hp : χ.primitiveCharacter = 1 := by
            have : Subsingleton (DirichletCharacter ℂ q) := by
              rw [h1]
              infer_instance
            exact Subsingleton.elim _ _
          rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, hp, DirichletCharacter.changeLevel_one]
        have hne2 : q ≠ 2 := by
          intro h2
          apply hχ
          have hp : χ.primitiveCharacter = 1 := by
            have hcard : Fintype.card (DirichletCharacter ℂ q) = 1 := by
              rw [← Nat.card_eq_fintype_card,
                DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q, h2]
              decide
            have : Subsingleton (DirichletCharacter ℂ q) :=
              Fintype.card_le_one_iff_subsingleton.mp (by omega)
            exact Subsingleton.elim _ _
          rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, hp, DirichletCharacter.changeLevel_one]
        omega
      have hqdvd : q ∣ d := χ.conductor_dvd_level
      have hq_le : q ≤ d := Nat.le_of_dvd (by omega) hqdvd
      have hq_lt : (q : ℝ) < Real.sqrt x := lt_of_le_of_lt (by exact_mod_cast hq_le) hd_lt
      have hprim_ne : χ.primitiveCharacter ≠ 1 := by
        intro h1
        apply hχ
        rw [← DirichletCharacter.changeLevel_primitiveCharacter χ, h1, DirichletCharacter.changeLevel_one]
      have hprim_bound :
          ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
              (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
                (χ.primitiveCharacter : ZMod q → ℂ) (↑n : ZMod q)‖ ≤
          gmBound x q := by
        by_cases hle : x ≤ (10 : ℝ) ^ (8 : ℕ)
        · exact hModerate hGRH x q χ.primitiveCharacter hx hle hq3 hq_lt
            χ.primitiveCharacter_isPrimitive hprim_ne
        · exact hLarge hGRH x q χ.primitiveCharacter (le_of_lt (lt_of_not_ge hle)) hq3 hq_lt
            χ.primitiveCharacter_isPrimitive hprim_ne
      set m := d / q
      have hm_mul : q * m = d := Nat.mul_div_cancel' hqdvd
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0, mul_zero] at hm_mul
        exact NeZero.ne d hm_mul.symm)
      have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by linarith : (1 : ℝ) ≤ x)
      have hdiff :
          ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
              (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod d → ℂ) (↑n : ZMod d)) -
            (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
              (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
                (χ.primitiveCharacter : ZMod q → ℂ) (↑n : ZMod q))‖ ≤
          (m.primeFactors.card : ℝ) * Real.log x := by
        have hsub_sum :
            (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
              (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod d → ℂ) (↑n : ZMod d)) -
            (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
              (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
                (χ.primitiveCharacter : ZMod q → ℂ) (↑n : ZMod q)) =
            ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
              (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
                ((χ : ZMod d → ℂ) (↑n : ZMod d) - (χ.primitiveCharacter : ZMod q → ℂ) (↑n : ZMod q)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun n _ => by ring)
        rw [hsub_sum]
        have hterm : ∀ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            ‖(↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
                ((χ : ZMod d → ℂ) (↑n : ZMod d) - (χ.primitiveCharacter : ZMod q → ℂ) (↑n : ZMod q))‖ ≤
              if ¬ Nat.Coprime n m then ArithmeticFunction.vonMangoldt n else 0 := by
          intro n _
          by_cases hcd : Nat.Coprime n d
          · have hagree : (χ : ZMod d → ℂ) (↑n : ZMod d) =
                (χ.primitiveCharacter : ZMod q → ℂ) (↑n : ZMod q) := by
              simpa only [Int.cast_natCast] using (χ.primitiveCharacter_apply_of_isCoprime hcd.isCoprime).symm
            rw [hagree, sub_self, mul_zero, norm_zero]
            split_ifs <;> first | exact le_rfl | exact ArithmeticFunction.vonMangoldt_nonneg
          · have hz_d : (χ : ZMod d → ℂ) (↑n : ZMod d) = 0 := by
              simpa using (χ.apply_eq_zero_iff (n : ℤ)).2
                (fun h => hcd (Nat.isCoprime_iff_coprime.mp h))
            by_cases hcq : Nat.Coprime n q
            · have hnot_m : ¬ Nat.Coprime n m := by
                intro hcm
                apply hcd
                rw [← hm_mul]
                exact hcq.mul_right hcm
              rw [ite_eq_left hnot_m, hz_d, zero_sub, norm_mul, norm_neg, Complex.norm_real,
                Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
              calc
                ArithmeticFunction.vonMangoldt n * ‖(χ.primitiveCharacter : ZMod q → ℂ) (↑n : ZMod q)‖
                    ≤ ArithmeticFunction.vonMangoldt n * 1 := by
                  gcongr
                  exact χ.primitiveCharacter.norm_le_one _
                _ = ArithmeticFunction.vonMangoldt n := mul_one _
            · have hz_q : (χ.primitiveCharacter : ZMod q → ℂ) (↑n : ZMod q) = 0 := by
                simpa using (χ.primitiveCharacter.apply_eq_zero_iff (n : ℤ)).2
                  (fun h => hcq (Nat.isCoprime_iff_coprime.mp h))
              rw [hz_d, hz_q, sub_self, mul_zero, norm_zero]
              split_ifs <;> first | exact le_rfl | exact ArithmeticFunction.vonMangoldt_nonneg
        have h1 : ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
              (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
                ((χ : ZMod d → ℂ) (↑n : ZMod d) - (χ.primitiveCharacter : ZMod q → ℂ) (↑n : ZMod q))‖ ≤
            ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n m),
              ArithmeticFunction.vonMangoldt n := by
          calc
            _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
                  ‖(↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
                    ((χ : ZMod d → ℂ) (↑n : ZMod d) - (χ.primitiveCharacter : ZMod q → ℂ) (↑n : ZMod q))‖ :=
              norm_sum_le _ _
            _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
                  if ¬ Nat.Coprime n m then ArithmeticFunction.vonMangoldt n else 0 :=
              Finset.sum_le_sum hterm
            _ = _ := (Finset.sum_filter _ _).symm
        have h2 := Conjectures.Goldbach.FiniteFixedNonunitMangoldt m ⌊x⌋₊ hm_pos hN1
        have hsub : (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n m) ⊆
            (Finset.range (⌊x⌋₊ + 1)).filter (fun n => ¬ Nat.Coprime n m) := by
          intro n hn
          obtain ⟨hn1, hbad⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn1; omega), hbad⟩
        calc
          _ ≤ ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n m),
                ArithmeticFunction.vonMangoldt n := h1
          _ ≤ ∑ n ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun n => ¬ Nat.Coprime n m),
                ArithmeticFunction.vonMangoldt n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          _ ≤ (m.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) := h2
          _ ≤ (m.primeFactors.card : ℝ) * Real.log x :=
            mul_le_mul_of_nonneg_left
              (Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le (by linarith)))
              (Nat.cast_nonneg _)
      have habsorb : gmBound x q + (m.primeFactors.card : ℝ) * Real.log x ≤ gmBound x d := by
        have hlog_split : Real.log (d : ℝ) = Real.log (q : ℝ) + Real.log (m : ℝ) := by
          have hcast : (d : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm_mul.symm
          rw [hcast, Real.log_mul (by positivity) (by positivity)]
        have hstep := primeFactors_mul_log_le_sqrt_term m hm_pos
        have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm_pos)
        have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
        have hdiff_eq : gmBound x d - gmBound x q =
            Real.sqrt x * (Real.log (m : ℝ) * Real.log x / (2 * Real.pi)) +
            Real.sqrt x * ((1 / 2 : ℝ) * Real.log (m : ℝ)) := by
          dsimp only [gmBound]
          rw [hlog_split]
          ring
        have hnonneg : 0 ≤ Real.sqrt x * ((1 / 2 : ℝ) * Real.log (m : ℝ)) := by positivity
        linarith
      have hsplit : (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod d → ℂ) (↑n : ZMod d)) =
          (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
              (χ.primitiveCharacter : ZMod q → ℂ) (↑n : ZMod q)) +
          ((∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod d → ℂ) (↑n : ZMod d)) -
           (∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *
              (χ.primitiveCharacter : ZMod q → ℂ) (↑n : ZMod q))) := by
        ring
      rw [hsplit]
      exact ((norm_add_le _ _).trans (add_le_add hprim_bound hdiff)).trans habsorb
  have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d]
  calc
    ∑ χ : DirichletCharacter ℂ d,
        ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
            (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod d → ℂ) (↑n : ZMod d) -
          (↑x : ℂ) / (↑d.totient : ℂ) * ∑ b : ZMod d, (χ : ZMod d → ℂ) b‖
      ≤ ∑ _χ : DirichletCharacter ℂ d, gmBound x d :=
      Finset.sum_le_sum (fun χ _ => hpoint χ)
    _ = (Fintype.card (DirichletCharacter ℂ d) : ℝ) * gmBound x d := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (d.totient : ℝ) * gmBound x d := by
      rw [hcard]
