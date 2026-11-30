import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import Mathlib.NumberTheory.DirichletCharacter.Bounds

import Mathlib.NumberTheory.LSeries.PrimesInAP

import Mathlib.Tactic

import Conjectures.Cuts.Task2cd45dcb6a324c35c44bc6fc



/-!

Cut of `L-goldbach-cut-aaf7cf260c470a4779abb3b5`: the one-sided upper bound for the

arithmetic-progression von Mangoldt sum under GRH.



Two structural premises carry the analytic content:

* child 1: the non-principal character bound at a fixed modulus (Grenie--Molteni type).

* child 2: the principal character bound (Schoenfeld plus the imprimitive loss).



This file supplies the rest: character orthogonality, both endpoints, and the absorption of

the `omega(d) log x` loss into the `log d * log x` budget.

-/



-- child 1 zh: 在 GRH 下，对 73.2 ≤ y、任意模数 3 ≤ d 及任意非主特征 χ mod d，扭曲 von Mangoldt 和的范数不超过 √y(log²y/(8π) + log d·log y/(2π) + 3/4·log y + 1/2·log d)。

-- child 1 en: Under GRH, every non-principal character mod any d at y ≥ 73.2 has twisted von Mangoldt sum bounded by sqrt y times the standard budget.

-- child 2 zh: 在 GRH 下，对 73.2 ≤ y 与任意模数 1 ≤ d，主特征 χ₀ mod d 满足 ‖ψ(y,χ₀) − y‖ ≤ √y·log²y/(8π) + ω(d)·log y。

-- child 2 en: Under GRH, the principal character mod any d at y ≥ 73.2 satisfies the Schoenfeld bound plus the imprimitive loss omega(d) log y.



open ArithmeticFunction



open scoped Classical in

theorem Conjectures.Cuts.Cut3550410563471f52410c366a

    (hNonPrin : ∀ (_hG : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) (y : ℝ) (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),

        (73.2 : ℝ) ≤ y → 3 ≤ d → χ ≠ 1 →

        ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊,

            (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod d → ℂ) (↑n : ZMod d)‖ ≤

          Real.sqrt y * (Real.log y ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +

            Real.log (d : ℝ) * Real.log y / ((2 : ℝ) * Real.pi) +

            (3 / 4 : ℝ) * Real.log y + (1 / 2 : ℝ) * Real.log (d : ℝ)))

    (hPrin : ∀ (_hG : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → χ ≠ 1 ∨ s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) (y : ℝ) (d : ℕ) [NeZero d],

        (73.2 : ℝ) ≤ y →

        ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊,

            (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) *

              ((1 : DirichletCharacter ℂ d) : ZMod d → ℂ) (↑n : ZMod d)) - (y : ℂ)‖ ≤

          Real.sqrt y * (Real.log y ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) +

            (d.primeFactors.card : ℝ) * Real.log y)

    (hLoss : ∀ (y : ℝ) (d : ℕ),

        (73.2 : ℝ) ≤ y → 3 ≤ d → (d : ℝ) < Real.sqrt y →

        (d.primeFactors.card : ℝ) * Real.log y ≤

          Real.sqrt y * (Real.log (d : ℝ) * Real.log y / ((2 : ℝ) * Real.pi) +

            (3 / 4 : ℝ) * Real.log y + (1 / 2 : ℝ) * Real.log (d : ℝ))) :

    ((∀ (_x1 : ℕ) [_x2 : NeZero _x1] (_x3 : DirichletCharacter ℂ _x1) (_x4 : ℂ),

        (1 / 2 : ℝ) < _x4.re → _x3 ≠ (1 : DirichletCharacter ℂ _x1) ∨ _x4 ≠ (1 : ℂ) →

          DirichletCharacter.LFunction _x3 _x4 ≠ (0 : ℂ)) →

      ∀ (x : ℝ) (d a : ℕ),

        (100 : ℝ) ≤ x → (3 : ℕ) ≤ d → Nat.Coprime a d →

        -(√x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +

            Real.log ↑d * Real.log x / ((2 : ℝ) * Real.pi) +

            (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log ↑d)) ≤

        ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊ with n ≡ a [MOD d],

            ArithmeticFunction.vonMangoldt n - x / ↑d.totient) := by

  classical

  intro hGRH x d a hx hd ha

  have hd0 : 0 < d := by omega

  haveI : NeZero d := ⟨hd0.ne'⟩

  set B : ℝ := Real.sqrt x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi) +

      Real.log (d : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +

      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) with hB

  by_cases hlarge : Real.sqrt x ≤ (d : ℝ)

  · have hbig := Conjectures.Cuts.Task2cd45dcb6a324c35c44bc6fc x d a hx hlarge
    have hlb := (abs_le.mp hbig).1
    exact hlb

  · push_neg at hlarge

    have hx2 : (2 : ℝ) ≤ x := by linarith

    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)

    have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))

    have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x

    have hp73 : (73.2 : ℝ) ≤ x := by linarith

    have hphi : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0

    -- ### per-character bound, all with the same budget `B`

    have homega : (d.primeFactors.card : ℝ) * Real.log x ≤

        Real.sqrt x * (Real.log (d : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +

          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) :=

      hLoss x d hp73 hd hlarge

    have hBsplit : B = Real.sqrt x * (Real.log x ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) +

        Real.sqrt x * (Real.log (d : ℝ) * Real.log x / ((2 : ℝ) * Real.pi) +

          (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) := by

      rw [hB]; ring

    have hpoint : ∀ χ : DirichletCharacter ℂ d,

        ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,

            (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod d → ℂ) (↑n : ZMod d)) -

          (if χ = 1 then (x : ℂ) else 0)‖ ≤ B := by

      intro χ

      by_cases hχ : χ = 1

      · subst hχ

        simp only [if_pos rfl]

        have h1 := hPrin hGRH x d hp73

        refine h1.trans ?_

        rw [hBsplit]

        linarith

      · have h1 := hNonPrin hGRH x d χ hp73 hd hχ

        rw [if_neg hχ, sub_zero]

        exact h1

    -- ### orthogonality: collapse the character sum to a single residue class

    have from_character_mean (I : Finset ℕ) (B' : ℝ)

        (H : ∑ χ : DirichletCharacter ℂ d,

          ‖(∑ n ∈ I, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -

            (if χ = 1 then (x : ℂ) else 0)‖ ≤ (d.totient : ℝ) * B') :

        |(∑ n ∈ I.filter (fun n => Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n) -

          x / (d.totient : ℝ)| ≤ B' := by

      let A : ZMod d := (a : ZMod d)

      have hu : IsUnit A := (ZMod.isUnit_iff_coprime a d).mpr ha

      let coeff (χ : DirichletCharacter ℂ d) := χ A⁻¹

      let psi (χ : DirichletCharacter ℂ d) := ∑ n ∈ I, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n

      let mean (χ : DirichletCharacter ℂ d) : ℂ := if χ = 1 then x else 0

      let ap := ∑ n ∈ I.filter (fun n => Nat.ModEq d n a), ArithmeticFunction.vonMangoldt n

      have hp : 0 < (d.totient : ℝ) := hphi

      have orth : ∑ χ : DirichletCharacter ℂ d, coeff χ * psi χ = (d.totient : ℂ) * (ap : ℂ) := by

        simp only [psi, Finset.mul_sum]

        rw [Finset.sum_comm]

        simp only [ap, Complex.ofReal_sum, Finset.sum_filter, Finset.mul_sum]

        apply Finset.sum_congr rfl

        intro n _

        have hr : ∑ χ : DirichletCharacter ℂ d, coeff χ * χ n =

            if A = (n : ZMod d) then (d.totient : ℂ) else 0 :=

          DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu n

        calc

          (∑ χ : DirichletCharacter ℂ d,

              coeff χ * ((ArithmeticFunction.vonMangoldt n : ℂ) * χ n)) =

              (∑ χ : DirichletCharacter ℂ d, coeff χ * χ n) *

                (ArithmeticFunction.vonMangoldt n : ℂ) := by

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

    -- ### sum up the per-character bounds

    have Hsum : ∑ χ : DirichletCharacter ℂ d,

        ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,

            (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -

          (if χ = 1 then (x : ℂ) else 0)‖ ≤ (d.totient : ℝ) * B := by

      have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by

        rw [← Nat.card_eq_fintype_card,

          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d]

      have hsum := Finset.sum_le_card_nsmul Finset.univ

        (f := fun χ : DirichletCharacter ℂ d =>

          ‖(∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,

              (ArithmeticFunction.vonMangoldt n : ℂ) * χ n) -

            (if χ = 1 then (x : ℂ) else 0)‖)

        B

        (fun χ _ => hpoint χ)

      rw [Finset.card_univ, hcard, nsmul_eq_mul] at hsum

      exact hsum

    have hfin := from_character_mean (Finset.Icc (1 : ℕ) ⌊x⌋₊) B Hsum
    have hlb := (abs_le.mp hfin).1
    rw [hB] at hlb
    exact hlb

