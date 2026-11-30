import GBLinnikCircle
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

open Finset GBLinnikCircle GBLinnikFourier
namespace GBLinnikMajorAnalyticCharacter

noncomputable def gauss {q : ℕ} [NeZero q] (P : ZMod q → ℂ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ u : (ZMod q)ˣ, P (u : ZMod q) * χ ((u : ZMod q)⁻¹)

noncomputable def onUnits (q : ℕ) (P : ZMod q → ℂ) (x : ZMod q) : ℂ := by
  classical
  exact if IsUnit x then P x else 0

theorem expand {q : ℕ} [NeZero q] (P : ZMod q → ℂ) (x : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q, gauss P χ * χ x) =
      (q.totient : ℂ) * onUnits q P x := by
  classical
  unfold gauss onUnits
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit _) x, mul_ite, mul_zero]
  split_ifs with hx
  · rw [Finset.sum_eq_single hx.unit]
    · rw [hx.unit_spec, ite_eq_left rfl, mul_comm]
    · intro b _ hb
      rw [ite_eq_right]
      intro he
      exact hb (Units.ext (he.trans hx.unit_spec.symm))
    · simp
  · apply Finset.sum_eq_zero
    intro u _
    rw [ite_eq_right]
    rintro rfl
    exact hx u.isUnit

noncomputable def phase (q a : ℕ) (x : ZMod q) : ℂ :=
  wave (x.val : ℤ) ((a : ℝ) / q)

theorem wave_mod (q a n : ℕ) [NeZero q] :
    wave (n : ℤ) ((a : ℝ) / q) = phase q a (n : ZMod q) := by
  unfold phase wave
  rw [ZMod.val_natCast]
  have hn : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  simp only [Complex.ofReal_div, Complex.ofReal_natCast, Int.cast_natCast]
  have he : (2 : ℂ) * ↑Real.pi * Complex.I * (n : ℂ) * ((a : ℂ) / (q : ℂ)) =
      (2 : ℂ) * ↑Real.pi * Complex.I * ((n % q : ℕ) : ℂ) *
      ((a : ℂ) / (q : ℂ)) +
      (((n / q * a : ℕ) : ℂ)) * (2 * ↑Real.pi * Complex.I) := by
    simp only [Nat.cast_mul]
    have hn' : (n : ℂ) = (q : ℂ) * ((n / q : ℕ) : ℂ) + ((n % q : ℕ) : ℂ) := by
      exact_mod_cast hn
    field_simp
    linear_combination (a : ℂ) * hn'
  rw [he, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem wave_add_arg (n : ℤ) (a b : ℝ) :
    wave n (a+b) = wave n a * wave n b := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

noncomputable def twisted {q : ℕ} (N : ℕ) (A : ℕ → ℝ)
    (χ : DirichletCharacter ℂ q) (β : ℝ) : ℂ :=
  ∑ n ∈ Ico 1 (N+1), sineCoeff N A n * wave (n : ℤ) β * χ (n : ZMod q)

noncomputable def bad (N q a : ℕ) (A : ℕ → ℝ) (β : ℝ) : ℂ :=
  ∑ n ∈ Ico 1 (N+1), if n.Coprime q then 0 else
    sineCoeff N A n * wave (n : ℤ) ((a : ℝ)/q+β)

theorem primeSpectrum_eq (N q a : ℕ) [NeZero q] (A : ℕ → ℝ) (β : ℝ) :
    primeSpectrum N A ((a : ℝ)/q+β) =
      (∑ χ : DirichletCharacter ℂ q, gauss (phase q a) χ * twisted N A χ β) /
        (q.totient : ℂ) + bad N q a A β := by
  classical
  have hq : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hf : (∑ χ : DirichletCharacter ℂ q, gauss (phase q a) χ * twisted N A χ β) =
      (∑ n ∈ Ico 1 (N+1), sineCoeff N A n * wave (n : ℤ) β *
        onUnits q (phase q a) (n : ZMod q)) * (q.totient : ℂ) := by
    unfold twisted
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    simp_rw [show ∀ χ : DirichletCharacter ℂ q,
        gauss (phase q a) χ * (sineCoeff N A n * wave (n : ℤ) β * χ (n : ZMod q)) =
        (sineCoeff N A n * wave (n : ℤ) β) * (gauss (phase q a) χ * χ (n : ZMod q))
      from fun χ => by ring]
    rw [← Finset.mul_sum, expand]
    ring
  rw [hf, mul_div_cancel_right₀ _ hq]
  unfold primeSpectrum GBLinnikCircle.spectrum bad
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  unfold onUnits
  by_cases hc : n.Coprime q
  · have hu := (ZMod.isUnit_iff_coprime n q).mpr hc
    simp only [ite_eq_left hc,ite_eq_left hu,add_zero,wave_add_arg,wave_mod q a n]
    ring
  · have hu := mt (ZMod.isUnit_iff_coprime n q).mp hc
    simp [hc,hu]

end GBLinnikMajorAnalyticCharacter

#print axioms GBLinnikMajorAnalyticCharacter.primeSpectrum_eq
