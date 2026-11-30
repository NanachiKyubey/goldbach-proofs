import GBLinnikMajorAnalyticCompactInduced
import GBLinnikMajorAnalyticCompactL2
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

open Finset GBLinnikFourier
open scoped ArithmeticFunction
namespace GBLinnikMajorAnalyticCompactGauss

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

noncomputable def sineCoeff (N n : ℕ) : ℂ :=
  ((Real.sin (Real.pi*(n:ℝ)/N)^2 : ℝ):ℂ) * (Λ n : ℂ)

noncomputable def compactPrime (N : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Ico 1 (N+1), sineCoeff N n * wave (n:ℤ) β

noncomputable def twisted {q : ℕ} (N : ℕ)
    (χ : DirichletCharacter ℂ q) (β : ℝ) : ℂ :=
  ∑ n ∈ Ico 1 (N+1), sineCoeff N n * wave (n : ℤ) β * χ (n : ZMod q)

noncomputable def bad (N q a : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Ico 1 (N+1), if n.Coprime q then 0 else
    sineCoeff N n * wave (n : ℤ) ((a : ℝ)/q+β)

theorem compactPrime_eq (N q a : ℕ) [NeZero q] (β : ℝ) :
    compactPrime N ((a : ℝ)/q+β) =
      (∑ χ : DirichletCharacter ℂ q, gauss (phase q a) χ * twisted N χ β) /
        (q.totient : ℂ) + bad N q a β := by
  classical
  have hq : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hf : (∑ χ : DirichletCharacter ℂ q, gauss (phase q a) χ * twisted N χ β) =
      (∑ n ∈ Ico 1 (N+1), sineCoeff N n * wave (n : ℤ) β *
        onUnits q (phase q a) (n : ZMod q)) * (q.totient : ℂ) := by
    unfold twisted
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    simp_rw [show ∀ χ : DirichletCharacter ℂ q,
        gauss (phase q a) χ * (sineCoeff N n * wave (n : ℤ) β * χ (n : ZMod q)) =
        (sineCoeff N n * wave (n : ℤ) β) * (gauss (phase q a) χ * χ (n : ZMod q))
      from fun χ => by ring]
    rw [← Finset.mul_sum, expand]
    ring
  rw [hf, mul_div_cancel_right₀ _ hq]
  unfold compactPrime bad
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

theorem twisted_eq_compact {q : ℕ} (N : ℕ) (χ : DirichletCharacter ℂ q) (β : ℝ) :
    twisted N χ β = GBLinnikMajorAnalyticCompactTransfer.compact N q χ β := by
  unfold twisted GBLinnikMajorAnalyticCompactTransfer.compact
  apply sum_congr rfl
  intro n _
  unfold sineCoeff GBLinnikMajorAnalyticCompactTransfer.coef
  ring

open GBLinnikMajorAnalyticCompactAssembly
open GBLinnikMajorAnalyticCompactInduced
open Classical

theorem primitiveCharacter_eq_one_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter=1 ↔ χ=1 := by
  haveI : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩
  rw [← DirichletCharacter.changeLevel_eq_one_iff χ.conductor_dvd_level,χ.changeLevel_primitiveCharacter]

theorem centered_induction_bound {q N : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] (hN : 0<N) (β : ℝ) :
    ‖centered χ N β-centered χ.primitiveCharacter N β‖ ≤
      (q.primeFactors.card:ℝ)*Real.log (N:ℝ) := by
  unfold centered
  rw [primitiveCharacter_eq_one_iff χ]
  calc
    _ = ‖GBLinnikMajorAnalyticCompactTransfer.compact N q χ β -
      GBLinnikMajorAnalyticCompactTransfer.compact N χ.conductor χ.primitiveCharacter β‖ := by
      congr 1
      ring
    _ ≤ nonunitMass N q := induction_norm _ _ _
    _ ≤ _ := nonunitMass_le hN

/-- Exact character spectrum of the actual compact Λ sum, after subtracting its
principal continuum model. The remaining bad terms are genuinely nonunits. -/
theorem centered_gauss {q : ℕ} [NeZero q] (N a : ℕ) (β : ℝ) :
    compactPrime N ((a:ℝ)/q+β) -
      gauss (phase q a) (1 : DirichletCharacter ℂ q)/(q.totient:ℂ) *
        (N:ℂ) * GBLinnikMajorAnalyticCompactTransfer.main ((N:ℝ)*β) =
      (∑ χ : DirichletCharacter ℂ q, gauss (phase q a) χ * centered χ N β) /
        (q.totient:ℂ) + bad N q a β := by
  rw [compactPrime_eq]
  simp_rw [twisted_eq_compact]
  unfold centered
  simp_rw [mul_sub]
  rw [sum_sub_distrib,sub_div]
  have hG :
     (∑ χ : DirichletCharacter ℂ q, gauss (phase q a) χ *
        (if χ=1 then (N:ℂ)*GBLinnikMajorAnalyticCompactTransfer.main ((N:ℝ)*β) else 0)) =
      gauss (phase q a) (1 : DirichletCharacter ℂ q) *
        ((N:ℂ)*GBLinnikMajorAnalyticCompactTransfer.main ((N:ℝ)*β)) := by
    rw [sum_eq_single (1:DirichletCharacter ℂ q)]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg hb,mul_zero]
    · simp
  rw [hG]
  ring

end GBLinnikMajorAnalyticCompactGauss

#print axioms GBLinnikMajorAnalyticCompactGauss.compactPrime_eq
