import GBLinnikMajorAnalyticCompactGauss
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators Classical
noncomputable section
namespace GBLinnikSelbergWeightedProgression
/-- Character orthogonality transfers a common error bound to every reduced residue class
without increasing it. -/
theorem weighted_progression_error (q a : ℕ) [NeZero q] (ha : Nat.Coprime a q)
    (R : Finset ℕ) (w : ℕ → ℝ) (A B : ℝ)
    (hχ : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ k ∈ R, χ (k : ZMod q) * (w k : ℂ)) -
        (if χ = 1 then (A : ℂ) else 0)‖ ≤ B) :
    |(∑ k ∈ R.filter (fun k => k % q = a % q), w k) - A / (q.totient : ℝ)| ≤ B := by
  classical
  let S : ℝ := ∑ k ∈ R.filter (fun k => k % q = a % q), w k
  let ψ (χ : DirichletCharacter ℂ q) : ℂ :=
    ∑ k ∈ R, χ (k : ZMod q) * (w k : ℂ)
  let M (χ : DirichletCharacter ℂ q) : ℂ := if χ = 1 then (A : ℂ) else 0
  let t := (a : ZMod q)⁻¹
  have ha' : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have ht : IsUnit t := isUnit_of_dvd_one ⟨(a : ZMod q), (ZMod.inv_mul_of_unit _ ha').symm⟩
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr q.pos_of_neZero
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hterm (k : ℕ) :
      (if k % q = a % q then (w k : ℂ) else 0) =
       (q.totient : ℂ)⁻¹ * (∑ χ : DirichletCharacter ℂ q, χ t * χ (k : ZMod q)) *
        (w k : ℂ) := by
    dsimp [t]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha']
    have hq : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
    by_cases hk : k % q = a % q
    · have he : (a : ZMod q) = (k : ZMod q) := (ZMod.natCast_eq_natCast_iff' a k q).2 hk.symm
      simp [hk, he, hq]
    · have he : (a : ZMod q) ≠ (k : ZMod q) := fun he =>
        hk ((ZMod.natCast_eq_natCast_iff' a k q).1 he).symm
      simp [hk, he]
  have hexpand : (S : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ t * ψ χ := by
    have hs : (S : ℂ) = ∑ k ∈ R, if k % q = a % q
        then (w k : ℂ) else 0 := by
      dsimp only [S]
      rw [Finset.sum_filter, Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp
    rw [hs]
    simp_rw [hterm, mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro χ _
    simp only [ψ, Finset.mul_sum, mul_assoc]
  -- Only the principal character contributes a main term.
  have hmain : (∑ χ : DirichletCharacter ℂ q, χ t * M χ) = (A : ℂ) := by
    simp [M, mul_ite, MulChar.one_apply ht]
  have herr : ((S - A / q.totient : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ t * (ψ χ - M χ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div]
    simp only [Complex.ofReal_natCast, hexpand, mul_sub, Finset.sum_sub_distrib, hmain,
      div_eq_mul_inv]
    ring
  -- Bound each weighted error and count the φ(q) characters.
  have hsum : ‖∑ χ : DirichletCharacter ℂ q, χ t * (ψ χ - M χ)‖ ≤ (q.totient : ℝ) * B := by
    calc
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, B := by
        apply norm_sum_le_of_le
        intro χ _
        rw [norm_mul]
        calc
          _ ≤ 1 * ‖ψ χ - M χ‖ :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one t) (norm_nonneg _)
          _ ≤ B := by
            simpa only [one_mul] using hχ χ
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  change |S - A / q.totient| ≤ B
  calc
    _ = ‖((S - A / q.totient : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    _ = (q.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ q, χ t * (ψ χ - M χ)‖ := by
      rw [herr, norm_mul, norm_inv]
      simp
    _ ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * B) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hφ.le)
    _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hφ.ne', one_mul]



end GBLinnikSelbergWeightedProgression
#print axioms GBLinnikSelbergWeightedProgression.weighted_progression_error
