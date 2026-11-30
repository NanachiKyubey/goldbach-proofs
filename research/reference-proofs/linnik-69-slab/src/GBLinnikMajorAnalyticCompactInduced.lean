import GBLinnikMajorAnalyticCompactTransfer
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

open Finset ArithmeticFunction
namespace GBLinnikMajorAnalyticCompactInduced
open GBLinnikMajorAnalyticCompactTransfer
open GBLinnikFourier
open scoped ArithmeticFunction
noncomputable section

lemma chi_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n:ZMod q)‖≤1 := by
  by_cases hn : IsUnit (n : ZMod q)
  · rw [← hn.unit_spec]
    exact le_of_eq (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity hn.unit))
  · simp [MulChar.map_nonunit χ hn]

lemma coprime_coeff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {n : ℕ}
    (h : n.Coprime q) :
    coef q χ n = coef χ.conductor χ.primitiveCharacter n := by
  have hh : IsCoprime (n:ℤ) (q:ℤ) := h.cast
  have he := χ.primitiveCharacter_apply_of_isCoprime hh
  push_cast at he
  simp [coef,he]

lemma noncoprime_coeff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {n : ℕ}
    (h : ¬n.Coprime q) : coef q χ n = 0 := by
  have hu := mt (ZMod.isUnit_iff_coprime n q).mp h
  simp [coef, MulChar.map_nonunit χ hu]

def nonunitMass (N q : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 (N+1), if n.Coprime q then 0 else Λ n

/-- Exact induced-character loss: terms coprime to the old modulus are
unchanged; all omitted prime-power terms remain visible. -/
theorem compact_induction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (N : ℕ) (β : ℝ) :
    compact N q χ β - compact N χ.conductor χ.primitiveCharacter β =
      -(∑ n ∈ Ico 1 (N+1), if n.Coprime q then 0 else
        ((Real.sin (Real.pi*(n:ℝ)/N)^2 : ℝ):ℂ) * wave (n:ℤ) β *
          coef χ.conductor χ.primitiveCharacter n) := by
  unfold compact
  rw [← sum_sub_distrib,← sum_neg_distrib]
  apply sum_congr rfl
  intro n hn
  by_cases h : n.Coprime q
  · simp [h,coprime_coeff χ h]
  · simp [h,noncoprime_coeff χ h]

theorem induction_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (N : ℕ) (β : ℝ) :
    ‖compact N q χ β - compact N χ.conductor χ.primitiveCharacter β‖ ≤ nonunitMass N q := by
  haveI : NeZero χ.conductor := ⟨fun h => NeZero.ne q ((Nat.zero_dvd.mp (h ▸ χ.conductor_dvd_level)))⟩
  rw [compact_induction, norm_neg]
  unfold nonunitMass
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n hn
  by_cases h : n.Coprime q
  · rw [if_pos h,if_pos h,norm_zero]
  rw [if_neg h,if_neg h,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hw : ‖wave (n:ℤ) β‖=1 := by
    unfold wave
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  have hS : Real.sin (Real.pi*(n:ℝ)/N)^2≤1 := by
    nlinarith only [Real.sin_le_one (Real.pi*(n:ℝ)/N),
      Real.neg_one_le_sin (Real.pi*(n:ℝ)/N),
      mul_nonneg (show 0≤1-Real.sin (Real.pi*(n:ℝ)/N) by linarith [Real.sin_le_one (Real.pi*(n:ℝ)/N)])
        (show 0≤1+Real.sin (Real.pi*(n:ℝ)/N) by linarith [Real.neg_one_le_sin (Real.pi*(n:ℝ)/N)])]
  rw [hw,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) hS).trans (by
    unfold coef
    rw [norm_mul,Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (chi_bound _ _))

/- The following arithmetic counting proof is migrated from the repository's
`Conjectures.Goldbach.GrhGoldbachExceptionDensity` (GoldbachDensityProgression). -/
theorem sum_vonMangoldt_not_coprime_le (q X : ℕ) (hq : 0 < q) (hX : 0 < X) :
    (∑ n ∈ (Finset.range (X + 1)).filter (fun n => ¬n.Coprime q), vonMangoldt n) ≤
      (q.primeFactors.card : ℝ) * Real.log (X : ℝ) := by
  classical
  let bad := (Finset.range (X + 1)).filter (fun n => ¬n.Coprime q)
  let powers := bad.filter IsPrimePow
  have hsupport : ∑ n ∈ powers, vonMangoldt n = ∑ n ∈ bad, vonMangoldt n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hn'
    exact vonMangoldt_eq_zero_iff.mpr
      (fun hpow => hn' (Finset.mem_filter.mpr ⟨hn, hpow⟩))
  have hinfo {n : ℕ} (hn : n ∈ powers) :
      n ≤ X ∧ ¬n.Coprime q ∧ IsPrimePow n := by
    obtain ⟨hbad, hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hrange, hnc⟩ := Finset.mem_filter.mp hbad
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hrange), hnc, hp⟩
  have hmaps : ∀ n ∈ powers, n.minFac ∈ q.primeFactors := by
    intro n hn
    obtain ⟨_, hnc, hpow⟩ := hinfo hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    rw [hp.pow_minFac hk.ne']
    apply hp.mem_primeFactors _ hq.ne'
    by_contra hnd
    exact hnc ((Nat.coprime_pow_left_iff hk p q).2 (hp.coprime_iff_not_dvd.mpr hnd))
  have hfiber (p : ℕ) (hpq : p ∈ q.primeFactors) :
      (∑ n ∈ powers.filter (fun n => n.minFac = p), vonMangoldt n) ≤
        Real.log (X : ℝ) := by
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpq
    have hsub : powers.filter (fun n => n.minFac = p) ⊆ (p ^ Nat.log p X).divisors := by
      intro n hn
      obtain ⟨hn', hmin⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnX, _, hpow⟩ := hinfo hn'
      obtain ⟨k, _, _, heq⟩ := (isPrimePow_nat_iff_bounded_log_minFac n).mp hpow
      rw [hmin] at heq
      have hk : k ≤ Nat.log p X := (Nat.le_log_iff_pow_le hp.one_lt hX.ne').2
        (heq ▸ hnX)
      apply Nat.mem_divisors.mpr
      refine ⟨?_, pow_ne_zero _ hp.ne_zero⟩
      rw [heq]
      exact pow_dvd_pow p hk
    calc
      _ ≤ ∑ n ∈ (p ^ Nat.log p X).divisors, vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
      _ = Real.log ((p ^ Nat.log p X : ℕ) : ℝ) := vonMangoldt_sum
      _ ≤ _ := Real.log_le_log (by exact_mod_cast pow_pos hp.pos (Nat.log p X))
        (by exact_mod_cast Nat.pow_log_le_self p hX.ne')
  calc
    _ = ∑ n ∈ powers, vonMangoldt n := hsupport.symm
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ powers.filter (fun n => n.minFac = p),
          vonMangoldt n := (Finset.sum_fiberwise_of_maps_to hmaps (fun n => vonMangoldt n)).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log (X : ℝ) := Finset.sum_le_sum hfiber
    _ = _ := by simp [nsmul_eq_mul]


theorem nonunitMass_le {q N : ℕ} [NeZero q] (hN : 0<N) :
    nonunitMass N q ≤ (q.primeFactors.card:ℝ)*Real.log (N:ℝ) := by
  unfold nonunitMass
  calc
    _ ≤ ∑ n ∈ range (N+1), if n.Coprime q then 0 else Λ n := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_range.mpr (mem_Ico.mp hn).2
      · intro n _ _
        split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
    _ = ∑ n ∈ (range (N+1)).filter (fun n => ¬n.Coprime q), Λ n := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn : n.Coprime q
      · rw [if_pos hn,if_neg (not_not_intro hn)]
      · rw [if_neg hn,if_pos hn]
    _ ≤ _ := sum_vonMangoldt_not_coprime_le q N (NeZero.pos q) hN


end
end GBLinnikMajorAnalyticCompactInduced
#print axioms GBLinnikMajorAnalyticCompactInduced.compact_induction
#print axioms GBLinnikMajorAnalyticCompactInduced.induction_norm
