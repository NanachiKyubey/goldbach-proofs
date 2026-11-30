import BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgression
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Finite Slab Ordinary Progression Explicit Formula Bounds (`OrdinaryProgressionBounds.lean`)

Companion module to `OrdinaryProgression.lean` (Part 3), proving directly from
`BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise` (zero `sorry`, zero custom `axiom`,
zero `native_decide`, zero `Float`, zero `set_option backward.*`) the exact smoothed
prime-progression explicit formula error bounds used by `CertTypes.checkCellCert` and
`OrdinaryBudget.lean` for BOTH weight modes:

1. **Elementary Character & Totient Foundations**:
   - `sqrt_le_totient_of_odd` (`√M ≤ φ(M)` for odd `M`);
   - `card_even_odd_characters` (exact half-even / half-odd parity balance for `M ≥ 3`);
   - `sum_re_logDeriv_primitive_le_zero` (`∑_{χ mod M} Re(L'/L(σ, ψ_χ)) ≤ 0` for `σ > 1`,
     elementary proof via `DirichletCharacter.changeLevel` without algebraic number fields).
2. **Riemann Zeta (`f = 1`) Two-Pole Partial Fraction, Hadamard–Poisson & Quarter-Line Bound**:
   - `two_pole_residue_limit_zeta`, `hadamard_poisson_zeta`, `norm_logDeriv_zeta_quarter_sharp`.
3. **Exact Zero-Sum Bounds Matching `CertTypes.lean`**:
   - Quadratic primitive bound `quad_zero_sum_bound_primitive`: `≤ (50 / 193) * log f - 1 / 16`
     (`primitive_beta_offset = -1/16`, eq. 30);
   - Quadratic average bound `quad_zero_sum_avg_bound_odd`:
     `≤ max (3 / 5) ((50 / 193) * log M - 115 / 386 + (3 / 5) * exp (-log M / 2))` (`beta_zero_bound`, eq. 16);
   - Linear average bound `lin_zero_sum_avg_bound_odd`:
     `≤ max (3127 / 500) ((43 / 80) * log M)` via exact 3-point Poisson combination at
     `σ ∈ {53/50, 3/2, 2}` with weights `(43/200, 41/200, 47/400)` summing to `43/80 = 0.5375` (eq. 1, 15).
4. **Smoothed Progression Explicit Formulas & Progression Reductions**:
   - Quadratic weight `ordQuadKernel(u) = u * (1 - u)` (`X = N / 6`, contour shift to `Re(s) = -1/4`);
   - Linear weight `cesaroKernel(u) = 1 - u` (`X = N / 2`, contour shift to `Re(s) = 1/4`);
   - Exported `quad_character_avg_error_bound`, `quad_progression_error_bound`,
     `quad_primitive_char_error_bound`, `linear_character_avg_error_bound`,
     and `linear_progression_error_bound`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction
open BuchstabSwitchingK2.SmoothExplicitFormula
open scoped BigOperators LSeries.notation

noncomputable section

/-! ### Section 1: Elementary Character & Totient Foundations -/

/-- For every odd prime `p ≥ 3` and exponent `k ≥ 1`, `p ^ k ≤ φ(p ^ k) ^ 2`. -/
private lemma prime_pow_le_sq_totient_of_odd {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) :
    p ^ k ≤ Nat.totient (p ^ k) ^ 2 := by
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hp.two_le
    rcases hodd with ⟨m, hm⟩
    lia
  rw [Nat.totient_prime_pow hp (by lia : 0 < k), mul_pow, ← pow_mul]
  cases k with
  | zero => lia
  | succ m =>
    have h1 : p ≤ (p - 1) ^ 2 := by
      have hsq : (p - 1) ^ 2 + 2 * p = p ^ 2 + 1 := by
        zify [show 1 ≤ p by lia]; ring
      nlinarith
    have h2 : p ^ m ≤ p ^ (m * 2) := Nat.pow_le_pow_right hp.pos (by lia)
    calc p ^ (m + 1) = p ^ m * p := by rw [pow_succ]
      _ ≤ p ^ (m * 2) * (p - 1) ^ 2 := Nat.mul_le_mul h2 h1

/-- For every odd positive integer `M`, `M ≤ φ(M) ^ 2`. -/
theorem nat_le_sq_totient_of_odd : ∀ {M : ℕ}, Odd M → M ≤ Nat.totient M ^ 2 := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hM
    by_cases hM1 : M ≤ 1
    · rcases hM with ⟨m, hm⟩
      have hMeq : M = 1 := by lia
      subst hMeq; norm_num
    · have hM_gt1 : 1 < M := by lia
      have hM_pos : 0 < M := by lia
      set p := M.minFac
      have hp : p.Prime := Nat.minFac_prime (by lia)
      have hp_dvd : p ∣ M := Nat.minFac_dvd M
      have hp_odd : Odd p := by
        rcases hM with ⟨m, hm⟩
        by_contra hnot
        have hpeven : Even p := Nat.not_odd_iff_even.mp hnot
        have h2p : 2 ∣ p := even_iff_two_dvd.mp hpeven
        have h2M : 2 ∣ M := dvd_trans h2p hp_dvd
        lia
      set k := M.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd hM_pos.ne' hp_dvd
      have hpk_dvd : p ^ k ∣ M := Nat.ordProj_dvd M p
      set M' := M / p ^ k
      have hM_eq : M = p ^ k * M' := (Nat.mul_div_cancel' hpk_dvd).symm
      have hcop : Nat.Coprime (p ^ k) M' := by
        have h1 : ¬ p ∣ M' := Nat.not_dvd_ordCompl hp hM_pos.ne'
        exact (hp.coprime_iff_not_dvd.mpr h1).pow_left k
      have hM'_odd : Odd M' := by
        rw [hM_eq] at hM
        exact (Nat.odd_mul.mp hM).2
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
      have hM'_lt : M' < M := Nat.div_lt_self hM_pos hpk_gt1
      have h1 := prime_pow_le_sq_totient_of_odd hp hp_odd (by lia : 1 ≤ k)
      have h2 := ih M' hM'_lt hM'_odd
      rw [hM_eq, Nat.totient_mul hcop, mul_pow]
      exact Nat.mul_le_mul h1 h2

/-- For every odd positive integer `M`, `Real.sqrt (M : ℝ) ≤ (Nat.totient M : ℝ)`. -/
theorem sqrt_le_totient_of_odd {M : ℕ} (hM : Odd M) :
    Real.sqrt (M : ℝ) ≤ (Nat.totient M : ℝ) := by
  rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
  exact_mod_cast nat_le_sq_totient_of_odd hM

/-- For every odd `M ≥ 5`, `4 ≤ Nat.totient M`. -/
theorem totient_ge_four_of_odd_ge_five {M : ℕ} (hM : Odd M) (h5 : 5 ≤ M) :
    4 ≤ Nat.totient M := by
  have hsq := nat_le_sq_totient_of_odd hM
  have heven : Even (Nat.totient M) := Nat.totient_even (by lia)
  rcases heven with ⟨t, ht⟩
  by_contra hlt
  have ht1 : t ≤ 1 := by lia
  have hphi2 : Nat.totient M ≤ 2 := by lia
  have hM4 : M ≤ 4 := hsq.trans (by nlinarith)
  lia

/-- For every `M ≥ 3`, `(-1 : ZMod M) ≠ 1`. -/
private lemma neg_one_ne_one_zmod {M : ℕ} (hM : 3 ≤ M) : (-1 : ZMod M) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod M) = 0 := by
    have : (1 : ZMod M) + 1 = 0 := by linear_combination -h
    simpa [one_add_one_eq_two] using this
  have hdvd : M ∣ 2 := (ZMod.natCast_eq_zero_iff 2 M).mp (by simpa using h2)
  have hle : M ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  lia

/-- For `M ≥ 3`, the sum of `χ (-1)` over all Dirichlet characters mod `M` is `0`. -/
theorem sum_char_neg_one_eq_zero {M : ℕ} [NeZero M] (hM : 3 ≤ M) :
    ∑ χ : DirichletCharacter ℂ M, χ (-1) = 0 := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := M)
    (a := (1 : ZMod M)) isUnit_one (-1 : ZMod M)
  have hne : (1 : ZMod M) ≠ -1 := (neg_one_ne_one_zmod hM).symm
  simpa [hne] using h

/-- For `M ≥ 3`, exactly half the Dirichlet characters mod `M` are even and half are odd. -/
theorem card_even_odd_characters {M : ℕ} [NeZero M] (hM : 3 ≤ M) :
    ((Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ (-1) = 1)).card : ℝ) =
      (Nat.totient M : ℝ) / 2 ∧
    ((Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ (-1) ≠ 1)).card : ℝ) =
      (Nat.totient M : ℝ) / 2 := by
  set Ev := Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ (-1) = 1)
  set Od := Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ (-1) ≠ 1)
  have hcard_tot : Ev.card + Od.card = Nat.totient M := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (DirichletCharacter ℂ M)))
      (p := fun χ => χ (-1) = 1)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at h1
    exact h1
  have hsum := sum_char_neg_one_eq_zero (M := M) hM
  have hsplit : (∑ χ : DirichletCharacter ℂ M, χ (-1)) =
      (Ev.card : ℂ) - (Od.card : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : DirichletCharacter ℂ M => χ (-1) = 1)]
    have hE : ∑ χ ∈ Ev, χ (-1) = (Ev.card : ℂ) := by
      have : ∀ χ ∈ Ev, χ (-1) = 1 := fun χ hχ => (Finset.mem_filter.mp hχ).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hO : ∑ χ ∈ Od, χ (-1) = -(Od.card : ℂ) := by
      have : ∀ χ ∈ Od, χ (-1) = -1 := fun χ hχ => by
        have hne : χ (-1) ≠ 1 := (Finset.mem_filter.mp hχ).2
        rcases χ.even_or_odd with hev | hodd
        · exact absurd hev hne
        · exact hodd
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    change (∑ χ ∈ Ev, χ (-1)) + (∑ χ ∈ Od, χ (-1)) = (Ev.card : ℂ) - (Od.card : ℂ)
    rw [hE, hO, sub_eq_add_neg]
  rw [hsplit] at hsum
  have hre := congrArg Complex.re hsum
  simp only [sub_re, natCast_re, zero_re] at hre
  have htotR : (Ev.card : ℝ) + (Od.card : ℝ) = (Nat.totient M : ℝ) := by exact_mod_cast hcard_tot
  constructor <;> linarith

/-- Elementary nonnegativity of the character sum `∑_{χ mod M} ψ_χ(p^k)` for every prime `p`
and `k : ℕ`, proved via `DirichletCharacter.changeLevel` without number fields. -/
theorem sum_primitive_apply_prime_pow_nonneg {M : ℕ} [NeZero M] {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ (∑ χ : DirichletCharacter ℂ M, χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor)).re := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, Nat.cast_one, map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, natCast_re]
    exact Nat.cast_nonneg _
  have hM_ne : M ≠ 0 := NeZero.ne M
  set a := M.factorization p
  set M' := M / p ^ a
  have hpa_dvd : p ^ a ∣ M := Nat.ordProj_dvd M p
  have hM'_dvd : M' ∣ M := Nat.div_dvd_of_dvd hpa_dvd
  have hM_eq : M = p ^ a * M' := (Nat.mul_div_cancel' hpa_dvd).symm
  have hM'_ne : M' ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hM_eq; exact hM_ne hM_eq
  have : NeZero M' := ⟨hM'_ne⟩
  have hp_ndvd_M' : ¬ p ∣ M' := Nat.not_dvd_ordCompl hp hM_ne
  have hcop_p_M' : Nat.Coprime p M' := hp.coprime_iff_not_dvd.mpr hp_ndvd_M'
  have hcop_pk_M' : Nat.Coprime (p ^ k) M' := hcop_p_M'.pow_left k
  have hcop_pa_M' : Nat.Coprime (p ^ a) M' := hcop_p_M'.pow_left a
  let S_good := Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ.conductor ∣ M')
  have hzero_bad : ∀ χ : DirichletCharacter ℂ M, ¬ (χ.conductor ∣ M') →
      χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) = 0 := by
    intro χ hndvd
    have hpdvd_cond : p ∣ χ.conductor := by
      by_contra hnp
      have hcop_c_pa : Nat.Coprime χ.conductor (p ^ a) :=
        (hp.coprime_iff_not_dvd.mpr hnp).symm.pow_right a
      have hc_dvd : χ.conductor ∣ p ^ a * M' := hM_eq ▸ χ.conductor_dvd_level
      exact hndvd (hcop_c_pa.dvd_of_dvd_mul_left hc_dvd)
    have hncop : ¬ IsCoprime ((p ^ k : ℕ) : ℤ) (χ.conductor : ℤ) := by
      intro hcopZ
      have hcopN : Nat.Coprime (p ^ k) χ.conductor := Nat.isCoprime_iff_coprime.mp hcopZ
      have hp_dvd_pk : p ∣ p ^ k := dvd_pow_self p hk0
      have h1 : p ∣ 1 := hcopN ▸ Nat.dvd_gcd hp_dvd_pk hpdvd_cond
      exact hp.ne_one (Nat.dvd_one.mp h1)
    have h0 := (χ.primitiveCharacter.apply_eq_zero_iff (a := ((p ^ k : ℕ) : ℤ))).mpr hncop
    simpa only [Int.cast_natCast] using h0
  have hsum_filt : ∑ χ : DirichletCharacter ℂ M,
        χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) =
      ∑ χ ∈ S_good, χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : DirichletCharacter ℂ M => χ.conductor ∣ M')]
    have hbad : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ M => ¬ χ.conductor ∣ M'),
        χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) = 0 :=
      Finset.sum_eq_zero fun χ hχ => hzero_bad χ (Finset.mem_filter.mp hχ).2
    rw [hbad, add_zero]
  have hbij : ∑ χ ∈ S_good, χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) =
      ∑ χ' : DirichletCharacter ℂ M', χ' ((p ^ k : ℕ) : ZMod M') := by
    symm
    refine Finset.sum_bij (fun χ' _ => DirichletCharacter.changeLevel hM'_dvd χ') ?_ ?_ ?_ ?_
    · intro χ' _
      simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [DirichletCharacter.conductor_changeLevel χ' hM'_dvd]
      exact χ'.conductor_dvd_level
    · intro χ₁ _ χ₂ _ hEq
      exact DirichletCharacter.changeLevel_injective hM'_dvd hEq
    · intro χ hχ
      have hc_dvd : χ.conductor ∣ M' := (Finset.mem_filter.mp hχ).2
      have hft : χ.FactorsThrough M' :=
        (χ.mem_conductorSet_iff_conductor_dvd hM'_dvd).mpr hc_dvd
      refine ⟨hft.χ₀, Finset.mem_univ _, ?_⟩
      exact hft.eq_changeLevel.symm
    · intro χ' _
      have h1 := DirichletCharacter.primitiveCharacter_changeLevel_apply hM'_dvd χ' ((p ^ k : ℕ) : ℤ)
      have h2 := χ'.primitiveCharacter_apply_of_isCoprime (a := ((p ^ k : ℕ) : ℤ))
        (Nat.isCoprime_iff_coprime.mpr hcop_pk_M')
      simpa only [Int.cast_natCast] using (h1.trans h2).symm
  rw [hsum_filt, hbij]
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := M')
    (a := (1 : ZMod M')) isUnit_one ((p ^ k : ℕ) : ZMod M')
  have horth' : ∑ χ' : DirichletCharacter ℂ M', χ' ((p ^ k : ℕ) : ZMod M') =
      if (1 : ZMod M') = ((p ^ k : ℕ) : ZMod M') then (Nat.totient M' : ℂ) else 0 := by
    simpa using horth
  rw [horth']
  split_ifs
  · simp only [natCast_re]; exact Nat.cast_nonneg _
  · simp

/-- The primitive `L`-function `L(s, χ.primitiveCharacter)` attached to `χ : DirichletCharacter ℂ M`,
packaged cleanly with its `NeZero χ.conductor` proof. -/
def primitiveLFunction {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (s : ℂ) : ℂ :=
  @DirichletCharacter.LFunction χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s

private lemma LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    L (↗χ * ↗Λ) s = -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) := by
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, neg_div,
    DirichletCharacter.LFunction_eq_LSeries χ hs,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]

private lemma finset_sum_tsum_eq_tsum_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    ∑ i ∈ s, ∑' n : ℕ, f i n = ∑' n : ℕ, ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Summable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Summable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_s : Summable (fun n => ∑ i ∈ s, f i n) := summable_sum hfs
    rw [Finset.sum_insert ha, ih hfs, ← hfa.tsum_add hsum_s]
    refine tsum_congr fun n => ?_
    rw [Finset.sum_insert ha]

/-- **Elementary Dedekind-Zeta Derivative Nonpositivity (`sum_re_logDeriv_primitive_le_zero`)**:
for every `M ≥ 1` and `σ > 1`, `∑_{χ mod M} Re((L'/L)(σ, χ.primitiveCharacter)) ≤ 0`. -/
theorem sum_re_logDeriv_primitive_le_zero {M : ℕ} [NeZero M] {σ : ℝ} (hσ : 1 < σ) :
    ∑ χ : DirichletCharacter ℂ M,
      (deriv (primitiveLFunction χ) (σ : ℂ) / primitiveLFunction χ (σ : ℂ)).re ≤ 0 := by
  have hσc : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hsumm_χ : ∀ χ : DirichletCharacter ℂ M,
      Summable (fun n : ℕ => LSeries.term (↗χ.primitiveCharacter * ↗Λ) (σ : ℂ) n) := fun χ =>
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.primitiveCharacter hσc
  have hchar_eq : ∀ χ : DirichletCharacter ℂ M,
      -(deriv (primitiveLFunction χ) (σ : ℂ) / primitiveLFunction χ (σ : ℂ)) =
        ∑' n : ℕ, LSeries.term (↗χ.primitiveCharacter * ↗Λ) (σ : ℂ) n := by
    intro χ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have h := LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ.primitiveCharacter hσc
    unfold primitiveLFunction
    rw [← h]; rfl
  have hsum_neg : -(∑ χ : DirichletCharacter ℂ M,
        deriv (primitiveLFunction χ) (σ : ℂ) / primitiveLFunction χ (σ : ℂ)) =
      ∑' n : ℕ, ∑ χ : DirichletCharacter ℂ M,
        LSeries.term (↗χ.primitiveCharacter * ↗Λ) (σ : ℂ) n := by
    rw [← Finset.sum_neg_distrib]
    simp_rw [hchar_eq]
    apply finset_sum_tsum_eq_tsum_sum
    intro χ _; exact hsumm_χ χ
  have hsumm_all : Summable (fun n : ℕ => ∑ χ : DirichletCharacter ℂ M,
      LSeries.term (↗χ.primitiveCharacter * ↗Λ) (σ : ℂ) n) :=
    summable_sum fun χ _ => hsumm_χ χ
  have hre_eq : -(∑ χ : DirichletCharacter ℂ M,
        (deriv (primitiveLFunction χ) (σ : ℂ) / primitiveLFunction χ (σ : ℂ)).re) =
      ∑' n : ℕ, (∑ χ : DirichletCharacter ℂ M,
        LSeries.term (↗χ.primitiveCharacter * ↗Λ) (σ : ℂ) n).re := by
    have h1 := congrArg Complex.re hsum_neg
    rw [neg_re, Complex.re_sum] at h1
    rw [h1]
    exact Complex.reCLM.map_tsum hsumm_all
  have hterm_nn : ∀ n : ℕ, 0 ≤ (∑ χ : DirichletCharacter ℂ M,
      LSeries.term (↗χ.primitiveCharacter * ↗Λ) (σ : ℂ) n).re := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; simp [LSeries.term]
    · by_cases hpp : IsPrimePow n
      · rw [isPrimePow_nat_iff] at hpp
        rcases hpp with ⟨p, k, hp, _, rfl⟩
        have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
        have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpk_ne)
        have hfac : ∀ χ : DirichletCharacter ℂ M,
            LSeries.term (↗χ.primitiveCharacter * ↗Λ) (σ : ℂ) (p ^ k) =
              ((Λ (p ^ k) / ((p ^ k : ℕ) : ℝ) ^ σ : ℝ) : ℂ) *
                χ.primitiveCharacter ((p ^ k : ℕ) : ZMod χ.conductor) := by
          intro χ
          simp only [LSeries.term, hpk_ne, ↓reduceIte, Pi.mul_apply, Complex.ofReal_div]
          rw [show (((p ^ k : ℕ) : ℂ) ^ (σ : ℂ)) = ((((p ^ k : ℕ) : ℝ) ^ σ : ℝ) : ℂ) from by
            rw [Complex.ofReal_cpow hpk_pos.le]; simp]
          ring
        simp_rw [hfac, ← Finset.mul_sum, Complex.re_ofReal_mul]
        exact mul_nonneg
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hpk_pos.le _))
          (sum_primitive_apply_prime_pow_nonneg hp k)
      · have hL0 : Λ n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        have h0 : ∀ χ : DirichletCharacter ℂ M,
            LSeries.term (↗χ.primitiveCharacter * ↗Λ) (σ : ℂ) n = 0 := by
          intro χ; simp [LSeries.term, hn0, hL0]
        simp [h0]
  have htsum_nn : 0 ≤ ∑' n : ℕ, (∑ χ : DirichletCharacter ℂ M,
      LSeries.term (↗χ.primitiveCharacter * ↗Λ) (σ : ℂ) n).re :=
    tsum_nonneg hterm_nn
  linarith

/-! ### Section 2: Riemann Zeta (`f = 1`) Two-Pole Partial Fraction, Hadamard–Poisson & Quarter-Line Bound -/

/-- Entire completed Riemann xi-function `ξ(s) = s * (s - 1) * Λ₀(s) + 1`, satisfying
`ξ(1 - s) = ξ(s)` and `ξ(s) = s * (s - 1) * Γ_ℝ(s) * ζ(s)` on `0 < Re(s), s ≠ 1`. -/
def xiZeta (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

theorem differentiable_xiZeta : Differentiable ℂ xiZeta :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add
    (differentiable_const 1)

theorem xiZeta_one_sub (s : ℂ) : xiZeta (1 - s) = xiZeta s := by
  unfold xiZeta
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem xiZeta_eq_mul_completed (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xiZeta s = s * (s - 1) * completedRiemannZeta s := by
  unfold xiZeta
  rw [completedRiemannZeta_eq]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]
  ring

theorem xiZeta_eq_mul_riemannZeta {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) :
    xiZeta s = s * (s - 1) * s.Gammaℝ * riemannZeta s := by
  have hs_ne0 : s ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
  rw [xiZeta_eq_mul_completed s hs_ne0 hs1, riemannZeta_def_of_ne_zero hs_ne0]
  have hG : s.Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  field_simp [hG]

theorem xiZeta_conj (s : ℂ) : xiZeta (starRingEnd ℂ s) = starRingEnd ℂ (xiZeta s) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [xiZeta]
  · by_cases hs1 : s = 1
    · subst hs1; simp [xiZeta]
    · have hc0 : starRingEnd ℂ s ≠ 0 := by simpa using hs0
      have hc1 : starRingEnd ℂ s ≠ 1 := by
        intro h; exact hs1 (by simpa using congrArg (starRingEnd ℂ) h)
      rw [xiZeta_eq_mul_completed _ hc0 hc1, xiZeta_eq_mul_completed s hs0 hs1,
        completedRiemannZeta_conj]
      simp [map_mul, map_sub]

theorem xiZeta_eq_zero_iff_crit (hRH : CitedPremises.RiemannZetaZerosOnLine) (s : ℂ) :
    xiZeta s = 0 ↔ s.re = 1 / 2 ∧ riemannZeta s = 0 := by
  constructor
  · intro h0
    by_cases hs0 : s = 0
    · subst hs0; simp [xiZeta] at h0
    · by_cases hs1 : s = 1
      · subst hs1; simp [xiZeta] at h0
      · by_cases hre_pos : 0 < s.re
        · rw [xiZeta_eq_mul_riemannZeta hre_pos hs1] at h0
          have hfac : s * (s - 1) * s.Gammaℝ ≠ 0 :=
            mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
              (Complex.Gammaℝ_ne_zero_of_re_pos hre_pos)
          have hz : riemannZeta s = 0 := (mul_eq_zero.mp h0).resolve_left hfac
          have hntriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
            rintro ⟨n, hn⟩
            have hre := congrArg Complex.re hn
            simp at hre
            linarith [Nat.cast_nonneg (α := ℝ) n]
          exact ⟨hRH s hz hntriv hs1, hz⟩
        · have h1re : 0 < (1 - s).re := by simp; linarith [le_of_not_gt hre_pos]
          have h1s_ne1 : 1 - s ≠ 1 := fun h => hs0 (by linear_combination -h)
          have h1s_ne0 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
          have h0' : xiZeta (1 - s) = 0 := by rw [xiZeta_one_sub]; exact h0
          rw [xiZeta_eq_mul_riemannZeta h1re h1s_ne1] at h0'
          have hfac : (1 - s) * (1 - s - 1) * (1 - s).Gammaℝ ≠ 0 :=
            mul_ne_zero (mul_ne_zero h1s_ne0 (sub_ne_zero.mpr h1s_ne1))
              (Complex.Gammaℝ_ne_zero_of_re_pos h1re)
          have hz' : riemannZeta (1 - s) = 0 := (mul_eq_zero.mp h0').resolve_left hfac
          have hntriv' : ¬∃ n : ℕ, 1 - s = -2 * ((n : ℂ) + 1) := by
            rintro ⟨n, hn⟩
            have := congrArg Complex.re hn
            simp at this h1re
            linarith [Nat.cast_nonneg (α := ℝ) n]
          have hhalf := hRH (1 - s) hz' hntriv' h1s_ne1
          simp at hhalf
          linarith [le_of_not_gt hre_pos]
  · rintro ⟨hre, hz⟩
    have hs1 : s ≠ 1 := fun h => by rw [h] at hre; norm_num at hre
    rw [xiZeta_eq_mul_riemannZeta (by linarith) hs1, hz, mul_zero]

lemma xiZeta_logDeriv_eq_right {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    deriv xiZeta s / xiZeta s =
      1 / s + 1 / (s - 1) + deriv Complex.Gammaℝ s / s.Gammaℝ +
        deriv riemannZeta s / riemannZeta s := by
  have hs_ne0 : s ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
  have hs_sub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hG_ne0 : s.Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  have hopen : IsOpen {w : ℂ | 0 < w.re ∧ w ≠ 1} :=
    show IsOpen ({w : ℂ | 0 < w.re} ∩ {w : ℂ | w ≠ 1}) from
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : xiZeta =ᶠ[𝓝 s] fun w => w * (w - 1) * w.Gammaℝ * riemannZeta w := by
    filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with w hw
    exact xiZeta_eq_mul_riemannZeta hw.1 hw.2
  have hG_diff : DifferentiableAt ℂ Complex.Gammaℝ s := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2)) s := by
      refine DifferentiableAt.const_cpow ?_ (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      exact differentiableAt_id.neg.div_const 2
    have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (w / 2)) s :=
      (Complex.differentiableAt_Gamma (s / 2) fun m hm => by
        have := congrArg Complex.re hm; simp at this; linarith).comp s
        (differentiableAt_id.div_const 2)
    exact h1.mul h2
  have hZ_diff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hP1 : HasDerivAt (fun w : ℂ => w * (w - 1)) (1 * (s - 1) + s * 1) s :=
    (hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)
  have hP2 : HasDerivAt (fun w : ℂ => w * (w - 1) * w.Gammaℝ)
      ((1 * (s - 1) + s * 1) * s.Gammaℝ + s * (s - 1) * deriv Complex.Gammaℝ s) s :=
    hP1.mul hG_diff.hasDerivAt
  have hP3 : HasDerivAt (fun w : ℂ => w * (w - 1) * w.Gammaℝ * riemannZeta w)
      (((1 * (s - 1) + s * 1) * s.Gammaℝ + s * (s - 1) * deriv Complex.Gammaℝ s) * riemannZeta s +
        s * (s - 1) * s.Gammaℝ * deriv riemannZeta s) s :=
    hP2.mul hZ_diff.hasDerivAt
  rw [hev.deriv_eq, xiZeta_eq_mul_riemannZeta hs0 hs1, hP3.deriv]
  field_simp [hs_ne0, hs_sub1, hG_ne0, hz]

lemma xiZeta_neg_logDeriv_eq_one_sub {s : ℂ} (_hxi : xiZeta s ≠ 0) :
    -(deriv xiZeta s / xiZeta s) = deriv xiZeta (1 - s) / xiZeta (1 - s) := by
  have hcomp : HasDerivAt (fun w : ℂ => xiZeta (1 - w)) (-deriv xiZeta (1 - s)) s := by
    have h1 := (differentiable_xiZeta (1 - s)).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) s := by
      have h := (hasDerivAt_id s).neg.const_add (1 : ℂ)
      have hfn : (fun x : ℂ => (1 : ℂ) + (-id) x) = fun w => 1 - w := by
        ext w; simp [sub_eq_add_neg]
      rwa [hfn] at h
    have h3 : HasDerivAt (fun w : ℂ => xiZeta (1 - w)) (deriv xiZeta (1 - s) * -1) s := by
      simpa [Function.comp_def] using h1.comp s h2
    simpa only [mul_neg_one] using h3
  have heq : (fun w : ℂ => xiZeta (1 - w)) = xiZeta := funext xiZeta_one_sub
  rw [heq] at hcomp
  rw [hcomp.deriv, xiZeta_one_sub, neg_div, neg_neg]

lemma xiZeta_logDeriv_conj {s : ℂ} (_hxi : xiZeta s ≠ 0) :
    deriv xiZeta (starRingEnd ℂ s) / xiZeta (starRingEnd ℂ s) =
      starRingEnd ℂ (deriv xiZeta s / xiZeta s) := by
  have hderiv : deriv xiZeta (starRingEnd ℂ s) = starRingEnd ℂ (deriv xiZeta s) := by
    have h1 : HasDerivAt xiZeta (deriv xiZeta s) s := (differentiable_xiZeta s).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => starRingEnd ℂ (xiZeta (starRingEnd ℂ w)))
        (starRingEnd ℂ (deriv xiZeta s)) (starRingEnd ℂ s) := by
      rw [hasDerivAt_iff_tendsto_slope]
      have ht := hasDerivAt_iff_tendsto_slope.mp h1
      have hconj := (Complex.continuous_conj.tendsto (deriv xiZeta s)).comp ht
      have hmap : Filter.Tendsto (starRingEnd ℂ) (𝓝[≠] (starRingEnd ℂ s)) (𝓝[≠] s) := by
        rw [tendsto_nhdsWithin_iff]
        have hct : ContinuousAt (starRingEnd ℂ) (starRingEnd ℂ s) := Complex.continuous_conj.continuousAt
        rw [ContinuousAt, Complex.conj_conj] at hct
        refine ⟨hct.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun w hw => by
            intro heq; exact hw (by simpa using congrArg (starRingEnd ℂ) heq)⟩
      refine (hconj.comp hmap).congr fun w => ?_
      simp only [Function.comp_apply, slope_def_field, Complex.conj_conj, map_div₀, map_sub]
    have heq : (fun w : ℂ => starRingEnd ℂ (xiZeta (starRingEnd ℂ w))) = xiZeta := by
      ext w; rw [xiZeta_conj, Complex.conj_conj]
    rw [heq] at h2
    exact h2.deriv
  rw [hderiv, xiZeta_conj, map_div₀]

/-- Logarithmic derivative of `Complex.Gammaℝ` on `0 < s.re`. -/
lemma norm_logDeriv_Gammaℝ_le_log {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖deriv Complex.Gammaℝ s / s.Gammaℝ‖ ≤ 6 + (5 / 2 : ℝ) * Real.log (2 + ‖s‖) := by
  have hs0 : 0 < s.re := by linarith
  have h := norm_logDeriv_gammaFactor_le_log (1 : DirichletCharacter ℂ 1) hs
  have hgf : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) = Complex.Gammaℝ := by
    ext w; simp [DirichletCharacter.gammaFactor]
  rwa [hgf] at h

/-- Horizontal-edge bound for `ξ'/ξ` on `1/4 ≤ xr ≤ σ₁` at height `±T'` from
`exists_good_shift_height_zeta`. -/
private lemma xiZeta_horizontal_bound (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {σ₁ : ℝ} (hσ1_ge3 : 3 ≤ σ₁) {M : ℕ} (hM : 2 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (xr yr : ℝ), 1 - σ₁ ≤ xr → xr ≤ σ₁ → (yr = T' ∨ yr = -T') →
        xiZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv xiZeta ((xr : ℂ) + (yr : ℂ) * I) / xiZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2 := by
  obtain ⟨T', hT1, hT2, hhor⟩ :=
    exists_good_shift_height_zeta hRH (T := (M : ℝ)) (by exact_mod_cast hM)
  refine ⟨T', hT1, hT2, ?_⟩
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hT'_pos : 0 < T' := by linarith
  have hlog680 : 1 ≤ Real.log (680 * ((M : ℝ) + 3)) := by
    have : Real.exp 1 ≤ 680 * ((M : ℝ) + 3) := by
      have := Real.exp_one_lt_d9; linarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  have hlog4 : 1 ≤ Real.log (4 + σ₁) := by
    have : Real.exp 1 ≤ 4 + σ₁ := by
      have := Real.exp_one_lt_d9; linarith
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  have hright_bound : ∀ (xr yr : ℝ), 1 / 2 ≤ xr → xr ≤ σ₁ → (yr = T' ∨ yr = -T') →
      xiZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv xiZeta ((xr : ℂ) + (yr : ℂ) * I) / xiZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2 := by
    intro xr yr hxr1 hxr2 hyr
    set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos hT'_pos
      · rw [abs_neg]; exact abs_of_pos hT'_pos
    have hz_ne1 : z ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp [z] at this; rw [this] at hyr_abs; simp at hyr_abs; linarith
    have hz_ne0 : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
    have hnz_le : 2 + ‖z‖ ≤ (4 + σ₁) * (680 * ((M : ℝ) + 3)) := by
      have h1 := norm_add_le (xr : ℂ) ((yr : ℂ) * I)
      have h2 : ‖z‖ ≤ σ₁ + T' := by
        have h' : ‖z‖ ≤ xr + T' := by
          simpa [z, Complex.norm_real, abs_of_pos (by linarith : 0 < xr), hyr_abs] using h1
        linarith
      nlinarith
    have hlogz : Real.log (2 + ‖z‖) ≤ Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁) := by
      have h := Real.log_le_log (by positivity) hnz_le
      rw [Real.log_mul (by positivity) (by positivity)] at h; linarith
    have hgam : ‖deriv Complex.Gammaℝ z / z.Gammaℝ‖ ≤
        6 + (5 / 2 : ℝ) * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) := by
      have h := norm_logDeriv_Gammaℝ_le_log (s := z) (by simp [z]; linarith)
      linarith
    have hrat1 : ‖(1 : ℂ) / z‖ ≤ 2 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hz_ne0)]
      have : (1 / 2 : ℝ) ≤ ‖z‖ := (show (1 / 2 : ℝ) ≤ z.re by simp [z]; linarith).trans (Complex.re_le_norm z)
      linarith
    have hrat2 : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 := by
      have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hne)]
      have him : T' ≤ ‖z - 1‖ := by
        have := Complex.abs_im_le_norm (z - 1)
        simpa [z, hyr_abs] using this
      linarith
    have hZ_info : riemannZeta z ≠ 0 ∧
        ‖deriv riemannZeta z / riemannZeta z‖ ≤
          12000 * (Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
      by_cases hxr32 : xr ≤ 3 / 2
      · obtain ⟨hzne, hbd⟩ := hhor xr yr (by linarith) hxr32 hyr
        refine ⟨hzne, hbd.trans ?_⟩
        have hlog_sq : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ≤ 2 * Real.log (680 * ((M : ℝ) + 3)) := by
          have hle : 1440 * ((M : ℝ) + 3) ^ 2 ≤ (680 * ((M : ℝ) + 3)) ^ 2 := by nlinarith
          have h := Real.log_le_log (by positivity) hle
          rw [Real.log_pow] at h; push_cast at h; exact h
        have hlog_nn : 0 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) :=
          Real.log_nonneg (by nlinarith)
        have hsq := pow_le_pow_left₀ hlog_nn hlog_sq 2
        nlinarith
      · refine ⟨riemannZeta_ne_zero_of_one_le_re (by simp [z]; linarith), ?_⟩
        have h32 := norm_logDeriv_zeta_three_halves_le (s := z) (by simp [z]; linarith)
        nlinarith
    have hxi_ne : xiZeta z ≠ 0 := by
      rw [xiZeta_eq_mul_riemannZeta (by simp [z]; linarith) hz_ne1]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hz_ne0 (sub_ne_zero.mpr hz_ne1))
        (Complex.Gammaℝ_ne_zero_of_re_pos (by simp [z]; linarith))) hZ_info.1
    refine ⟨hxi_ne, ?_⟩
    rw [xiZeta_logDeriv_eq_right (by simp [z]; linarith) hz_ne1 hZ_info.1]
    have htri1 := norm_add_le (1 / z + 1 / (z - 1) + deriv Complex.Gammaℝ z / z.Gammaℝ)
      (deriv riemannZeta z / riemannZeta z)
    have htri2 := norm_add_le (1 / z + 1 / (z - 1)) (deriv Complex.Gammaℝ z / z.Gammaℝ)
    have htri3 := norm_add_le ((1 : ℂ) / z) ((1 : ℂ) / (z - 1))
    nlinarith [hZ_info.2]
  intro xr yr hxr1 hxr2 hyr
  by_cases hhalf : 1 / 2 ≤ xr
  · exact hright_bound xr yr hhalf hxr2 hyr
  · have h1xr1 : 1 / 2 ≤ 1 - xr := by linarith
    have h1xr2 : 1 - xr ≤ σ₁ := by linarith
    have hneg_yr : -yr = T' ∨ -yr = -T' := by
      rcases hyr with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg T')
    have hr := hright_bound (1 - xr) (-yr) h1xr1 h1xr2 hneg_yr
    set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
    have h1z : 1 - z = ((1 - xr : ℝ) : ℂ) + ((-yr : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [z]
    have hxi_ne : xiZeta z ≠ 0 := by rw [← xiZeta_one_sub, h1z]; exact hr.1
    refine ⟨hxi_ne, ?_⟩
    rw [← norm_neg, xiZeta_neg_logDeriv_eq_one_sub hxi_ne, h1z]
    exact hr.2

private lemma integral_inv_sq_add_le_pi_div {R : ℝ} (hR_pos : 0 < R) (t T : ℝ) :
    ∫ y : ℝ in -T..T, 1 / (R ^ 2 + (y - t) ^ 2) ≤ Real.pi / R := by
  have hden_ne : ∀ y : ℝ, R ^ 2 + (y - t) ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => R ^ 2 + (y - t) ^ 2) :=
    continuous_const.add ((continuous_id.sub continuous_const).pow 2)
  have hderiv : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (1 / R) * Real.arctan ((y - t) / R))
      (1 / (R ^ 2 + (y - t) ^ 2)) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => (y - t) / R) (1 / R) y :=
      ((hasDerivAt_id y).sub_const t).div_const R
    have h2 : HasDerivAt (fun y : ℝ => Real.arctan ((y - t) / R))
        (1 / (1 + ((y - t) / R) ^ 2) * (1 / R)) y := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan ((y - t) / R)).comp y h1
    have h3 := h2.const_mul (1 / R)
    have heq : (1 / R) * (1 / (1 + ((y - t) / R) ^ 2) * (1 / R)) = 1 / (R ^ 2 + (y - t) ^ 2) := by
      have hden : 1 + ((y - t) / R) ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hden2 : R ^ 2 + (y - t) ^ 2 ≠ 0 := hden_ne y
      field_simp [hR_pos.ne', hden, hden2]
    rwa [heq] at h3
  have hcont : Continuous (fun y : ℝ => 1 / (R ^ 2 + (y - t) ^ 2)) :=
    continuous_const.div hcont_den hden_ne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y) (hcont.intervalIntegrable _ _)]
  have h1 := Real.arctan_lt_pi_div_two ((T - t) / R)
  have h2 := Real.neg_pi_div_two_lt_arctan ((-T - t) / R)
  have hinv_pos : 0 < 1 / R := one_div_pos.mpr hR_pos
  nlinarith [show (1 / R) * (Real.pi / 2) - (1 / R) * (-(Real.pi / 2)) = Real.pi / R by ring]

private lemma integral_rpow_neg_three_halves_le {R : ℝ} (hR_pos : 0 < R) (t : ℝ) {T : ℝ}
    (hT : |t| < T) :
    ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤ 4 * R ^ (-(1 / 2 : ℝ)) := by
  have hcont : Continuous (fun y : ℝ => (R + |y - t|) ^ (-(3 / 2 : ℝ))) :=
    Continuous.rpow (continuous_const.add (continuous_abs.comp (continuous_id.sub continuous_const)))
      continuous_const fun y => Or.inl (by linarith [abs_nonneg (y - t)])
  have hsplit : ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) =
      (∫ y : ℝ in -T..t, (R + |y - t|) ^ (-(3 / 2 : ℝ))) +
      (∫ y : ℝ in t..T, (R + |y - t|) ^ (-(3 / 2 : ℝ))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have ht_in : -T ≤ t ∧ t ≤ T := by have := abs_lt.mp hT; exact ⟨this.1.le, this.2.le⟩
  have hleft : ∫ y : ℝ in -T..t, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤ 2 * R ^ (-(1 / 2 : ℝ)) := by
    have hcongr : Set.EqOn (fun y : ℝ => (R + |y - t|) ^ (-(3 / 2 : ℝ)))
        (fun y : ℝ => (R + (t - y)) ^ (-(3 / 2 : ℝ))) (Set.uIcc (-T) t) := fun y hy => by
      rw [Set.uIcc_of_le ht_in.1] at hy; dsimp only; rw [abs_of_nonpos (by linarith [hy.2]), neg_sub]
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ y ∈ Set.uIcc (-T) t,
        HasDerivAt (fun y : ℝ => 2 * (R + (t - y)) ^ (-(1 / 2 : ℝ)))
          ((R + (t - y)) ^ (-(3 / 2 : ℝ))) y := fun y hy => by
      rw [Set.uIcc_of_le ht_in.1] at hy
      have hpos : 0 < R + (t - y) := by linarith [hy.2]
      have h1 : HasDerivAt (fun y : ℝ => R + (t - y)) (-1) y := by
        have h := ((hasDerivAt_id y).neg.const_add t).const_add R
        have hfn : (fun x : ℝ => R + (t + (-id) x)) = fun y => R + (t - y) := by
          ext z; simp [sub_eq_add_neg]
        rwa [hfn] at h
      have h2 : HasDerivAt (fun y : ℝ => (R + (t - y)) ^ (-(1 / 2 : ℝ)))
          ((-(1 / 2 : ℝ)) * (R + (t - y)) ^ (-(1 / 2 : ℝ) - 1) * (-1)) y := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).comp y h1
      have h3 := h2.const_mul 2
      have heq : 2 * ((-(1 / 2 : ℝ)) * (R + (t - y)) ^ (-(1 / 2 : ℝ) - 1) * (-1)) =
          (R + (t - y)) ^ (-(3 / 2 : ℝ)) := by
        rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
      rwa [heq] at h3
    have hc' : ContinuousOn (fun y : ℝ => (R + (t - y)) ^ (-(3 / 2 : ℝ))) (Set.uIcc (-T) t) := by
      rw [Set.uIcc_of_le ht_in.1]
      exact ContinuousOn.rpow (continuousOn_const.add (continuousOn_const.sub continuousOn_id))
        continuousOn_const fun y hy => Or.inl (by linarith [hy.2])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc'.intervalIntegrable]
    have hnn : 0 ≤ 2 * (R + (t - -T)) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [ht_in.1]) _)
    simpa using sub_le_self (2 * R ^ (-(1 / 2 : ℝ))) hnn
  have hright : ∫ y : ℝ in t..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤ 2 * R ^ (-(1 / 2 : ℝ)) := by
    have hcongr : Set.EqOn (fun y : ℝ => (R + |y - t|) ^ (-(3 / 2 : ℝ)))
        (fun y : ℝ => (R + (y - t)) ^ (-(3 / 2 : ℝ))) (Set.uIcc t T) := fun y hy => by
      rw [Set.uIcc_of_le ht_in.2] at hy; dsimp only; rw [abs_of_nonneg (by linarith [hy.1])]
    rw [intervalIntegral.integral_congr hcongr]
    have hd : ∀ y ∈ Set.uIcc t T,
        HasDerivAt (fun y : ℝ => -(2 * (R + (y - t)) ^ (-(1 / 2 : ℝ))))
          ((R + (y - t)) ^ (-(3 / 2 : ℝ))) y := fun y hy => by
      rw [Set.uIcc_of_le ht_in.2] at hy
      have hpos : 0 < R + (y - t) := by linarith [hy.1]
      have h1 : HasDerivAt (fun y : ℝ => R + (y - t)) 1 y :=
        ((hasDerivAt_id y).sub_const t).const_add R
      have h2 : HasDerivAt (fun y : ℝ => (R + (y - t)) ^ (-(1 / 2 : ℝ)))
          ((-(1 / 2 : ℝ)) * (R + (y - t)) ^ (-(1 / 2 : ℝ) - 1) * 1) y := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).comp y h1
      have h3 := (h2.const_mul 2).neg
      have heq : -(2 * ((-(1 / 2 : ℝ)) * (R + (y - t)) ^ (-(1 / 2 : ℝ) - 1) * 1)) =
          (R + (y - t)) ^ (-(3 / 2 : ℝ)) := by
        rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
      rwa [heq] at h3
    have hc' : ContinuousOn (fun y : ℝ => (R + (y - t)) ^ (-(3 / 2 : ℝ))) (Set.uIcc t T) := by
      rw [Set.uIcc_of_le ht_in.2]
      exact ContinuousOn.rpow (continuousOn_const.add (continuousOn_id.sub continuousOn_const))
        continuousOn_const fun y hy => Or.inl (by linarith [hy.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc'.intervalIntegrable]
    have hnn : 0 ≤ 2 * (R + (T - t)) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [ht_in.2]) _)
    simp only [sub_self, add_zero, sub_neg_eq_add]; linarith
  linarith

/-- Elementary vertical tail bound `∫_{-T}^T (A + B log(2 + R + |y|)) / (R^2 + (y - t)^2) dy`. -/
private lemma integral_log_div_sq_le_aux {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 2 ≤ R)
    (t : ℝ) {T : ℝ} (hT : |t| < T) :
    ∫ y : ℝ in -T..T, (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2) ≤
      ((Real.pi + 32) / R) * (A + B * Real.log (2 + R + |t|) + B * (2 + Real.log R)) := by
  have hR_pos : 0 < R := by linarith
  have hT_nn : 0 ≤ T := le_trans (abs_nonneg t) hT.le
  set C0 : ℝ := A + B * Real.log (2 + R + |t|) + B * Real.log R
  have hC0_nn : 0 ≤ C0 := add_nonneg (add_nonneg hA
    (mul_nonneg hB (Real.log_nonneg (by linarith [abs_nonneg t]))))
    (mul_nonneg hB (Real.log_nonneg (by linarith)))
  have hsub : ∀ y : ℝ, Real.log (2 + R + |y|) ≤
      Real.log (2 + R + |t|) + Real.log R + 2 * Real.sqrt (|y - t| / R) := fun y => by
    have h1 : 2 + R + |y| ≤ (2 + R + |t|) * R * (1 + |y - t| / R) := by
      have habs : |y| ≤ |t| + |y - t| := by
        have := abs_add_le (y - t) t; rw [sub_add_cancel] at this; linarith
      have hmul : (2 + R + |t|) * R * (1 + |y - t| / R) =
          (2 + R + |t|) * R + (2 + R + |t|) * |y - t| := by field_simp [hR_pos.ne']
      rw [hmul]; nlinarith [abs_nonneg t, abs_nonneg (y - t)]
    have h2 := Real.log_le_log (by linarith [abs_nonneg y]) h1
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by linarith [abs_nonneg t]) hR_pos.ne'] at h2
    have h3 : Real.log (1 + |y - t| / R) ≤ 2 * Real.sqrt (|y - t| / R) := by
      have hu : 0 ≤ |y - t| / R := by positivity
      have hsq : Real.log (1 + Real.sqrt (|y - t| / R)) ≤ Real.sqrt (|y - t| / R) := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt (|y - t| / R) by positivity); linarith
      have hle : 1 + |y - t| / R ≤ (1 + Real.sqrt (|y - t| / R)) ^ 2 := by
        nlinarith [Real.sq_sqrt hu, Real.sqrt_nonneg (|y - t| / R)]
      have hl := Real.log_le_log (by linarith) hle
      rw [Real.log_pow] at hl; push_cast at hl; linarith
    linarith
  have hsqrt_maj : ∀ y : ℝ, Real.sqrt (|y - t| / R) / (R ^ 2 + (y - t) ^ 2) ≤
      4 * R ^ (-(1 / 2 : ℝ)) * (R + |y - t|) ^ (-(3 / 2 : ℝ)) := fun y => by
    set u : ℝ := |y - t|
    have hu : 0 ≤ u := abs_nonneg _
    have hRu_pos : 0 < R + u := by linarith
    have hsq_u : (R + u) ^ 2 ≤ 2 * (R ^ 2 + u ^ 2) := by nlinarith [sq_nonneg (R - u)]
    have hpow_le : (R + u) ^ (3 / 2 : ℝ) * (R ^ (1 / 2 : ℝ) * Real.sqrt (u / R)) ≤
        4 * (R ^ 2 + u ^ 2) := by
      have h1 : R ^ (1 / 2 : ℝ) * Real.sqrt (u / R) = Real.sqrt u := by
        rw [Real.sqrt_div hu, ← Real.sqrt_eq_rpow]
        have hne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
        field_simp [hne]
      rw [h1]
      have h2 : Real.sqrt u ≤ (R + u) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
      have h3 : (R + u) ^ (3 / 2 : ℝ) * (R + u) ^ (1 / 2 : ℝ) = (R + u) ^ 2 := by
        rw [← Real.rpow_add hRu_pos]; norm_num
      have h4 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hRu_pos.le (3 / 2 : ℝ))
      rw [h3] at h4; nlinarith [sq_nonneg R, sq_nonneg u]
    rw [Real.rpow_neg hR_pos.le, Real.rpow_neg hRu_pos.le, show (y - t) ^ 2 = u ^ 2 by exact (sq_abs _).symm]
    rw [div_le_iff₀ (by positivity)]
    have hpos1 : (0 : ℝ) < R ^ (1 / 2 : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (R + u) ^ (3 / 2 : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ (R ^ (1 / 2 : ℝ))⁻¹ * ((R + u) ^ (3 / 2 : ℝ))⁻¹ by positivity)
    have hL : (R ^ (1 / 2 : ℝ))⁻¹ * ((R + u) ^ (3 / 2 : ℝ))⁻¹ *
        ((R + u) ^ (3 / 2 : ℝ) * (R ^ (1 / 2 : ℝ) * Real.sqrt (u / R))) = Real.sqrt (u / R) := by
      field_simp [hpos1.ne', hpos2.ne']
    rw [hL] at hmul; linarith
  have hden_ne : ∀ y : ℝ, R ^ 2 + (y - t) ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => R ^ 2 + (y - t) ^ 2) :=
    continuous_const.add ((continuous_id.sub continuous_const).pow 2)
  have hint_atan := integral_inv_sq_add_le_pi_div hR_pos t T
  have hint_rpow := integral_rpow_neg_three_halves_le hR_pos t hT
  have hpt' : ∀ y : ℝ, (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2) ≤
      C0 * (1 / (R ^ 2 + (y - t) ^ 2)) + 8 * B * R ^ (-(1 / 2 : ℝ)) * (R + |y - t|) ^ (-(3 / 2 : ℝ)) := fun y => by
    have h1 := hsub y; have h2 := hsqrt_maj y
    have hden : 0 < R ^ 2 + (y - t) ^ 2 := by positivity
    calc (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2)
        ≤ (C0 + 2 * B * Real.sqrt (|y - t| / R)) / (R ^ 2 + (y - t) ^ 2) :=
          div_le_div_of_nonneg_right (by dsimp [C0]; nlinarith) hden.le
      _ = C0 * (1 / (R ^ 2 + (y - t) ^ 2)) + 2 * B * (Real.sqrt (|y - t| / R) / (R ^ 2 + (y - t) ^ 2)) := by ring
      _ ≤ C0 * (1 / (R ^ 2 + (y - t) ^ 2)) + 2 * B * (4 * R ^ (-(1 / 2 : ℝ)) * (R + |y - t|) ^ (-(3 / 2 : ℝ))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring
  have hclog : Continuous (fun y : ℝ => Real.log (2 + R + |y|)) :=
    Continuous.log (f := fun y : ℝ => 2 + R + |y|) (continuous_const.add continuous_abs)
      fun y => ne_of_gt (by linarith [abs_nonneg y])
  have hcL : Continuous (fun y : ℝ => (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2)) :=
    (continuous_const.add (continuous_const.mul hclog)).div hcont_den hden_ne
  have hc1 : Continuous (fun y : ℝ => C0 * (1 / (R ^ 2 + (y - t) ^ 2))) :=
    continuous_const.mul (continuous_const.div hcont_den hden_ne)
  have hc2 : Continuous (fun y : ℝ => 8 * B * R ^ (-(1 / 2 : ℝ)) * (R + |y - t|) ^ (-(3 / 2 : ℝ))) :=
    continuous_const.mul (Continuous.rpow (continuous_const.add (continuous_abs.comp (continuous_id.sub continuous_const)))
      continuous_const fun y => Or.inl (by linarith [abs_nonneg (y - t)]))
  have hc12 : Continuous (fun y : ℝ =>
      C0 * (1 / (R ^ 2 + (y - t) ^ 2)) + 8 * B * R ^ (-(1 / 2 : ℝ)) * (R + |y - t|) ^ (-(3 / 2 : ℝ))) :=
    hc1.add hc2
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
    (hcL.intervalIntegrable (-T) T) (hc12.intervalIntegrable (-T) T) fun y _ => hpt' y
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable (-T) T) (hc2.intervalIntegrable (-T) T),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hR_inv : R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ)) = 1 / R := by
    rw [← Real.rpow_add hR_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -(1 : ℝ) by norm_num,
      Real.rpow_neg_one, one_div]
  have ht1 := mul_le_mul_of_nonneg_left hint_atan hC0_nn
  have ht2 : 8 * B * R ^ (-(1 / 2 : ℝ)) * ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤ (32 / R) * B := by
    calc 8 * B * R ^ (-(1 / 2 : ℝ)) * _
        ≤ 8 * B * R ^ (-(1 / 2 : ℝ)) * (4 * R ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hint_rpow (by positivity)
      _ = 32 * B * (R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ))) := by ring
      _ = (32 / R) * B := by rw [hR_inv]; ring
  have hsum : C0 * (Real.pi / R) + (32 / R) * B ≤ ((Real.pi + 32) / R) * (C0 + 2 * B) := by
    have h1 : C0 * (Real.pi / R) ≤ (Real.pi / R) * (C0 + 2 * B) := by
      have hp : 0 ≤ Real.pi / R := by positivity
      nlinarith
    have h2 : (32 / R) * B ≤ (32 / R) * (C0 + 2 * B) := by
      have hp : 0 ≤ 32 / R := by positivity
      nlinarith
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hC0_eq : C0 + 2 * B = A + B * Real.log (2 + R + |t|) + B * (2 + Real.log R) := by dsimp [C0]; ring
  rw [hC0_eq] at hsum; linarith

private lemma analyticAt_Gammaℝ {p : ℂ} (hp : 0 < p.re) : AnalyticAt ℂ Complex.Gammaℝ p := by
  have hdG : DifferentiableOn ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2))
      {w : ℂ | 0 < w.re} := fun w hw => by
    have hd1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) w :=
      DifferentiableAt.const_cpow (differentiableAt_id.neg.div_const 2)
        (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    have hd2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) w :=
      (Complex.differentiableAt_Gamma (w / 2) fun m hm => by
        have := congrArg Complex.re hm; simp at this; linarith [show (0 : ℝ) < w.re from hw]).comp w
        (differentiableAt_id.div_const 2)
    exact (hd1.mul hd2).differentiableWithinAt
  have han : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) p :=
    (hdG.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) p hp
  have heq : (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)) = Complex.Gammaℝ :=
    funext fun z => (Complex.Gammaℝ_def z).symm
  rwa [heq] at han

private lemma analyticAt_one_div_sub (a b : ℂ) (hab : b ≠ a) :
    AnalyticAt ℂ (fun w : ℂ => (1 : ℂ) / (w - a)) b := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => (1 : ℂ) / (w - a)) {w : ℂ | w ≠ a} := fun w hw =>
    ((differentiableAt_const (1 : ℂ)).fun_div (differentiableAt_id.sub_const a)
      (sub_ne_zero.mpr hw)).differentiableWithinAt
  exact hd.analyticAt (isOpen_ne.mem_nhds hab)

private lemma xiZeta_zero_logDeriv_pole {p : ℂ} (hp_re : 0 < p.re) (hp_ne1 : p ≠ 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ w in 𝓝[≠] p,
        deriv xiZeta w / xiZeta w = (analyticOrderNatAt riemannZeta p : ℂ) / (w - p) + g w := by
  have hp_ne0 : p ≠ 0 := fun h => by rw [h] at hp_re; simp at hp_re
  have hU : IsOpen {w : ℂ | 0 < w.re ∧ w ≠ 1} :=
    show IsOpen ({w : ℂ | 0 < w.re} ∩ {w : ℂ | w ≠ 1}) from
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hdZ : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} := fun w hw =>
    (differentiableAt_riemannZeta hw).differentiableWithinAt
  have hanU : AnalyticOnNhd ℂ riemannZeta {w : ℂ | w ≠ 1} := hdZ.analyticOnNhd isOpen_ne
  have hanZ : AnalyticAt ℂ riemannZeta p := hanU p hp_ne1
  have hnotZ : ¬ ∀ᶠ w in 𝓝 p, riemannZeta w = 0 := by
    intro hev
    have hconn : IsPreconnected {w : ℂ | w ≠ 1} :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    have h0 := hanU.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hp_ne1 hev (show (2 : ℂ) ≠ 1 by norm_num)
    exact riemannZeta_ne_zero_of_one_le_re (by norm_num) h0
  obtain ⟨g₀, hg₀, hldZ⟩ := logDeriv_eq_order_div_add_analytic riemannZeta p hanZ hnotZ
  have hG_an : AnalyticAt ℂ Complex.Gammaℝ p := analyticAt_Gammaℝ hp_re
  have h0_an : AnalyticAt ℂ (fun w : ℂ => (1 : ℂ) / w) p := by
    simpa only [sub_zero] using analyticAt_one_div_sub 0 p hp_ne0
  have hanG : AnalyticAt ℂ (fun w => 1 / w + 1 / (w - 1) + deriv Complex.Gammaℝ w / w.Gammaℝ) p :=
    (h0_an.add (analyticAt_one_div_sub 1 p hp_ne1)).add
      (hG_an.deriv.div hG_an (Complex.Gammaℝ_ne_zero_of_re_pos hp_re))
  refine ⟨fun w => g₀ w + (1 / w + 1 / (w - 1) + deriv Complex.Gammaℝ w / w.Gammaℝ),
    hg₀.add hanG, ?_⟩
  filter_upwards [hldZ, nhdsWithin_le_nhds (hU.mem_nhds ⟨hp_re, hp_ne1⟩)] with w hw hwU
  rw [xiZeta_logDeriv_eq_right hwU.1 hwU.2 hw.1, hw.2]; ring

private lemma two_pole_zeta_right_edge_bound
    {σ₁ R T' t b₁ b₂ a₁ a₂ : ℝ}
    (hR2 : 2 ≤ R) (hσ1_ge3 : 3 ≤ σ₁) (hT'_gt : |t| < T')
    (hb1 : R ≤ σ₁ - b₁) (hb2 : R ≤ σ₁ - b₂) (hdiff_eq : |b₁ - b₂| = |a₁ - a₂|) :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
      (-(deriv xiZeta ((σ₁ : ℂ) + (y : ℂ) * I) / xiZeta ((σ₁ : ℂ) + (y : ℂ) * I))) *
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((b₁ : ℂ) + (t : ℂ) * I)) -
         1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((b₂ : ℂ) + (t : ℂ) * I)))‖ ≤
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) := by
  have hT'_pos : 0 < T' := lt_of_le_of_lt (abs_nonneg t) hT'_gt
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  have hpt : ∀ y ∈ Set.Icc (-T') T',
      ‖(-(deriv xiZeta ((σ₁ : ℂ) + (y : ℂ) * I) / xiZeta ((σ₁ : ℂ) + (y : ℂ) * I))) *
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((b₁ : ℂ) + (t : ℂ) * I)) -
           1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((b₂ : ℂ) + (t : ℂ) * I)))‖ ≤
        |a₁ - a₂| * ((29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
          (R ^ 2 + (y - t) ^ 2)) := by
    intro y _
    set z : ℂ := (σ₁ : ℂ) + (y : ℂ) * I
    have hz_ne1 : z ≠ 1 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
    have hz_ne0 : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
    have hz_Z : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [z]; linarith)
    have hld : ‖deriv xiZeta z / xiZeta z‖ ≤
        29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|) := by
      rw [xiZeta_logDeriv_eq_right (by simp [z]; linarith) hz_ne1 hz_Z]
      have h1 : ‖(1 : ℂ) / z‖ ≤ 1 := by
        rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr hz_ne0)]
        exact (show (1 : ℝ) ≤ z.re by simp [z]; linarith).trans (Complex.re_le_norm z)
      have h2 : ‖(1 : ℂ) / (z - 1)‖ ≤ 2 := by
        have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
        rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hne)]
        have : (2 : ℝ) ≤ ‖z - 1‖ := (show (2 : ℝ) ≤ (z - 1).re by simp [z]; linarith).trans (Complex.re_le_norm _)
        linarith
      have h3 := norm_logDeriv_zeta_three_halves_le (s := z) (by simp [z]; linarith)
      have h4 := norm_logDeriv_Gammaℝ_le_log (s := z) (by simp [z]; linarith)
      have hnz : 2 + ‖z‖ ≤ (2 + σ₁) * (2 + R + |y|) := by
        have hn := norm_add_le (σ₁ : ℂ) ((y : ℂ) * I)
        have h' : ‖z‖ ≤ σ₁ + |y| := by simpa [z, Complex.norm_real, abs_of_pos (by linarith : 0 < σ₁)] using hn
        nlinarith [abs_nonneg y]
      have hlog := Real.log_le_log (by positivity) hnz
      rw [Real.log_mul (by positivity) (by positivity)] at hlog
      have ht1 := norm_add_le (1 / z + 1 / (z - 1) + deriv Complex.Gammaℝ z / z.Gammaℝ) (deriv riemannZeta z / riemannZeta z)
      have ht2 := norm_add_le (1 / z + 1 / (z - 1)) (deriv Complex.Gammaℝ z / z.Gammaℝ)
      have ht3 := norm_add_le ((1 : ℂ) / z) ((1 : ℂ) / (z - 1))
      linarith
    have hK_bd : ‖1 / (z - ((b₁ : ℂ) + (t : ℂ) * I)) - 1 / (z - ((b₂ : ℂ) + (t : ℂ) * I))‖ ≤
        |a₁ - a₂| / (R ^ 2 + (y - t) ^ 2) := by
      have hd1 : z - ((b₁ : ℂ) + (t : ℂ) * I) ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [z] at this; linarith
      have hd2 : z - ((b₂ : ℂ) + (t : ℂ) * I) ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp [z] at this; linarith
      have heq : 1 / (z - ((b₁ : ℂ) + (t : ℂ) * I)) - 1 / (z - ((b₂ : ℂ) + (t : ℂ) * I)) =
          (((b₁ - b₂ : ℝ) : ℂ)) / ((z - ((b₁ : ℂ) + (t : ℂ) * I)) * (z - ((b₂ : ℂ) + (t : ℂ) * I))) := by
        field_simp [hd1, hd2]; push_cast; ring
      rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hdiff_eq]
      have hn1 : R ^ 2 + (y - t) ^ 2 ≤ ‖z - ((b₁ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; nlinarith
      have hn2 : R ^ 2 + (y - t) ^ 2 ≤ ‖z - ((b₂ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; nlinarith
      have hprod : R ^ 2 + (y - t) ^ 2 ≤ ‖z - ((b₁ : ℂ) + (t : ℂ) * I)‖ * ‖z - ((b₂ : ℂ) + (t : ℂ) * I)‖ :=
        le_of_sq_le_sq (by rw [mul_pow]; nlinarith [sq_nonneg (y - t)]) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
    rw [norm_mul, norm_neg]
    calc ‖deriv xiZeta z / xiZeta z‖ * ‖1 / (z - ((b₁ : ℂ) + (t : ℂ) * I)) - 1 / (z - ((b₂ : ℂ) + (t : ℂ) * I))‖
        ≤ (29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) *
            (|a₁ - a₂| / (R ^ 2 + (y - t) ^ 2)) :=
          mul_le_mul hld hK_bd (norm_nonneg _) (by
            have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + σ₁ by linarith)
            have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + R + |y| by linarith [abs_nonneg y])
            linarith)
      _ = _ := by ring
  have hclog_R : Continuous (fun y : ℝ => Real.log (2 + R + |y|)) :=
    Continuous.log (f := fun y : ℝ => 2 + R + |y|) (continuous_const.add continuous_abs)
      fun y => ne_of_gt (by linarith [abs_nonneg y])
  have hden_ne : ∀ y : ℝ, R ^ 2 + (y - t) ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => R ^ 2 + (y - t) ^ 2) :=
    continuous_const.add ((continuous_id.sub continuous_const).pow 2)
  have hc_maj : Continuous (fun y : ℝ =>
      |a₁ - a₂| * ((29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
        (R ^ 2 + (y - t) ^ 2))) :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul hclog_R)).div hcont_den hden_ne)
  have hint_bd : ‖∫ y : ℝ in -T'..T',
        (-(deriv xiZeta ((σ₁ : ℂ) + (y : ℂ) * I) / xiZeta ((σ₁ : ℂ) + (y : ℂ) * I))) *
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((b₁ : ℂ) + (t : ℂ) * I)) -
           1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((b₂ : ℂ) + (t : ℂ) * I)))‖ ≤
      ∫ y : ℝ in -T'..T',
        |a₁ - a₂| * ((29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
          (R ^ 2 + (y - t) ^ 2)) :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun y hy => hpt y ⟨hy.1.le, hy.2⟩)
      (hc_maj.intervalIntegrable (-T') T')
  rw [intervalIntegral.integral_const_mul] at hint_bd
  have hlog_int := integral_log_div_sq_le_aux
    (A := 29 + (5 / 2 : ℝ) * Real.log (2 + σ₁)) (B := 5 / 2)
    (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + σ₁ by linarith); linarith)
    (by norm_num) hR2 t hT'_gt
  have hmul := mul_le_mul_of_nonneg_left
    (hint_bd.trans (mul_le_mul_of_nonneg_left hlog_int (abs_nonneg _))) (by positivity : 0 ≤ 1 / (2 * Real.pi))
  exact hmul.trans_eq (by ring)

private lemma tendsto_two_pole_zeta_vert_zero (a₁ a₂ t A0 : ℝ) (hA0_ge2 : 2 ≤ A0) :
    Filter.Tendsto
      (fun n : ℕ => 2 * (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / ((n : ℝ) + 2)) *
        (29 + (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + A0 + 2)) +
          (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)))) atTop (𝓝 0) := by
  have hlog4 : ∀ x : ℝ, 0 < x → Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := fun x hx => by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (1 / 4 : ℝ) by positivity)
    rw [Real.log_rpow hx] at h1; linarith
  have hdom : Filter.Tendsto (fun n : ℕ =>
      (|a₁ - a₂| / Real.pi) * (Real.pi + 32) * (34 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) *
        (1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have h2 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ)) atTop (𝓝 0) :=
      h1.congr fun n => by rw [Real.rpow_neg (by positivity), one_div]
    simpa using h2.const_mul _
  refine squeeze_zero (fun n => by
    have hlog1 : 0 ≤ Real.log (2 + ((n : ℝ) + A0 + 2)) := Real.log_nonneg (by linarith)
    have hlog2 : 0 ≤ Real.log (2 + ((n : ℝ) + 2) + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hlog3 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    positivity) (fun n => ?_) hdom
  have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have h1 : Real.log (2 + ((n : ℝ) + A0 + 2)) ≤ 4 * (1 + |t| + A0) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    refine (hlog4 _ (by linarith)).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by linarith [abs_nonneg t]) hn2_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith)
      (by nlinarith [abs_nonneg t]) (by norm_num)) (by norm_num)
  have h2 : Real.log (2 + ((n : ℝ) + 2) + |t|) ≤ 4 * (1 + |t| + A0) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    refine (hlog4 _ (by linarith [abs_nonneg t])).trans ?_
    rw [mul_assoc, ← Real.mul_rpow (by linarith [abs_nonneg t]) hn2_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [abs_nonneg t])
      (by nlinarith [abs_nonneg t]) (by norm_num)) (by norm_num)
  have h3 : Real.log ((n : ℝ) + 2) ≤ 4 * (1 + |t| + A0) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    refine (hlog4 _ hn2_pos).trans ?_
    have hge1 : (1 : ℝ) ≤ (1 + |t| + A0) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
    nlinarith [Real.rpow_nonneg hn2_pos.le (1 / 4 : ℝ)]
  have hn_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hbr : 29 + (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + A0 + 2)) +
      (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) +
      (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)) ≤
      (34 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by linarith
  have hpow_div : ((n : ℝ) + 2) ^ (1 / 4 : ℝ) / ((n : ℝ) + 2) = 1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ) := by
    rw [div_eq_iff hn2_pos.ne', one_div_mul_eq_div, eq_div_iff (by positivity)]
    rw [← Real.rpow_add hn2_pos]; norm_num
  calc 2 * (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / ((n : ℝ) + 2)) * _
      ≤ (|a₁ - a₂| / Real.pi) * ((Real.pi + 32) / ((n : ℝ) + 2)) *
          ((34 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ)) := by
        have heq : 2 * (|a₁ - a₂| / (2 * Real.pi)) = |a₁ - a₂| / Real.pi := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = (|a₁ - a₂| / Real.pi) * (Real.pi + 32) * (34 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) *
          (((n : ℝ) + 2) ^ (1 / 4 : ℝ) / ((n : ℝ) + 2)) := by ring
    _ = _ := by rw [hpow_div]

private lemma tendsto_two_pole_zeta_hor_zero (a₁ a₂ t σ₁ : ℝ) (hσ1_ge3 : 3 ≤ σ₁) :
    Filter.Tendsto (fun M : ℕ =>
      (1 / Real.pi) * (2 * σ₁ - 1) * (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
        (|a₁ - a₂| / (((M : ℝ) - |t|) ^ 2))) atTop (𝓝 0) := by
  have h2σ1_pos : 0 < 2 * σ₁ - 1 := by linarith
  have hlog4 : ∀ x : ℝ, 0 < x → Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := fun x hx => by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (1 / 4 : ℝ) by positivity)
    rw [Real.log_rpow hx] at h1; linarith
  set C : ℝ := (1 / Real.pi) * (2 * σ₁ - 1) * 12050 * |a₁ - a₂| *
    (120 + Real.log (4 + σ₁)) ^ 2 * 4
  have hdom : Filter.Tendsto (fun M : ℕ => C / ((M : ℝ) ^ (3 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_natCast_atTop_atTop
    simpa [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv] using h1.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun M => by positivity) ?_ hdom
  filter_upwards [Filter.eventually_ge_atTop (max 2 (2 * Nat.ceil (|t|) + 4))] with M hM
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_left _ _).trans hM
  have hMt : 2 * |t| + 4 ≤ (M : ℝ) := by
    have h1 : 2 * Nat.ceil (|t|) + 4 ≤ M := (le_max_right _ _).trans hM
    have h2 : |t| ≤ (Nat.ceil (|t|) : ℝ) := Nat.le_ceil _
    have h3 : (2 * Nat.ceil (|t|) + 4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  have hM_sub : (M : ℝ) / 2 ≤ (M : ℝ) - |t| := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_sub_pos : 0 < (M : ℝ) - |t| := by linarith
  have hsq_inv : 1 / ((M : ℝ) - |t|) ^ 2 ≤ 4 / (M : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlogM : Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁) ≤
      (120 + Real.log (4 + σ₁)) * (M : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (680 * ((M : ℝ) + 3)) ≤ 4 * (680 * ((M : ℝ) + 3)) ^ (1 / 4 : ℝ) :=
      hlog4 _ (by positivity)
    have h680 : 680 * ((M : ℝ) + 3) ≤ 2560 * (M : ℝ) := by linarith
    have h2560 : (2560 * (M : ℝ)) ^ (1 / 4 : ℝ) ≤ 30 * (M : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hM_pos.le]
      have h30 : (2560 : ℝ) ^ (1 / 4 : ℝ) ≤ 30 := by
        have hpow : (2560 : ℝ) ≤ (30 : ℝ) ^ (4 : ℕ) := by norm_num
        have h := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h
        exact h
      nlinarith [Real.rpow_nonneg hM_pos.le (1 / 4 : ℝ)]
    have hM14 : 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlog4_nn : 0 ≤ Real.log (4 + σ₁) := Real.log_nonneg (by linarith)
    have h2 := Real.rpow_le_rpow (by positivity) h680 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  have hsq_log : (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2 ≤
      (120 + Real.log (4 + σ₁)) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
    have hnn : 0 ≤ Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁) :=
      add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
    have h := pow_le_pow_left₀ hnn hlogM 2
    rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at h
    exact h
  have hdiv_pow : (M : ℝ) ^ (1 / 2 : ℝ) / (M : ℝ) ^ 2 = 1 / (M : ℝ) ^ (3 / 2 : ℝ) := by
    rw [div_eq_iff (by positivity), one_div_mul_eq_div, eq_div_iff (by positivity)]
    rw [show (M : ℝ) ^ 2 = (M : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hM_pos]
    congr 1; norm_num
  have h1 := mul_le_mul_of_nonneg_right hsq_log (show 0 ≤ |a₁ - a₂| / ((M : ℝ) - |t|) ^ 2 by positivity)
  have h2 : |a₁ - a₂| / ((M : ℝ) - |t|) ^ 2 ≤ |a₁ - a₂| * (4 / (M : ℝ) ^ 2) := by
    rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left hsq_inv (abs_nonneg _)
  have h3 : (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2 *
      (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2) ≤
      ((120 + Real.log (4 + σ₁)) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ)) * (|a₁ - a₂| * (4 / (M : ℝ) ^ 2)) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  calc (1 / Real.pi) * (2 * σ₁ - 1) * (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
        (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2)
      = (1 / Real.pi) * (2 * σ₁ - 1) * 12050 *
          ((Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2 *
            (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2)) := by ring
    _ ≤ (1 / Real.pi) * (2 * σ₁ - 1) * 12050 *
          (((120 + Real.log (4 + σ₁)) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ)) * (|a₁ - a₂| * (4 / (M : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C * ((M : ℝ) ^ (1 / 2 : ℝ) / (M : ℝ) ^ 2) := by dsimp [C]; ring
    _ = C / (M : ℝ) ^ (3 / 2 : ℝ) := by rw [hdiv_pow]; ring

private lemma two_pole_zeta_horiz_edge_bound
    {σ₁ T' t a₁ a₂ ε : ℝ} {M : ℕ}
    (hσ1_ge3 : 3 ≤ σ₁) (hT'_pos : 0 < T') (hT1 : (M : ℝ) ≤ T') (hM_gt_t : |t| + 2 < (M : ℝ))
    (hhor : ∀ xr yr : ℝ, 1 - σ₁ ≤ xr → xr ≤ σ₁ → (yr = T' ∨ yr = -T') →
      xiZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
      ‖deriv xiZeta ((xr : ℂ) + (yr : ℂ) * I) / xiZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2)
    (hhor_eps : (1 / Real.pi) * (2 * σ₁ - 1) *
        (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
        (|a₁ - a₂| / (((M : ℝ) - |t|) ^ 2)) ≤ ε / 2) :
    ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 - σ₁)..σ₁,
          -(deriv xiZeta ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I) / xiZeta ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) *
            (1 / (((xr : ℂ) + ((-T' : ℝ) : ℂ) * I) - ((a₁ : ℂ) + (t : ℂ) * I)) -
             1 / (((xr : ℂ) + ((-T' : ℝ) : ℂ) * I) - ((a₂ : ℂ) + (t : ℂ) * I)))) -
       (∫ xr : ℝ in (1 - σ₁)..σ₁,
          -(deriv xiZeta ((xr : ℂ) + (T' : ℂ) * I) / xiZeta ((xr : ℂ) + (T' : ℂ) * I)) *
            (1 / (((xr : ℂ) + (T' : ℂ) * I) - ((a₁ : ℂ) + (t : ℂ) * I)) -
             1 / (((xr : ℂ) + (T' : ℂ) * I) - ((a₂ : ℂ) + (t : ℂ) * I)))))‖ ≤ ε / 2 := by
  set s₁ : ℂ := (a₁ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (a₂ : ℂ) + (t : ℂ) * I
  let G : ℂ → ℂ := fun w => -(deriv xiZeta w / xiZeta w) * (1 / (w - s₁) - 1 / (w - s₂))
  change ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ ε / 2
  have hnorm_fac : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hsingle : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
      ‖∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        (2 * σ₁ - 1) * (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
          (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2) := by
    intro yr hyr
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos hT'_pos
      · rw [abs_neg]; exact abs_of_pos hT'_pos
    have hdiff_y : (M : ℝ) - |t| ≤ |yr - t| := by
      have h1 : |yr| - |t| ≤ |yr - t| := abs_sub_abs_le_abs_sub yr t
      linarith
    have hdiff_pos : 0 < (M : ℝ) - |t| := by linarith
    have hpt : ∀ xr ∈ Set.uIoc (1 - σ₁) σ₁,
        ‖G ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
            (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2) := by
      intro xr hxr
      rw [Set.uIoc_of_le (by linarith)] at hxr
      have hbd := (hhor xr yr hxr.1.le hxr.2 hyr).2
      set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
      have hd1 : z - s₁ ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [z, s₁] at this; rw [this] at hdiff_y; simp at hdiff_y; linarith
      have hd2 : z - s₂ ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [z, s₂] at this; rw [this] at hdiff_y; simp at hdiff_y; linarith
      have hK : ‖1 / (z - s₁) - 1 / (z - s₂)‖ ≤ |a₁ - a₂| / ((M : ℝ) - |t|) ^ 2 := by
        have heq : 1 / (z - s₁) - 1 / (z - s₂) = (s₁ - s₂) / ((z - s₁) * (z - s₂)) := by
          field_simp [hd1, hd2]; ring
        rw [heq, norm_div, norm_mul]
        have hnum : ‖s₁ - s₂‖ = |a₁ - a₂| := by
          have : s₁ - s₂ = ((a₁ - a₂ : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, s₂]
          rw [this, Complex.norm_real, Real.norm_eq_abs]
        have hn1 : (M : ℝ) - |t| ≤ ‖z - s₁‖ := hdiff_y.trans (by
          simpa [z, s₁] using Complex.abs_im_le_norm (z - s₁))
        have hn2 : (M : ℝ) - |t| ≤ ‖z - s₂‖ := hdiff_y.trans (by
          simpa [z, s₂] using Complex.abs_im_le_norm (z - s₂))
        rw [hnum]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (by nlinarith [norm_nonneg (z - s₁), norm_nonneg (z - s₂)])
      dsimp [G]; rw [norm_mul, norm_neg]
      exact mul_le_mul hbd hK (norm_nonneg _) (by positivity)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |σ₁ - (1 - σ₁)| = 2 * σ₁ - 1 by rw [abs_of_pos (by linarith)]; ring] at h
    exact h.trans_eq (by ring)
  rw [norm_mul, hnorm_fac]
  have htri := norm_sub_le
    (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I))
    (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I))
  have h1 := hsingle (-T') (Or.inr rfl)
  have h2 := hsingle T' (Or.inl rfl)
  calc (1 / (2 * Real.pi)) * ‖_‖
      ≤ (1 / (2 * Real.pi)) * (2 * ((2 * σ₁ - 1) *
          (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
            (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (1 / Real.pi) * (2 * σ₁ - 1) * (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
          (|a₁ - a₂| / ((M : ℝ) - |t|) ^ 2) := by ring
    _ ≤ ε / 2 := hhor_eps

/-- Exact two-pole partial-fraction limit for `xiZeta` (`f = 1`, zero `log f` term!). -/
theorem two_pole_residue_limit_zeta (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {a₁ a₂ : ℝ} (ha1 : a₁ ≠ 1 / 2) (ha2 : a₂ ≠ 1 / 2) (ha12 : a₁ ≠ a₂) (t : ℝ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S_zeros : Finset ℂ, S ⊆ S_zeros ∧
      (∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) ∧
      ‖(deriv xiZeta ((a₁ : ℂ) + (t : ℂ) * I) / xiZeta ((a₁ : ℂ) + (t : ℂ) * I)) -
       (deriv xiZeta ((a₂ : ℂ) + (t : ℂ) * I) / xiZeta ((a₂ : ℂ) + (t : ℂ) * I)) -
       ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) *
         (1 / (((a₁ : ℂ) + (t : ℂ) * I) - ρ) - 1 / (((a₂ : ℂ) + (t : ℂ) * I) - ρ))‖ ≤ ε := by
  classical
  set s₁ : ℂ := (a₁ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (a₂ : ℂ) + (t : ℂ) * I
  have hs12_ne : s₁ ≠ s₂ := fun h => ha12 (by have := congrArg Complex.re h; simp [s₁, s₂] at this; exact this)
  have hs1_ne0 : xiZeta s₁ ≠ 0 := fun h0 => ha1 (by
    have := ((xiZeta_eq_zero_iff_crit hRH s₁).mp h0).1; simpa [s₁] using this)
  have hs2_ne0 : xiZeta s₂ ≠ 0 := fun h0 => ha2 (by
    have := ((xiZeta_eq_zero_iff_crit hRH s₂).mp h0).1; simpa [s₂] using this)
  set A0 : ℝ := max (|a₁|) (|a₂|) + 2
  have hA0_ge2 : 2 ≤ A0 := by dsimp [A0]; linarith [abs_nonneg a₁, le_max_left (|a₁|) (|a₂|)]
  have hA0_a1 : |a₁| ≤ A0 - 2 := by dsimp [A0]; linarith [le_max_left (|a₁|) (|a₂|)]
  have hA0_a2 : |a₂| ≤ A0 - 2 := by dsimp [A0]; linarith [le_max_right (|a₁|) (|a₂|)]
  have hS_im_bd : ∃ B_S : ℕ, ∀ ρ ∈ S, |ρ.im| < (B_S : ℝ) := by
    by_cases hSne : S.Nonempty
    · refine ⟨Nat.floor (S.sup' hSne fun ρ => |ρ.im|) + 1, fun ρ hρ => ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      exact (Finset.le_sup' (fun ρ : ℂ => |ρ.im|) hρ).trans_lt (Nat.lt_floor_add_one _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne; exact ⟨0, by simp⟩
  obtain ⟨B_S, hB_S⟩ := hS_im_bd
  -- Choose `σ₁ = n + A0 + 2` large enough so vertical edge integrals `< ε / 2`!
  have hvert_lim := tendsto_two_pole_zeta_vert_zero a₁ a₂ t A0 hA0_ge2
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp hvert_lim) (ε / 2) (by linarith)
  have hn₀_le : 2 * (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / ((n₀ : ℝ) + 2)) *
      (29 + (5 / 2 : ℝ) * Real.log (2 + ((n₀ : ℝ) + A0 + 2)) +
        (5 / 2 : ℝ) * Real.log (2 + ((n₀ : ℝ) + 2) + |t|) +
        (5 / 2 : ℝ) * (2 + Real.log ((n₀ : ℝ) + 2))) ≤ ε / 2 := by
    have h := hn₀ n₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h
    · exact h.le
    · have hlog1 : 0 ≤ Real.log (2 + ((n₀ : ℝ) + A0 + 2)) := Real.log_nonneg (by linarith)
      have hlog2 : 0 ≤ Real.log (2 + ((n₀ : ℝ) + 2) + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      have hlog3 : 0 ≤ Real.log ((n₀ : ℝ) + 2) := Real.log_nonneg (by linarith)
      positivity
  set R : ℝ := (n₀ : ℝ) + 2
  set σ₁ : ℝ := R + A0
  have hR2 : 2 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hσ1_ge3 : 3 ≤ σ₁ := by dsimp [σ₁]; linarith
  have hR_a1 : R ≤ σ₁ - a₁ := by
    have := le_abs_self a₁; dsimp [σ₁]; linarith
  have hR_a2 : R ≤ σ₁ - a₂ := by
    have := le_abs_self a₂; dsimp [σ₁]; linarith
  have hL_a1 : R ≤ σ₁ + a₁ - 1 := by
    have := neg_le_abs a₁; dsimp [σ₁]; linarith
  have hL_a2 : R ≤ σ₁ + a₂ - 1 := by
    have := neg_le_abs a₂; dsimp [σ₁]; linarith
  -- Choose height `M` large enough so horizontal edges `< ε / 2` and `M > max(B_S, |t| + 2)`!
  have h2σ1_pos : 0 < 2 * σ₁ - 1 := by linarith
  have hhor_lim := tendsto_two_pole_zeta_hor_zero a₁ a₂ t σ₁ hσ1_ge3
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hhor_lim) (ε / 2) (by linarith)
  set M : ℕ := max (max M₀ (max 2 B_S)) (Nat.ceil (|t|) + 3)
  have hM_ge2 : 2 ≤ M := le_trans (le_trans (le_max_left 2 B_S) (le_max_right M₀ _)) (le_max_left _ _)
  have hM_geM0 : M₀ ≤ M := le_trans (le_max_left M₀ _) (le_max_left _ _)
  have hM_geBS : B_S ≤ M := le_trans (le_trans (le_max_right 2 B_S) (le_max_right M₀ _)) (le_max_left _ _)
  have hM_gt_t : |t| + 2 < (M : ℝ) := by
    have h1 : Nat.ceil (|t|) + 3 ≤ M := le_max_right _ _
    have h2 : |t| ≤ (Nat.ceil (|t|) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (|t|) + 3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
    linarith
  have hhor_eps : (1 / Real.pi) * (2 * σ₁ - 1) * (12050 * (Real.log (680 * ((M : ℝ) + 3)) + Real.log (4 + σ₁)) ^ 2) *
      (|a₁ - a₂| / (((M : ℝ) - |t|) ^ 2)) ≤ ε / 2 := by
    have h := hM₀ M hM_geM0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  obtain ⟨T', hT1, hT2, hhor⟩ := xiZeta_horizontal_bound hRH hσ1_ge3 hM_ge2
  have hT'_pos : 0 < T' := by linarith [show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM_ge2]
  have hT'_gt_t : |t| + 2 < T' := lt_of_lt_of_le hM_gt_t hT1
  -- Construct the finite set `S_zeros` of critical zeros of `ζ` with `-T' < ρ.im < T'`.
  have hZ_strip : ∀ n : ℤ, ∃ Z : Finset ℂ, ∀ ρ : ℂ,
      ρ ∈ Metric.closedBall ((1 / 2 : ℂ) + ((n : ℝ) + 1 / 2 : ℂ) * I) (3 / 4) →
      xiZeta ρ = 0 → ρ ∈ Z := by
    intro n
    have hcomp : IsCompact (Metric.closedBall ((1 / 2 : ℂ) + ((n : ℝ) + 1 / 2 : ℂ) * I) (3 / 4)) :=
      isCompact_closedBall _ _
    have hfin : ({ρ : ℂ | xiZeta ρ = 0} ∩
        Metric.closedBall ((1 / 2 : ℂ) + ((n : ℝ) + 1 / 2 : ℂ) * I) (3 / 4)).Finite := by
      refine IsCompact.finite (hcomp.of_isClosed_subset
        ((isClosed_eq differentiable_xiZeta.continuous continuous_const).inter Metric.isClosed_closedBall)
        Set.inter_subset_right) ?_
      rw [isDiscrete_iff_discreteTopology]
      -- Isolated zeros of nonzero entire function `xiZeta` (`xiZeta 0 = 1 ≠ 0`)!
      rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨ρ, hρ_zero, hρ_ball⟩
      have han : AnalyticOnNhd ℂ xiZeta Set.univ :=
        differentiable_xiZeta.differentiableOn.analyticOnNhd isOpen_univ
      have hne0 : ¬ ∀ᶠ w in 𝓝 ρ, xiZeta w = 0 := by
        intro hev
        have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (Set.mem_univ ρ) hev (Set.mem_univ 0)
        simp [xiZeta] at h0
      rcases (han ρ (Set.mem_univ ρ)).eventually_eq_zero_or_eventually_ne_zero with hev0 | hevne
      · exact absurd hev0 hne0
      · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hevne
        obtain ⟨r, hr, hball⟩ := hevne
        rw [isOpen_induced_iff]
        refine ⟨Metric.ball ρ r, Metric.isOpen_ball, ?_⟩
        ext ⟨w, hw0, hwb⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_ball]
        constructor
        · intro hdist
          by_contra hne
          have hne_val : w ≠ ρ := fun h => hne (Subtype.ext h)
          exact hball hdist hne_val hw0
        · intro heq
          have hw_eq : w = ρ := congrArg Subtype.val heq
          subst hw_eq
          simpa using hr
    exact ⟨hfin.toFinset, fun ρ hball h0 => hfin.mem_toFinset.mpr ⟨h0, hball⟩⟩
  let Z_strip : ℤ → Finset ℂ := fun n => Classical.choose (hZ_strip n)
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ Metric.closedBall ((1 / 2 : ℂ) + ((n : ℝ) + 1 / 2 : ℂ) * I) (3 / 4) →
      xiZeta ρ = 0 → ρ ∈ Z_strip n := fun n => Classical.choose_spec (hZ_strip n)
  let bigBox := (Finset.Icc (-(M : ℤ) - 2) ((M : ℤ) + 2)).biUnion Z_strip
  let S_zeros := bigBox.filter (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ riemannZeta ρ = 0)
  have hS_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
    have h := (Finset.mem_filter.mp hρ).2; exact ⟨h.1, h.2.2.2⟩
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      1 - σ₁ < ρ.re ∧ ρ.re < σ₁ ∧ -T' < ρ.im ∧ ρ.im < T' ∧ xiZeta ρ = 0 := by
    intro ρ
    constructor
    · intro hρ
      have h := (Finset.mem_filter.mp hρ).2
      refine ⟨by linarith [h.1], by linarith [h.1], h.2.1, h.2.2.1,
        (xiZeta_eq_zero_iff_crit hRH ρ).mpr ⟨h.1, h.2.2.2⟩⟩
    · rintro ⟨_, _, him1, him2, hxi0⟩
      obtain ⟨hre, hz⟩ := (xiZeta_eq_zero_iff_crit hRH ρ).mp hxi0
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, ?_, ?_⟩,
        hre, him1, him2, hz⟩
      · simp only [Finset.mem_Icc]
        have hfl := Int.floor_le ρ.im
        have hlt := Int.lt_floor_add_one ρ.im
        constructor
        · have : -(M : ℝ) - 2 < (Int.floor ρ.im : ℝ) := by linarith
          have h' : (-(M : ℤ) - 2 : ℝ) < (Int.floor ρ.im : ℝ) := by push_cast; linarith
          exact_mod_cast h'.le
        · have : (Int.floor ρ.im : ℝ) < (M : ℝ) + 2 := by linarith
          have h' : (Int.floor ρ.im : ℝ) < ((M : ℤ) + 2 : ℝ) := by push_cast; linarith
          exact_mod_cast h'.le
      · refine hZ_strip_mem (Int.floor ρ.im) ρ ?_ hxi0
        rw [Metric.mem_closedBall, Complex.dist_eq]
        have hsub : ρ - ((1 / 2 : ℂ) + ((Int.floor ρ.im : ℝ) + 1 / 2 : ℂ) * I) =
            ((ρ.im - ((Int.floor ρ.im : ℝ) + 1 / 2) : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp [hre]
        rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
        constructor <;> linarith
  have hS_sub : S ⊆ S_zeros := fun ρ hρ => by
    obtain ⟨hre, hz⟩ := hS ρ hρ
    have him := hB_S ρ hρ
    have hBS_le : (B_S : ℝ) ≤ T' := le_trans (by exact_mod_cast hM_geBS) hT1
    rw [hS_iff]
    refine ⟨by linarith, by linarith, by linarith [(abs_lt.mp him).1],
      by linarith [(abs_lt.mp him).2], (xiZeta_eq_zero_iff_crit hRH ρ).mpr ⟨hre, hz⟩⟩
  -- Apply `residue_rectangle_simple_poles` to `G(w) = -(ξ'/ξ)(w) * (1/(w - s₁) - 1/(w - s₂))`
  let K : ℂ → ℂ := fun w => 1 / (w - s₁) - 1 / (w - s₂)
  let G : ℂ → ℂ := fun w => -(deriv xiZeta w / xiZeta w) * K w
  let S_all : Finset ℂ := insert s₁ (insert s₂ S_zeros)
  have hs1_notS : s₁ ∉ S_zeros := fun h => ha1 ((hS_crit s₁ h).1 ▸ by simp [s₁])
  have hs2_notS : s₂ ∉ S_zeros := fun h => ha2 ((hS_crit s₂ h).1 ▸ by simp [s₂])
  let res : ℂ → ℂ := fun p =>
    if p = s₁ then -(deriv xiZeta s₁ / xiZeta s₁)
    else if p = s₂ then deriv xiZeta s₂ / xiZeta s₂
    else -((analyticOrderNatAt riemannZeta p : ℂ) * K p)
  have hG_diff : DifferentiableOn ℂ G
      ((Set.Icc (1 - σ₁) σ₁ ×ℂ Set.Icc (-T') T') \ (S_all : Set ℂ)) := by
    intro w hw
    rcases hw with ⟨hwR, hwS⟩
    have hw_ne1 : w ≠ s₁ := fun h => hwS (by simp [S_all, h])
    have hw_ne2 : w ≠ s₂ := fun h => hwS (by simp [S_all, h])
    have hw_xi : xiZeta w ≠ 0 := by
      intro h0
      rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hwR
      rcases hwR with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      rcases eq_or_lt_of_le hx1 with hxeq1 | hxlt1
      · have := ((xiZeta_eq_zero_iff_crit hRH w).mp h0).1; linarith
      · rcases eq_or_lt_of_le hx2 with hxeq2 | hxlt2
        · have := ((xiZeta_eq_zero_iff_crit hRH w).mp h0).1; linarith
        · rcases eq_or_lt_of_le hy1 with hyeq | hylt1
          · have h' := (hhor w.re (-T') hxlt1.le hxlt2.le (Or.inr rfl)).1
            have hw_eq : ((w.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = w := by
              apply Complex.ext <;> simp [← hyeq]
            exact h' (hw_eq.symm ▸ h0)
          · rcases eq_or_lt_of_le hy2 with hyeq | hylt2
            · have h' := (hhor w.re T' hxlt1.le hxlt2.le (Or.inl rfl)).1
              have hw_eq : ((w.re : ℂ) + (T' : ℂ) * I) = w := by
                apply Complex.ext <;> simp [hyeq]
              exact h' (hw_eq.symm ▸ h0)
            · exact hwS (by
                simp only [S_all, Finset.mem_coe, Finset.mem_insert]
                exact Or.inr (Or.inr ((hS_iff w).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, h0⟩)))
    have han : AnalyticAt ℂ xiZeta w :=
      differentiable_xiZeta.differentiableOn.analyticOnNhd isOpen_univ w (Set.mem_univ w)
    have hdK : DifferentiableAt ℂ K w :=
      ((differentiableAt_const (1 : ℂ)).fun_div (differentiableAt_id.sub_const s₁) (sub_ne_zero.mpr hw_ne1)).sub
      ((differentiableAt_const (1 : ℂ)).fun_div (differentiableAt_id.sub_const s₂) (sub_ne_zero.mpr hw_ne2))
    exact (((han.deriv.differentiableAt.fun_div han.differentiableAt hw_xi).fun_neg).fun_mul hdK).differentiableWithinAt
  have han_xi : AnalyticOnNhd ℂ xiZeta Set.univ :=
    differentiable_xiZeta.differentiableOn.analyticOnNhd isOpen_univ
  have hpoles : ∀ p ∈ S_all, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ w in 𝓝[≠] p, G w = res p / (w - p) + g w := by
    intro p hp
    simp only [S_all, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hpS
    · simp only [res, ↓reduceIte]
      let F : ℂ → ℂ := fun w => -(deriv xiZeta w / xiZeta w)
      have hF : AnalyticAt ℂ F s₁ :=
        ((han_xi s₁ (Set.mem_univ _)).deriv.div (han_xi s₁ (Set.mem_univ _)) hs1_ne0).neg
      have h2 : AnalyticAt ℂ (fun w => -(1 / (w - s₂))) s₁ := (analyticAt_one_div_sub s₂ s₁ hs12_ne).neg
      refine ⟨fun w => dslope F s₁ w + F w * (-(1 / (w - s₂))),
        (hF.dslope s₁).add (hF.mul h2), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hne : w - s₁ ≠ 0 := sub_ne_zero.mpr hw
      have hds := sub_smul_dslope F s₁ w
      rw [smul_eq_mul] at hds
      have hFw : F w = F s₁ + (w - s₁) * dslope F s₁ w := by linear_combination -hds
      have h1 : F w / (w - s₁) = F s₁ / (w - s₁) + dslope F s₁ w := by
        rw [hFw]; field_simp [hne]
      dsimp only [G, K, F] at h1 ⊢
      calc -(deriv xiZeta w / xiZeta w) * (1 / (w - s₁) - 1 / (w - s₂))
          = -(deriv xiZeta w / xiZeta w) / (w - s₁) + -(deriv xiZeta w / xiZeta w) * -(1 / (w - s₂)) := by ring
        _ = _ := by rw [h1]; ring
    · simp only [res, hs12_ne.symm, ↓reduceIte]
      let F : ℂ → ℂ := fun w => -(deriv xiZeta w / xiZeta w)
      have hF : AnalyticAt ℂ F s₂ :=
        ((han_xi s₂ (Set.mem_univ _)).deriv.div (han_xi s₂ (Set.mem_univ _)) hs2_ne0).neg
      have h1 : AnalyticAt ℂ (fun w => 1 / (w - s₁)) s₂ := analyticAt_one_div_sub s₁ s₂ hs12_ne.symm
      refine ⟨fun w => -dslope F s₂ w + F w * (1 / (w - s₁)),
        (hF.dslope s₂).neg.add (hF.mul h1), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hne : w - s₂ ≠ 0 := sub_ne_zero.mpr hw
      have hds := sub_smul_dslope F s₂ w
      rw [smul_eq_mul] at hds
      have hFw : F w = F s₂ + (w - s₂) * dslope F s₂ w := by linear_combination -hds
      have h2 : -(F w / (w - s₂)) = (-F s₂) / (w - s₂) + -dslope F s₂ w := by
        rw [hFw]; field_simp [hne]; ring
      dsimp only [G, K, F] at h2 ⊢
      calc -(deriv xiZeta w / xiZeta w) * (1 / (w - s₁) - 1 / (w - s₂))
          = -(-(deriv xiZeta w / xiZeta w) / (w - s₂)) + -(deriv xiZeta w / xiZeta w) * (1 / (w - s₁)) := by ring
        _ = _ := by rw [h2]; ring
    · have hp1 : p ≠ s₁ := fun h => hs1_notS (h ▸ hpS)
      have hp2 : p ≠ s₂ := fun h => hs2_notS (h ▸ hpS)
      simp only [res, hp1, hp2, ↓reduceIte]
      have hp_re : 0 < p.re := by linarith [(hS_crit p hpS).1]
      have hp_ne1 : p ≠ 1 := fun h => by have := (hS_crit p hpS).1; rw [h] at this; norm_num at this
      obtain ⟨gX, hgX, hldX⟩ := xiZeta_zero_logDeriv_pole hp_re hp_ne1
      have hanK : AnalyticAt ℂ K p := (analyticAt_one_div_sub s₁ p hp1).sub (analyticAt_one_div_sub s₂ p hp2)
      obtain ⟨g_p, hg_p, hev_p⟩ := neg_mul_eq_residue_div_add_analytic hgX hanK hldX
      refine ⟨g_p, hg_p, ?_⟩
      filter_upwards [hev_p] with w hw
      simpa only [G, neg_mul] using hw
  have hres_eq := residue_rectangle_simple_poles G (1 - σ₁) σ₁ (-T') T' S_all res
    (by linarith) (by linarith)
    (fun p hp => by
      simp only [S_all, Finset.mem_insert] at hp
      rcases hp with rfl | rfl | hpS
      · refine ⟨by simp [s₁]; linarith, by simp [s₁]; linarith,
          by simp [s₁]; linarith [(abs_lt.mp (by linarith : |t| < T')).1],
          by simp [s₁]; linarith [(abs_lt.mp (by linarith : |t| < T')).2]⟩
      · refine ⟨by simp [s₂]; linarith, by simp [s₂]; linarith,
          by simp [s₂]; linarith [(abs_lt.mp (by linarith : |t| < T')).1],
          by simp [s₂]; linarith [(abs_lt.mp (by linarith : |t| < T')).2]⟩
      · rcases (hS_iff p).mp hpS with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hG_diff hpoles
  have hres_sum : ∑ p ∈ S_all, res p =
      -(deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂ -
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          (1 / (s₁ - ρ) - 1 / (s₂ - ρ))) := by
    have h1 : s₁ ∉ insert s₂ S_zeros := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hs12_ne, hs1_notS⟩
    rw [Finset.sum_insert h1, Finset.sum_insert hs2_notS]
    simp only [res, ↓reduceIte, hs12_ne.symm]
    have hsumZ : ∑ ρ ∈ S_zeros,
        (if ρ = s₁ then -(deriv xiZeta s₁ / xiZeta s₁)
         else if ρ = s₂ then deriv xiZeta s₂ / xiZeta s₂
         else -((analyticOrderNatAt riemannZeta ρ : ℂ) * K ρ)) =
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          (1 / (s₁ - ρ) - 1 / (s₂ - ρ)) := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hne1 : ρ ≠ s₁ := fun h => hs1_notS (h ▸ hρ)
      have hne2 : ρ ≠ s₂ := fun h => hs2_notS (h ▸ hρ)
      simp only [hne1, hne2, ↓reduceIte, K]
      rw [show ρ - s₁ = -(s₁ - ρ) by ring, show ρ - s₂ = -(s₂ - ρ) by ring, div_neg, div_neg]
      ring
    rw [hsumZ]; ring
  -- Bound the four rectangle boundary integrals: right edge, left edge (symmetric!), top/bottom edges
  have hshift := contour_vertical_shift_identity (1 - σ₁) σ₁ (-T') T' G (∑ p ∈ S_all, res p) hres_eq
  -- Express `∑ res` directly from `hres_eq`: `2πi * ∑ res = rectBdInt ...`
  have hnorm_sum_res : ‖∑ p ∈ S_all, res p‖ ≤
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I))‖ +
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))‖ +
      ‖(I / (2 * (Real.pi : ℂ))) * ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))‖ := by
    have heq : ∑ p ∈ S_all, res p =
        ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I))) -
        ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))) -
        ((I / (2 * (Real.pi : ℂ))) * ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))) := by
      linear_combination -hshift
    rw [heq]
    have h1 := norm_sub_le
      (((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I))) -
       ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))))
      ((I / (2 * (Real.pi : ℂ))) * ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I))))
    have h2 := norm_sub_le
      ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)))
      ((1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)))
    linarith
  -- Right & left vertical edges via `two_pole_zeta_right_edge_bound` and `xiZeta_neg_logDeriv_eq_one_sub`
  have hR_edge : ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I))‖ ≤
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) :=
    two_pole_zeta_right_edge_bound hR2 hσ1_ge3 (by linarith) hR_a1 hR_a2 rfl
  have hL_edge : ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (29 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) := by
    have hchg : ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) =
        ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
      simpa [neg_neg] using (intervalIntegral.integral_comp_neg (a := -T') (b := T')
        (fun y : ℝ => G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))).symm
    have hpt_flip : ∀ y : ℝ, G (((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) =
        -(deriv xiZeta ((σ₁ : ℂ) + (y : ℂ) * I) / xiZeta ((σ₁ : ℂ) + (y : ℂ) * I)) *
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) -
           1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₂ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I))) := by
      intro y
      set w : ℂ := ((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I
      have h1w : 1 - w = (σ₁ : ℂ) + (y : ℂ) * I := by apply Complex.ext <;> simp [w]
      have hw_ne0 : xiZeta w ≠ 0 := fun h0 => by
        have := ((xiZeta_eq_zero_iff_crit hRH w).mp h0).1; simp [w] at this; linarith
      have hfe := xiZeta_neg_logDeriv_eq_one_sub hw_ne0
      rw [h1w] at hfe
      have hK_flip : K w = -(1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) -
          1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₂ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I))) := by
        dsimp [K]
        have h1 : w - s₁ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
          apply Complex.ext <;> simp [w, s₁] <;> ring
        have h2 : w - s₂ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₂ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
          apply Complex.ext <;> simp [w, s₂] <;> ring
        rw [h1, h2, div_neg, div_neg]; ring
      dsimp [G]; rw [hfe, hK_flip]; ring
    rw [hchg]; simp_rw [hpt_flip]
    have hb := two_pole_zeta_right_edge_bound (σ₁ := σ₁) (R := R) (T' := T') (t := -t)
      (b₁ := 1 - a₁) (b₂ := 1 - a₂) (a₁ := a₁) (a₂ := a₂)
      hR2 hσ1_ge3 (by rw [abs_neg]; linarith) (by linarith) (by linarith)
      (by rw [show (1 - a₁) - (1 - a₂) = -(a₁ - a₂) by ring, abs_neg])
    rwa [abs_neg] at hb
  -- Horizontal edge bound:
  have hH_edge : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ ε / 2 :=
    two_pole_zeta_horiz_edge_bound hσ1_ge3 hT'_pos hT1 hM_gt_t hhor hhor_eps
  refine ⟨S_zeros, hS_sub, hS_crit, ?_⟩
  have hnorm_eq : ‖(deriv xiZeta s₁ / xiZeta s₁) - (deriv xiZeta s₂ / xiZeta s₂) -
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) * (1 / (s₁ - ρ) - 1 / (s₂ - ρ))‖ =
      ‖∑ p ∈ S_all, res p‖ := by rw [hres_sum, norm_neg]
  have hσ1_eq : (n₀ : ℝ) + A0 + 2 = σ₁ := by dsimp [σ₁, R]; ring
  rw [hσ1_eq] at hn₀_le
  rw [hnorm_eq]
  linarith

/-- **Exact Hadamard–Poisson Inequality for `riemannZeta` (`f = 1`)**:
for every `σ > 1`, `t : ℝ`, and finite set `S` of critical zeros of `ζ`:
`∑ ρ ∈ S, m_ρ * 2(σ - 1/2) / ((σ - 1/2)^2 + (t - ρ.im)^2) ≤ 2 * Re(ξ'/ξ(σ + it))`. -/
theorem hadamard_poisson_zeta (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) ≤
      2 * (deriv xiZeta ((σ : ℂ) + (t : ℂ) * I) / xiZeta ((σ : ℂ) + (t : ℂ) * I)).re := by
  set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I
  have hs1_ne0 : xiZeta s₁ ≠ 0 := fun h0 => by
    have := ((xiZeta_eq_zero_iff_crit hRH s₁).mp h0).1; simp [s₁] at this; linarith
  have hs2_ne0 : xiZeta s₂ ≠ 0 := fun h0 => by
    have := ((xiZeta_eq_zero_iff_crit hRH s₂).mp h0).1; simp [s₂] at this; linarith
  have h1s2 : 1 - s₂ = starRingEnd ℂ s₁ := by apply Complex.ext <;> simp [s₁, s₂]
  have hrhs_eq : (deriv xiZeta s₁ / xiZeta s₁).re - (deriv xiZeta s₂ / xiZeta s₂).re =
      2 * (deriv xiZeta s₁ / xiZeta s₁).re := by
    have hfe := xiZeta_neg_logDeriv_eq_one_sub hs2_ne0
    rw [h1s2, xiZeta_logDeriv_conj hs1_ne0] at hfe
    have hsub : deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂ =
        deriv xiZeta s₁ / xiZeta s₁ + starRingEnd ℂ (deriv xiZeta s₁ / xiZeta s₁) := by
      linear_combination hfe
    have hre := congrArg Complex.re hsub
    simp only [sub_re, add_re, conj_re] at hre
    linarith
  have hK_crit : ∀ ρ : ℂ, ρ.re = 1 / 2 →
      (1 / (s₁ - ρ) - 1 / (s₂ - ρ)).re = 2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := by
    intro ρ hρ
    have h1 : s₁ - ρ = ((σ - 1 / 2 : ℝ) : ℂ) + ((t - ρ.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [s₁, hρ]
    have h2 : ρ - s₂ = ((σ - 1 / 2 : ℝ) : ℂ) + ((ρ.im - t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [s₂, hρ]; ring
    have hre_inv : ∀ (a b : ℝ), ((1 : ℂ) / ((a : ℂ) + (b : ℂ) * I)).re = a / (a ^ 2 + b ^ 2) := by
      intro a b; rw [one_div, Complex.inv_re]; simp [Complex.normSq_apply, sq]
    rw [show s₂ - ρ = -(ρ - s₂) by ring, div_neg, sub_neg_eq_add, add_re, h1, h2, hre_inv, hre_inv]
    rw [show (ρ.im - t) ^ 2 = (t - ρ.im) ^ 2 by ring]; ring
  have hα_pos : 0 < σ - 1 / 2 := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S_zeros, hS_sub, hS_crit, hbd⟩ := two_pole_residue_limit_zeta hRH
    (a₁ := σ) (a₂ := 1 - σ) (by linarith) (by linarith) (by linarith) t S hS hε
  have hS_le : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) ≤
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun ρ _ _ => by positivity
  have hre_sum : (∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) *
        (1 / (s₁ - ρ) - 1 / (s₂ - ρ))).re =
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [show (analyticOrderNatAt riemannZeta ρ : ℂ) =
      ((analyticOrderNatAt riemannZeta ρ : ℝ) : ℂ) by norm_cast,
      Complex.re_ofReal_mul, hK_crit ρ (hS_crit ρ hρ).1]
  have hneg_re : (-(deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂ -
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) * (1 / (s₁ - ρ) - 1 / (s₂ - ρ)))).re ≤ ε :=
    (Complex.re_le_norm _).trans (by rwa [norm_neg])
  simp only [neg_re, sub_re] at hneg_re
  rw [hrhs_eq, hre_sum] at hneg_re
  linarith

/-- Real-axis form of `hadamard_poisson_zeta` at `t = 0`:
`∑ ρ ∈ S, m_ρ * 2(σ - 1/2) / ((σ - 1/2)^2 + ρ.im^2) ≤ 2 * (1 / σ + 1 / (σ - 1)) - log π + Re(digamma(σ / 2)) + 2 * Re(ζ'/ζ(σ))`. -/
theorem hadamard_poisson_zeta_real (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {σ : ℝ} (hσ : 1 < σ)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + ρ.im ^ 2)) ≤
      2 * (1 / σ + 1 / (σ - 1)) - Real.log Real.pi + (Complex.digamma ((σ : ℂ) / 2)).re +
        2 * (deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
  have h := hadamard_poisson_zeta hRH hσ 0 S hS
  simp only [ofReal_zero, zero_mul, add_zero, zero_sub, neg_sq] at h
  have hs1 : (σ : ℂ) ≠ 1 := fun h1 => by have := congrArg Complex.re h1; simp at this; linarith
  have hsZ : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  rw [xiZeta_logDeriv_eq_right (by simp; linarith) hs1 hsZ] at h
  have hG : deriv Complex.Gammaℝ (σ : ℂ) / (σ : ℂ).Gammaℝ =
      -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((σ : ℂ) / 2) := by
    have h1 := logDeriv_gammaFactor_eq (1 : DirichletCharacter ℂ 1) (s := (σ : ℂ)) (by simp; linarith)
    have hgf : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) = Complex.Gammaℝ := by
      ext w; simp [DirichletCharacter.gammaFactor]
    rw [hgf] at h1
    simpa using h1
  rw [hG] at h
  have hre1 : ((1 : ℂ) / (σ : ℂ)).re = 1 / σ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre2 : ((1 : ℂ) / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  have hreG : (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((σ : ℂ) / 2)).re =
      -Real.log Real.pi / 2 + (1 / 2 : ℝ) * (Complex.digamma ((σ : ℂ) / 2)).re := by
    rw [add_re, div_ofNat_re, neg_re, ofReal_re,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  simp only [add_re, hre1, hre2, hreG] at h
  linarith

/-- **Sharp Quarter-Line Bound for `ζ'/ζ(1/4 + it)`** (analogous to `norm_logDeriv_LFunction_quarter_sharp`):
`‖ζ'/ζ(1/4 + it)‖ ≤ 250 + 23 * Real.log (5 + |t|)`. -/
theorem norm_logDeriv_zeta_quarter_sharp (hRH : CitedPremises.RiemannZetaZerosOnLine) (t : ℝ) :
    ‖deriv riemannZeta ((1 / 4 : ℂ) + (t : ℂ) * I) / riemannZeta ((1 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
      250 + 23 * Real.log (5 + |t|) := by
  set s₁ : ℂ := ((1 / 4 : ℝ) : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((2 : ℝ) : ℂ) + (t : ℂ) * I
  set s₃ : ℂ := ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hs1_eq : (1 / 4 : ℂ) + (t : ℂ) * I = s₁ := by dsimp [s₁]; push_cast; rfl
  rw [hs1_eq]
  have hs1_ne1 : s₁ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₁] at this
  have hs2_ne1 : s₂ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₂] at this
  have hs3_ne1 : s₃ ≠ 1 := fun h => by have := congrArg Complex.re h; simp [s₃] at this; norm_num at this
  have hs1_Z_ne : riemannZeta s₁ ≠ 0 := fun h0 => by
    have hntriv : ¬∃ n : ℕ, s₁ = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      simp [s₁] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have := hRH s₁ h0 hntriv hs1_ne1
    simp [s₁] at this
  have hs2_Z_ne : riemannZeta s₂ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s₂])
  have hs3_Z_ne : riemannZeta s₃ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [s₃]; norm_num)
  have hdiff_le : ‖deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂‖ ≤
      7 * (deriv xiZeta s₃ / xiZeta s₃).re := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨S_zeros, _, hS_crit, hbd⟩ := two_pole_residue_limit_zeta hRH
      (a₁ := 1 / 4) (a₂ := 2) (by norm_num) (by norm_num) (by norm_num) t ∅ (by simp) hε
    have hkern : ∀ ρ ∈ S_zeros,
        ‖1 / (s₁ - ρ) - 1 / (s₂ - ρ)‖ ≤
          (7 / 2 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
      intro ρ hρ
      have hre := (hS_crit ρ hρ).1
      have hd1 : s₁ - ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s₁, hre] at this; norm_num at this
      have hd2 : s₂ - ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s₂, hre] at this; norm_num at this
      have heq : 1 / (s₁ - ρ) - 1 / (s₂ - ρ) = (s₂ - s₁) / ((s₁ - ρ) * (s₂ - ρ)) := by
        field_simp [hd1, hd2]; ring
      rw [heq, norm_div, norm_mul]
      have hnum : ‖s₂ - s₁‖ = 7 / 4 := by
        have h : s₂ - s₁ = ((7 / 4 : ℝ) : ℂ) := by
          apply Complex.ext
          · simp [s₁, s₂]; norm_num
          · simp [s₁, s₂]
        rw [h, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      rw [hnum]
      set u : ℝ := (t - ρ.im) ^ 2
      have hn1 : ‖s₁ - ρ‖ ^ 2 = 1 / 16 + u := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s₁, hre, u]; ring
      have hn2 : ‖s₂ - ρ‖ ^ 2 = 9 / 4 + u := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s₂, hre, u]; ring
      have hprod : (1 + u) / 4 ≤ ‖s₁ - ρ‖ * ‖s₂ - ρ‖ :=
        le_of_sq_le_sq (by rw [mul_pow, hn1, hn2]; nlinarith [sq_nonneg (t - ρ.im)])
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hsimp : (7 / 2 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + u)) =
          (7 / 4 : ℝ) / ((1 + u) / 4) := by
        have h1 : (3 / 2 - 1 / 2 : ℝ) = 1 := by norm_num
        rw [h1, one_pow]
        have hu1 : (1 : ℝ) + u ≠ 0 := by positivity
        field_simp [hu1]
      rw [hsimp]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod
    have hsum_bd : ‖∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) *
          (1 / (s₁ - ρ) - 1 / (s₂ - ρ))‖ ≤ 7 * (deriv xiZeta s₃ / xiZeta s₃).re := by
      calc _ ≤ ∑ ρ ∈ S_zeros, ‖(analyticOrderNatAt riemannZeta ρ : ℂ) * (1 / (s₁ - ρ) - 1 / (s₂ - ρ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) *
              ((7 / 2 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + (t - ρ.im) ^ 2))) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            rw [norm_mul, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hkern ρ hρ) (Nat.cast_nonneg _)
        _ = (7 / 2 : ℝ) * ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) *
              (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (7 / 2 : ℝ) * (2 * (deriv xiZeta s₃ / xiZeta s₃).re) :=
            mul_le_mul_of_nonneg_left (hadamard_poisson_zeta hRH (by norm_num) t S_zeros hS_crit) (by norm_num)
        _ = 7 * (deriv xiZeta s₃ / xiZeta s₃).re := by ring
    have htri := norm_add_le
      ((deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂) -
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) * (1 / (s₁ - ρ) - 1 / (s₂ - ρ)))
      (∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℂ) * (1 / (s₁ - ρ) - 1 / (s₂ - ρ)))
    rw [sub_add_cancel] at htri; linarith
  have hsplit1 : deriv riemannZeta s₁ / riemannZeta s₁ =
      (deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂) +
      deriv xiZeta s₂ / xiZeta s₂ -
      (1 / s₁ + 1 / (s₁ - 1) + deriv Complex.Gammaℝ s₁ / s₁.Gammaℝ) := by
    have h := xiZeta_logDeriv_eq_right (by simp [s₁]) hs1_ne1 hs1_Z_ne
    linear_combination -h
  have hX2 : ‖deriv xiZeta s₂ / xiZeta s₂‖ ≤ 28 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
    rw [xiZeta_logDeriv_eq_right (by simp [s₂]) hs2_ne1 hs2_Z_ne]
    have h1 : ‖(1 : ℂ) / s₂‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr (by intro h; have := congrArg Complex.re h; simp [s₂] at this))]
      exact (show (1 : ℝ) ≤ s₂.re by simp [s₂]).trans (Complex.re_le_norm s₂)
    have h2 : ‖(1 : ℂ) / (s₂ - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hs2_ne1))]
      exact (show (1 : ℝ) ≤ (s₂ - 1).re by simp [s₂]; norm_num).trans (Complex.re_le_norm _)
    have h3 := norm_logDeriv_zeta_three_halves_le (s := s₂) (by simp [s₂]; norm_num)
    have h4 := norm_logDeriv_Gammaℝ_le_log (s := s₂) (by simp [s₂]; norm_num)
    have hns : 2 + ‖s₂‖ ≤ 5 + |t| := by
      have := norm_add_le ((2 : ℝ) : ℂ) ((t : ℂ) * I)
      have h' : ‖s₂‖ ≤ 2 + |t| := by simpa [s₂, Complex.norm_real] using this
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have ht1 := norm_add_le (1 / s₂ + 1 / (s₂ - 1) + deriv Complex.Gammaℝ s₂ / s₂.Gammaℝ) (deriv riemannZeta s₂ / riemannZeta s₂)
    have ht2 := norm_add_le (1 / s₂ + 1 / (s₂ - 1)) (deriv Complex.Gammaℝ s₂ / s₂.Gammaℝ)
    have ht3 := norm_add_le ((1 : ℂ) / s₂) ((1 : ℂ) / (s₂ - 1))
    linarith
  have hX3 : (deriv xiZeta s₃ / xiZeta s₃).re ≤ 29 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [xiZeta_logDeriv_eq_right (by simp [s₃]) hs3_ne1 hs3_Z_ne]
    have h1 : ‖(1 : ℂ) / s₃‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr (by intro h; have := congrArg Complex.re h; simp [s₃] at this))]
      exact (show (1 : ℝ) ≤ s₃.re by simp [s₃]; norm_num).trans (Complex.re_le_norm s₃)
    have h2 : ‖(1 : ℂ) / (s₃ - 1)‖ ≤ 2 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs3_ne1))]
      have : (1 / 2 : ℝ) ≤ ‖s₃ - 1‖ := (show (1 / 2 : ℝ) ≤ (s₃ - 1).re by simp [s₃]; norm_num).trans (Complex.re_le_norm _)
      linarith
    have h3 := norm_logDeriv_zeta_three_halves_le (s := s₃) (by simp [s₃])
    have h4 := norm_logDeriv_Gammaℝ_le_log (s := s₃) (by simp [s₃]; norm_num)
    have hns : 2 + ‖s₃‖ ≤ 5 + |t| := by
      have := norm_add_le ((3 / 2 : ℝ) : ℂ) ((t : ℂ) * I)
      have h' : ‖s₃‖ ≤ 3 / 2 + |t| := by simpa [s₃, Complex.norm_real, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] using this
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have ht1 := norm_add_le (1 / s₃ + 1 / (s₃ - 1) + deriv Complex.Gammaℝ s₃ / s₃.Gammaℝ) (deriv riemannZeta s₃ / riemannZeta s₃)
    have ht2 := norm_add_le (1 / s₃ + 1 / (s₃ - 1)) (deriv Complex.Gammaℝ s₃ / s₃.Gammaℝ)
    have ht3 := norm_add_le ((1 : ℂ) / s₃) ((1 : ℂ) / (s₃ - 1))
    linarith
  have htail1 : ‖1 / s₁ + 1 / (s₁ - 1) + deriv Complex.Gammaℝ s₁ / s₁.Gammaℝ‖ ≤
      16 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
    have h1 : ‖(1 : ℂ) / s₁‖ ≤ 4 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr (by intro h; have := congrArg Complex.re h; simp [s₁] at this))]
      have : (1 / 4 : ℝ) ≤ ‖s₁‖ := (show (1 / 4 : ℝ) ≤ s₁.re by simp [s₁]).trans (Complex.re_le_norm s₁)
      linarith
    have h2 : ‖(1 : ℂ) / (s₁ - 1)‖ ≤ 2 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1_ne1))]
      have : (3 / 4 : ℝ) ≤ ‖s₁ - 1‖ := by
        have hre : (1 - s₁).re = 3 / 4 := by simp [s₁]; norm_num
        have := Complex.re_le_norm (1 - s₁)
        rw [hre, norm_sub_rev] at this; exact this
      linarith
    have hg1 : ‖deriv Complex.Gammaℝ s₁ / s₁.Gammaℝ‖ ≤ 10 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
      have h := norm_logDeriv_gammaFactor_le_log_quarter (1 : DirichletCharacter ℂ 1) (s := s₁) (by simp [s₁])
      have hgf : DirichletCharacter.gammaFactor (1 : DirichletCharacter ℂ 1) = Complex.Gammaℝ := by
        ext w; simp [DirichletCharacter.gammaFactor]
      rw [hgf] at h
      have hns : 3 + ‖s₁‖ ≤ 5 + |t| := by
        have := norm_add_le ((1 / 4 : ℝ) : ℂ) ((t : ℂ) * I)
        have h' : ‖s₁‖ ≤ 1 / 4 + |t| := by simpa [s₁, Complex.norm_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using this
        linarith
      have hlog := Real.log_le_log (by positivity) hns
      linarith
    have ht1 := norm_add_le (1 / s₁ + 1 / (s₁ - 1)) (deriv Complex.Gammaℝ s₁ / s₁.Gammaℝ)
    have ht2 := norm_add_le ((1 : ℂ) / s₁) ((1 : ℂ) / (s₁ - 1))
    linarith
  rw [hsplit1]
  have ht1 := norm_sub_le ((deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂) + deriv xiZeta s₂ / xiZeta s₂)
    (1 / s₁ + 1 / (s₁ - 1) + deriv Complex.Gammaℝ s₁ / s₁.Gammaℝ)
  have ht2 := norm_add_le (deriv xiZeta s₁ / xiZeta s₁ - deriv xiZeta s₂ / xiZeta s₂) (deriv xiZeta s₂ / xiZeta s₂)
  have hlog_nn : 0 ≤ Real.log (5 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  linarith

/-! ### Section 3: Exact Zero-Sum Bounds (`B_quad` & `B_lin`) Matching `CertTypes.lean` -/

/-- Exact kernel comparison for quadratic weight on the critical line (`α = 193 / 100`):
`1 / ‖(ρ + 1) * (ρ + 2)‖ ≤ (50 / 193) * (2 * (193 / 100) / ((193 / 100)^2 + ρ.im^2))`. -/
lemma quad_kernel_le_poisson_193 {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    (1 : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
  have hsimp : (50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) =
      1 / ((193 / 100 : ℝ) ^ 2 + ρ.im ^ 2) := by
    have hα : (243 / 100 - 1 / 2 : ℝ) = 193 / 100 := by norm_num
    rw [hα]; ring
  rw [hsimp]
  have hsq : ((193 / 100 : ℝ) ^ 2 + ρ.im ^ 2) ^ 2 ≤ ‖(ρ + 1) * (ρ + 2)‖ ^ 2 := by
    rw [Complex.sq_norm, map_mul, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, Complex.re_ofNat, Complex.im_ofNat, hre, add_zero]
    nlinarith [sq_nonneg ρ.im]
  have hle : (193 / 100 : ℝ) ^ 2 + ρ.im ^ 2 ≤ ‖(ρ + 1) * (ρ + 2)‖ :=
    le_of_sq_le_sq hsq (norm_nonneg _)
  exact one_div_le_one_div_of_le (by positivity) hle

/-- Real-axis bound `Re(L'/L(243/100, χ)) ≤ 335 / 1000` for every Dirichlet character `χ`. -/
lemma re_logDeriv_LFunction_243_le {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) :
    (deriv (DirichletCharacter.LFunction χ) ((243 / 100 : ℝ) : ℂ) /
      DirichletCharacter.LFunction χ ((243 / 100 : ℝ) : ℂ)).re ≤ 335 / 1000 := by
  refine (Complex.re_le_norm _).trans ?_
  have hs1 : 1 < (((243 / 100 : ℝ) : ℂ)).re := by simp; norm_num
  have hls := LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ hs1
  rw [← norm_neg, ← hls]
  unfold LSeries
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term (↗χ * ↗Λ) ((243 / 100 : ℝ) : ℂ) n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1).norm
  have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ))) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((243 / 100 : ℝ) : ℂ)) hs1
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), ofReal_re]
  have hpt : ∀ n : ℕ, ‖LSeries.term (↗χ * ↗Λ) ((243 / 100 : ℝ) : ℂ) n‖ ≤
      (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hn_pos, ofReal_re]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hpt hsum_dom).trans neg_logDeriv_zeta_243_le)

/-- **Individual Primitive Character Quadratic Zero-Sum Bound (`fin:18`, eq. 30)**:
for every primitive `ψ ≠ 1` modulo `f` and any finite set `S` of critical zeros of `L(·, ψ)`:
`∑ ρ ∈ S, m_ρ / ‖(ρ + 1) * (ρ + 2)‖ ≤ (50 / 193) * Real.log f - 1 / 16` (`primitive_beta_offset = -1/16`)! -/
theorem quad_zero_sum_bound_primitive {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (50 / 193 : ℝ) * Real.log (f : ℝ) - 1 / 16 := by
  have h1 : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (50 / 193 : ℝ) * (Real.log (f : ℝ) +
        2 * (deriv (DirichletCharacter.completedLFunction ψ) ((243 / 100 : ℝ) : ℂ) /
          DirichletCharacter.completedLFunction ψ ((243 / 100 : ℝ) : ℂ)).re) := by
    have hpois := hadamard_poisson_primitive ψ hprim hψ hPrimLine (σ := 243 / 100) (by norm_num) 0 S hS
    simp only [ofReal_zero, zero_mul, add_zero, zero_sub, neg_sq] at hpois
    calc ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖
        = ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * (1 / ‖(ρ + 1) * (ρ + 2)‖) := by
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            ((50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2))) :=
          Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (quad_kernel_le_poisson_193 (hS ρ hρ).1) (Nat.cast_nonneg _)
      _ = (50 / 193 : ℝ) * ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpois (by norm_num)
  have hLne : DirichletCharacter.LFunction ψ ((243 / 100 : ℝ) : ℂ) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp; norm_num)
  rw [completedLFunction_logDeriv_eq_right' ψ hψ (by simp) hLne, add_re,
    logDeriv_gammaFactor_eq ψ (by simp)] at h1
  have hreL := re_logDeriv_LFunction_243_le ψ
  have hpi := log_pi_gt_11447
  have hdig : (if ψ (-1) = 1 then
      (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((243 / 100 : ℝ) : ℂ) / 2)).re
    else
      (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((243 / 100 : ℝ) : ℂ) + 1) / 2)).re) ≤
      (-11447 / 10000 + 229 / 1000) / 2 := by
    split_ifs
    · have h2 : (((243 / 100 : ℝ) : ℂ) / 2) = ((243 / 200 : ℝ) : ℂ) := by push_cast; ring
      rw [h2, add_re, div_ofNat_re, neg_re, ofReal_re,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      linarith [re_digamma_1215_le]
    · have h2 : ((((243 / 100 : ℝ) : ℂ) + 1) / 2) = ((343 / 200 : ℝ) : ℂ) := by push_cast; ring
      rw [h2, add_re, div_ofNat_re, neg_re, ofReal_re,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      linarith [re_digamma_1715_le]
  have hgam_re : ((if ψ (-1) = 1 then
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((243 / 100 : ℝ) : ℂ) / 2)
      else
        -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((243 / 100 : ℝ) : ℂ) + 1) / 2))).re ≤
      (-11447 / 10000 + 229 / 1000) / 2 := by
    split_ifs at hdig ⊢ <;> exact hdig
  linarith

private lemma primitiveLFunction_one_eq_riemannZeta {M : ℕ} [NeZero M] :
    primitiveLFunction (1 : DirichletCharacter ℂ M) = riemannZeta := by
  have hcond1 : (1 : DirichletCharacter ℂ M).conductor = 1 := DirichletCharacter.conductor_one
  have haux : ∀ {f : ℕ} (hf : f = 1) (ψ : DirichletCharacter ℂ f) (hnz : NeZero f),
      @DirichletCharacter.LFunction f hnz ψ = riemannZeta := by
    intro f hf ψ hnz; subst hf
    exact DirichletCharacter.LFunction_modOne_eq
  exact haux hcond1 _ ⟨(1 : DirichletCharacter ℂ M).conductor_ne_zero⟩

/-- **Principal Character (`ζ`) Quadratic Zero-Sum Bound**:
`∑ ρ ∈ S, m_ρ / ‖(ρ + 1) * (ρ + 2)‖ ≤ 3 / 5 - 115 / 386` (and hence `≤ 3 / 5 - 1 / 16` and `≤ 3 / 5`). -/
theorem quad_zero_sum_bound_zeta (hRH : CitedPremises.RiemannZetaZerosOnLine)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (3 / 5 : ℝ) - 115 / 386 := by
  have hpois := hadamard_poisson_zeta_real hRH (σ := 243 / 100) (by norm_num) S hS
  have hzeta_le0 : (deriv riemannZeta ((243 / 100 : ℝ) : ℂ) / riemannZeta ((243 / 100 : ℝ) : ℂ)).re ≤ 0 := by
    have h := sum_re_logDeriv_primitive_le_zero (M := 1) (σ := 243 / 100) (by norm_num)
    have huniv : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
      ext χ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim χ 1
    rw [huniv, Finset.sum_singleton, primitiveLFunction_one_eq_riemannZeta] at h
    exact h
  have h2 : (((243 / 100 : ℝ) : ℂ) / 2) = ((243 / 200 : ℝ) : ℂ) := by push_cast; ring
  rw [h2] at hpois
  have h1 : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
      (50 / 193 : ℝ) * (2 * (1 / (243 / 100) + 1 / (243 / 100 - 1)) - Real.log Real.pi +
        (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re + 2 * (deriv riemannZeta ((243 / 100 : ℝ) : ℂ) /
          riemannZeta ((243 / 100 : ℝ) : ℂ)).re) := by
    calc ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖
        = ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) * (1 / ‖(ρ + 1) * (ρ + 2)‖) := by
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
            ((50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2))) :=
          Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (quad_kernel_le_poisson_193 (hS ρ hρ).1) (Nat.cast_nonneg _)
      _ = (50 / 193 : ℝ) * ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
            (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpois (by norm_num)
  linarith [log_pi_gt_11447, re_digamma_1215_le]

/-- **All-Character Average Quadratic Zero-Sum Bound (`fin:9`, eq. 16 — `beta_zero_bound`)**:
for any odd `M ≥ 1` and any finite critical-zero sets `S χ` for `primitiveLFunction χ`:
`(1 / φ(M)) * ∑ χ mod M, ∑ ρ ∈ S χ, m_ρ / ‖(ρ + 1) * (ρ + 2)‖ ≤
  max (3 / 5) ((50 / 193) * Real.log M - 115 / 386 + (3 / 5) * Real.exp (-Real.log M / 2))`. -/
theorem quad_zero_sum_avg_bound_odd
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {M : ℕ} [NeZero M] (hM_odd : Odd M)
    (S : DirichletCharacter ℂ M → Finset ℂ)
    (hS : ∀ χ : DirichletCharacter ℂ M, ∀ ρ ∈ S χ,
      ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0) :
    (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
          ‖(ρ + 1) * (ρ + 2)‖ ≤
      max (3 / 5 : ℝ) ((50 / 193 : ℝ) * Real.log (M : ℝ) - 115 / 386 +
        (3 / 5 : ℝ) * Real.exp (-Real.log (M : ℝ) / 2)) := by
  classical
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  by_cases hM1 : M = 1
  · subst hM1
    have huniv : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
      ext χ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim χ 1
    rw [huniv, Finset.sum_singleton, Nat.totient_one]
    have hL : primitiveLFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
      primitiveLFunction_one_eq_riemannZeta
    have hS1 : ∀ ρ ∈ S 1, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
      simpa [hL] using hS 1 ρ hρ
    have hb := quad_zero_sum_bound_zeta hRH (S 1) hS1
    rw [hL]
    refine le_trans (by simpa using hb) (le_max_of_le_left (by norm_num))
  · have hM3 : 3 ≤ M := by rcases hM_odd with ⟨m, hm⟩; lia
    have hphi_pos : (0 : ℝ) < (Nat.totient M : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by lia))
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
    -- Bound each character `χ` using `hadamard_poisson_primitive` (for `χ ≠ 1`) and `hadamard_poisson_zeta_real` (for `χ = 1`)
    have hper_char : ∀ χ : DirichletCharacter ℂ M,
        ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
          ‖(ρ + 1) * (ρ + 2)‖ ≤
        (50 / 193 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi +
          (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
           else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) +
          (if χ = 1 then 2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)) else 0) +
          2 * (deriv (primitiveLFunction χ) ((243 / 100 : ℝ) : ℂ) /
            primitiveLFunction χ ((243 / 100 : ℝ) : ℂ)).re) := by
      intro χ
      by_cases hχ1 : χ = 1
      · subst hχ1
        have hL : primitiveLFunction (1 : DirichletCharacter ℂ M) = riemannZeta :=
          primitiveLFunction_one_eq_riemannZeta
        have hS1 : ∀ ρ ∈ S 1, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
          simpa [hL] using hS 1 ρ hρ
        have hpois := hadamard_poisson_zeta_real hRH (σ := 243 / 100) (by norm_num) (S 1) hS1
        have h2 : (((243 / 100 : ℝ) : ℂ) / 2) = ((243 / 200 : ℝ) : ℂ) := by push_cast; ring
        rw [h2] at hpois
        rw [hL]
        have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ M))
        have h1 : ∑ ρ ∈ S 1, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖ ≤
            (50 / 193 : ℝ) * (2 * (1 / (243 / 100) + 1 / (243 / 100 - 1)) - Real.log Real.pi +
              (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re +
              2 * (deriv riemannZeta ((243 / 100 : ℝ) : ℂ) / riemannZeta ((243 / 100 : ℝ) : ℂ)).re) := by
          calc _ = ∑ ρ ∈ S 1, (analyticOrderNatAt riemannZeta ρ : ℝ) * (1 / ‖(ρ + 1) * (ρ + 2)‖) := by
                refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ ∑ ρ ∈ S 1, (analyticOrderNatAt riemannZeta ρ : ℝ) *
                  ((50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2))) :=
                Finset.sum_le_sum fun ρ hρ =>
                  mul_le_mul_of_nonneg_left (quad_kernel_le_poisson_193 (hS1 ρ hρ).1) (Nat.cast_nonneg _)
            _ = (50 / 193 : ℝ) * ∑ ρ ∈ S 1, (analyticOrderNatAt riemannZeta ρ : ℝ) *
                  (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hpois (by norm_num)
        have hneg1 : (1 : DirichletCharacter ℂ M) (-1) = 1 := DirichletCharacter.even_one
        simp only [hneg1, ↓reduceIte]
        linarith
      · have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
        have hψ_ne1 : χ.primitiveCharacter ≠ 1 := by
          intro h1
          have hc1 : χ.conductor = 1 := by
            have := congrArg DirichletCharacter.conductor h1
            rw [χ.primitiveCharacter_isPrimitive, DirichletCharacter.conductor_one] at this
            exact this
          exact hχ1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc1)
        have hLdef : primitiveLFunction χ = DirichletCharacter.LFunction χ.primitiveCharacter := rfl
        rw [hLdef]
        have hSχ : ∀ ρ ∈ S χ, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction χ.primitiveCharacter ρ = 0 :=
          hS χ
        have hpois := hadamard_poisson_primitive χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
          hψ_ne1 hPrimLine (σ := 243 / 100) (by norm_num) 0 (S χ) hSχ
        simp only [ofReal_zero, zero_mul, add_zero, zero_sub, neg_sq] at hpois
        have hLne : DirichletCharacter.LFunction χ.primitiveCharacter ((243 / 100 : ℝ) : ℂ) ≠ 0 :=
          DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl hψ_ne1) (by simp; norm_num)
        rw [completedLFunction_logDeriv_eq_right' _ hψ_ne1 (by simp) hLne, add_re,
          logDeriv_gammaFactor_eq _ (by simp)] at hpois
        have hcond_le : Real.log (χ.conductor : ℝ) ≤ Real.log (M : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
            (by exact_mod_cast Nat.le_of_dvd (by lia) χ.conductor_dvd_level)
        have hpar : χ.primitiveCharacter (-1) = χ (-1) := by
          have h := χ.primitiveCharacter_apply_of_isCoprime (a := (-1 : ℤ)) isCoprime_one_left.neg_left
          simpa using h
        have hgam_eq : 2 * (if χ.primitiveCharacter (-1) = 1 then
              -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((243 / 100 : ℝ) : ℂ) / 2)
            else
              -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((243 / 100 : ℝ) : ℂ) + 1) / 2)).re =
            -Real.log Real.pi +
              (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
               else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) := by
          rw [hpar]
          split_ifs
          · have h2 : (((243 / 100 : ℝ) : ℂ) / 2) = ((243 / 200 : ℝ) : ℂ) := by push_cast; ring
            rw [h2, add_re, div_ofNat_re, neg_re, ofReal_re,
              show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]; ring
          · have h2 : ((((243 / 100 : ℝ) : ℂ) + 1) / 2) = ((343 / 200 : ℝ) : ℂ) := by push_cast; ring
            rw [h2, add_re, div_ofNat_re, neg_re, ofReal_re,
              show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]; ring
        have hsum_le : ∑ ρ ∈ S χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) ρ : ℝ) /
              ‖(ρ + 1) * (ρ + 2)‖ ≤
            (50 / 193 : ℝ) * (Real.log (χ.conductor : ℝ) +
              2 * ((deriv (DirichletCharacter.LFunction χ.primitiveCharacter) ((243 / 100 : ℝ) : ℂ) /
                DirichletCharacter.LFunction χ.primitiveCharacter ((243 / 100 : ℝ) : ℂ)).re +
              (if χ.primitiveCharacter (-1) = 1 then
                -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((243 / 100 : ℝ) : ℂ) / 2)
              else
                -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((((243 / 100 : ℝ) : ℂ) + 1) / 2)).re)) := by
          calc _ = ∑ ρ ∈ S χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) ρ : ℝ) *
                (1 / ‖(ρ + 1) * (ρ + 2)‖) := by refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ ∑ ρ ∈ S χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) ρ : ℝ) *
                  ((50 / 193 : ℝ) * (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2))) :=
                Finset.sum_le_sum fun ρ hρ =>
                  mul_le_mul_of_nonneg_left (quad_kernel_le_poisson_193 (hSχ ρ hρ).1) (Nat.cast_nonneg _)
            _ = (50 / 193 : ℝ) * ∑ ρ ∈ S χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) ρ : ℝ) *
                  (2 * (243 / 100 - 1 / 2) / ((243 / 100 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hpois (by norm_num)
        simp only [hχ1, ↓reduceIte, add_zero]
        linarith
    -- Sum `hper_char` over ALL `χ : DirichletCharacter ℂ M`!
    have hcard_univ : ((Finset.univ : Finset (DirichletCharacter ℂ M)).card : ℝ) = (Nat.totient M : ℝ) := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hdig_sum : ∑ χ : DirichletCharacter ℂ M,
        (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
         else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) =
        ((Nat.totient M : ℝ) / 2) *
          ((Complex.digamma ((243 / 200 : ℝ) : ℂ)).re + (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : DirichletCharacter ℂ M => χ (-1) = 1)]
      have hE : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ (-1) = 1),
          (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
           else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) =
          ((Nat.totient M : ℝ) / 2) * (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re := by
        have hc : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ M => χ (-1) = 1),
            (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
             else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) =
            (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re := fun χ hχ =>
          ite_eq_left_iff.mpr fun h => absurd (Finset.mem_filter.mp hχ).2 h
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, (card_even_odd_characters hM3).1]
      have hO : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ M => ¬ χ (-1) = 1),
          (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
           else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) =
          ((Nat.totient M : ℝ) / 2) * (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re := by
        have hc : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ M => ¬ χ (-1) = 1),
            (if χ (-1) = 1 then (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re
             else (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) =
            (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re := fun χ hχ =>
          ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_filter.mp hχ).2
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, (card_even_odd_characters hM3).2]
      rw [hE, hO]; ring
    have hpole_sum : ∑ χ : DirichletCharacter ℂ M,
        (if χ = 1 then 2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)) else 0) =
        2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)) := by simp
    have hL_sum := sum_re_logDeriv_primitive_le_zero (M := M) (σ := 243 / 100) (by norm_num)
    have htot := Finset.sum_le_sum fun χ (_ : χ ∈ Finset.univ) => hper_char χ
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, hcard_univ, hdig_sum, hpole_sum, ← Finset.mul_sum] at htot
    have havg : (1 / (Nat.totient M : ℝ)) *
        ∑ χ : DirichletCharacter ℂ M,
          ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
            ‖(ρ + 1) * (ρ + 2)‖ ≤
        (50 / 193 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi +
          (1 / 2 : ℝ) * ((Complex.digamma ((243 / 200 : ℝ) : ℂ)).re + (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) +
          2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)) / (Nat.totient M : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 1 / (Nat.totient M : ℝ))
      refine h1.trans ?_
      have hL0 : (1 / (Nat.totient M : ℝ)) * ((50 / 193 : ℝ) * (2 * ∑ χ : DirichletCharacter ℂ M,
          (deriv (primitiveLFunction χ) ((243 / 100 : ℝ) : ℂ) /
            primitiveLFunction χ ((243 / 100 : ℝ) : ℂ)).re)) ≤ 0 := by
        have : 0 ≤ (1 / (Nat.totient M : ℝ)) * ((50 / 193 : ℝ) * 2) := by positivity
        nlinarith
      have heq : (1 / (Nat.totient M : ℝ)) * ((50 / 193 : ℝ) *
          ((Nat.totient M : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi) +
           (Nat.totient M : ℝ) / 2 * ((Complex.digamma ((243 / 200 : ℝ) : ℂ)).re +
             (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) +
           2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)))) =
          (50 / 193 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi +
            (1 / 2 : ℝ) * ((Complex.digamma ((243 / 200 : ℝ) : ℂ)).re +
              (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re) +
            2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)) / (Nat.totient M : ℝ)) := by
        field_simp [hphi_pos.ne']
      linarith
    have hexp_ge : 1 / (Nat.totient M : ℝ) ≤ Real.exp (-Real.log (M : ℝ) / 2) := by
      have hsq := sqrt_le_totient_of_odd hM_odd
      have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
      have hexp_eq : Real.exp (-Real.log (M : ℝ) / 2) = 1 / Real.sqrt (M : ℝ) := by
        rw [show -Real.log (M : ℝ) / 2 = -(Real.log (M : ℝ) / 2) by ring, Real.exp_neg,
          Real.sqrt_eq_rpow, Real.rpow_def_of_pos hM_pos, one_div]
        congr 2; ring
      rw [hexp_eq]
      exact one_div_le_one_div_of_le hsqrt_pos hsq
    have hcoeff_pole : (50 / 193 : ℝ) * (2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1))) ≤ 3 / 5 := by norm_num
    have hterm_pole : (50 / 193 : ℝ) * (2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)) / (Nat.totient M : ℝ)) ≤
        (3 / 5 : ℝ) * Real.exp (-Real.log (M : ℝ) / 2) := by
      calc _ = ((50 / 193 : ℝ) * (2 * (1 / (243 / 100 : ℝ) + 1 / (243 / 100 - 1)))) * (1 / (Nat.totient M : ℝ)) := by ring
        _ ≤ (3 / 5 : ℝ) * Real.exp (-Real.log (M : ℝ) / 2) :=
          mul_le_mul hcoeff_pole hexp_ge (by positivity) (by norm_num)
    have harch : (50 / 193 : ℝ) * (-Real.log Real.pi +
        (1 / 2 : ℝ) * ((Complex.digamma ((243 / 200 : ℝ) : ℂ)).re +
          (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re)) ≤ -115 / 386 := by
      linarith [log_pi_gt_11447, re_digamma_1215_le, re_digamma_1715_le]
    refine le_trans (havg.trans (by linarith)) (le_max_right _ _)

/-- **Exact 3-Point Poisson Kernel Inequality for Linear Weight `1 / |ρ(ρ+1)|`**:
at `α₁ = 14/25` (`σ₁ = 53/50`), `α₂ = 1` (`σ₂ = 3/2`), `α₃ = 3/2` (`σ₃ = 2`) with weights
`(43/200, 41/200, 47/400)` summing to `43 / 80 = 0.5375` exact! -/
lemma lin_kernel_three_poisson_le {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    (1 : ℝ) / ‖ρ * (ρ + 1)‖ ≤
      (43 / 200 : ℝ) * (2 * (53 / 50 - 1 / 2) / ((53 / 50 - 1 / 2) ^ 2 + ρ.im ^ 2)) +
      (41 / 200 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + ρ.im ^ 2)) +
      (47 / 400 : ℝ) * (2 * (2 - 1 / 2) / ((2 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
  set u : ℝ := ρ.im ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hnorm_sq : ‖ρ * (ρ + 1)‖ ^ 2 = (1 / 4 + u) * (9 / 4 + u) := by
    rw [Complex.sq_norm, map_mul, Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, hre, add_zero, u]; ring
  set d₁ : ℝ := (14 / 25 : ℝ) ^ 2 + u
  set d₂ : ℝ := (1 : ℝ) + u
  set d₃ : ℝ := (9 / 4 : ℝ) + u
  have hd1 : 0 < d₁ := by positivity
  have hd2 : 0 < d₂ := by positivity
  have hd3 : 0 < d₃ := by positivity
  have hrhs_eq :
      (43 / 200 : ℝ) * (2 * (53 / 50 - 1 / 2) / ((53 / 50 - 1 / 2) ^ 2 + u)) +
      (41 / 200 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + u)) +
      (47 / 400 : ℝ) * (2 * (2 - 1 / 2) / ((2 - 1 / 2) ^ 2 + u)) =
      ((43 / 200 : ℝ) * (28 / 25) * d₂ * d₃ + (41 / 200 : ℝ) * 2 * d₁ * d₃ +
        (47 / 400 : ℝ) * 3 * d₁ * d₂) / (d₁ * d₂ * d₃) := by
    have h1 : (53 / 50 - 1 / 2 : ℝ) ^ 2 + u = d₁ := by dsimp [d₁]; ring
    have h2 : (3 / 2 - 1 / 2 : ℝ) ^ 2 + u = d₂ := by dsimp [d₂]; ring
    have h3 : (2 - 1 / 2 : ℝ) ^ 2 + u = d₃ := by dsimp [d₃]; ring
    rw [h1, h2, h3]; field_simp [hd1.ne', hd2.ne', hd3.ne']; ring
  rw [hrhs_eq]
  have hN_pos : 0 < (43 / 200 : ℝ) * (28 / 25) * d₂ * d₃ + (41 / 200 : ℝ) * 2 * d₁ * d₃ +
      (47 / 400 : ℝ) * 3 * d₁ * d₂ := by positivity
  have hnorm_pos : 0 < ‖ρ * (ρ + 1)‖ := by
    have h : 0 < ‖ρ * (ρ + 1)‖ ^ 2 := by rw [hnorm_sq]; positivity
    exact (sq_pos_iff.mp h |> fun hne => lt_of_le_of_ne (norm_nonneg _) hne.symm)
  rw [div_le_div_iff₀ hnorm_pos (by positivity), one_mul]
  refine le_of_sq_le_sq ?_ (by positivity)
  have hrhs_sq :
      (((43 / 200 : ℝ) * (28 / 25) * d₂ * d₃ + (41 / 200 : ℝ) * 2 * d₁ * d₃ +
        (47 / 400 : ℝ) * 3 * d₁ * d₂) * ‖ρ * (ρ + 1)‖) ^ 2 =
      ((43 / 200 : ℝ) * (28 / 25) * d₂ * d₃ + (41 / 200 : ℝ) * 2 * d₁ * d₃ +
        (47 / 400 : ℝ) * 3 * d₁ * d₂) ^ 2 * ((1 / 4 + u) * (9 / 4 + u)) := by
    rw [mul_pow, hnorm_sq]
  rw [hrhs_sq]
  -- Exact SOS identity: `LHS - RHS = (1/500) * u^4 * (u - 1)^2 + positive polynomial in u ≥ 0`!
  have hpoly : (d₁ * d₂ * d₃) ^ 2 + (1 / 500 : ℝ) * u ^ 4 * (u - 1) ^ 2 ≤
      ((43 / 200 : ℝ) * (28 / 25) * d₂ * d₃ + (41 / 200 : ℝ) * 2 * d₁ * d₃ +
        (47 / 400 : ℝ) * 3 * d₁ * d₂) ^ 2 * ((1 / 4 + u) * (9 / 4 + u)) := by
    have hdiff_eq :
        ((43 / 200 : ℝ) * (28 / 25) * d₂ * d₃ + (41 / 200 : ℝ) * 2 * d₁ * d₃ +
          (47 / 400 : ℝ) * 3 * d₁ * d₂) ^ 2 * ((1 / 4 + u) * (9 / 4 + u)) -
        ((d₁ * d₂ * d₃) ^ 2 + (1 / 500 : ℝ) * u ^ 4 * (u - 1) ^ 2) =
        (8894529 / 10000000000 : ℝ) +
        (90596331 / 2500000000 : ℝ) * u +
        (134669237 / 10000000000 : ℝ) * u ^ 2 +
        (586525653 / 5000000000 : ℝ) * u ^ 3 +
        (499485121 / 40000000000 : ℝ) * u ^ 4 +
        (1925577 / 1000000000 : ℝ) * u ^ 5 +
        (461089 / 100000000 : ℝ) * u ^ 6 := by
      dsimp [d₁, d₂, d₃]; ring
    have hnn : 0 ≤ (8894529 / 10000000000 : ℝ) +
        (90596331 / 2500000000 : ℝ) * u +
        (134669237 / 10000000000 : ℝ) * u ^ 2 +
        (586525653 / 5000000000 : ℝ) * u ^ 3 +
        (499485121 / 40000000000 : ℝ) * u ^ 4 +
        (1925577 / 1000000000 : ℝ) * u ^ 5 +
        (461089 / 100000000 : ℝ) * u ^ 6 := by positivity
    linarith
  have hsq_nn : 0 ≤ (1 / 500 : ℝ) * u ^ 4 * (u - 1) ^ 2 := by positivity
  linarith

/-- Principal character (`ζ`) linear zero-sum bound: `∑ ρ ∈ S, m_ρ / ‖ρ * (ρ + 1)‖ ≤ 3 < 6.254`. -/
theorem lin_zero_sum_bound_zeta (hRH : CitedPremises.RiemannZetaZerosOnLine)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤ 3 := by
  have hkern : ∀ ρ : ℂ, ρ.re = 1 / 2 →
      (1 : ℝ) / ‖ρ * (ρ + 1)‖ ≤ (2 / 3 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
    intro ρ hre
    have hsimp : (2 / 3 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + ρ.im ^ 2)) =
        (4 / 3 : ℝ) / (1 + ρ.im ^ 2) := by ring
    rw [hsimp]
    have hnorm_sq : ‖ρ * (ρ + 1)‖ ^ 2 = (1 / 4 + ρ.im ^ 2) * (9 / 4 + ρ.im ^ 2) := by
      rw [Complex.sq_norm, map_mul, Complex.normSq_apply, Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, hre, add_zero]; ring
    have hnorm_pos : 0 < ‖ρ * (ρ + 1)‖ := by
      have : 0 < ‖ρ * (ρ + 1)‖ ^ 2 := by rw [hnorm_sq]; positivity
      exact lt_of_le_of_ne (norm_nonneg _) (sq_pos_iff.mp this).symm
    rw [div_le_div_iff₀ hnorm_pos (by positivity), one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hnorm_sq]; nlinarith [sq_nonneg ρ.im]
  have hpois := hadamard_poisson_zeta_real hRH (σ := 3 / 2) (by norm_num) S hS
  have hzeta_le0 : (deriv riemannZeta ((3 / 2 : ℝ) : ℂ) / riemannZeta ((3 / 2 : ℝ) : ℂ)).re ≤ 0 := by
    have h := sum_re_logDeriv_primitive_le_zero (M := 1) (σ := 3 / 2) (by norm_num)
    have huniv : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
      ext χ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim χ 1
    rw [huniv, Finset.sum_singleton, primitiveLFunction_one_eq_riemannZeta] at h
    exact h
  have hdig : (Complex.digamma (((3 / 2 : ℝ) : ℂ) / 2)).re ≤ -220 / 1000 := by
    have h1 : (((3 / 2 : ℝ) : ℂ) / 2) = ((3 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [h1]
    exact (re_digamma_ofReal_mono (by norm_num) (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4)).trans re_digamma_125_le
  have hsum : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖ ≤
      (2 / 3 : ℝ) * (2 * (1 / (3 / 2 : ℝ) + 1 / (3 / 2 - 1)) - Real.log Real.pi +
        (Complex.digamma (((3 / 2 : ℝ) : ℂ) / 2)).re +
        2 * (deriv riemannZeta ((3 / 2 : ℝ) : ℂ) / riemannZeta ((3 / 2 : ℝ) : ℂ)).re) := by
    calc _ = ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) * (1 / ‖ρ * (ρ + 1)‖) := by
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
            ((2 / 3 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + ρ.im ^ 2))) :=
          Finset.sum_le_sum fun ρ hρ =>
            mul_le_mul_of_nonneg_left (hkern ρ (hS ρ hρ).1) (Nat.cast_nonneg _)
      _ = (2 / 3 : ℝ) * ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) *
            (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpois (by norm_num)
  linarith [log_pi_gt_11447]

/-- Helper: average Poisson zero sum over all `χ mod M` (`M ≥ 3`) at any `σ > 1` with upper
bound `D` on `Re(digamma ((σ + 1) / 2))`. -/
private lemma avg_poisson_bound_odd
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {M : ℕ} [NeZero M] (hM3 : 3 ≤ M) {σ D : ℝ} (hσ : 1 < σ)
    (hdig : (Complex.digamma ((((σ + 1) / 2 : ℝ) : ℂ))).re ≤ D)
    (S : DirichletCharacter ℂ M → Finset ℂ)
    (hS : ∀ χ : DirichletCharacter ℂ M, ∀ ρ ∈ S χ,
      ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0) :
    (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) *
          (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + ρ.im ^ 2)) ≤
      Real.log (M : ℝ) - Real.log Real.pi + D +
        2 * (1 / σ + 1 / (σ - 1)) / (Nat.totient M : ℝ) := by
  classical
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  have hphi_pos : (0 : ℝ) < (Nat.totient M : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by lia))
  have hdig0 : (Complex.digamma (((σ / 2 : ℝ) : ℂ))).re ≤ D :=
    (re_digamma_ofReal_mono (by linarith) (by linarith : σ / 2 ≤ (σ + 1) / 2)).trans hdig
  have hper : ∀ χ : DirichletCharacter ℂ M,
      ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + ρ.im ^ 2)) ≤
      Real.log (M : ℝ) - Real.log Real.pi + D +
        (if χ = 1 then 2 * (1 / σ + 1 / (σ - 1)) else 0) +
        2 * (deriv (primitiveLFunction χ) (σ : ℂ) /
          primitiveLFunction χ (σ : ℂ)).re := by
    intro χ
    by_cases hχ1 : χ = 1
    · subst hχ1
      have hL : primitiveLFunction (1 : DirichletCharacter ℂ M) = riemannZeta :=
        primitiveLFunction_one_eq_riemannZeta
      have hS1 : ∀ ρ ∈ S 1, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
        simpa [hL] using hS 1 ρ hρ
      have hp := hadamard_poisson_zeta_real hRH hσ (S 1) hS1
      rw [show ((σ : ℂ) / 2) = ((σ / 2 : ℝ) : ℂ) by push_cast; ring] at hp
      rw [hL]; simp only [↓reduceIte]
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ M))
      linarith
    · have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      have hψ_ne1 : χ.primitiveCharacter ≠ 1 := by
        intro h1
        have hc1 : χ.conductor = 1 := by
          have := congrArg DirichletCharacter.conductor h1
          rw [χ.primitiveCharacter_isPrimitive, DirichletCharacter.conductor_one] at this
          exact this
        exact hχ1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc1)
      have hLdef : primitiveLFunction χ = DirichletCharacter.LFunction χ.primitiveCharacter := rfl
      rw [hLdef]
      have hSχ : ∀ ρ ∈ S χ, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction χ.primitiveCharacter ρ = 0 :=
        hS χ
      have hp := hadamard_poisson_primitive χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
        hψ_ne1 hPrimLine hσ 0 (S χ) hSχ
      simp only [ofReal_zero, zero_mul, add_zero, zero_sub, neg_sq] at hp
      have hLne : DirichletCharacter.LFunction χ.primitiveCharacter (σ : ℂ) ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl hψ_ne1) (by simp; linarith)
      rw [completedLFunction_logDeriv_eq_right' _ hψ_ne1 (by simp; linarith) hLne, add_re,
        logDeriv_gammaFactor_eq _ (by simp; linarith)] at hp
      have hcond_le : Real.log (χ.conductor : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
          (by exact_mod_cast Nat.le_of_dvd (by lia) χ.conductor_dvd_level)
      have hgam_le : 2 * (if χ.primitiveCharacter (-1) = 1 then
            -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((σ : ℂ) / 2)
          else
            -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (((σ : ℂ) + 1) / 2)).re ≤
          -Real.log Real.pi + D := by
        split_ifs
        · rw [show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; ring, add_re, div_ofNat_re,
            neg_re, ofReal_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
          linarith
        · rw [show ((σ : ℂ) + 1) / 2 = (((σ + 1) / 2 : ℝ) : ℂ) by push_cast; ring, add_re, div_ofNat_re,
            neg_re, ofReal_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
          linarith
      simp only [hχ1, ↓reduceIte, add_zero]
      linarith
  have htot := Finset.sum_le_sum fun χ (_ : χ ∈ Finset.univ) => hper χ
  have hcard_univ : ((Finset.univ : Finset (DirichletCharacter ℂ M)).card : ℝ) = (Nat.totient M : ℝ) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_univ,
    ← Finset.mul_sum] at htot
  have hpole_sum : ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then 2 * (1 / σ + 1 / (σ - 1)) else 0) =
      2 * (1 / σ + 1 / (σ - 1)) := by simp
  rw [hpole_sum] at htot
  have hL_sum := sum_re_logDeriv_primitive_le_zero (M := M) hσ
  have h1 := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ 1 / (Nat.totient M : ℝ))
  have h2 : (1 / (Nat.totient M : ℝ)) *
      ((Nat.totient M : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi + D) +
       2 * (1 / σ + 1 / (σ - 1))) =
      Real.log (M : ℝ) - Real.log Real.pi + D + 2 * (1 / σ + 1 / (σ - 1)) / (Nat.totient M : ℝ) := by
    field_simp [hphi_pos.ne']
  have hL0 : (1 / (Nat.totient M : ℝ)) * (2 * ∑ χ : DirichletCharacter ℂ M,
      (deriv (primitiveLFunction χ) (σ : ℂ) / primitiveLFunction χ (σ : ℂ)).re) ≤ 0 := by
    have : 0 ≤ (1 / (Nat.totient M : ℝ)) * 2 := by positivity
    nlinarith
  linarith

/-- **All-Character Average Linear Zero-Sum Bound (`fin:1`, eq. 1 & 15 — `linearOrdCoeffHi`)**:
for every odd `M ≥ 1` and any finite critical-zero sets `S χ` for `primitiveLFunction χ`:
`(1 / φ(M)) * ∑ χ mod M, ∑ ρ ∈ S χ, m_ρ / ‖ρ * (ρ + 1)‖ ≤ max (3127 / 500) ((43 / 80) * Real.log M)`. -/
theorem lin_zero_sum_avg_bound_odd
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {M : ℕ} [NeZero M] (hM_odd : Odd M)
    (S : DirichletCharacter ℂ M → Finset ℂ)
    (hS : ∀ χ : DirichletCharacter ℂ M, ∀ ρ ∈ S χ,
      ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0) :
    (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
          ‖ρ * (ρ + 1)‖ ≤
      max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (M : ℝ)) := by
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  by_cases hM1 : M = 1
  · subst hM1
    have huniv : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
      ext χ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim χ 1
    rw [huniv, Finset.sum_singleton, Nat.totient_one]
    have hL : primitiveLFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
      primitiveLFunction_one_eq_riemannZeta
    have hS1 : ∀ ρ ∈ S 1, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
      simpa [hL] using hS 1 ρ hρ
    rw [hL]
    exact le_trans (by simpa using lin_zero_sum_bound_zeta hRH (S 1) hS1) (le_max_of_le_left (by norm_num))
  · have hM3 : 3 ≤ M := by rcases hM_odd with ⟨m, hm⟩; lia
    have hphi_pos : (0 : ℝ) < (Nat.totient M : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by lia))
    have hP1 := avg_poisson_bound_odd hGRH hM3 (σ := 53 / 50) (D := -521 / 1000) (by norm_num)
      (by simpa [show ((53 / 50 + 1) / 2 : ℝ) = 103 / 100 by norm_num] using re_digamma_103_le) S hS
    have hP2 := avg_poisson_bound_odd hGRH hM3 (σ := 3 / 2) (D := -220 / 1000) (by norm_num)
      (by simpa [show ((3 / 2 + 1) / 2 : ℝ) = 5 / 4 by norm_num] using re_digamma_125_le) S hS
    have hP3 := avg_poisson_bound_odd hGRH hM3 (σ := 2) (D := 229 / 1000) (by norm_num)
      ((re_digamma_ofReal_mono (by norm_num) (by norm_num : ((2 + 1) / 2 : ℝ) ≤ 343 / 200)).trans re_digamma_1715_le) S hS
    have hcomb : (1 / (Nat.totient M : ℝ)) *
        ∑ χ : DirichletCharacter ℂ M,
          ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
            ‖ρ * (ρ + 1)‖ ≤
        (43 / 200 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi - 521 / 1000 +
          2 * (1 / (53 / 50 : ℝ) + 1 / (53 / 50 - 1)) / (Nat.totient M : ℝ)) +
        (41 / 200 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi - 220 / 1000 +
          2 * (1 / (3 / 2 : ℝ) + 1 / (3 / 2 - 1)) / (Nat.totient M : ℝ)) +
        (47 / 400 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi + 229 / 1000 +
          2 * (1 / (2 : ℝ) + 1 / (2 - 1)) / (Nat.totient M : ℝ)) := by
      have hle_sum : ∑ χ : DirichletCharacter ℂ M,
            ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
              ‖ρ * (ρ + 1)‖ ≤
          (43 / 200 : ℝ) * ∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
            (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) *
              (2 * (53 / 50 - 1 / 2) / ((53 / 50 - 1 / 2) ^ 2 + ρ.im ^ 2)) +
          (41 / 200 : ℝ) * ∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
            (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) *
              (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + ρ.im ^ 2)) +
          (47 / 400 : ℝ) * ∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
            (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) *
              (2 * (2 - 1 / 2) / ((2 - 1 / 2) ^ 2 + ρ.im ^ 2)) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun ρ hρ => ?_
        have hk := lin_kernel_three_poisson_le (hS χ ρ hρ).1
        have hm := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt (primitiveLFunction χ) ρ))
        linarith [show (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
          ‖ρ * (ρ + 1)‖ = (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) *
          (1 / ‖ρ * (ρ + 1)‖) by ring]
      have hmul := mul_le_mul_of_nonneg_left hle_sum (by positivity : 0 ≤ 1 / (Nat.totient M : ℝ))
      linarith
    -- Simplify `hcomb`: `≤ (43/80) * log M - 74/100 + (91/10) / φ(M)`!
    have hsimp : (1 / (Nat.totient M : ℝ)) *
        ∑ χ : DirichletCharacter ℂ M,
          ∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) /
            ‖ρ * (ρ + 1)‖ ≤
        (43 / 80 : ℝ) * Real.log (M : ℝ) - 74 / 100 + (91 / 10 : ℝ) / (Nat.totient M : ℝ) := by
      have hpi := log_pi_gt_11447
      have hphi_inv_nn : 0 ≤ 1 / (Nat.totient M : ℝ) := by positivity
      have hcoeff_phi :
          (43 / 200 : ℝ) * (2 * (1 / (53 / 50 : ℝ) + 1 / (53 / 50 - 1))) +
          (41 / 200 : ℝ) * (2 * (1 / (3 / 2 : ℝ) + 1 / (3 / 2 - 1))) +
          (47 / 400 : ℝ) * (2 * (1 / (2 : ℝ) + 1 / (2 - 1))) ≤ 91 / 10 := by norm_num
      have hphi_bd :
          ((43 / 200 : ℝ) * (2 * (1 / (53 / 50 : ℝ) + 1 / (53 / 50 - 1))) +
           (41 / 200 : ℝ) * (2 * (1 / (3 / 2 : ℝ) + 1 / (3 / 2 - 1))) +
           (47 / 400 : ℝ) * (2 * (1 / (2 : ℝ) + 1 / (2 - 1)))) / (Nat.totient M : ℝ) ≤
          (91 / 10 : ℝ) / (Nat.totient M : ℝ) :=
        div_le_div_of_nonneg_right hcoeff_phi hphi_pos.le
      have hdist :
          (43 / 200 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi - 521 / 1000 +
            2 * (1 / (53 / 50 : ℝ) + 1 / (53 / 50 - 1)) / (Nat.totient M : ℝ)) +
          (41 / 200 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi - 220 / 1000 +
            2 * (1 / (3 / 2 : ℝ) + 1 / (3 / 2 - 1)) / (Nat.totient M : ℝ)) +
          (47 / 400 : ℝ) * (Real.log (M : ℝ) - Real.log Real.pi + 229 / 1000 +
            2 * (1 / (2 : ℝ) + 1 / (2 - 1)) / (Nat.totient M : ℝ)) =
          (43 / 80 : ℝ) * Real.log (M : ℝ) - (43 / 80 : ℝ) * Real.log Real.pi - 521 / 4000 * (43 / 50) -
            220 / 1000 * (41 / 200) + 229 / 1000 * (47 / 400) +
          ((43 / 200 : ℝ) * (2 * (1 / (53 / 50 : ℝ) + 1 / (53 / 50 - 1))) +
           (41 / 200 : ℝ) * (2 * (1 / (3 / 2 : ℝ) + 1 / (3 / 2 - 1))) +
           (47 / 400 : ℝ) * (2 * (1 / (2 : ℝ) + 1 / (2 - 1)))) / (Nat.totient M : ℝ) := by ring
      linarith
    by_cases hphi13 : 13 ≤ Nat.totient M
    · have hphi13R : (13 : ℝ) ≤ (Nat.totient M : ℝ) := by exact_mod_cast hphi13
      have hdiv : (91 / 10 : ℝ) / (Nat.totient M : ℝ) ≤ 7 / 10 := by
        rw [div_le_iff₀ hphi_pos]; linarith
      exact le_trans (by linarith) (le_max_right _ _)
    · have hphi12 : Nat.totient M ≤ 12 := by lia
      have hM_le144 : M ≤ 144 := (nat_le_sq_totient_of_odd hM_odd).trans (by nlinarith)
      by_cases hM3_eq : M = 3
      · subst hM3_eq
        have hphi3 : (Nat.totient 3 : ℝ) = 2 := by
          have : Nat.totient 3 = 2 := by decide
          exact_mod_cast this
        have hlog3 : Real.log ((3 : ℕ) : ℝ) < 2 := by
          rw [Nat.cast_ofNat, Real.log_lt_iff_lt_exp (by norm_num)]
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h2 : (4 : ℝ) ≤ Real.exp 2 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
          linarith
        have hstep : (43 / 80 : ℝ) * Real.log ((3 : ℕ) : ℝ) - 74 / 100 + (91 / 10 : ℝ) / (Nat.totient 3 : ℝ) ≤
            3127 / 500 := by
          rw [hphi3]
          calc (43 / 80 : ℝ) * Real.log ((3 : ℕ) : ℝ) - 74 / 100 + (91 / 10 : ℝ) / 2
              ≤ (43 / 80 : ℝ) * 2 - 74 / 100 + (91 / 10 : ℝ) / 2 := by gcongr
            _ ≤ 3127 / 500 := by norm_num
        exact (hsimp.trans hstep).trans (le_max_left _ _)
      · have hM5 : 5 ≤ M := by rcases hM_odd with ⟨m, hm⟩; lia
        have hphi4 : (4 : ℝ) ≤ (Nat.totient M : ℝ) := by
          exact_mod_cast totient_ge_four_of_odd_ge_five hM_odd hM5
        have hdiv4 : (91 / 10 : ℝ) / (Nat.totient M : ℝ) ≤ 91 / 40 := by
          rw [div_le_iff₀ hphi_pos]; linarith
        have hlog144 : Real.log (M : ℝ) ≤ 5 := by
          rw [Real.log_le_iff_le_exp (by positivity)]
          have h1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by
            have := Real.exp_one_gt_d9; linarith
          have h5 : (144 : ℝ) ≤ (271 / 100 : ℝ) ^ (5 : ℕ) := by norm_num
          have hexp5 : (271 / 100 : ℝ) ^ (5 : ℕ) ≤ Real.exp (5 : ℝ) := by
            have h := pow_le_pow_left₀ (by norm_num) h1 5
            rwa [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * 1 = 5 by norm_num] at h
          have hM144R : (M : ℝ) ≤ 144 := by exact_mod_cast hM_le144
          linarith
        exact le_trans (by linarith) (le_max_left _ _)

/-! ## Section 4: Quadratic Weight `ordQuadKernel(u) = u * (1 - u)` Explicit Formula (`Re(s) = 3/2 → -1/4`) -/

/-- Quadratic weight kernel `w_quad(u) = u * (1 - u)` on `(0, 1]`, zero elsewhere. -/
def ordQuadKernel (u : ℝ) : ℝ :=
  if 0 < u ∧ u ≤ 1 then u * (1 - u) else 0

/-- Complexified `Ioc (0, 1]` indicator representation of `ordQuadKernel` for Mellin inversion. -/
def ordQuadIocC (u : ℝ) : ℂ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (1 : ℂ)) u -
    (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (2 : ℂ)) u

/-- Exact Mellin transform `1 / ((s + 1) * (s + 2))` of `ordQuadKernel`. -/
def ordMellinQuad (s : ℂ) : ℂ :=
  1 / ((s + 1) * (s + 2))

/-- Weighted Mellin integrand factor `x^s / ((s + 1) * (s + 2))`. -/
def ordQuadWeight (x : ℝ) (s : ℂ) : ℂ :=
  ordMellinQuad s * (x : ℂ) ^ s

theorem ordQuadKernel_nonneg (u : ℝ) : 0 ≤ ordQuadKernel u := by
  unfold ordQuadKernel
  split_ifs with h
  · exact mul_nonneg h.1.le (by linarith [h.2])
  · exact le_rfl

theorem ordQuadKernel_le_quarter (u : ℝ) : ordQuadKernel u ≤ 1 / 4 := by
  unfold ordQuadKernel
  split_ifs with h
  · nlinarith [sq_nonneg (u - 1 / 2)]
  · norm_num

theorem ordQuadKernel_of_gt_one {u : ℝ} (hu : 1 < u) : ordQuadKernel u = 0 := by
  unfold ordQuadKernel
  simp [not_le.mpr hu]

theorem ordQuadKernel_one : ordQuadKernel 1 = 0 := by
  unfold ordQuadKernel; norm_num

theorem ordQuadIocC_eq_of_pos {u : ℝ} (hu : 0 < u) :
    ordQuadIocC u = (ordQuadKernel u : ℂ) := by
  unfold ordQuadIocC ordQuadKernel
  by_cases hu1 : u ≤ 1
  · have hmem : u ∈ Set.Ioc (0 : ℝ) 1 := ⟨hu, hu1⟩
    simp only [Set.indicator_of_mem hmem, hu, hu1, and_self, ↓reduceIte, cpow_one]
    have h2 : (u : ℂ) ^ (2 : ℂ) = (u : ℂ) ^ (2 : ℕ) := Complex.cpow_natCast (u : ℂ) 2
    rw [h2]; push_cast; ring
  · simp [hu1]

theorem continuousAt_ordQuadIocC {u : ℝ} (hu : 0 < u) : ContinuousAt ordQuadIocC u := by
  let g : ℝ → ℂ := fun t => ((t * max (1 - t) 0 : ℝ) : ℂ)
  have hg : Continuous g :=
    Complex.continuous_ofReal.comp
      (continuous_id.mul ((continuous_const.sub continuous_id).max continuous_const))
  have hev : g =ᶠ[𝓝 u] ordQuadIocC := by
    filter_upwards [isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu)] with t (ht : 0 < t)
    rw [ordQuadIocC_eq_of_pos ht]
    dsimp [g, ordQuadKernel]
    by_cases ht1 : t ≤ 1
    · simp [ht, ht1]
    · simp [ht, ht1, max_eq_right (by linarith : 1 - t ≤ 0)]
  exact hg.continuousAt.congr hev

theorem hasMellin_ordQuadIocC {s : ℂ} (hs : -1 < s.re) :
    HasMellin ordQuadIocC s (ordMellinQuad s) := by
  have h1 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h2 := hasMellin_cpow_Ioc (2 : ℂ) (s := s) (by simp; linarith)
  have hsub := hasMellin_sub h1.1 h2.1
  refine ⟨hsub.1, hsub.2.trans ?_⟩
  rw [h1.2, h2.2]
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hs2 : s + 2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  unfold ordMellinQuad
  field_simp [hs1, hs2]
  ring

theorem norm_ordMellinQuad_le_of_re_ge {s : ℂ} (hs : -1 / 4 ≤ s.re) :
    ‖ordMellinQuad s‖ ≤ 1 / (1 + s.im ^ 2) := by
  unfold ordMellinQuad
  rw [norm_div, norm_one, norm_mul]
  have h1sq : 9 / 16 + s.im ^ 2 ≤ ‖s + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have h2sq : 49 / 16 + s.im ^ 2 ≤ ‖s + 2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  have hprod_sq : (1 + s.im ^ 2) ^ 2 ≤ (‖s + 1‖ * ‖s + 2‖) ^ 2 := by
    rw [mul_pow]
    have hmul := mul_le_mul h1sq h2sq (by positivity) (sq_nonneg _)
    nlinarith [sq_nonneg s.im]
  have hprod : 1 + s.im ^ 2 ≤ ‖s + 1‖ * ‖s + 2‖ :=
    le_of_sq_le_sq hprod_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) hprod

theorem norm_ordMellinQuad_eq (s : ℂ) : ‖ordMellinQuad s‖ = 1 / ‖(s + 1) * (s + 2)‖ := by
  unfold ordMellinQuad; rw [norm_div, norm_one]

theorem norm_ordQuadWeight {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖ordQuadWeight x s‖ = ‖ordMellinQuad s‖ * x ^ s.re := by
  unfold ordQuadWeight
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]

theorem ordQuadWeight_one (x : ℝ) : ordQuadWeight x 1 = ((x / 6 : ℝ) : ℂ) := by
  unfold ordQuadWeight ordMellinQuad
  rw [Complex.cpow_one]; push_cast; ring

theorem ordQuadWeight_zero (x : ℝ) : ordQuadWeight x 0 = (1 / 2 : ℂ) := by
  unfold ordQuadWeight ordMellinQuad
  rw [Complex.cpow_zero]; norm_num

theorem differentiableAt_ordQuadWeight {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ (ordQuadWeight x) s := by
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hs2 : s + 2 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hden : DifferentiableAt ℂ (fun z : ℂ => (z + 1) * (z + 2)) s :=
    (differentiableAt_id.add_const (1 : ℂ)).mul (differentiableAt_id.add_const (2 : ℂ))
  have hmel : DifferentiableAt ℂ ordMellinQuad s :=
    (differentiableAt_const (1 : ℂ)).div hden (mul_ne_zero hs1 hs2)
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact hmel.mul hpow

theorem analyticAt_ordQuadWeight {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : -1 < s.re) :
    AnalyticAt ℂ (ordQuadWeight x) s := by
  have hopen : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (ordQuadWeight x) {z : ℂ | -1 < z.re} := fun z hz =>
    (differentiableAt_ordQuadWeight hx hz).differentiableWithinAt
  exact hdiff.analyticOnNhd hopen s hs

private lemma verticalIntegrable_mellin_ordQuadIocC :
    Integrable (fun y : ℝ => mellin ordQuadIocC ((3 / 2 : ℝ) + (y : ℂ) * I)) := by
  have hm : ∀ y : ℝ, mellin ordQuadIocC (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
      ordMellinQuad (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) := fun y =>
    (hasMellin_ordQuadIocC (by simp; norm_num)).2
  simp_rw [hm]
  have hs : Continuous (fun y : ℝ => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h1 : Continuous (fun y : ℝ => (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) + 1) := hs.add continuous_const
  have h2 : Continuous (fun y : ℝ => (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) + 2) := hs.add continuous_const
  have hcont : Continuous (fun y : ℝ => ordMellinQuad (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    simp_rw [ordMellinQuad, one_div]
    exact (h1.mul h2).inv₀ fun y =>
      mul_ne_zero (Complex.ne_zero_of_re_pos (by simp; norm_num))
        (Complex.ne_zero_of_re_pos (by simp; norm_num))
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h := norm_ordMellinQuad_le_of_re_ge (s := ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) (by simp; norm_num)
  have him : (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I).im = y := by simp
  rw [him] at h
  rwa [inv_eq_one_div]

private lemma div_cpow_neg_eq_mul_ordQuad {n : ℕ} {x : ℝ} (hn : 0 < n) (hx : 0 < x) (s : ℂ) :
    (((n : ℝ) / x : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s * ((n : ℂ) ^ s)⁻¹ := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv : 0 < (n : ℝ) / x := div_pos hnR hx
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hdiv.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne'),
    ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hdiv.le, ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hnR.le,
    Real.log_div hnR.ne' hx.ne', Complex.ofReal_sub, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1; ring

/-- General vertical-integral representation of `∑_{1 ≤ n ≤ x} a_n * ordQuadKernel (n / x)`
on `Re(s) = 3 / 2`. -/
theorem sum_Icc_eq_vertical_integral_LSeries_ordQuad
    (a : ℕ → ℂ) (hsum : LSeriesSummable a (3 / 2 : ℂ)) {x : ℝ} (hx : 0 < x) :
    ∑ n ∈ Finset.Icc 1 (Nat.floor x), a n * (ordQuadKernel ((n : ℝ) / x) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I) *
          ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I) := by
  let sLine : ℝ → ℂ := fun y => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  have hsLine_eq : ∀ y : ℝ, sLine y = (3 / 2 : ℂ) + (y : ℂ) * I := fun y => by
    dsimp [sLine]; push_cast; rfl
  have hs_cont : Continuous sLine :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs_re : ∀ y : ℝ, -1 < (sLine y).re := fun y => by simp [sLine]; norm_num
  have hm_eq : ∀ y : ℝ, mellin ordQuadIocC (sLine y) = ordMellinQuad (sLine y) := fun y =>
    (hasMellin_ordQuadIocC (hs_re y)).2
  have hvi : Integrable (fun y : ℝ => ordMellinQuad (sLine y)) :=
    verticalIntegrable_mellin_ordQuadIocC.congr (Eventually.of_forall fun y => hm_eq y)
  have hvi_norm : Integrable (fun y : ℝ => ‖ordMellinQuad (sLine y)‖) := hvi.norm
  have hterm_id : ∀ n : ℕ, 1 ≤ n →
      a n * (ordQuadKernel ((n : ℝ) / x) : ℂ) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ, LSeries.term a (sLine y) n * (ordMellinQuad (sLine y) * (x : ℂ) ^ (sLine y)) := by
    intro n hn1
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    have hux : 0 < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr hn_pos) hx
    have hinv := mellinInv_mellin_eq (3 / 2 : ℝ) ordQuadIocC hux
      (hasMellin_ordQuadIocC (by simp; norm_num)).1
      verticalIntegrable_mellin_ordQuadIocC
      (continuousAt_ordQuadIocC hux)
    rw [← ordQuadIocC_eq_of_pos hux, ← hinv, mellinInv, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hpull : a n * ((1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-(sLine y)) • mellin ordQuadIocC (sLine y)) =
        (1 / (2 * (Real.pi : ℂ))) *
          (a n * ∫ y : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-(sLine y)) * mellin ordQuadIocC (sLine y)) := by
      simp only [smul_eq_mul]; ring
    rw [hpull, ← integral_const_mul]
    refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hm_eq y, div_cpow_neg_eq_mul_ordQuad hn_pos hx (sLine y),
      LSeries.term_of_ne_zero (Nat.pos_iff_ne_zero.mp hn_pos)]
    simp only [div_eq_mul_inv]; ring
  have hfin_eq_tsum :
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), a n * (ordQuadKernel ((n : ℝ) / x) : ℂ) =
        ∑' n : ℕ, (if n = 0 then 0 else a n * (ordQuadKernel ((n : ℝ) / x) : ℂ)) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (Nat.floor x))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; lia
      simp only [hn0, ↓reduceIte]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hgt : Nat.floor x < n := by
          by_contra hle
          exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, le_of_not_gt hle⟩)
        have h1_lt : 1 < (n : ℝ) / x := (one_lt_div hx).mpr (Nat.lt_of_floor_lt hgt)
        rw [ordQuadKernel_of_gt_one h1_lt, Complex.ofReal_zero, mul_zero]
  rw [hfin_eq_tsum]
  let F : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term a (sLine y) n * (ordMellinQuad (sLine y) * (x : ℂ) ^ (sLine y))
  have hLHS_terms : ∀ n : ℕ,
      (if n = 0 then 0 else a n * (ordQuadKernel ((n : ℝ) / x) : ℂ)) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, F n y := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [F, LSeries.term_zero]
    · simp only [hn0, ↓reduceIte]
      exact hterm_id n (Nat.one_le_iff_ne_zero.mpr hn0)
  simp_rw [hLHS_terms, tsum_mul_left]
  refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) ?_
  have hc2 : Continuous (fun y : ℝ => ordMellinQuad (sLine y)) := by
    have h1 : Continuous (fun y : ℝ => sLine y + 1) := hs_cont.add continuous_const
    have h2 : Continuous (fun y : ℝ => sLine y + 2) := hs_cont.add continuous_const
    simp_rw [ordMellinQuad, one_div]
    exact (h1.mul h2).inv₀ fun y =>
      mul_ne_zero (Complex.ne_zero_of_re_pos (by simp [sLine]; norm_num))
        (Complex.ne_zero_of_re_pos (by simp [sLine]; norm_num))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n => by
    have hc1 : Continuous (fun y : ℝ => LSeries.term a (sLine y) n) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]; exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn0]
        refine continuous_const.div (hs_cont.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun y => ?_
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl hn0
    have hc3 : Continuous (fun y : ℝ => (x : ℂ) ^ (sLine y)) :=
      hs_cont.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    exact (hc1.mul (hc2.mul hc3)).aestronglyMeasurable
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term a (3 / 2 : ℂ) n‖) :=
    summable_norm_iff.mpr hsum
  have hF_norm_eq : ∀ (n : ℕ) (y : ℝ),
      ‖F n y‖ = ‖LSeries.term a (3 / 2 : ℂ) n‖ * (x ^ (3 / 2 : ℝ) * ‖ordMellinQuad (sLine y)‖) := fun n y => by
    simp only [F, norm_mul]
    have ht_norm : ‖LSeries.term a (sLine y) n‖ = ‖LSeries.term a (3 / 2 : ℂ) n‖ := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp [sLine]
    have hx_norm : ‖(x : ℂ) ^ (sLine y)‖ = x ^ (3 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp [sLine]
    rw [ht_norm, hx_norm]; ring
  let Cy : ℝ → ℝ := fun y => x ^ (3 / 2 : ℝ) * ‖ordMellinQuad (sLine y)‖
  have hCy_int : Integrable Cy := hvi_norm.const_mul _
  have hCy_nn : ∀ y : ℝ, 0 ≤ Cy y := fun _ => by positivity
  have hCy_meas : Measurable Cy := (continuous_const.mul hc2.norm).measurable
  have hlint_ne_top : (∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ) ≠ ⊤ := by
    have hterm_lint : ∀ n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ =
        ENNReal.ofReal ‖LSeries.term a (3 / 2 : ℂ) n‖ * ∫⁻ y : ℝ, ENNReal.ofReal (Cy y) := fun n => by
      have heq : (fun y : ℝ => ‖F n y‖ₑ) =
          fun y : ℝ => ENNReal.ofReal ‖LSeries.term a (3 / 2 : ℂ) n‖ * ENNReal.ofReal (Cy y) := by
        ext y
        rw [← ofReal_norm, hF_norm_eq n y, ENNReal.ofReal_mul (norm_nonneg _)]
      rw [heq, lintegral_const_mul _ hCy_meas.ennreal_ofReal]
    simp_rw [hterm_lint, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ ?_
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum_norm]
      exact ENNReal.ofReal_ne_top
    · have hfin := hCy_int.2
      rw [hasFiniteIntegral_iff_eNorm] at hfin
      have heq : (fun y : ℝ => ENNReal.ofReal (Cy y)) = fun y : ℝ => ‖Cy y‖ₑ := by
        ext y; rw [Real.eNorm_eq_ofReal (hCy_nn y)]
      rw [heq]
      exact hfin.ne
  rw [← integral_tsum hF_meas hlint_ne_top]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← hsLine_eq y]
  unfold LSeries ordQuadWeight
  rw [← tsum_mul_right]

private lemma integrable_LSeries_ordQuadWeight (a : ℕ → ℂ)
    (hsum : LSeriesSummable a (3 / 2 : ℂ)) {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ => LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I) *
      ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
  have hvi : Integrable (fun y : ℝ => ‖ordMellinQuad ((3 / 2 : ℂ) + (y : ℂ) * I)‖) := by
    have h1 := verticalIntegrable_mellin_ordQuadIocC.norm
    refine h1.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    have hre : -1 < (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I).re := by simp; norm_num
    have heq : ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I = (3 / 2 : ℂ) + (y : ℂ) * I := by push_cast; rfl
    rw [(hasMellin_ordQuadIocC hre).2, heq]
  have hcont_w : Continuous (fun y : ℝ => ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have hs : Continuous (fun y : ℝ => (3 / 2 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have h1 : Continuous (fun y : ℝ => ((3 / 2 : ℂ) + (y : ℂ) * I) + 1) := hs.add continuous_const
    have h2 : Continuous (fun y : ℝ => ((3 / 2 : ℂ) + (y : ℂ) * I) + 2) := hs.add continuous_const
    unfold ordQuadWeight ordMellinQuad
    exact (continuous_const.div (h1.mul h2) fun y =>
      mul_ne_zero (Complex.ne_zero_of_re_pos (by simp; norm_num))
        (Complex.ne_zero_of_re_pos (by simp; norm_num))).mul
      (hs.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne')))
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term a (3 / 2 : ℂ) n‖) :=
    summable_norm_iff.mpr hsum
  have hcont_L : Continuous (fun y : ℝ => LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    unfold LSeries
    refine continuous_tsum (fun n => ?_) hsum_norm (fun n y => ?_)
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]; exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn0]
        refine continuous_const.div
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).const_cpow
            (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun y => ?_
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl hn0
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp
  refine (hvi.const_mul ((∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * x ^ (3 / 2 : ℝ))).mono'
    (hcont_L.mul hcont_w).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_ordQuadWeight hx]
  have hL_bd : ‖LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ ∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖ := by
    unfold LSeries
    have hsumm_y : Summable (fun n : ℕ => ‖LSeries.term a ((3 / 2 : ℂ) + (y : ℂ) * I) n‖) := by
      refine hsum_norm.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
    refine (norm_tsum_le_tsum_norm hsumm_y).trans_eq ?_
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
  have hre : ((3 / 2 : ℂ) + (y : ℂ) * I).re = 3 / 2 := by simp
  rw [hre]
  calc ‖LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * (‖ordMellinQuad ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * x ^ (3 / 2 : ℝ))
      ≤ (∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * (‖ordMellinQuad ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * x ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hL_bd (by positivity)
    _ = (∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * x ^ (3 / 2 : ℝ) *
          ‖ordMellinQuad ((3 / 2 : ℂ) + (y : ℂ) * I)‖ := by ring

theorem smoothedPsiAll_ordQuad_eq_vertical_integral {x : ℝ} (hx : 0 < x) :
    (smoothedPsiAll ordQuadKernel x : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, (-(deriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I) := by
  have hsum := sum_Icc_eq_vertical_integral_LSeries_ordQuad (↗Λ)
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; norm_num)) hx
  unfold smoothedPsiAll
  push_cast
  rw [hsum]
  refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) (integral_congr_ae (Eventually.of_forall fun y => ?_))
  dsimp only
  have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, neg_div]

theorem smoothedPsiChar_ordQuad_eq_vertical_integral {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) {x : ℝ} (hx : 0 < x) :
    smoothedPsiChar ordQuadKernel x χ =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction χ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction χ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((3 / 2 : ℂ) + (y : ℂ) * I) := by
  have hsum := sum_Icc_eq_vertical_integral_LSeries_ordQuad (↗χ * ↗Λ)
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simp; norm_num)) hx
  have hlhs : smoothedPsiChar ordQuadKernel x χ =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), (↗χ * ↗Λ) n * (ordQuadKernel ((n : ℝ) / x) : ℂ) := by
    unfold smoothedPsiChar
    refine Finset.sum_congr rfl fun n _ => by simp [Pi.mul_apply]; ring
  rw [hlhs, hsum]
  refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) (integral_congr_ae (Eventually.of_forall fun y => ?_))
  dsimp only
  have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
  rw [LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ hre]

/-! ### Left-Half-Plane (`Re(s) = -1/4`) Functional Equation, Gamma & Horizontal Bounds -/

/-- Exact functional shift for `Complex.Gammaℝ`: `Gammaℝ (s + 2) = (s / (2 * π)) * Gammaℝ s` for `s ≠ 0`. -/
lemma Gammaℝ_add_two {s : ℂ} (hs : s ≠ 0) :
    Complex.Gammaℝ (s + 2) = (s / (2 * (Real.pi : ℂ))) * Complex.Gammaℝ s := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h1 : -(s + 2) / 2 = -s / 2 + (-1 : ℂ) := by ring
  have h2 : (s + 2) / 2 = s / 2 + 1 := by ring
  have hs2_ne : s / 2 ≠ 0 := div_ne_zero hs two_ne_zero
  rw [h1, Complex.cpow_add _ _ hpi_ne, Complex.cpow_neg_one, h2, Complex.Gamma_add_one (s / 2) hs2_ne]
  field_simp [hpi_ne]

private lemma Gammaℝ_eq_mul_add_two {s : ℂ} (hs : s ≠ 0) :
    Complex.Gammaℝ s = (2 * (Real.pi : ℂ) / s) * Complex.Gammaℝ (s + 2) := by
  have h := Gammaℝ_add_two hs
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [h]; field_simp [hs, hpi_ne]

private lemma Gammaℝ_ne_zero_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    Complex.Gammaℝ s ≠ 0 := by
  rw [Gammaℝ_eq_mul_add_two hs0]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hs0)
    (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))

private lemma analyticAt_Gammaℝ_of_re_gt_neg_two {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    AnalyticAt ℂ Complex.Gammaℝ s := by
  have hopen : IsOpen ({w : ℂ | -2 < w.re} ∩ {w : ℂ | w ≠ 0}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : Complex.Gammaℝ =ᶠ[𝓝 s] fun w => (2 * (Real.pi : ℂ) / w) * Complex.Gammaℝ (w + 2) := by
    filter_upwards [hopen.mem_nhds ⟨hs, hs0⟩] with w ⟨_, hw0⟩
    exact Gammaℝ_eq_mul_add_two hw0
  have han2 : AnalyticAt ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) s :=
    (analyticAt_Gammaℝ (by simp; linarith)).comp (analyticAt_id.add analyticAt_const)
  exact ((analyticAt_const.div analyticAt_id hs0).mul han2).congr hev.symm

private lemma logDeriv_Gammaℝ_eq_add_two_sub {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) :
    deriv Complex.Gammaℝ s / Complex.Gammaℝ s =
      deriv Complex.Gammaℝ (s + 2) / Complex.Gammaℝ (s + 2) - 1 / s := by
  have hopen : IsOpen ({w : ℂ | -2 < w.re} ∩ {w : ℂ | w ≠ 0}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : Complex.Gammaℝ =ᶠ[𝓝 s] fun w => (2 * (Real.pi : ℂ) / w) * Complex.Gammaℝ (w + 2) := by
    filter_upwards [hopen.mem_nhds ⟨hs, hs0⟩] with w ⟨_, hw0⟩
    exact Gammaℝ_eq_mul_add_two hw0
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h1_ne : 2 * (Real.pi : ℂ) / s ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hs0
  have h2_ne : Complex.Gammaℝ (s + 2) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hd1 : HasDerivAt (fun w : ℂ => 2 * (Real.pi : ℂ) / w) (-(2 * (Real.pi : ℂ)) / s ^ 2) s := by
    have h := (hasDerivAt_inv hs0).const_mul (2 * (Real.pi : ℂ))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun w => by ring) |>.congr_deriv ?_
    ring
  have hd2_base : DifferentiableAt ℂ Complex.Gammaℝ (s + 2) :=
    (analyticAt_Gammaℝ (by simp; linarith)).differentiableAt
  have hd2 : HasDerivAt (fun w : ℂ => Complex.Gammaℝ (w + 2)) (deriv Complex.Gammaℝ (s + 2)) s := by
    simpa [Function.comp_def] using hd2_base.hasDerivAt.comp s ((hasDerivAt_id s).add_const (2 : ℂ))
  change logDeriv Complex.Gammaℝ s = _
  have hld : logDeriv Complex.Gammaℝ s =
      logDeriv (fun w : ℂ => (2 * (Real.pi : ℂ) / w) * Complex.Gammaℝ (w + 2)) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld, logDeriv_fun_mul s h1_ne h2_ne hd1.differentiableAt hd2.differentiableAt,
    logDeriv_apply, logDeriv_apply, hd1.deriv, hd2.deriv]
  field_simp [hs0, hpi_ne, h2_ne]
  ring

private lemma gammaFactor_ne_zero_of_re_ge_neg_half {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : -1 / 2 ≤ s.re) (hs0 : s ≠ 0) :
    DirichletCharacter.gammaFactor ψ s ≠ 0 := by
  rcases ψ.even_or_odd with hev | hodd
  · rw [hev.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) hs0
  · rw [hodd.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

private lemma analyticAt_gammaFactor_of_re_ge_neg_half {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : -1 / 2 ≤ s.re) (hs0 : s ≠ 0) :
    AnalyticAt ℂ (DirichletCharacter.gammaFactor ψ) s := by
  rcases ψ.even_or_odd with hev | hodd
  · rw [show DirichletCharacter.gammaFactor ψ = Complex.Gammaℝ from funext hev.gammaFactor_def]
    exact analyticAt_Gammaℝ_of_re_gt_neg_two (by linarith) hs0
  · rw [show DirichletCharacter.gammaFactor ψ = fun w => Complex.Gammaℝ (w + 1) from funext hodd.gammaFactor_def]
    exact (analyticAt_Gammaℝ (by simp; linarith)).comp (analyticAt_id.add analyticAt_const)

private lemma norm_logDeriv_gammaFactor_neg_quarter_le {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : -1 / 4 ≤ s.re) (hs_le : s.re ≤ 1 / 4) (hs0 : s ≠ 0) :
    ‖deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s‖ ≤
      6 + 1 / ‖s‖ + (5 / 2 : ℝ) * Real.log (5 + |s.im|) := by
  rcases ψ.even_or_odd with hev | hodd
  · rw [show DirichletCharacter.gammaFactor ψ = Complex.Gammaℝ from funext hev.gammaFactor_def,
      logDeriv_Gammaℝ_eq_add_two_sub (by linarith) hs0]
    have h2 := norm_logDeriv_Gammaℝ_le_log (s := s + 2) (by simp; linarith)
    have hns : 2 + ‖s + 2‖ ≤ 5 + |s.im| := by
      have hre : |(s + 2).re| ≤ 9 / 4 := by
        simp only [add_re, Complex.re_ofNat]; rw [abs_le]; constructor <;> linarith
      have him : |(s + 2).im| = |s.im| := by simp
      have hnorm := Complex.norm_le_abs_re_add_abs_im (s + 2)
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have htri := norm_sub_le (deriv Complex.Gammaℝ (s + 2) / Complex.Gammaℝ (s + 2)) ((1 : ℂ) / s)
    have hinv : ‖(1 : ℂ) / s‖ = 1 / ‖s‖ := by rw [norm_div, norm_one]
    rw [hinv] at htri
    linarith
  · rw [show DirichletCharacter.gammaFactor ψ = fun w => Complex.Gammaℝ (w + 1) from funext hodd.gammaFactor_def]
    have hd_GR : DifferentiableAt ℂ Complex.Gammaℝ (s + 1) :=
      (analyticAt_Gammaℝ (by simp; linarith)).differentiableAt
    have hcomp : deriv (fun w : ℂ => Complex.Gammaℝ (w + 1)) s = deriv Complex.Gammaℝ (s + 1) := by
      simpa [Function.comp_def] using (hd_GR.hasDerivAt.comp s ((hasDerivAt_id s).add_const (1 : ℂ))).deriv
    rw [hcomp]
    have h1 := norm_logDeriv_Gammaℝ_le_log (s := s + 1) (by simp; linarith)
    have hns : 2 + ‖s + 1‖ ≤ 5 + |s.im| := by
      have hre : |(s + 1).re| ≤ 5 / 4 := by
        simp only [add_re, one_re]; rw [abs_le]; constructor <;> linarith
      have him : |(s + 1).im| = |s.im| := by simp
      have hnorm := Complex.norm_le_abs_re_add_abs_im (s + 1)
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have hinv_nn : 0 ≤ 1 / ‖s‖ := by positivity
    linarith

private lemma completedLFunction_logDeriv_eq_of_re_ge_neg_half {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) {s : ℂ} (hs : -1 / 2 ≤ s.re) (hs0 : s ≠ 0)
    (hL_ne : DirichletCharacter.LFunction ψ s ≠ 0) :
    deriv (DirichletCharacter.completedLFunction ψ) s / DirichletCharacter.completedLFunction ψ s =
      deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s +
        deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s := by
  have hf1 : f ≠ 1 := by
    intro h1; subst h1; exact hψ (Subsingleton.elim _ _)
  have hopen : IsOpen ({w : ℂ | -1 < w.re} ∩ {w : ℂ | w ≠ 0}) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hev : DirichletCharacter.completedLFunction ψ =ᶠ[𝓝 s]
      fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w := by
    filter_upwards [hopen.mem_nhds ⟨show -1 < s.re by linarith, hs0⟩] with w ⟨hw, hw0⟩
    have hw' : -1 < w.re := hw
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inr hf1)
    have hg : DirichletCharacter.gammaFactor ψ w ≠ 0 := by
      rcases ψ.even_or_odd with hev' | hodd'
      · rw [hev'.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) hw0
      · rw [hodd'.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    exact ((eq_div_iff hg).mp h1).symm
  have hd_L : DifferentiableAt ℂ (DirichletCharacter.LFunction ψ) s :=
    DirichletCharacter.differentiable_LFunction hψ s
  have hd_g : DifferentiableAt ℂ (DirichletCharacter.gammaFactor ψ) s :=
    (analyticAt_gammaFactor_of_re_ge_neg_half ψ hs hs0).differentiableAt
  have hg_ne := gammaFactor_ne_zero_of_re_ge_neg_half ψ hs hs0
  change logDeriv (DirichletCharacter.completedLFunction ψ) s = _
  have hld : logDeriv (DirichletCharacter.completedLFunction ψ) s =
      logDeriv (fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld, logDeriv_fun_mul s hL_ne hg_ne hd_L hd_g, logDeriv_apply, logDeriv_apply]

/-- Elementary MVT telescoping bound: `∑' n : ℕ, Λ n / n^(5/4) ≤ 72`. -/
private lemma tsum_vonMangoldt_div_five_quarters_le :
    ∑' n : ℕ, (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) ≤ 72 := by
  have hdom_summ : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ))) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (5 / 4 : ℂ)) (by simp; norm_num)
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      norm_num
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-(9 / 8 : ℝ)) ≤ 8 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - (n : ℝ) ^ (-(1 / 8 : ℝ))) := by
    intro n hn
    set a : ℝ := ((n - 1 : ℕ) : ℝ)
    set b : ℝ := (n : ℝ)
    have ha_pos : 0 < a := by dsimp [a]; exact_mod_cast (show 0 < n - 1 by lia)
    have hab : a < b := by dsimp [a, b]; exact_mod_cast (show n - 1 < n by lia)
    have hba : b - a = 1 := by
      have : n = (n - 1) + 1 := by lia
      have hR : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      dsimp [a, b]; linarith
    let f : ℝ → ℝ := fun t => -8 * t ^ (-(1 / 8 : ℝ))
    have hcont : ContinuousOn f (Set.Icc a b) :=
      (continuousOn_id.rpow_const fun t ht => Or.inl (by dsimp only [id]; linarith [ht.1])).const_mul (-8)
    have hder : ∀ t ∈ Set.Ioo a b, HasDerivAt f (t ^ (-(9 / 8 : ℝ))) t := fun t ht => by
      have ht_pos : 0 < t := lt_trans ha_pos ht.1
      have h1 : HasDerivAt (fun u : ℝ => u ^ (-(1 / 8 : ℝ))) (-(1 / 8 : ℝ) * t ^ (-(1 / 8 : ℝ) - 1)) t := by
        simpa using (hasDerivAt_id t).rpow_const (p := -(1 / 8 : ℝ)) (Or.inl ht_pos.ne')
      refine (h1.const_mul (-8)).congr_deriv ?_
      have hexp : -(1 / 8 : ℝ) - 1 = -(9 / 8 : ℝ) := by norm_num
      rw [hexp]; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (-(9 / 8 : ℝ))) hab hcont hder
    have hfb : (f b - f a) / (b - a) = 8 * (a ^ (-(1 / 8 : ℝ)) - b ^ (-(1 / 8 : ℝ))) := by
      rw [hba, div_one]; dsimp [f]; ring
    rw [hfb] at hslope
    rw [← hslope]
    exact Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc.1) hc.2.le (by norm_num)
  refine hdom_summ.tsum_le_of_sum_range_le fun N => ?_
  have hterm : ∀ n : ℕ, 1 ≤ n →
      (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) ≤ 8 * (n : ℝ) ^ (-(9 / 8 : ℝ)) := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) ^ (1 / 8 : ℝ) by positivity)
      rw [Real.log_rpow hn_pos] at h1; linarith
    have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans hlog
    calc (Λ n : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)
        ≤ (8 * (n : ℝ) ^ (1 / 8 : ℝ)) / (n : ℝ) ^ (5 / 4 : ℝ) :=
          div_le_div_of_nonneg_right hΛ (by positivity)
      _ = 8 * ((n : ℝ) ^ (1 / 8 : ℝ) / (n : ℝ) ^ (5 / 4 : ℝ)) := by ring
      _ = 8 * (n : ℝ) ^ (-(9 / 8 : ℝ)) := by
          rw [← Real.rpow_sub hn_pos, show (1 / 8 : ℝ) - 5 / 4 = -(9 / 8 : ℝ) by norm_num]
  by_cases hN2 : N ≤ 2
  · have hsub : Finset.range N ⊆ {0, 1} := by
      intro n hn; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hn ⊢; lia
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ))) hsub
      fun n _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have h01 : ∑ n ∈ ({0, 1} : Finset ℕ), (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) = 0 := by
      simp [ArithmeticFunction.vonMangoldt_apply_one]
    linarith
  · push Not at hN2
    let M : ℕ := N - 2
    have hN_eq : N = 2 + M := by lia
    have hsplit : ∑ n ∈ Finset.range N, (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) =
        ∑ k ∈ Finset.range M, (Λ (k + 2) : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) := by
      rw [hN_eq, Finset.sum_range_add]
      have h01 : ∑ x ∈ Finset.range 2, (Λ x : ℝ) / ((x : ℝ) ^ (5 / 4 : ℝ)) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [ArithmeticFunction.vonMangoldt_apply_one]
      rw [h01, zero_add]
      refine Finset.sum_congr rfl fun k _ => by ring_nf
    rw [hsplit]
    have htel : ∑ k ∈ Finset.range M,
          (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) ≤ 1 := by
      have h := Finset.sum_range_sub' (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) M
      simp only [zero_add, Nat.cast_one, Real.one_rpow] at h
      have hnn : 0 ≤ ((M + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
      have heq : ∑ k ∈ Finset.range M,
            (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) =
          ∑ k ∈ Finset.range M,
            (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - (((k + 1) + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) :=
        Finset.sum_congr rfl fun k _ => by ring_nf
      rw [heq, h]; linarith
    calc ∑ k ∈ Finset.range M, (Λ (k + 2) : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ))
        ≤ ∑ k ∈ Finset.range M, 8 * (((k + 2 : ℕ) : ℝ) ^ (-(9 / 8 : ℝ))) :=
          Finset.sum_le_sum fun k _ => hterm (k + 2) (by lia)
      _ ≤ ∑ k ∈ Finset.range M, 64 * (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h := hstep (k + 2) (by lia)
          have hk1 : k + 2 - 1 = k + 1 := by lia
          rw [hk1] at h
          linarith
      _ = 64 * ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) - ((k + 2 : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) := by
          rw [Finset.mul_sum]
      _ ≤ 64 * 1 := mul_le_mul_of_nonneg_left htel (by norm_num)
      _ ≤ 72 := by norm_num

/-- Uniform bound on `‖L'/L(s, χ)‖ ≤ 72` for `5 / 4 ≤ s.re`. -/
theorem norm_logDeriv_LFunction_five_quarters_le {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) {s : ℂ} (hs : 5 / 4 ≤ s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤ 72 := by
  have hs1 : 1 < s.re := by linarith
  have hL := LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ hs1
  rw [← norm_neg, ← hL]
  unfold LSeries
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term (↗χ * ↗Λ) s n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1).norm
  have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ))) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (5 / 4 : ℂ)) (by simp; norm_num)
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      norm_num
  have hpt : ∀ n : ℕ, ‖LSeries.term (↗χ * ↗Λ) s n‖ ≤ (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hn_pos]
      have h1 := mul_le_of_le_one_left (ArithmeticFunction.vonMangoldt_nonneg (n := n)) (χ.norm_le_one n)
      have h2 := Real.rpow_le_rpow_of_exponent_le hn1 hs
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
        (div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) h2)
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hpt hsum_dom).trans tsum_vonMangoldt_div_five_quarters_le)

/-- Uniform bound on `‖ζ'/ζ(s)‖ ≤ 72` for `5 / 4 ≤ s.re`. -/
theorem norm_logDeriv_zeta_five_quarters_le {s : ℂ} (hs : 5 / 4 ≤ s.re) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ 72 := by
  have hs1 : 1 < s.re := by linarith
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1
  rw [← norm_neg, ← neg_div, ← hL]
  unfold LSeries
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term (↗Λ) s n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs1).norm
  have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ))) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (5 / 4 : ℂ)) (by simp; norm_num)
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      norm_num
  have hpt : ∀ n : ℕ, ‖LSeries.term (↗Λ) s n‖ ≤ (Λ n : ℝ) / ((n : ℝ) ^ (5 / 4 : ℝ)) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hn_pos]
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hn1 hs)
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hpt hsum_dom).trans tsum_vonMangoldt_div_five_quarters_le)

/-- Sharp bound on `Re(s) = -1/4` for primitive `L'/L(-1/4 + iy, ψ)` via the functional equation! -/
theorem norm_logDeriv_LFunction_neg_quarter_le {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine) (y : ℝ) :
    DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I) ≠ 0 ∧
    ‖deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      Real.log (f : ℝ) + 90 + 5 * Real.log (5 + |y|) := by
  set s : ℂ := (-1 / 4 : ℂ) + (y : ℂ) * I
  have hs_re : s.re = -1 / 4 := by simp [s]
  have hs_im : s.im = y := by simp [s]
  have hs_ne0 : s ≠ 0 := fun h0 => by have := congrArg Complex.re h0; rw [hs_re] at this; norm_num at this
  have hcomp_ne : DirichletCharacter.completedLFunction ψ s ≠ 0 := fun h0 => by
    have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s).mp h0).1
    linarith
  have hf1 : f ≠ 1 := fun h1 => hψ (by subst h1; exact Subsingleton.elim _ _)
  have hg_ne : DirichletCharacter.gammaFactor ψ s ≠ 0 :=
    gammaFactor_ne_zero_of_re_ge_neg_half ψ (by linarith) hs_ne0
  have hL_ne : DirichletCharacter.LFunction ψ s ≠ 0 := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hf1)]
    exact div_ne_zero hcomp_ne hg_ne
  refine ⟨hL_ne, ?_⟩
  have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hcomp_ne
  have hld_s := completedLFunction_logDeriv_eq_of_re_ge_neg_half ψ hψ (by linarith) hs_ne0 hL_ne
  have h1s_re : (1 - s).re = 5 / 4 := by simp [s]; norm_num
  have h1s_im : (1 - s).im = -y := by simp [s]
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hL_1s_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) (by linarith)
  have hld_1s := completedLFunction_logDeriv_eq_right' ψ⁻¹ hψinv (by linarith) hL_1s_ne
  have hsolve : deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s =
      -((Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s) +
        deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s) +
        deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s) := by
    linear_combination -hfe - hld_s - hld_1s
  rw [hsolve, norm_neg]
  have h1 := norm_logDeriv_LFunction_five_quarters_le ψ⁻¹ (s := 1 - s) (by linarith)
  have h2 := norm_logDeriv_gammaFactor_le_log ψ⁻¹ (s := 1 - s) (by linarith)
  have hns_1s : 2 + ‖1 - s‖ ≤ 5 + |y| := by
    have hnorm := Complex.norm_le_abs_re_add_abs_im (1 - s)
    rw [h1s_re, h1s_im, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)] at hnorm
    linarith
  have hlog2 := Real.log_le_log (by positivity) hns_1s
  have h3 := norm_logDeriv_gammaFactor_neg_quarter_le ψ (s := s) (by linarith) (by linarith) hs_ne0
  rw [hs_im] at h3
  have hs_norm_ge : 1 / 4 ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s
    rw [hs_re, abs_of_neg (by norm_num : (-1 / 4 : ℝ) < 0)] at this; linarith
  have hinv_s : 1 / ‖s‖ ≤ 4 := by
    rw [div_le_iff₀ (norm_pos_iff.mpr hs_ne0)]; linarith
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  have hnorm_logf : ‖(Real.log (f : ℝ) : ℂ)‖ = Real.log (f : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn]
  have ht1 := norm_add_le
    ((Real.log (f : ℝ) : ℂ) +
      deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s) +
      deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
    (deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s)
  have ht2 := norm_add_le
    ((Real.log (f : ℝ) : ℂ) +
      deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s))
    (deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - s) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - s))
  have ht3 := norm_add_le (Real.log (f : ℝ) : ℂ)
    (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - s) / DirichletCharacter.LFunction ψ⁻¹ (1 - s))
  linarith

private lemma xiZeta_eq_mul_riemannZeta_of_ne_zero {s : ℂ} (hs : -2 < s.re) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xiZeta s = s * (s - 1) * Complex.Gammaℝ s * riemannZeta s := by
  have hG_ne : Complex.Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_gt_neg_two hs hs0
  have h1 := xiZeta_eq_mul_completed s hs0 hs1
  have h2 := riemannZeta_def_of_ne_zero hs0
  rw [h1, h2]
  field_simp [hG_ne]

/-- Sharp bound on `Re(s) = -1/4` for `ζ'/ζ(-1/4 + iy)` via the functional equation! -/
theorem norm_logDeriv_zeta_neg_quarter_le (hRH : CitedPremises.RiemannZetaZerosOnLine) (y : ℝ) :
    riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) ≠ 0 ∧
    ‖deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
        riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      100 + 5 * Real.log (5 + |y|) := by
  set s : ℂ := (-1 / 4 : ℂ) + (y : ℂ) * I
  have hs_re : s.re = -1 / 4 := by simp [s]
  have hs_im : s.im = y := by simp [s]
  have hs_ne0 : s ≠ 0 := fun h0 => by have := congrArg Complex.re h0; rw [hs_re] at this; norm_num at this
  have hs_ne1 : s ≠ 1 := fun h1 => by have := congrArg Complex.re h1; rw [hs_re] at this; norm_num at this
  have hxi_ne : xiZeta s ≠ 0 := fun h0 => by
    have := ((xiZeta_eq_zero_iff_crit hRH s).mp h0).1; linarith
  have hG_ne : Complex.Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_gt_neg_two (by linarith) hs_ne0
  have hZ_ne : riemannZeta s ≠ 0 := by
    intro h0
    have h1 := xiZeta_eq_mul_riemannZeta_of_ne_zero (by linarith) hs_ne0 hs_ne1
    rw [h0, mul_zero] at h1
    exact hxi_ne h1
  refine ⟨hZ_ne, ?_⟩
  have hfe := xiZeta_neg_logDeriv_eq_one_sub hxi_ne
  have hld_s : deriv xiZeta s / xiZeta s =
      1 / s + 1 / (s - 1) + deriv Complex.Gammaℝ s / Complex.Gammaℝ s +
        deriv riemannZeta s / riemannZeta s := by
    have hopen : IsOpen (({w : ℂ | -2 < w.re} ∩ {w : ℂ | w ≠ 0}) ∩ {w : ℂ | w ≠ 1}) :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).inter isOpen_ne
    have hev : xiZeta =ᶠ[𝓝 s] fun w : ℂ => ((w * (w - 1)) * Complex.Gammaℝ w) * riemannZeta w := by
      filter_upwards [hopen.mem_nhds ⟨⟨show -2 < s.re by linarith, hs_ne0⟩, hs_ne1⟩] with w ⟨⟨hw, hw0⟩, hw1⟩
      simpa [mul_assoc] using xiZeta_eq_mul_riemannZeta_of_ne_zero hw hw0 hw1
    have hd_G : DifferentiableAt ℂ Complex.Gammaℝ s :=
      (analyticAt_Gammaℝ_of_re_gt_neg_two (by linarith) hs_ne0).differentiableAt
    have hd_Z : DifferentiableAt ℂ riemannZeta s := (analyticOn_riemannZeta s hs_ne1).differentiableAt
    have hd_id : DifferentiableAt ℂ (fun w : ℂ => w) s := differentiableAt_id
    have hd_sub : DifferentiableAt ℂ (fun w : ℂ => w - 1) s := differentiableAt_id.sub_const (1 : ℂ)
    have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    change logDeriv xiZeta s = _
    have h1 : logDeriv xiZeta s =
        logDeriv (fun w : ℂ => ((w * (w - 1)) * Complex.Gammaℝ w) * riemannZeta w) s := by
      simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    rw [h1,
      logDeriv_fun_mul (f := fun w : ℂ => (w * (w - 1)) * Complex.Gammaℝ w) (g := riemannZeta)
        s (mul_ne_zero (mul_ne_zero hs_ne0 hs1_ne) hG_ne) hZ_ne ((hd_id.mul hd_sub).mul hd_G) hd_Z,
      logDeriv_fun_mul (f := fun w : ℂ => w * (w - 1)) (g := Complex.Gammaℝ)
        s (mul_ne_zero hs_ne0 hs1_ne) hG_ne (hd_id.mul hd_sub) hd_G,
      logDeriv_fun_mul (f := fun w : ℂ => w) (g := fun w : ℂ => w - 1)
        s hs_ne0 hs1_ne hd_id hd_sub]
    have hld_id : logDeriv (fun w : ℂ => w) s = 1 / s := by simp [logDeriv_apply]
    have hld_sub : logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'']
    rw [hld_id, hld_sub, logDeriv_apply, logDeriv_apply]
  have h1s_re : (1 - s).re = 5 / 4 := by simp [s]; norm_num
  have h1s_im : (1 - s).im = -y := by simp [s]
  have h1s_ne1 : 1 - s ≠ 1 := fun h => by have := congrArg Complex.re h; rw [h1s_re] at this; norm_num at this
  have hZ_1s_ne : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
  have hld_1s := xiZeta_logDeriv_eq_right (s := 1 - s) (by linarith) h1s_ne1 hZ_1s_ne
  have hsolve : deriv riemannZeta s / riemannZeta s =
      -(deriv riemannZeta (1 - s) / riemannZeta (1 - s) +
        deriv Complex.Gammaℝ (1 - s) / Complex.Gammaℝ (1 - s) +
        deriv Complex.Gammaℝ s / Complex.Gammaℝ s +
        (1 / s + 1 / (s - 1) + 1 / (1 - s) + 1 / ((1 - s) - 1))) := by
    linear_combination -hfe - hld_s - hld_1s
  rw [hsolve, norm_neg]
  have h1 := norm_logDeriv_zeta_five_quarters_le (s := 1 - s) (by linarith)
  have h2 := norm_logDeriv_Gammaℝ_le_log (s := 1 - s) (by linarith)
  have hns_1s : 2 + ‖1 - s‖ ≤ 5 + |y| := by
    have hnorm := Complex.norm_le_abs_re_add_abs_im (1 - s)
    rw [h1s_re, h1s_im, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)] at hnorm
    linarith
  have hlog2 := Real.log_le_log (by positivity) hns_1s
  have h3 : ‖deriv Complex.Gammaℝ s / Complex.Gammaℝ s‖ ≤ 10 + (5 / 2 : ℝ) * Real.log (5 + |y|) := by
    rw [logDeriv_Gammaℝ_eq_add_two_sub (by linarith) hs_ne0]
    have hG2 := norm_logDeriv_Gammaℝ_le_log (s := s + 2) (by simp [s]; norm_num)
    have hns2 : 2 + ‖s + 2‖ ≤ 5 + |y| := by
      have hnorm := Complex.norm_le_abs_re_add_abs_im (s + 2)
      have hr : |(s + 2).re| = 7 / 4 := by simp [s]; norm_num
      have hi : |(s + 2).im| = |y| := by simp [s]
      linarith
    have hlogG := Real.log_le_log (by positivity) hns2
    have hns : 1 / 4 ≤ ‖s‖ := by
      have := Complex.abs_re_le_norm s; rw [hs_re] at this; norm_num at this; linarith
    have hinv : ‖(1 : ℂ) / s‖ ≤ 4 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hs_ne0)]; linarith
    have htri := norm_sub_le (deriv Complex.Gammaℝ (s + 2) / Complex.Gammaℝ (s + 2)) (1 / s)
    linarith
  have hpoles_zero : (1 : ℂ) / s + 1 / (s - 1) + 1 / (1 - s) + 1 / ((1 - s) - 1) = 0 := by
    have h1 : (1 - s) - 1 = -s := by ring
    have h2 : 1 - s = -(s - 1) := by ring
    rw [h1, h2, div_neg, div_neg]; ring
  rw [hpoles_zero, add_zero]
  have ht1 := norm_add_le
    (deriv riemannZeta (1 - s) / riemannZeta (1 - s) + deriv Complex.Gammaℝ (1 - s) / Complex.Gammaℝ (1 - s))
    (deriv Complex.Gammaℝ s / Complex.Gammaℝ s)
  have ht2 := norm_add_le
    (deriv riemannZeta (1 - s) / riemannZeta (1 - s))
    (deriv Complex.Gammaℝ (1 - s) / Complex.Gammaℝ (1 - s))
  linarith

private lemma integral_rpow_neg_three_halves_Icc_le_two {T : ℝ} (hT : 1 ≤ T) :
    ∫ y : ℝ in (1 : ℝ)..T, y ^ (-(3 / 2 : ℝ)) ≤ 2 := by
  have hder : ∀ y ∈ Set.uIcc (1 : ℝ) T,
      HasDerivAt (fun t : ℝ => -2 * t ^ (-(1 / 2 : ℝ))) (y ^ (-(3 / 2 : ℝ))) y := fun y hy => by
    rw [Set.uIcc_of_le hT] at hy
    have hy_pos : 0 < y := by linarith [hy.1]
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * y ^ (-(1 / 2 : ℝ) - 1)) y := by
      simpa using (hasDerivAt_id y).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hy_pos.ne')
    refine (h1.const_mul (-2)).congr_deriv ?_
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  have hcont : ContinuousOn (fun y : ℝ => y ^ (-(3 / 2 : ℝ))) (Set.uIcc 1 T) :=
    continuousOn_id.rpow_const fun y hy => Or.inl (by
      rw [Set.uIcc_of_le hT] at hy; dsimp only [id]; linarith [hy.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  simp only [Real.one_rpow]
  have hnn : 0 ≤ T ^ (-(1 / 2 : ℝ)) := by positivity
  linarith

/-- Elementary log-integral bound on `1 / (1 + y^2)`:
`∫ y in -T..T, Real.log (5 + |y|) / (1 + y ^ 2) ≤ 20`. -/
private lemma integral_log_add_five_div_one_add_sq_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ y : ℝ in -T..T, Real.log (5 + |y|) / (1 + y ^ 2) ≤ 20 := by
  have hlog_pt : ∀ y : ℝ, Real.log (5 + |y|) ≤ 2 + 2 * Real.sqrt |y| := fun y => by
    have h5 : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (25 / 4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      linarith
    have h1 : 5 + |y| ≤ 5 * (1 + |y|) := by linarith [abs_nonneg y]
    have h2 : Real.log (5 + |y|) ≤ Real.log 5 + Real.log (1 + |y|) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) h1
    have h3 : Real.log (1 + |y|) ≤ 2 * Real.sqrt |y| := by
      have hsq_pos : 0 < Real.sqrt (1 + |y|) := Real.sqrt_pos.mpr (by positivity)
      have hsq : Real.log (1 + |y|) = 2 * Real.log (Real.sqrt (1 + |y|)) := by
        rw [Real.log_sqrt (by positivity)]; ring
      have hle1 := Real.log_le_sub_one_of_pos hsq_pos
      have hle2 : Real.sqrt (1 + |y|) ≤ 1 + Real.sqrt |y| := by
        have hsq_le : Real.sqrt (1 + |y|) ^ 2 ≤ (1 + Real.sqrt |y|) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          nlinarith [Real.sq_sqrt (abs_nonneg y), Real.sqrt_nonneg |y|]
        exact le_of_sq_le_sq hsq_le (by positivity)
      linarith
    linarith
  have hden_ne : ∀ y : ℝ, (1 : ℝ) + y ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => (1 : ℝ) + y ^ 2) := continuous_const.add (continuous_pow 2)
  have hcont_lhs : Continuous (fun y : ℝ => Real.log (5 + |y|) / (1 + y ^ 2)) :=
    (Continuous.log (f := fun y : ℝ => 5 + |y|) (continuous_const.add continuous_abs)
      (fun y => by positivity)).div hcont_den hden_ne
  have hcont_rhs : Continuous (fun y : ℝ => (2 + 2 * Real.sqrt |y|) / (1 + y ^ 2)) :=
    (continuous_const.add (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs))).div
      hcont_den hden_ne
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
    (hcont_lhs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) fun y _ =>
      div_le_div_of_nonneg_right (hlog_pt y) (by positivity)
  have hcont1 : Continuous (fun y : ℝ => (2 : ℝ) / (1 + y ^ 2)) := continuous_const.div hcont_den hden_ne
  have hcont2 : Continuous (fun y : ℝ => 2 * Real.sqrt |y| / (1 + y ^ 2)) :=
    (continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)).div hcont_den hden_ne
  have hsplit_add : ∫ y : ℝ in -T..T, (2 + 2 * Real.sqrt |y|) / (1 + y ^ 2) =
      (∫ y : ℝ in -T..T, (2 : ℝ) / (1 + y ^ 2)) + ∫ y : ℝ in -T..T, 2 * Real.sqrt |y| / (1 + y ^ 2) := by
    rw [← intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun y _ => by ring
  have hint1 : ∫ y : ℝ in -T..T, (2 : ℝ) / (1 + y ^ 2) ≤ 2 * Real.pi := by
    have h := integral_inv_sq_add_le_pi_div (R := 1) (by norm_num) 0 T
    simp only [one_pow, sub_zero, div_one] at h
    have hmul : ∫ y : ℝ in -T..T, (2 : ℝ) / (1 + y ^ 2) = 2 * ∫ y : ℝ in -T..T, 1 / (1 + y ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => by ring
    linarith
  have hint2 : ∫ y : ℝ in -T..T, 2 * Real.sqrt |y| / (1 + y ^ 2) ≤ 12 := by
    have hpos_int : ∫ y : ℝ in (0 : ℝ)..T, Real.sqrt y / (1 + y ^ 2) ≤ 3 := by
      have hcont_p : Continuous (fun y : ℝ => Real.sqrt y / (1 + y ^ 2)) :=
        Real.continuous_sqrt.div hcont_den hden_ne
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_p.intervalIntegrable 0 1) (hcont_p.intervalIntegrable 1 T)]
      have h01 : ∫ y : ℝ in (0 : ℝ)..1, Real.sqrt y / (1 + y ^ 2) ≤ 1 := by
        have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
          (hcont_p.intervalIntegrable 0 1) intervalIntegrable_const fun y hy => by
            have hsq : Real.sqrt y ≤ 1 := Real.sqrt_le_one.mpr hy.2
            exact (div_le_one (by positivity : 0 < 1 + y ^ 2)).mpr (by nlinarith [sq_nonneg y])
        simpa using h
      have h1T : ∫ y : ℝ in (1 : ℝ)..T, Real.sqrt y / (1 + y ^ 2) ≤ 2 := by
        have hrp := integral_rpow_neg_three_halves_Icc_le_two hT
        have hcont_r : ContinuousOn (fun y : ℝ => y ^ (-(3 / 2 : ℝ))) (Set.uIcc 1 T) :=
          continuousOn_id.rpow_const fun y hy => Or.inl (by
            rw [Set.uIcc_of_le hT] at hy; dsimp only [id]; linarith [hy.1])
        have h := intervalIntegral.integral_mono_on (μ := volume) hT
          (hcont_p.intervalIntegrable 1 T) hcont_r.intervalIntegrable fun y hy => by
            have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
            have hrw : Real.sqrt y / y ^ 2 = y ^ (-(3 / 2 : ℝ)) := by
              rw [Real.sqrt_eq_rpow, show y ^ 2 = y ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hy_pos]
              congr 1; norm_num
            rw [← hrw]
            exact div_le_div_of_nonneg_left (Real.sqrt_nonneg y) (by positivity) (by linarith)
        linarith
      linarith
    have hsplit_sym : ∫ y : ℝ in -T..T, 2 * Real.sqrt |y| / (1 + y ^ 2) =
        (∫ y : ℝ in -T..(0 : ℝ), 2 * Real.sqrt |y| / (1 + y ^ 2)) +
        ∫ y : ℝ in (0 : ℝ)..T, 2 * Real.sqrt |y| / (1 + y ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont2.intervalIntegrable (-T) 0) (hcont2.intervalIntegrable 0 T)).symm
    have hneg_eq : ∫ y : ℝ in -T..(0 : ℝ), 2 * Real.sqrt |y| / (1 + y ^ 2) =
        ∫ y : ℝ in (0 : ℝ)..T, 2 * Real.sqrt |y| / (1 + y ^ 2) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
        (fun y : ℝ => 2 * Real.sqrt |y| / (1 + y ^ 2))
      simpa [abs_neg, neg_sq] using h.symm
    have hpos_eq : ∫ y : ℝ in (0 : ℝ)..T, 2 * Real.sqrt |y| / (1 + y ^ 2) =
        2 * ∫ y : ℝ in (0 : ℝ)..T, Real.sqrt y / (1 + y ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      rw [abs_of_nonneg hy.1]; ring
    rw [hsplit_sym, hneg_eq, hpos_eq]; linarith
  have hpi : Real.pi < 4 := Real.pi_lt_four
  linarith

/-- Left vertical edge bound on `Re(s) = -1/4` for primitive `ψ ≠ 1` with `ordQuadWeight`. -/
private lemma left_edge_bound_ordQuad_LFunction {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {x T' : ℝ} (hx : 0 < x) (hT' : 1 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
        (-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      (Real.log (f : ℝ) + 70) * x ^ (-(1 / 4 : ℝ)) := by
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  have hpt : ∀ y ∈ Set.Icc (-T') T',
      ‖(-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        x ^ (-(1 / 4 : ℝ)) *
          ((Real.log (f : ℝ) + 90) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := fun y _ => by
    rw [norm_mul, norm_neg, norm_ordQuadWeight hx]
    have hre : ((-1 / 4 : ℂ) + (y : ℂ) * I).re = -(1 / 4 : ℝ) := by simp; norm_num
    have him : ((-1 / 4 : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [hre]
    have hld := (norm_logDeriv_LFunction_neg_quarter_le ψ hprim hψ hPrimLine y).2
    have hm := norm_ordMellinQuad_le_of_re_ge (s := (-1 / 4 : ℂ) + (y : ℂ) * I) (by simp)
    rw [him] at hm
    have hmul := mul_le_mul hld hm (norm_nonneg _)
      (by have : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
          have : 0 ≤ Real.log (5 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
          linarith)
    calc ‖deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          (‖ordMellinQuad ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ * x ^ (-(1 / 4 : ℝ)))
        = (‖deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          ‖ordMellinQuad ((-1 / 4 : ℂ) + (y : ℂ) * I)‖) * x ^ (-(1 / 4 : ℝ)) := by ring
      _ ≤ ((Real.log (f : ℝ) + 90 + 5 * Real.log (5 + |y|)) * (1 / (1 + y ^ 2))) * x ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = x ^ (-(1 / 4 : ℝ)) *
          ((Real.log (f : ℝ) + 90) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := by ring
  have hden_ne : ∀ y : ℝ, (1 : ℝ) + y ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => (1 : ℝ) + y ^ 2) := continuous_const.add (continuous_pow 2)
  have hcont_rhs1 : Continuous (fun y : ℝ => (Real.log (f : ℝ) + 90) / (1 + y ^ 2)) :=
    continuous_const.div hcont_den hden_ne
  have hcont_rhs2 : Continuous (fun y : ℝ => 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) :=
    continuous_const.mul ((Continuous.log (f := fun y : ℝ => 5 + |y|)
      (continuous_const.add continuous_abs) (fun y => by positivity)).div hcont_den hden_ne)
  have hcont_lhs : Continuous (fun y : ℝ =>
      (-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)) := by
    have hs : Continuous (fun y : ℝ => (-1 / 4 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hL : Continuous (fun y : ℝ => DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      (DirichletCharacter.differentiable_LFunction hψ).continuous.comp hs
    have hdL : Continuous (fun y : ℝ => deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      ((DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn.comp_continuous
        hs (fun _ => Set.mem_univ _)
    have hw : Continuous (fun y : ℝ => ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (differentiableAt_ordQuadWeight hx (by simp; norm_num)).continuousAt.comp hs.continuousAt
    exact ((hdL.div hL fun y => (norm_logDeriv_LFunction_neg_quarter_le ψ hprim hψ hPrimLine y).1).neg).mul hw
  have hint_le : ‖∫ y : ℝ in -T'..T',
      (-(deriv (DirichletCharacter.LFunction ψ) ((-1 / 4 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y : ℝ in -T'..T', x ^ (-(1 / 4 : ℝ)) *
        ((Real.log (f : ℝ) + 90) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : -T' ≤ T')).trans ?_
    exact intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T' ≤ T')
      (hcont_lhs.norm.intervalIntegrable _ _)
      ((continuous_const.mul (hcont_rhs1.add hcont_rhs2)).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcont_rhs1.intervalIntegrable _ _) (hcont_rhs2.intervalIntegrable _ _)] at hint_le
  have h1 : ∫ y : ℝ in -T'..T', (Real.log (f : ℝ) + 90) / (1 + y ^ 2) ≤ (Real.log (f : ℝ) + 90) * Real.pi := by
    have h := integral_inv_sq_add_le_pi_div (R := 1) (by norm_num) 0 T'
    simp only [one_pow, sub_zero, div_one] at h
    have heq : ∫ y : ℝ in -T'..T', (Real.log (f : ℝ) + 90) / (1 + y ^ 2) =
        (Real.log (f : ℝ) + 90) * ∫ y : ℝ in -T'..T', 1 / (1 + y ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => by ring
    rw [heq]
    have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
    exact mul_le_mul_of_nonneg_left h (by linarith)
  have h2 : ∫ y : ℝ in -T'..T', 5 * (Real.log (5 + |y|) / (1 + y ^ 2)) ≤ 100 := by
    rw [intervalIntegral.integral_const_mul]
    linarith [integral_log_add_five_div_one_add_sq_le hT']
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have h100_div : (100 : ℝ) / (2 * Real.pi) ≤ 20 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in -T'..T', _‖
      ≤ (1 / (2 * Real.pi)) * (x ^ (-(1 / 4 : ℝ)) * ((Real.log (f : ℝ) + 90) * Real.pi + 100)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)
    _ = ((Real.log (f : ℝ) + 90) / 2 + 100 / (2 * Real.pi)) * x ^ (-(1 / 4 : ℝ)) := by
        field_simp [Real.pi_pos.ne']
    _ ≤ (Real.log (f : ℝ) + 70) * x ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Left vertical edge bound on `Re(s) = -1/4` for `riemannZeta` with `ordQuadWeight`. -/
private lemma left_edge_bound_ordQuad_zeta
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x T' : ℝ} (hx : 0 < x) (hT' : 1 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
        (-(deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      70 * x ^ (-(1 / 4 : ℝ)) := by
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  have hpt : ∀ y ∈ Set.Icc (-T') T',
      ‖(-(deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        x ^ (-(1 / 4 : ℝ)) *
          ((100 : ℝ) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := fun y _ => by
    rw [norm_mul, norm_neg, norm_ordQuadWeight hx]
    have hre : ((-1 / 4 : ℂ) + (y : ℂ) * I).re = -(1 / 4 : ℝ) := by simp; norm_num
    have him : ((-1 / 4 : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [hre]
    have hld := (norm_logDeriv_zeta_neg_quarter_le hRH y).2
    have hm := norm_ordMellinQuad_le_of_re_ge (s := (-1 / 4 : ℂ) + (y : ℂ) * I) (by simp)
    rw [him] at hm
    have hmul := mul_le_mul hld hm (norm_nonneg _)
      (by have : 0 ≤ Real.log (5 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y]); linarith)
    calc ‖deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          (‖ordMellinQuad ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ * x ^ (-(1 / 4 : ℝ)))
        = (‖deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          ‖ordMellinQuad ((-1 / 4 : ℂ) + (y : ℂ) * I)‖) * x ^ (-(1 / 4 : ℝ)) := by ring
      _ ≤ ((100 + 5 * Real.log (5 + |y|)) * (1 / (1 + y ^ 2))) * x ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = x ^ (-(1 / 4 : ℝ)) *
          ((100 : ℝ) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := by ring
  have hden_ne : ∀ y : ℝ, (1 : ℝ) + y ^ 2 ≠ 0 := fun y => ne_of_gt (by positivity)
  have hcont_den : Continuous (fun y : ℝ => (1 : ℝ) + y ^ 2) := continuous_const.add (continuous_pow 2)
  have hcont_rhs1 : Continuous (fun y : ℝ => (100 : ℝ) / (1 + y ^ 2)) :=
    continuous_const.div hcont_den hden_ne
  have hcont_rhs2 : Continuous (fun y : ℝ => 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) :=
    continuous_const.mul ((Continuous.log (f := fun y : ℝ => 5 + |y|)
      (continuous_const.add continuous_abs) (fun y => by positivity)).div hcont_den hden_ne)
  have hcont_lhs : Continuous (fun y : ℝ =>
      (-(deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
          riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)) := by
    have hs : Continuous (fun y : ℝ => (-1 / 4 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hZ : Continuous (fun y : ℝ => riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (analyticOn_riemannZeta _ (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this)).continuousAt.comp
          hs.continuousAt
    have hdZ : Continuous (fun y : ℝ => deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (analyticOn_riemannZeta _ (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this)).deriv.continuousAt.comp
          hs.continuousAt
    have hw : Continuous (fun y : ℝ => ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (differentiableAt_ordQuadWeight hx (by simp; norm_num)).continuousAt.comp hs.continuousAt
    exact ((hdZ.div hZ fun y => (norm_logDeriv_zeta_neg_quarter_le hRH y).1).neg).mul hw
  have hint_le : ‖∫ y : ℝ in -T'..T',
      (-(deriv riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I) /
          riemannZeta ((-1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordQuadWeight x ((-1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y : ℝ in -T'..T', x ^ (-(1 / 4 : ℝ)) *
        ((100 : ℝ) / (1 + y ^ 2) + 5 * (Real.log (5 + |y|) / (1 + y ^ 2))) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : -T' ≤ T')).trans ?_
    exact intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T' ≤ T')
      (hcont_lhs.norm.intervalIntegrable _ _)
      ((continuous_const.mul (hcont_rhs1.add hcont_rhs2)).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcont_rhs1.intervalIntegrable _ _) (hcont_rhs2.intervalIntegrable _ _)] at hint_le
  have h1 : ∫ y : ℝ in -T'..T', (100 : ℝ) / (1 + y ^ 2) ≤ 100 * Real.pi := by
    have h := integral_inv_sq_add_le_pi_div (R := 1) (by norm_num) 0 T'
    simp only [one_pow, sub_zero, div_one] at h
    have heq : ∫ y : ℝ in -T'..T', (100 : ℝ) / (1 + y ^ 2) = 100 * ∫ y : ℝ in -T'..T', 1 / (1 + y ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => by ring
    linarith
  have h2 : ∫ y : ℝ in -T'..T', 5 * (Real.log (5 + |y|) / (1 + y ^ 2)) ≤ 100 := by
    rw [intervalIntegral.integral_const_mul]
    linarith [integral_log_add_five_div_one_add_sq_le hT']
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have h100_div : (100 : ℝ) / (2 * Real.pi) ≤ 20 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in -T'..T', _‖
      ≤ (1 / (2 * Real.pi)) * (x ^ (-(1 / 4 : ℝ)) * (100 * Real.pi + 100)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)
    _ = (50 + 100 / (2 * Real.pi)) * x ^ (-(1 / 4 : ℝ)) := by field_simp [Real.pi_pos.ne']; ring
    _ ≤ 70 * x ^ (-(1 / 4 : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Horizontal strip bound on `xr ∈ [-1/4, 3/2]` at `yr = ±T'` for primitive `L(·, ψ)` using
`exists_good_shift_height_LFunction` + reflection `logDeriv_LFunction_inv_eq_conj`. -/
private lemma horizontal_LFunction_neg_quarter_bound {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {M : ℕ} (hM : 2 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
  have hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    fun s hs0 hs1 hz => hPrimLine f ψ hprim s hs0 hs1 hz
  obtain ⟨T', hT1, hT2, hhor⟩ := exists_good_shift_height_LFunction ψ hψ hLine (T := (M : ℝ)) (by exact_mod_cast hM)
  refine ⟨T', hT1, hT2, fun xr yr hxr1 hxr2 hyr => ?_⟩
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  have hlogM_ge1 : 1 ≤ Real.log (680 * ((M : ℝ) + 3)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith
  by_cases hxr_ge : 1 / 4 ≤ xr
  · obtain ⟨hne, hbd⟩ := hhor xr yr hxr_ge hxr2 hyr
    refine ⟨hne, hbd.trans ?_⟩
    nlinarith [sq_nonneg (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)))]
  · push Not at hxr_ge
    set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos (by linarith)
      · rw [abs_neg]; exact abs_of_pos (by linarith)
    have hz_ne0 : z ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0; simp [z] at this; rw [this] at hyr_abs; simp at hyr_abs; linarith
    have hf1 : f ≠ 1 := fun h1 => hψ (by subst h1; exact Subsingleton.elim _ _)
    have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
    -- Reflect `1 - z = (1 - xr) + (-yr) * I`, whose conjugate is `(1 - xr) + yr * I`!
    set w : ℂ := ((1 - xr : ℝ) : ℂ) + (yr : ℂ) * I
    have hw_conj : starRingEnd ℂ (1 - z) = w := by apply Complex.ext <;> simp [z, w]
    have hw_info := hhor (1 - xr) yr (by linarith) (by linarith) hyr
    have hL_1z_ne : DirichletCharacter.LFunction ψ⁻¹ (1 - z) ≠ 0 := by
      rw [LFunction_inv_eq_conj ψ hψ (1 - z), hw_conj]
      exact (map_ne_zero (starRingEnd ℂ)).mpr hw_info.1
    have hcomp_1z_ne : DirichletCharacter.completedLFunction ψ⁻¹ (1 - z) ≠ 0 := by
      intro h0
      have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - z) (Or.inr hf1)
      rw [h0, zero_div] at h1; exact hL_1z_ne h1
    have hcomp_z_ne : DirichletCharacter.completedLFunction ψ z ≠ 0 := by
      have hfe := hprim.completedLFunction_one_sub (1 - z)
      rw [show (1 : ℂ) - (1 - z) = z by ring] at hfe
      rw [hfe]
      have hfpow_ne : (f : ℂ) ^ ((1 - z) - 1 / 2) ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff]; exact fun h => (Nat.cast_ne_zero.mpr (NeZero.ne f)) h.1
      have hrne : DirichletCharacter.rootNumber ψ ≠ 0 := by
        have hcomp2 : DirichletCharacter.completedLFunction ψ 2 ≠ 0 := fun h0 => by
          have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine 2).mp h0).1; norm_num at this
        have hfe2 := hprim.completedLFunction_one_sub (-1 : ℂ)
        rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring] at hfe2
        intro hr0; rw [hr0, mul_zero, zero_mul] at hfe2; exact hcomp2 hfe2
      exact mul_ne_zero (mul_ne_zero hfpow_ne hrne) hcomp_1z_ne
    have hg_z_ne : DirichletCharacter.gammaFactor ψ z ≠ 0 :=
      gammaFactor_ne_zero_of_re_ge_neg_half ψ (by simp [z]; linarith) hz_ne0
    have hL_z_ne : DirichletCharacter.LFunction ψ z ≠ 0 := by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ z (Or.inr hf1)]
      exact div_ne_zero hcomp_z_ne hg_z_ne
    refine ⟨hL_z_ne, ?_⟩
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hcomp_z_ne
    have hld_z := completedLFunction_logDeriv_eq_of_re_ge_neg_half ψ hψ (by simp [z]; linarith) hz_ne0 hL_z_ne
    have hld_1z := completedLFunction_logDeriv_eq_right' ψ⁻¹ hψinv (by simp [z]; linarith) hL_1z_ne
    have hsolve : deriv (DirichletCharacter.LFunction ψ) z / DirichletCharacter.LFunction ψ z =
        -((Real.log (f : ℝ) : ℂ) +
          deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z) +
          deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - z) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - z) +
          deriv (DirichletCharacter.gammaFactor ψ) z / DirichletCharacter.gammaFactor ψ z) := by
      linear_combination -hfe - hld_z - hld_1z
    rw [hsolve, norm_neg]
    have h1 : ‖deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z)‖ ≤
        3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
      rw [logDeriv_LFunction_inv_eq_conj ψ hψ (1 - z), Complex.norm_conj, hw_conj]
      exact hw_info.2
    have h2 := norm_logDeriv_gammaFactor_le_log ψ⁻¹ (s := 1 - z) (by simp [z]; linarith)
    have h3 := norm_logDeriv_gammaFactor_neg_quarter_le ψ (s := z) (by simp [z]; linarith) (by simp [z]; linarith) hz_ne0
    have hns_1z : 2 + ‖1 - z‖ ≤ 680 * ((M : ℝ) + 3) := by
      have hn := Complex.norm_le_abs_re_add_abs_im (1 - z)
      have hr : |(1 - z).re| ≤ 5 / 4 := by simp [z]; rw [abs_le]; constructor <;> linarith
      have hi : |(1 - z).im| = T' := by simp [z, hyr_abs]
      linarith
    have hns_z : 5 + |z.im| ≤ 680 * ((M : ℝ) + 3) := by simp [z, hyr_abs]; linarith
    have hz_norm_ge2 : 2 ≤ ‖z‖ := by
      have := Complex.abs_im_le_norm z; simp [z, hyr_abs] at this; linarith
    have hinv_z : 1 / ‖z‖ ≤ 1 := by
      rw [div_le_one (norm_pos_iff.mpr hz_ne0)]; linarith
    have hlog2 := Real.log_le_log (by positivity) hns_1z
    have hlog3 := Real.log_le_log (by positivity) hns_z
    have hnorm_logf : ‖(Real.log (f : ℝ) : ℂ)‖ = Real.log (f : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn]
    set Lg : ℝ := Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))
    have hL1 : 1 ≤ Lg := by dsimp [Lg]; linarith
    have hL_le_sq : Lg ≤ Lg ^ 2 := by nlinarith
    have h1_le_sq : 1 ≤ Lg ^ 2 := by nlinarith
    have ht1 := norm_add_le
      ((Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z) +
        deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - z) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - z))
      (deriv (DirichletCharacter.gammaFactor ψ) z / DirichletCharacter.gammaFactor ψ z)
    have ht2 := norm_add_le
      ((Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z))
      (deriv (DirichletCharacter.gammaFactor ψ⁻¹) (1 - z) / DirichletCharacter.gammaFactor ψ⁻¹ (1 - z))
    have ht3 := norm_add_le (Real.log (f : ℝ) : ℂ)
      (deriv (DirichletCharacter.LFunction ψ⁻¹) (1 - z) / DirichletCharacter.LFunction ψ⁻¹ (1 - z))
    linarith

/-- Horizontal strip bound on `xr ∈ [-1/4, 3/2]` at `yr = ±T'` for `riemannZeta`. -/
private lemma horizontal_zeta_neg_quarter_bound
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {M : ℕ} (hM : 2 ≤ M) :
    ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
            riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 := by
  obtain ⟨T', hT1, hT2, hhor⟩ := exists_good_shift_height_zeta hRH (T := (M : ℝ)) (by exact_mod_cast hM)
  refine ⟨T', hT1, hT2, fun xr yr hxr1 hxr2 hyr => ?_⟩
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM_ge1 : 1 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; nlinarith
  by_cases hxr_ge : 1 / 4 ≤ xr
  · obtain ⟨hne, hbd⟩ := hhor xr yr hxr_ge hxr2 hyr
    refine ⟨hne, hbd.trans ?_⟩
    nlinarith [sq_nonneg (Real.log (1440 * ((M : ℝ) + 3) ^ 2))]
  · push Not at hxr_ge
    set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
    have hyr_abs : |yr| = T' := by
      rcases hyr with rfl | rfl
      · exact abs_of_pos (by linarith)
      · rw [abs_neg]; exact abs_of_pos (by linarith)
    have hz_ne0 : z ≠ 0 := fun h0 => by
      have := congrArg Complex.im h0; simp [z] at this; rw [this] at hyr_abs; simp at hyr_abs; linarith
    have hz_ne1 : z ≠ 1 := fun h1 => by
      have := congrArg Complex.im h1; simp [z] at this; rw [this] at hyr_abs; simp at hyr_abs; linarith
    have hyr_neg : (-yr = T' ∨ -yr = -T') := by
      rcases hyr with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg T')
    have h1z_eq : 1 - z = ((1 - xr : ℝ) : ℂ) + ((-yr : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [z]
    have h1z_info := hhor (1 - xr) (-yr) (by linarith) (by linarith) hyr_neg
    rw [← h1z_eq] at h1z_info
    have h1z_ne0 : 1 - z ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [z] at this; linarith
    have h1z_ne1 : 1 - z ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp [z] at this; rw [this] at hyr_abs; simp at hyr_abs; linarith
    have hxi_1z_ne : xiZeta (1 - z) ≠ 0 := by
      rw [xiZeta_eq_mul_riemannZeta_of_ne_zero (by simp [z]; linarith) h1z_ne0 h1z_ne1]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1z_ne0 (sub_ne_zero.mpr h1z_ne1))
        (Complex.Gammaℝ_ne_zero_of_re_pos (by simp [z]; linarith))) h1z_info.1
    have hxi_z_ne : xiZeta z ≠ 0 := by rwa [xiZeta_one_sub] at hxi_1z_ne
    have hZ_z_ne : riemannZeta z ≠ 0 := fun h0 => by
      have h := xiZeta_eq_mul_riemannZeta_of_ne_zero (by simp [z]; linarith) hz_ne0 hz_ne1
      rw [h0, mul_zero] at h; exact hxi_z_ne h
    refine ⟨hZ_z_ne, ?_⟩
    have hfe := xiZeta_neg_logDeriv_eq_one_sub hxi_z_ne
    have hG_ne : Complex.Gammaℝ z ≠ 0 := Gammaℝ_ne_zero_of_re_gt_neg_two (by simp [z]; linarith) hz_ne0
    have hld_z : deriv xiZeta z / xiZeta z =
        1 / z + 1 / (z - 1) + deriv Complex.Gammaℝ z / Complex.Gammaℝ z +
          deriv riemannZeta z / riemannZeta z := by
      have hopen : IsOpen (({w : ℂ | -2 < w.re} ∩ {w : ℂ | w ≠ 0}) ∩ {w : ℂ | w ≠ 1}) :=
        ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne).inter isOpen_ne
      have hev : xiZeta =ᶠ[𝓝 z] fun w : ℂ => ((w * (w - 1)) * Complex.Gammaℝ w) * riemannZeta w := by
        filter_upwards [hopen.mem_nhds ⟨⟨by simp [z]; linarith, hz_ne0⟩, hz_ne1⟩] with w ⟨⟨hw, hw0⟩, hw1⟩
        simpa [mul_assoc] using xiZeta_eq_mul_riemannZeta_of_ne_zero hw hw0 hw1
      have hd_G : DifferentiableAt ℂ Complex.Gammaℝ z :=
        (analyticAt_Gammaℝ_of_re_gt_neg_two (by simp [z]; linarith) hz_ne0).differentiableAt
      have hd_Z : DifferentiableAt ℂ riemannZeta z := (analyticOn_riemannZeta z hz_ne1).differentiableAt
      have hd_id : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
      have hd_sub : DifferentiableAt ℂ (fun w : ℂ => w - 1) z := differentiableAt_id.sub_const (1 : ℂ)
      have hz1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
      change logDeriv xiZeta z = _
      have h1 : logDeriv xiZeta z =
          logDeriv (fun w : ℂ => ((w * (w - 1)) * Complex.Gammaℝ w) * riemannZeta w) z := by
        simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
      rw [h1,
        logDeriv_fun_mul (f := fun w : ℂ => (w * (w - 1)) * Complex.Gammaℝ w) (g := riemannZeta)
          z (mul_ne_zero (mul_ne_zero hz_ne0 hz1_ne) hG_ne) hZ_z_ne ((hd_id.mul hd_sub).mul hd_G) hd_Z,
        logDeriv_fun_mul (f := fun w : ℂ => w * (w - 1)) (g := Complex.Gammaℝ)
          z (mul_ne_zero hz_ne0 hz1_ne) hG_ne (hd_id.mul hd_sub) hd_G,
        logDeriv_fun_mul (f := fun w : ℂ => w) (g := fun w : ℂ => w - 1)
          z hz_ne0 hz1_ne hd_id hd_sub]
      have hld_id : logDeriv (fun w : ℂ => w) z = 1 / z := by simp [logDeriv_apply]
      have hld_sub : logDeriv (fun w : ℂ => w - 1) z = 1 / (z - 1) := by
        rw [logDeriv_apply, deriv_sub_const, deriv_id'']
      rw [hld_id, hld_sub, logDeriv_apply, logDeriv_apply]
    have hld_1z := xiZeta_logDeriv_eq_right (s := 1 - z) (by simp [z]; linarith) h1z_ne1 h1z_info.1
    have hpoles_zero : (1 : ℂ) / z + 1 / (z - 1) + 1 / (1 - z) + 1 / ((1 - z) - 1) = 0 := by
      have h1 : (1 - z) - 1 = -z := by ring
      have h2 : 1 - z = -(z - 1) := by ring
      rw [h1, h2, div_neg, div_neg]; ring
    have hsolve : deriv riemannZeta z / riemannZeta z =
        -(deriv riemannZeta (1 - z) / riemannZeta (1 - z) +
          deriv Complex.Gammaℝ (1 - z) / Complex.Gammaℝ (1 - z) +
          deriv Complex.Gammaℝ z / Complex.Gammaℝ z) := by
      linear_combination -hfe - hld_z - hld_1z - hpoles_zero
    rw [hsolve, norm_neg]
    have h2 := norm_logDeriv_Gammaℝ_le_log (s := 1 - z) (by simp [z]; linarith)
    have h3 : ‖deriv Complex.Gammaℝ z / Complex.Gammaℝ z‖ ≤ 7 + (5 / 2 : ℝ) * Real.log (5 + T') := by
      rw [logDeriv_Gammaℝ_eq_add_two_sub (by simp [z]; linarith) hz_ne0]
      have hG2 := norm_logDeriv_Gammaℝ_le_log (s := z + 2) (by simp [z]; linarith)
      have hns2 : 2 + ‖z + 2‖ ≤ 5 + T' := by
        have hn := Complex.norm_le_abs_re_add_abs_im (z + 2)
        have hr : |(z + 2).re| ≤ 9 / 4 := by simp [z]; rw [abs_le]; constructor <;> linarith
        have hi : |(z + 2).im| = T' := by simp [z, hyr_abs]
        linarith
      have hlogG := Real.log_le_log (by positivity) hns2
      have hnz : 2 ≤ ‖z‖ := by
        have := Complex.abs_im_le_norm z; simp [z, hyr_abs] at this; linarith
      have hinv : ‖(1 : ℂ) / z‖ ≤ 1 := by
        rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr hz_ne0)]; linarith
      have htri := norm_sub_le (deriv Complex.Gammaℝ (z + 2) / Complex.Gammaℝ (z + 2)) (1 / z)
      linarith
    have hns_1z : 2 + ‖1 - z‖ ≤ 1440 * ((M : ℝ) + 3) ^ 2 := by
      have hn := Complex.norm_le_abs_re_add_abs_im (1 - z)
      have hr : |(1 - z).re| ≤ 5 / 4 := by simp [z]; rw [abs_le]; constructor <;> linarith
      have hi : |(1 - z).im| = T' := by simp [z, hyr_abs]
      nlinarith
    have hns_T : 5 + T' ≤ 1440 * ((M : ℝ) + 3) ^ 2 := by nlinarith
    have hlog2 := Real.log_le_log (by positivity) hns_1z
    have hlog3 := Real.log_le_log (by linarith : 0 < 5 + T') hns_T
    set Lg : ℝ := Real.log (1440 * ((M : ℝ) + 3) ^ 2)
    have hL_le_sq : Lg ≤ Lg ^ 2 := by nlinarith
    have h1_le_sq : 1 ≤ Lg ^ 2 := by nlinarith
    have ht1 := norm_add_le
      (deriv riemannZeta (1 - z) / riemannZeta (1 - z) + deriv Complex.Gammaℝ (1 - z) / Complex.Gammaℝ (1 - z))
      (deriv Complex.Gammaℝ z / Complex.Gammaℝ z)
    have ht2 := norm_add_le
      (deriv riemannZeta (1 - z) / riemannZeta (1 - z))
      (deriv Complex.Gammaℝ (1 - z) / Complex.Gammaℝ (1 - z))
    linarith

/-- Horizontal edge difference bound for `ordQuadWeight` on `[-1/4, 3/2]`. -/
private lemma horiz_diff_bound_ordQuad (g : ℂ → ℂ) (C : ℝ) {x T' : ℝ} {M : ℕ}
    (hx : 0 < x) (hM : 2 ≤ M) (hTM1 : (M : ℝ) ≤ T') (hC : 0 ≤ C)
    (hbd : ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
      ‖g ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ C * (M : ℝ)) :
    ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) *
          ordQuadWeight x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + (T' : ℂ) * I)) *
          ordQuadWeight x ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤
      ((7 / 4 : ℝ) * C * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by lia)
  have hnorm_fac : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hsingle : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
      ‖∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + (yr : ℂ) * I)) *
          ordQuadWeight x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        (7 / 4 : ℝ) * (C * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / (M : ℝ)) := fun yr hyr => by
    have hyr_sq : (M : ℝ) ^ 2 ≤ 1 + yr ^ 2 := by
      rcases hyr with rfl | rfl <;> nlinarith
    have hpt : ∀ xr ∈ Set.uIoc (-1 / 4 : ℝ) (3 / 2),
        ‖(-g ((xr : ℂ) + (yr : ℂ) * I)) * ordQuadWeight x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          C * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / (M : ℝ) := fun xr hxr => by
      rw [Set.uIoc_of_le (by norm_num)] at hxr
      rw [norm_mul, norm_neg, norm_ordQuadWeight hx]
      have hre : ((xr : ℂ) + (yr : ℂ) * I).re = xr := by simp
      have him : ((xr : ℂ) + (yr : ℂ) * I).im = yr := by simp
      rw [hre]
      have hg := hbd xr yr hxr.1.le hxr.2 hyr
      have hm : ‖ordMellinQuad ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ 1 / (M : ℝ) ^ 2 := by
        have hm1 := norm_ordMellinQuad_le_of_re_ge (s := (xr : ℂ) + (yr : ℂ) * I) (by rw [hre]; linarith [hxr.1])
        rw [him] at hm1
        exact hm1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hyr_sq)
      have hx_le : x ^ xr ≤ max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) := by
        rcases le_or_gt 1 x with hx1 | hx1
        · exact (Real.rpow_le_rpow_of_exponent_le hx1 hxr.2).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith [hxr.1])).trans (le_max_left _ _)
      have hprod : ‖ordMellinQuad ((xr : ℂ) + (yr : ℂ) * I)‖ * x ^ xr ≤
          (1 / (M : ℝ) ^ 2) * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) :=
        mul_le_mul hm hx_le (by positivity) (by positivity)
      calc ‖g ((xr : ℂ) + (yr : ℂ) * I)‖ * (‖ordMellinQuad ((xr : ℂ) + (yr : ℂ) * I)‖ * x ^ xr)
          ≤ (C * (M : ℝ)) * ((1 / (M : ℝ) ^ 2) * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ))) :=
            mul_le_mul hg hprod (by positivity) (by positivity)
        _ = C * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / (M : ℝ) := by
            field_simp [hM_pos.ne']
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |(3 / 2 : ℝ) - (-1 / 4)| = 7 / 4 by norm_num] at h
    exact h.trans_eq (by ring)
  rw [norm_mul, hnorm_fac]
  have htri := norm_sub_le
    (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) *
      ordQuadWeight x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I))
    (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + (T' : ℂ) * I)) *
      ordQuadWeight x ((xr : ℂ) + (T' : ℂ) * I))
  have h1 := hsingle (-T') (Or.inr rfl)
  have h2 := hsingle T' (Or.inl rfl)
  calc (1 / (2 * Real.pi)) * ‖_‖
      ≤ (1 / (2 * Real.pi)) * (2 * ((7 / 4 : ℝ) * (C * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / (M : ℝ)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((7 / 4 : ℝ) * C * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ) := by ring

/-- Exact pole behavior of `-(L'/L)(s, ψ) * ordQuadWeight x s` at `s = 0` when `ψ` is even primitive (`ψ ≠ 1`):
simple pole with residue `-(1 / 2)`. -/
private lemma ordQuad_LFunction_pole_at_zero_even {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    (heven : ψ (-1) = 1) {x : ℝ} (hx : 0 < x) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)) *
          ordQuadWeight x s = (-(1 / 2 : ℂ)) / (s - 0) + g s := by
  have hf1 : f ≠ 1 := fun h1 => hψ (by subst h1; exact Subsingleton.elim _ _)
  let H : ℂ → ℂ := fun w => DirichletCharacter.completedLFunction ψ w / (2 * (Real.pi : ℂ) * Complex.Gammaℝ (w + 2))
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hG2_ne : Complex.Gammaℝ ((0 : ℂ) + 2) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
  have hH_an : AnalyticAt ℂ H 0 := by
    have hcomp_an : AnalyticAt ℂ (DirichletCharacter.completedLFunction ψ) 0 :=
      (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ 0 (Set.mem_univ 0)
    have hG_an : AnalyticAt ℂ (fun w : ℂ => Complex.Gammaℝ (w + 2)) 0 :=
      (analyticAt_Gammaℝ (by simp)).comp (analyticAt_id.add analyticAt_const)
    exact hcomp_an.div (analyticAt_const.mul hG_an) (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hG2_ne)
  have hH0_ne : H 0 ≠ 0 := by
    dsimp [H]
    have hcomp0_ne : DirichletCharacter.completedLFunction ψ 0 ≠ 0 := fun h0 => by
      have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine 0).mp h0).1; simp at this
    exact div_ne_zero hcomp0_ne (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hG2_ne)
  have heven' : ψ.Even := heven
  have hld_L : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
      deriv (DirichletCharacter.LFunction ψ) w / DirichletCharacter.LFunction ψ w =
        (1 : ℂ) / (w - 0) + deriv H w / H w := by
    have hopen_an : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ H w ∧ H w ≠ 0 :=
      (hH_an.eventually_analyticAt).and (hH_an.continuousAt.eventually_ne hH0_ne)
    have hopen_L : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        DirichletCharacter.LFunction ψ =ᶠ[𝓝 w] fun u : ℂ => u * H u := by
      have hU1 : IsOpen {w : ℂ | -1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hU : IsOpen ({w : ℂ | -1 < w.re} ∩ {w : ℂ | w ≠ 0}) := hU1.inter isOpen_ne
      filter_upwards [nhdsWithin_le_nhds (hU1.mem_nhds (show -1 < (0 : ℂ).re by simp)),
        self_mem_nhdsWithin] with w hw hw0
      filter_upwards [hU.mem_nhds ⟨hw, hw0⟩] with u ⟨hu, hu0⟩
      have hu' : -1 < u.re := hu
      have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ u (Or.inr hf1)
      have hg : DirichletCharacter.gammaFactor ψ u = Complex.Gammaℝ u := heven'.gammaFactor_def u
      rw [h1, hg, Gammaℝ_eq_mul_add_two hu0]
      dsimp [H]
      have hGu : Complex.Gammaℝ (u + 2) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
      field_simp [hu0, hpi_ne, hGu]
    filter_upwards [nhdsWithin_le_nhds hopen_an, hopen_L, self_mem_nhdsWithin] with w ⟨hHan, hHne⟩ hloc hw0
    have hw0' : w ≠ 0 := hw0
    change logDeriv (DirichletCharacter.LFunction ψ) w = _
    have heq_ld : logDeriv (DirichletCharacter.LFunction ψ) w = logDeriv (fun u : ℂ => u * H u) w := by
      simp only [logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds]
    rw [heq_ld, logDeriv_fun_mul (f := fun u : ℂ => u) (g := H) w hw0' hHne differentiableAt_id hHan.differentiableAt]
    simp [logDeriv_apply]
  have hg0_an : AnalyticAt ℂ (fun w => deriv H w / H w) 0 := hH_an.deriv.div hH_an hH0_ne
  have hW_an : AnalyticAt ℂ (ordQuadWeight x) 0 := analyticAt_ordQuadWeight hx (by simp)
  obtain ⟨G, hG_an, hG_ev⟩ := neg_mul_eq_residue_div_add_analytic hg0_an hW_an hld_L
  refine ⟨G, hG_an, hG_ev.mono fun s hs => ?_⟩
  rw [ordQuadWeight_zero x, one_mul] at hs
  exact hs

private lemma tendsto_const_div_nat_zero' (C : ℝ) :
    Tendsto (fun M : ℕ => C / (M : ℝ)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C

/-- **Quadratic Weight Explicit Formula (Primitive `ψ ≠ 1`, `Re(s) = 3/2 → -1/4`)**:
for any `x > 0` and `ε > 0`, there exists a finite set `S` of critical zeros of `L(·, ψ)` with
`‖smoothedPsiChar ordQuadKernel x ψ‖ ≤ (∑ ρ ∈ S, m_ρ / ‖(ρ+1)(ρ+2)‖) * √x + (if ψ (-1) = 1 then 1/2 else 0) + (log f + 70) * x^(-1/4) + ε`. -/
theorem norm_smoothedPsiChar_ordQuad_le_zeroSum {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) ∧
      ‖smoothedPsiChar ordQuadKernel x ψ‖ ≤
        (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) *
          Real.sqrt x +
        (if ψ (-1) = 1 then (1 / 2 : ℝ) else 0) +
        (Real.log (f : ℝ) + 70) * x ^ (-(1 / 4 : ℝ)) + ε := by
  classical
  have hf1 : f ≠ 1 := fun h1 => hψ (by subst h1; exact Subsingleton.elim _ _)
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  let FL : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)) * ordQuadWeight x s
  have hgood : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 :=
    fun M hM => horizontal_LFunction_neg_quarter_bound ψ hprim hψ hPrimLine hM
  let Tseq : ℕ → ℝ := fun M => if hM : 2 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM
    · exact (Classical.choose_spec (hgood M hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  have hFL_int : Integrable (fun y : ℝ => FL ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have h1 := integrable_LSeries_ordQuadWeight (↗ψ * ↗Λ)
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ (by simp; norm_num)) hx
    refine h1.congr (Eventually.of_forall fun y => ?_)
    have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
    dsimp [FL]; rw [LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction ψ hre]
  have htend_V1 : Tendsto (fun M : ℕ =>
      ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -Tseq M..Tseq M, FL ((3 / 2 : ℂ) + (y : ℂ) * I)‖)
      atTop (𝓝 ‖smoothedPsiChar ordQuadKernel x ψ‖) := by
    have hv := smoothedPsiChar_ordQuad_eq_vertical_integral ψ hx
    have ht := ((intervalIntegral_tendsto_integral hFL_int hTseq_bot hTseq_top).const_mul
      (1 / (2 * (Real.pi : ℂ)))).norm
    rwa [← hv] at ht
  set C_hor : ℝ := 3050 * (Real.log (f : ℝ) + 16) ^ 2
  let errSeq : ℕ → ℝ := fun M =>
    ((7 / 4 : ℝ) * C_hor * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ)
  have htend_err : Tendsto errSeq atTop (𝓝 0) := by
    dsimp [errSeq]; exact tendsto_const_div_nat_zero' _
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp htend_V1) (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp htend_err) (ε / 2) (by linarith)
  set M : ℕ := max 2 (max M₁ M₂)
  have hM : 2 ≤ M := le_max_left _ _
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = Tseq M ∨ yr = -Tseq M) →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
    dsimp [Tseq]; simp only [hM, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_ge2 : 2 ≤ T' := le_trans (by exact_mod_cast hM) hTM1
  have hV1_close : ‖smoothedPsiChar ordQuadKernel x ψ‖ ≤
      ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((3 / 2 : ℂ) + (y : ℂ) * I)‖ + ε / 2 := by
    have h := hM₁ M (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, abs_lt] at h; linarith
  have herr_small : errSeq M ≤ ε / 2 := by
    have h := hM₂ M (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [errSeq, C_hor]; positivity)] at h
    exact h.le
  -- Collect critical zeros in `(-1/4, 3/2) × (-T', T')`
  let stripSpec := fun n : ℤ => local_expansion_LFunction_at_height ψ hψ ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_strip n := fun n ρ hb hz => by
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ DirichletCharacter.LFunction ψ ρ = 0)
  have hS_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 := fun ρ hρ => by
    have h := (Finset.mem_filter.mp hρ).2; exact ⟨h.1, h.2.2.2⟩
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (-1 / 4 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ≠ 0 ∧
        DirichletCharacter.LFunction ψ ρ = 0) := fun ρ => by
    constructor
    · intro hρ
      have h := (Finset.mem_filter.mp hρ).2
      have hne0 : ρ ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h
      exact ⟨by linarith [h.1], by linarith [h.1], h.2.1, h.2.2.1, hne0, h.2.2.2⟩
    · rintro ⟨hre1, _, him1, him2, hne0, hz⟩
      have hre_pos : 0 < ρ.re := by
        by_contra hnp
        have hcomp_ne : DirichletCharacter.completedLFunction ψ ρ ≠ 0 := fun h0 => by
          have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp h0).1; linarith
        have hg_ne := gammaFactor_ne_zero_of_re_ge_neg_half ψ (by linarith) hne0
        have hL_ne : DirichletCharacter.LFunction ψ ρ ≠ 0 := by
          rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ ρ (Or.inr hf1)]
          exact div_ne_zero hcomp_ne hg_ne
        exact hL_ne hz
      have hre_lt1 : ρ.re < 1 := by
        by_contra hge1
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (not_lt.mp hge1) hz
      have hhalf : ρ.re = 1 / 2 := hPrimLine f ψ hprim ρ hre_pos hre_lt1 hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, ?_, ?_⟩, hhalf, him1, him2, hz⟩
      · simp only [Finset.mem_Icc]
        have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
        constructor
        · have : (-(M : ℤ) - 2 : ℝ) < (Int.floor ρ.im : ℝ) := by push_cast; linarith
          have hgtZ : -(M : ℤ) - 2 < Int.floor ρ.im := by exact_mod_cast this
          lia
        · have : (Int.floor ρ.im : ℝ) < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith
          have hltZ : Int.floor ρ.im < (M : ℤ) + 1 := by exact_mod_cast this
          lia
      · refine hZ_strip_mem (Int.floor ρ.im) ρ ?_ hz
        rw [Metric.mem_closedBall, Complex.dist_eq]
        have hre_sub : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).re = -(3 / 2 : ℝ) := by
          simp [hhalf]; norm_num
        have him_sub : |(ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
          simp only [sub_im, add_im, Complex.im_ofNat, zero_add, mul_im, ofReal_re, I_im, mul_one,
            ofReal_im, I_re, mul_zero, add_zero]
          have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
          rw [abs_le]; constructor <;> linarith
        have hsq : ‖ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hre_sub]
          have : ((ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            nlinarith [abs_le.mp him_sub]
          nlinarith
        exact le_of_sq_le_sq hsq (by norm_num)
  have h0_notS : (0 : ℂ) ∉ S_zeros := fun h => ((hS_iff 0).mp h).2.2.2.2.1 rfl
  let S_poles : Finset ℂ := if ψ (-1) = 1 then insert 0 S_zeros else S_zeros
  let res : ℂ → ℂ := fun p =>
    if p = 0 then -(1 / 2 : ℂ)
    else -((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℂ) * ordQuadWeight x p)
  have hrect_ne0 : ∀ s ∈ (Set.Icc (-1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ),
      DirichletCharacter.LFunction ψ s ≠ 0 := by
    rintro s ⟨hsR, hsP⟩ h0
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1', hx2'⟩, ⟨hy1, hy2⟩⟩
    rcases eq_or_lt_of_le hx1' with hxeq1 | hxlt1
    · have hq := (norm_logDeriv_LFunction_neg_quarter_le ψ hprim hψ hPrimLine s.im).1
      have hs14 : ((-1 / 4 : ℂ) + (s.im : ℂ) * I) = s := by
        apply Complex.ext <;> simp [← hxeq1]
      rw [hs14] at hq; exact hq h0
    · rcases eq_or_lt_of_le hx2' with hxeq2 | hxlt2
      · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by linarith) h0
      · rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
        · have hh := (hTM_hor s.re (-T') hx1' hx2' (Or.inr rfl)).1
          have hs_bot : ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s := by apply Complex.ext <;> simp [← hyeq1]
          rw [hs_bot] at hh; exact hh h0
        · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
          · have hh := (hTM_hor s.re T' hx1' hx2' (Or.inl rfl)).1
            have hs_top : ((s.re : ℂ) + (T' : ℂ) * I) = s := by apply Complex.ext <;> simp [hyeq2]
            rw [hs_top] at hh; exact hh h0
          · by_cases hs0 : s = 0
            · subst hs0
              rcases ψ.even_or_odd with hev | hodd
              · have hev' : ψ (-1) = 1 := hev
                exact hsP (by simp [S_poles, hev'])
              · have hcomp0 : DirichletCharacter.completedLFunction ψ 0 ≠ 0 := fun hc => by
                  have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine 0).mp hc).1; simp at this
                have hg0 : DirichletCharacter.gammaFactor ψ 0 ≠ 0 := by
                  rw [hodd.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
                have hL0 : DirichletCharacter.LFunction ψ 0 ≠ 0 := by
                  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ 0 (Or.inr hf1)]
                  exact div_ne_zero hcomp0 hg0
                exact hL0 h0
            · have hsZ : s ∈ S_zeros := (hS_iff s).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, hs0, h0⟩
              exact hsP (by dsimp [S_poles]; split_ifs <;> simp [hsZ])
  have hFL_diff : DifferentiableOn ℂ FL
      ((Set.Icc (-1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ)) := fun s hs => by
    have hne0 := hrect_ne0 s hs
    have hs_re : -1 < s.re := by
      have hmem := hs.1; rw [mem_reProdIm, Set.mem_Icc] at hmem; linarith [hmem.1.1]
    have hanL : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) s :=
      (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ s (Set.mem_univ s)
    exact (((hanL.deriv.differentiableAt.fun_div hanL.differentiableAt hne0).fun_neg).fun_mul
      (differentiableAt_ordQuadWeight hx hs_re)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, FL s = res p / (s - p) + g s := fun p hp => by
    by_cases hp0 : p = 0
    · subst hp0
      have hev : ψ (-1) = 1 := by
        by_contra hne
        simp only [S_poles, hne, ↓reduceIte] at hp
        exact h0_notS hp
      obtain ⟨g, hg, hgev⟩ := ordQuad_LFunction_pole_at_zero_even ψ hprim hψ hPrimLine hev hx
      refine ⟨g, hg, hgev.mono fun s hs => ?_⟩
      simpa [FL, res] using hs
    · have hpZ : p ∈ S_zeros := by
        dsimp [S_poles] at hp; split_ifs at hp
        · exact (Finset.mem_insert.mp hp).resolve_left hp0
        · exact hp
      have hp_re : -1 < p.re := by linarith [(hS_crit p hpZ).1]
      have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) Set.univ :=
        (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd isOpen_univ
      have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, DirichletCharacter.LFunction ψ z = 0 := fun hev => by
        have hzero2 := hanL.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (Set.mem_univ p) hev (Set.mem_univ 2)
        have hL2 : DirichletCharacter.LFunction ψ 2 ≠ 0 :=
          DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by norm_num)
        exact hL2 hzero2
      obtain ⟨g₀, hg₀, hld⟩ := logDeriv_eq_order_div_add_analytic _ p (hanL p (Set.mem_univ p)) hnot_zero
      obtain ⟨G, hG, hev⟩ := neg_mul_eq_residue_div_add_analytic hg₀ (analyticAt_ordQuadWeight hx hp_re)
        (hld.mono fun _ hs => hs.2)
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      simpa [FL, res, hp0] using hs
  have hres_eq := residue_rectangle_simple_poles FL (-1 / 4) (3 / 2) (-T') T' S_poles res
    (by norm_num) (by linarith)
    (fun p hp => by
      dsimp [S_poles] at hp; split_ifs at hp
      · rcases Finset.mem_insert.mp hp with rfl | hpZ
        · exact ⟨by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩
        · rcases (hS_iff p).mp hpZ with ⟨h1, h2, h3, h4, _, _⟩; exact ⟨h1, h2, h3, h4⟩
      · rcases (hS_iff p).mp hp with ⟨h1, h2, h3, h4, _, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hFL_diff hpoles
  have hshift := contour_vertical_shift_identity (-1 / 4) (3 / 2) (-T') T' FL
    (∑ p ∈ S_poles, res p) hres_eq
  have hR_bound : ‖∑ p ∈ S_poles, res p‖ ≤
      (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) *
        Real.sqrt x + (if ψ (-1) = 1 then (1 / 2 : ℝ) else 0) := by
    have hsumZ : ‖∑ ρ ∈ S_zeros, res ρ‖ ≤
        (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) *
          Real.sqrt x := by
      calc ‖∑ ρ ∈ S_zeros, res ρ‖
          ≤ ∑ ρ ∈ S_zeros, ‖res ρ‖ := norm_sum_le _ _
        _ = (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) *
              Real.sqrt x := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ρ hρ => ?_
            have hne0 : ρ ≠ 0 := ((hS_iff ρ).mp hρ).2.2.2.2.1
            dsimp [res]; simp only [hne0, ↓reduceIte]
            rw [norm_neg, norm_mul, Complex.norm_natCast, norm_ordQuadWeight hx, norm_ordMellinQuad_eq,
              (hS_crit ρ hρ).1, ← Real.sqrt_eq_rpow]
            ring
    dsimp [S_poles]
    split_ifs with hev
    · rw [Finset.sum_insert h0_notS]
      have h0_norm : ‖res 0‖ = 1 / 2 := by simp [res]
      have htri := norm_add_le (res 0) (∑ ρ ∈ S_zeros, res ρ)
      linarith
    · linarith
  have hV0_bound := left_edge_bound_ordQuad_LFunction ψ hprim hψ hPrimLine hx (by linarith : 1 ≤ T')
  have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
    have hsq_le : (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 ≤
        (Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ) := by
      have h680 : Real.log 680 ≤ 8 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h8 := pow_le_pow_left₀ (by norm_num) h1 8
        rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * 1 = 8 by norm_num] at h8
        have : (680 : ℝ) ≤ (27 / 10 : ℝ) ^ (8 : ℕ) := by norm_num
        linarith
      have hM3 : Real.log ((M : ℝ) + 3) ≤ 8 * (M : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < ((M : ℝ) + 3) ^ (1 / 4 : ℝ) by positivity)
        rw [Real.log_rpow (by positivity)] at h1
        have h2 : ((M : ℝ) + 3) ^ (1 / 4 : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
          have h16 : (16 * (M : ℝ)) ^ (1 / 4 : ℝ) = 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
            have : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
            rw [this]
          exact (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans_eq h16
        linarith
      have hMq1 : 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
      have hL : Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) ≤
          (Real.log (f : ℝ) + 16) * (M : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        have : Real.log (f : ℝ) ≤ Real.log (f : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) :=
          le_mul_of_one_le_right hlogf_nn hMq1
        nlinarith
      have hlog_nn : 0 ≤ Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) :=
        add_nonneg hlogf_nn (Real.log_nonneg (by linarith))
      have hsq1 := pow_le_pow_left₀ hlog_nn hL 2
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity),
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at hsq1
      have hhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      exact hsq1.trans (mul_le_mul_of_nonneg_left hhalf (sq_nonneg _))
    dsimp [FL, errSeq, C_hor]
    refine horiz_diff_bound_ordQuad
      (fun s => deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)
      (3050 * (Real.log (f : ℝ) + 16) ^ 2) hx hM hTM1 (by positivity) fun xr yr hx1' hx2' hyr => ?_
    exact ((hTM_hor xr yr hx1' hx2' hyr).2).trans
      (by calc 3050 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2
            ≤ 3050 * ((Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ)) := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
          _ = (3050 * (Real.log (f : ℝ) + 16) ^ 2) * (M : ℝ) := by ring)
  have hneg14_cast : (((-1 / 4 : ℝ) : ℂ)) = (-1 / 4 : ℂ) := by norm_num
  have h32_cast : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [hneg14_cast, h32_cast] at hshift
  refine ⟨S_zeros, hS_crit, ?_⟩
  rw [hshift] at hV1_close
  have htri1 := norm_add_le
    ((∑ p ∈ S_poles, res p) +
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((-1 / 4 : ℂ) + (y : ℂ) * I))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I))))
  have htri2 := norm_add_le (∑ p ∈ S_poles, res p)
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((-1 / 4 : ℂ) + (y : ℂ) * I))
  dsimp [FL] at htri1 htri2 hV1_close hH_tot
  linarith

/-- **Quadratic Weight Explicit Formula (`riemannZeta`, `Re(s) = 3/2 → -1/4`)**:
for any `x > 0` and `ε > 0`, there exists a finite set `S` of critical zeros of `ζ` with
`|smoothedPsiAll ordQuadKernel x - x / 6| ≤ (∑ ρ ∈ S, m_ρ / ‖(ρ+1)(ρ+2)‖) * √x + 70 * x^(-1/4) + ε`. -/
theorem abs_smoothedPsiAll_ordQuad_sub_sixth_le_zeroSum
    (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) ∧
      |smoothedPsiAll ordQuadKernel x - x / 6| ≤
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) *
          Real.sqrt x + 70 * x ^ (-(1 / 4 : ℝ)) + ε := by
  classical
  let FZ : ℂ → ℂ := fun s => (-(deriv riemannZeta s / riemannZeta s)) * ordQuadWeight x s
  have hgood : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
            riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 :=
    fun M hM => horizontal_zeta_neg_quarter_bound hRH hM
  let Tseq : ℕ → ℝ := fun M => if hM : 2 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM
    · exact (Classical.choose_spec (hgood M hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  have hFZ_int : Integrable (fun y : ℝ => FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have h1 := integrable_LSeries_ordQuadWeight (↗Λ)
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; norm_num)) hx
    refine h1.congr (Eventually.of_forall fun y => ?_)
    have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
    dsimp [FZ]; rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, neg_div]
  have htend_V1 : Tendsto (fun M : ℕ =>
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -Tseq M..Tseq M, FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        ((x / 6 : ℝ) : ℂ)‖)
      atTop (𝓝 |smoothedPsiAll ordQuadKernel x - x / 6|) := by
    have hv := smoothedPsiAll_ordQuad_eq_vertical_integral hx
    have ht := (((intervalIntegral_tendsto_integral hFZ_int hTseq_bot hTseq_top).const_mul
      (1 / (2 * (Real.pi : ℂ)))).sub_const ((x / 6 : ℝ) : ℂ)).norm
    rw [← hv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
    exact ht
  set C_hor : ℝ := 3050 * 676
  let errSeq : ℕ → ℝ := fun M =>
    ((7 / 4 : ℝ) * C_hor * max (x ^ (-(1 / 4 : ℝ))) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ)
  have htend_err : Tendsto errSeq atTop (𝓝 0) := by
    dsimp [errSeq]; exact tendsto_const_div_nat_zero' _
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp htend_V1) (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp htend_err) (ε / 2) (by linarith)
  set M : ℕ := max 2 (max M₁ M₂)
  have hM : 2 ≤ M := le_max_left _ _
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = Tseq M ∨ yr = -Tseq M) →
        riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
            riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 := by
    dsimp [Tseq]; simp only [hM, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hV1_close : |smoothedPsiAll ordQuadKernel x - x / 6| ≤
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        ((x / 6 : ℝ) : ℂ)‖ + ε / 2 := by
    have h := hM₁ M (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, abs_lt] at h; linarith
  have herr_small : errSeq M ≤ ε / 2 := by
    have h := hM₂ M (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [errSeq, C_hor]; positivity)] at h
    exact h.le
  let stripSpec := fun n : ℤ => local_expansion_zeta_at_height ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      ρ ≠ 1 → riemannZeta ρ = 0 → ρ ∈ Z_strip n := fun n ρ hb hne1 hz => by
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hne1, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ riemannZeta ρ = 0)
  have hS_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
    have h := (Finset.mem_filter.mp hρ).2; exact ⟨h.1, h.2.2.2⟩
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (-1 / 4 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) := fun ρ => by
    constructor
    · intro hρ
      have h := (Finset.mem_filter.mp hρ).2
      have hne1 : ρ ≠ 1 := fun h1 => by rw [h1] at h; norm_num at h
      exact ⟨by linarith [h.1], by linarith [h.1], h.2.1, h.2.2.1, hne1, h.2.2.2⟩
    · rintro ⟨hre1, _, him1, him2, hne1, hz⟩
      have hnot_triv : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩
        have hre := congrArg Complex.re hn; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hhalf : ρ.re = 1 / 2 := hRH ρ hz hnot_triv hne1
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, ?_, ?_⟩, hhalf, him1, him2, hz⟩
      · simp only [Finset.mem_Icc]
        have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
        constructor
        · have : (-(M : ℤ) - 2 : ℝ) < (Int.floor ρ.im : ℝ) := by push_cast; linarith
          have hgtZ : -(M : ℤ) - 2 < Int.floor ρ.im := by exact_mod_cast this
          lia
        · have : (Int.floor ρ.im : ℝ) < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith
          have hltZ : Int.floor ρ.im < (M : ℤ) + 1 := by exact_mod_cast this
          lia
      · refine hZ_strip_mem (Int.floor ρ.im) ρ ?_ hne1 hz
        rw [Metric.mem_closedBall, Complex.dist_eq]
        have hre_sub : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).re = -(3 / 2 : ℝ) := by
          simp [hhalf]; norm_num
        have him_sub : |(ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
          simp only [sub_im, add_im, Complex.im_ofNat, zero_add, mul_im, ofReal_re, I_im, mul_one,
            ofReal_im, I_re, mul_zero, add_zero]
          have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
          rw [abs_le]; constructor <;> linarith
        have hsq : ‖ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hre_sub]
          have : ((ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            nlinarith [abs_le.mp him_sub]
          nlinarith
        exact le_of_sq_le_sq hsq (by norm_num)
  have h1_notS : (1 : ℂ) ∉ S_zeros := fun h => ((hS_iff 1).mp h).2.2.2.2.1 rfl
  let S_poles : Finset ℂ := insert (1 : ℂ) S_zeros
  let res : ℂ → ℂ := fun p =>
    if p = 1 then ((x / 6 : ℝ) : ℂ)
    else -((analyticOrderNatAt riemannZeta p : ℂ) * ordQuadWeight x p)
  have hrect_regular : ∀ s ∈ (Set.Icc (-1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ),
      s ≠ 1 ∧ riemannZeta s ≠ 0 := by
    rintro s ⟨hsR, hsP⟩
    have hs1 : s ≠ 1 := fun h1 => hsP (by rw [h1]; exact Finset.mem_insert_self 1 S_zeros)
    refine ⟨hs1, fun h0 => ?_⟩
    have hsZ : s ∉ S_zeros := fun hz => hsP (Finset.mem_insert_of_mem hz)
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1', hx2'⟩, ⟨hy1, hy2⟩⟩
    rcases eq_or_lt_of_le hx1' with hxeq1 | hxlt1
    · have hq := (norm_logDeriv_zeta_neg_quarter_le hRH s.im).1
      have hs14 : ((-1 / 4 : ℂ) + (s.im : ℂ) * I) = s := by
        apply Complex.ext <;> simp [← hxeq1]
      rw [hs14] at hq; exact hq h0
    · rcases eq_or_lt_of_le hx2' with hxeq2 | hxlt2
      · exact riemannZeta_ne_zero_of_one_lt_re (by linarith) h0
      · rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
        · have hh := (hTM_hor s.re (-T') hx1' hx2' (Or.inr rfl)).1
          have hs_bot : ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s := by apply Complex.ext <;> simp [← hyeq1]
          rw [hs_bot] at hh; exact hh h0
        · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
          · have hh := (hTM_hor s.re T' hx1' hx2' (Or.inl rfl)).1
            have hs_top : ((s.re : ℂ) + (T' : ℂ) * I) = s := by apply Complex.ext <;> simp [hyeq2]
            rw [hs_top] at hh; exact hh h0
          · exact hsZ ((hS_iff s).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, hs1, h0⟩)
  have hFZ_diff : DifferentiableOn ℂ FZ
      ((Set.Icc (-1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ)) := fun s hs => by
    rcases hrect_regular s hs with ⟨hs1, hne0⟩
    have hs_re : -1 < s.re := by
      have hmem := hs.1; rw [mem_reProdIm, Set.mem_Icc] at hmem; linarith [hmem.1.1]
    have hanz : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
    exact (((hanz.deriv.differentiableAt.fun_div hanz.differentiableAt hne0).fun_neg).fun_mul
      (differentiableAt_ordQuadWeight hx hs_re)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, FZ s = res p / (s - p) + g s := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hpZ
    · obtain ⟨g₁, hg₁, hpole1⟩ := neg_logDeriv_riemannZeta_near_one
      obtain ⟨G, hG, hev⟩ := pos_mul_eq_residue_div_add_analytic hg₁
        (analyticAt_ordQuadWeight hx (by simp)) hpole1
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      dsimp [FZ, res]; simp only [↓reduceIte]
      rw [one_mul, ordQuadWeight_one] at hs; exact hs
    · rcases (hS_iff p).mp hpZ with ⟨hp_re14, _, _, _, hp_ne1, _⟩
      have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, riemannZeta z = 0 := fun hev => by
        have hev1 : riemannZeta₁ =ᶠ[𝓝 p] 0 := by
          filter_upwards [hev, isOpen_ne.mem_nhds hp_ne1] with z hz hz1
          have h1 := riemannZeta_eq_inv_sub_mul hz1
          rw [hz, eq_comm, mul_eq_zero] at h1
          exact h1.resolve_left (inv_ne_zero (sub_ne_zero.mpr hz1))
        have han1 : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
          differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
        have h01 := han1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          convex_univ.isPreconnected (Set.mem_univ p) hev1 (Set.mem_univ (1 : ℂ))
        rw [riemannZeta₁_one, Pi.zero_apply] at h01
        exact one_ne_zero h01
      obtain ⟨g₀, hg₀, hld⟩ := logDeriv_eq_order_div_add_analytic _ p
        (analyticOn_riemannZeta p hp_ne1) hnot_zero
      obtain ⟨G, hG, hev⟩ := neg_mul_eq_residue_div_add_analytic hg₀
        (analyticAt_ordQuadWeight hx (by linarith)) (hld.mono fun _ hs => hs.2)
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      simpa [FZ, res, hp_ne1] using hs
  have hres_eq := residue_rectangle_simple_poles FZ (-1 / 4) (3 / 2) (-T') T' S_poles res
    (by norm_num) (by linarith [show (2 : ℝ) ≤ T' by exact le_trans (by exact_mod_cast hM) hTM1])
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hpZ
      · exact ⟨by norm_num, by norm_num, by simp; linarith [show (2 : ℝ) ≤ T' by exact le_trans (by exact_mod_cast hM) hTM1],
          by simp; linarith [show (2 : ℝ) ≤ T' by exact le_trans (by exact_mod_cast hM) hTM1]⟩
      · rcases (hS_iff p).mp hpZ with ⟨h1, h2, h3, h4, _, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hFZ_diff hpoles
  have hshift := contour_vertical_shift_identity (-1 / 4) (3 / 2) (-T') T' FZ
    (∑ p ∈ S_poles, res p) hres_eq
  have hres_split : ∑ p ∈ S_poles, res p =
      ((x / 6 : ℝ) : ℂ) + ∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ) := by
    dsimp [S_poles]; rw [Finset.sum_insert h1_notS]
    congr 1
    · simp [res]
    · refine Finset.sum_congr rfl fun ρ hρ => by simp [res, ((hS_iff ρ).mp hρ).2.2.2.2.1]
  have hR_bound : ‖∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ)‖ ≤
      (∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt x := by
    calc ‖∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ)‖
        ≤ ∑ ρ ∈ S_zeros, ‖-((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ)‖ := norm_sum_le _ _
      _ = (∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          rw [norm_neg, norm_mul, Complex.norm_natCast, norm_ordQuadWeight hx, norm_ordMellinQuad_eq,
            (hS_crit ρ hρ).1, ← Real.sqrt_eq_rpow]; ring
  have hT'_ge1 : 1 ≤ T' := by linarith [show (2 : ℝ) ≤ T' by exact le_trans (by exact_mod_cast hM) hTM1]
  have hV0_bound := left_edge_bound_ordQuad_zeta hRH hx hT'_ge1
  have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
    have hsq_le : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 ≤ 676 * (M : ℝ) := by
      have h1440 : Real.log 1440 ≤ 10 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 := pow_le_pow_left₀ (by norm_num) h1 10
        rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * 1 = 10 by norm_num] at h10
        have : (1440 : ℝ) ≤ (5 / 2 : ℝ) ^ (10 : ℕ) := by norm_num
        linarith
      have hM3 : Real.log ((M : ℝ) + 3) ≤ 8 * (M : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < ((M : ℝ) + 3) ^ (1 / 4 : ℝ) by positivity)
        rw [Real.log_rpow (by positivity)] at h1
        have h2 : ((M : ℝ) + 3) ^ (1 / 4 : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
          have h16 : (16 * (M : ℝ)) ^ (1 / 4 : ℝ) = 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
            have : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
            rw [this]
          exact (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans_eq h16
        linarith
      have hMq1 : 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
      have hL : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ≤ 26 * (M : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; linarith
      have hlog_nn : 0 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) := Real.log_nonneg (by nlinarith)
      have hsq1 := pow_le_pow_left₀ hlog_nn hL 2
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity),
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at hsq1
      have hhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      nlinarith
    dsimp [FZ, errSeq, C_hor]
    refine horiz_diff_bound_ordQuad (fun s => deriv riemannZeta s / riemannZeta s) (3050 * 676)
      hx hM hTM1 (by norm_num) fun xr yr hx1' hx2' hyr => ?_
    exact ((hTM_hor xr yr hx1' hx2' hyr).2).trans (by linarith)
  have hneg14_cast : (((-1 / 4 : ℝ) : ℂ)) = (-1 / 4 : ℂ) := by norm_num
  have h32_cast : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [hneg14_cast, h32_cast] at hshift
  have hshift_sub :
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) - ((x / 6 : ℝ) : ℂ) =
        (∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ)) +
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((-1 / 4 : ℂ) + (y : ℂ) * I)) +
        (I / (2 * (Real.pi : ℂ))) *
          ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
           (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))) := by
    rw [hshift, hres_split]; ring
  refine ⟨S_zeros, hS_crit, ?_⟩
  rw [hshift_sub] at hV1_close
  have htri1 := norm_add_le
    ((∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ)) +
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((-1 / 4 : ℂ) + (y : ℂ) * I))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))))
  have htri2 := norm_add_le
    (∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordQuadWeight x ρ))
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((-1 / 4 : ℂ) + (y : ℂ) * I))
  dsimp [FZ] at htri1 htri2 hV1_close hH_tot
  linarith

/-! ## Section 5: Linear Weight `cesaroKernel(u) = 1 - u` Sharp Explicit Formula (`Re(s) = 3/2 → 1/4`) -/

/-- Weighted Mellin integrand factor `x^s / (s * (s + 1))` for `cesaroKernel`. -/
def ordCesaroWeight (x : ℝ) (s : ℂ) : ℂ :=
  mellinCesaro s * (x : ℂ) ^ s

private lemma norm_ordCesaroWeight {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖ordCesaroWeight x s‖ = ‖mellinCesaro s‖ * x ^ s.re := by
  unfold ordCesaroWeight
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]

private lemma ordCesaroWeight_one (x : ℝ) : ordCesaroWeight x 1 = ((x / 2 : ℝ) : ℂ) := by
  unfold ordCesaroWeight mellinCesaro
  rw [Complex.cpow_one]; push_cast; ring

private lemma differentiableAt_ordCesaroWeight {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (ordCesaroWeight x) s := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hs1 : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith)
  have hden : DifferentiableAt ℂ (fun z : ℂ => z * (z + 1)) s :=
    differentiableAt_id.mul (differentiableAt_id.add_const (1 : ℂ))
  have hmel : DifferentiableAt ℂ mellinCesaro s :=
    (differentiableAt_const (1 : ℂ)).div hden (mul_ne_zero hs0 hs1)
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
    differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact hmel.mul hpow

private lemma analyticAt_ordCesaroWeight {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ (ordCesaroWeight x) s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (ordCesaroWeight x) {z : ℂ | 0 < z.re} := fun z hz =>
    (differentiableAt_ordCesaroWeight hx hz).differentiableWithinAt
  exact hdiff.analyticOnNhd hopen s hs

private lemma integrable_LSeries_ordCesaroWeight (a : ℕ → ℂ)
    (hsum : LSeriesSummable a (3 / 2 : ℂ)) {x : ℝ} (hx : 0 < x) :
    Integrable (fun y : ℝ => LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I) *
      ordCesaroWeight x ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
  have hhs : Continuous (fun y : ℝ => (3 / 2 : ℂ) + (y : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hmel_cont : Continuous (fun y : ℝ => mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have h1 : Continuous (fun y : ℝ => ((3 / 2 : ℂ) + (y : ℂ) * I) + 1) := hhs.add continuous_const
    simp_rw [mellinCesaro, one_div]
    exact (hhs.mul h1).inv₀ fun y =>
      mul_ne_zero (Complex.ne_zero_of_re_pos (by simp))
        (Complex.ne_zero_of_re_pos (by simp; norm_num))
  have hvi : Integrable (fun y : ℝ => ‖mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I)‖) := by
    refine integrable_inv_one_add_sq.mono' hmel_cont.norm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), inv_eq_one_div]
    unfold mellinCesaro
    rw [norm_div, norm_one, norm_mul]
    have h1sq : (9 / 4 : ℝ) + y ^ 2 ≤ ‖(3 / 2 : ℂ) + (y : ℂ) * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have h2sq : (25 / 4 : ℝ) + y ^ 2 ≤ ‖((3 / 2 : ℂ) + (y : ℂ) * I) + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    have hprod_sq : (1 + y ^ 2) ^ 2 ≤ (‖(3 / 2 : ℂ) + (y : ℂ) * I‖ * ‖((3 / 2 : ℂ) + (y : ℂ) * I) + 1‖) ^ 2 := by
      rw [mul_pow]; nlinarith [mul_le_mul h1sq h2sq (by positivity) (sq_nonneg _), sq_nonneg y]
    have hprod : 1 + y ^ 2 ≤ ‖(3 / 2 : ℂ) + (y : ℂ) * I‖ * ‖((3 / 2 : ℂ) + (y : ℂ) * I) + 1‖ :=
      le_of_sq_le_sq hprod_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hprod
  have hcont_w : Continuous (fun y : ℝ => ordCesaroWeight x ((3 / 2 : ℂ) + (y : ℂ) * I)) :=
    hmel_cont.mul (hhs.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne')))
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term a (3 / 2 : ℂ) n‖) :=
    summable_norm_iff.mpr hsum
  have hcont_L : Continuous (fun y : ℝ => LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    unfold LSeries
    refine continuous_tsum (fun n => ?_) hsum_norm (fun n y => ?_)
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term_zero]; exact continuous_const
      · simp only [LSeries.term_of_ne_zero hn0]
        refine continuous_const.div (hhs.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun y => ?_
        rw [Ne, cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]; exact Or.inl hn0
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
  refine (hvi.const_mul ((∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * x ^ (3 / 2 : ℝ))).mono'
    (hcont_L.mul hcont_w).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_ordCesaroWeight hx]
  have hL_bd : ‖LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ ∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖ := by
    unfold LSeries
    have hsumm_y : Summable (fun n : ℕ => ‖LSeries.term a ((3 / 2 : ℂ) + (y : ℂ) * I) n‖) := by
      refine hsum_norm.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
    refine (norm_tsum_le_tsum_norm hsumm_y).trans_eq ?_
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [LSeries.term_of_ne_zero hn0, norm_div]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
  have hre : ((3 / 2 : ℂ) + (y : ℂ) * I).re = 3 / 2 := by simp
  rw [hre]
  calc ‖LSeries a ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * (‖mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * x ^ (3 / 2 : ℝ))
      ≤ (∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * (‖mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I)‖ * x ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hL_bd (by positivity)
    _ = (∑' n : ℕ, ‖LSeries.term a (3 / 2 : ℂ) n‖) * x ^ (3 / 2 : ℝ) *
          ‖mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I)‖ := by ring

private lemma norm_mellinCesaro_quarter_le_16_div_5 (y : ℝ) :
    ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 16 / 5 := by
  unfold mellinCesaro
  rw [norm_div, norm_one, norm_mul]
  have h1 : 1 / 4 ≤ ‖(1 / 4 : ℂ) + (y : ℂ) * I‖ := by
    have := Complex.re_le_norm ((1 / 4 : ℂ) + (y : ℂ) * I); simpa using this
  have h2 : 5 / 4 ≤ ‖((1 / 4 : ℂ) + (y : ℂ) * I) + 1‖ := by
    have := Complex.re_le_norm (((1 / 4 : ℂ) + (y : ℂ) * I) + 1); simp at this; linarith
  have hprod : 5 / 16 ≤ ‖(1 / 4 : ℂ) + (y : ℂ) * I‖ * ‖((1 / 4 : ℂ) + (y : ℂ) * I) + 1‖ := by nlinarith
  exact (div_le_div_of_nonneg_left zero_le_one (by norm_num) hprod).trans (by norm_num)

private lemma norm_mellinCesaro_quarter_le_inv_sq {y : ℝ} (hy : 1 ≤ |y|) :
    ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 1 / y ^ 2 := by
  unfold mellinCesaro
  rw [norm_div, norm_one, norm_mul]
  have h1 : |y| ≤ ‖(1 / 4 : ℂ) + (y : ℂ) * I‖ := by
    have := Complex.abs_im_le_norm ((1 / 4 : ℂ) + (y : ℂ) * I); simpa using this
  have h2 : |y| ≤ ‖((1 / 4 : ℂ) + (y : ℂ) * I) + 1‖ := by
    have := Complex.abs_im_le_norm (((1 / 4 : ℂ) + (y : ℂ) * I) + 1); simpa using this
  have hprod : y ^ 2 ≤ ‖(1 / 4 : ℂ) + (y : ℂ) * I‖ * ‖((1 / 4 : ℂ) + (y : ℂ) * I) + 1‖ := by
    have hsq : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
    nlinarith [abs_nonneg y]
  exact div_le_div_of_nonneg_left zero_le_one (by nlinarith [sq_abs y]) hprod

private lemma continuous_norm_mellinCesaro_quarter :
    Continuous (fun y : ℝ => ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖) := by
  unfold mellinCesaro
  have hs : Continuous (fun y : ℝ => (1 / 4 : ℂ) + (y : ℂ) * I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  exact (continuous_const.div (hs.mul (hs.add continuous_const)) fun y =>
    mul_ne_zero (Complex.ne_zero_of_re_pos (by simp))
      (Complex.ne_zero_of_re_pos (by simp; norm_num))).norm

private lemma norm_mellinCesaro_quarter_neg (y : ℝ) :
    ‖mellinCesaro ((1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * I)‖ =
      ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ := by
  have hc : (1 / 4 : ℂ) + ((-y : ℝ) : ℂ) * I = starRingEnd ℂ ((1 / 4 : ℂ) + (y : ℂ) * I) := by
    apply Complex.ext <;> simp
  unfold mellinCesaro
  rw [hc]
  have hmap : 1 / (starRingEnd ℂ ((1 / 4 : ℂ) + (y : ℂ) * I) * (starRingEnd ℂ ((1 / 4 : ℂ) + (y : ℂ) * I) + 1)) =
      starRingEnd ℂ (1 / (((1 / 4 : ℂ) + (y : ℂ) * I) * (((1 / 4 : ℂ) + (y : ℂ) * I) + 1))) := by
    simp [map_mul, map_add]
  rw [hmap, Complex.norm_conj]

private lemma integral_inv_sq_Icc_le_one {T : ℝ} (hT : 1 ≤ T) :
    ∫ y : ℝ in (1 : ℝ)..T, (1 : ℝ) / y ^ 2 ≤ 1 := by
  have hder : ∀ y ∈ Set.uIcc (1 : ℝ) T, HasDerivAt (fun t : ℝ => -(1 : ℝ) / t) ((1 : ℝ) / y ^ 2) y := by
    intro y hy
    rw [Set.uIcc_of_le hT] at hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    have h := (hasDerivAt_inv hy0).neg
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [div_eq_mul_inv]) |>.congr_deriv ?_
    ring
  have hcont : ContinuousOn (fun y : ℝ => (1 : ℝ) / y ^ 2) (Set.uIcc 1 T) :=
    continuousOn_const.div (continuousOn_pow 2) fun y hy => by
      rw [Set.uIcc_of_le hT] at hy; exact pow_ne_zero 2 (ne_of_gt (by linarith [hy.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  have hT_pos : 0 < T := by linarith
  have h1T : 0 < 1 / T := by positivity
  rw [neg_div, neg_div, div_one]; linarith

/-- Sharp 2-piece bound: `∫ y in -T..T, ‖mellinCesaro (1/4 + iy)‖ ≤ 9` for `1 ≤ T`. -/
theorem integral_norm_mellinCesaro_quarter_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ y : ℝ in -T..T, ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 9 := by
  have hc := continuous_norm_mellinCesaro_quarter
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-T) (-1)) (hc.intervalIntegrable (-1) T),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 1) (hc.intervalIntegrable 1 T)]
  have hmid : ∫ y : ℝ in (-1 : ℝ)..1, ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 32 / 5 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (hc.intervalIntegrable (-1) 1) intervalIntegrable_const fun y _ => norm_mellinCesaro_quarter_le_16_div_5 y
    norm_num at h; exact h
  have hright : ∫ y : ℝ in (1 : ℝ)..T, ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 1 := by
    have hcont_r : ContinuousOn (fun y : ℝ => (1 : ℝ) / y ^ 2) (Set.uIcc 1 T) :=
      continuousOn_const.div (continuousOn_pow 2) fun y hy => by
        rw [Set.uIcc_of_le hT] at hy; exact pow_ne_zero 2 (ne_of_gt (by linarith [hy.1]))
    have h := intervalIntegral.integral_mono_on (μ := volume) hT
      (hc.intervalIntegrable 1 T) hcont_r.intervalIntegrable fun y hy =>
        norm_mellinCesaro_quarter_le_inv_sq (by rw [abs_of_pos (by linarith [hy.1])]; exact hy.1)
    exact h.trans (integral_inv_sq_Icc_le_one hT)
  have hleft : ∫ y : ℝ in -T..(-1 : ℝ), ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 1 := by
    have hchg := intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := T)
      (fun y : ℝ => ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)
    simp_rw [norm_mellinCesaro_quarter_neg] at hchg
    rw [← hchg]; exact hright
  linarith

/-- Sharp 2-piece bound: `∫ y in -T..T, log (5 + |y|) * ‖mellinCesaro (1/4 + iy)‖ ≤ 26` for `1 ≤ T`. -/
theorem integral_log_mul_norm_mellinCesaro_quarter_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ y : ℝ in -T..T, Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 26 := by
  have hc : Continuous (fun y : ℝ => Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖) :=
    (Continuous.log (f := fun y : ℝ => 5 + |y|) (continuous_const.add continuous_abs)
      (fun y => by positivity)).mul continuous_norm_mellinCesaro_quarter
  have hlog6 : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (25 / 4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-T) (-1)) (hc.intervalIntegrable (-1) T),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 1) (hc.intervalIntegrable 1 T)]
  have hmid : ∫ y : ℝ in (-1 : ℝ)..1, Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 64 / 5 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (hc.intervalIntegrable (-1) 1) intervalIntegrable_const fun y hy => by
        have habs : |y| ≤ 1 := abs_le.mpr ⟨hy.1, hy.2⟩
        have hlg : Real.log (5 + |y|) ≤ 2 := (Real.log_le_log (by positivity) (by linarith)).trans hlog6
        exact mul_le_mul hlg (norm_mellinCesaro_quarter_le_16_div_5 y) (norm_nonneg _) (by norm_num)
    norm_num at h; exact h
  have hright : ∫ y : ℝ in (1 : ℝ)..T, Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 6 := by
    have hcont1 : ContinuousOn (fun y : ℝ => (2 : ℝ) * ((1 : ℝ) / y ^ 2)) (Set.uIcc 1 T) :=
      continuousOn_const.mul (continuousOn_const.div (continuousOn_pow 2) fun y hy => by
        rw [Set.uIcc_of_le hT] at hy; exact pow_ne_zero 2 (ne_of_gt (by linarith [hy.1])))
    have hcont2 : ContinuousOn (fun y : ℝ => (2 : ℝ) * y ^ (-(3 / 2 : ℝ))) (Set.uIcc 1 T) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun y hy => Or.inl (by
        rw [Set.uIcc_of_le hT] at hy; dsimp only [id]; linarith [hy.1]))
    have hcont12 : ContinuousOn (fun y : ℝ => (2 : ℝ) * ((1 : ℝ) / y ^ 2) + (2 : ℝ) * y ^ (-(3 / 2 : ℝ))) (Set.uIcc 1 T) :=
      hcont1.add hcont2
    have h := intervalIntegral.integral_mono_on (μ := volume) hT (hc.intervalIntegrable 1 T)
      hcont12.intervalIntegrable fun y hy => by
        have hy_pos : 0 < y := by linarith [hy.1]
        rw [abs_of_pos hy_pos]
        have h5y : 5 + y ≤ 6 * y := by linarith [hy.1]
        have hlg1 : Real.log (5 + y) ≤ Real.log 6 + Real.log y := by
          rw [← Real.log_mul (by norm_num) hy_pos.ne']; exact Real.log_le_log (by positivity) h5y
        have hlg2 : Real.log y ≤ 2 * y ^ (1 / 2 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (show 0 < y ^ (1 / 2 : ℝ) by positivity)
          rw [Real.log_rpow hy_pos] at h1; linarith
        have hlg : Real.log (5 + y) ≤ 2 + 2 * y ^ (1 / 2 : ℝ) := by linarith
        have hm := norm_mellinCesaro_quarter_le_inv_sq (by rw [abs_of_pos hy_pos]; exact hy.1)
        have hrw : y ^ (1 / 2 : ℝ) / y ^ 2 = y ^ (-(3 / 2 : ℝ)) := by
          rw [show y ^ 2 = y ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hy_pos]; congr 1; norm_num
        calc Real.log (5 + y) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖
            ≤ (2 + 2 * y ^ (1 / 2 : ℝ)) * (1 / y ^ 2) :=
              mul_le_mul hlg hm (norm_nonneg _) (by positivity)
          _ = 2 * (1 / y ^ 2) + 2 * (y ^ (1 / 2 : ℝ) / y ^ 2) := by ring
          _ = 2 * (1 / y ^ 2) + 2 * y ^ (-(3 / 2 : ℝ)) := by rw [hrw]
    rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    have h1 := integral_inv_sq_Icc_le_one hT
    have h2 := integral_rpow_neg_three_halves_Icc_le_two hT
    linarith
  have hleft : ∫ y : ℝ in -T..(-1 : ℝ), Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤ 6 := by
    have hchg := intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := T)
      (fun y : ℝ => Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)
    simp_rw [abs_neg, norm_mellinCesaro_quarter_neg] at hchg
    rw [← hchg]; exact hright
  linarith

/-- Sharp quarter-line left-edge bound for primitive `ψ ≠ 1` with `ordCesaroWeight`:
`≤ (6 * log f + 450) * x ^ (1/4)`. -/
private lemma left_edge_bound_LFunction_cesaro_sharp {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {x T' : ℝ} (hx : 0 < x) (hT' : 1 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
        (-(deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      (6 * Real.log (f : ℝ) + 450) * x ^ (1 / 4 : ℝ) := by
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  have hne_q : ∀ y : ℝ, DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I) ≠ 0 := fun y h0 => by
    have := hPrimLine f ψ hprim ((1 / 4 : ℂ) + (y : ℂ) * I) (by simp) (by simp; norm_num) h0
    simp at this
  have hcont_lhs : Continuous (fun y : ℝ =>
      (-(deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)) := by
    have hs : Continuous (fun y : ℝ => (1 / 4 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hL : Continuous (fun y : ℝ => DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I)) :=
      (DirichletCharacter.differentiable_LFunction hψ).continuous.comp hs
    have hdL : Continuous (fun y : ℝ => deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I)) :=
      ((DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn.comp_continuous
        hs (fun _ => Set.mem_univ _)
    have hw : Continuous (fun y : ℝ => ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (differentiableAt_ordCesaroWeight hx (by simp)).continuousAt.comp hs.continuousAt
    exact ((hdL.div hL hne_q).neg).mul hw
  have hcont1 : Continuous (fun y : ℝ =>
      ((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖) :=
    continuous_const.mul continuous_norm_mellinCesaro_quarter
  have hcont2 : Continuous (fun y : ℝ =>
      23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) :=
    continuous_const.mul ((Continuous.log (f := fun y : ℝ => 5 + |y|)
      (continuous_const.add continuous_abs) (fun y => by positivity)).mul continuous_norm_mellinCesaro_quarter)
  have hpt : ∀ y ∈ Set.Icc (-T') T',
      ‖(-(deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        x ^ (1 / 4 : ℝ) *
          (((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ +
            23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) := fun y _ => by
    rw [norm_mul, norm_neg, norm_ordCesaroWeight hx]
    have hre : ((1 / 4 : ℂ) + (y : ℂ) * I).re = 1 / 4 := by simp
    rw [hre]
    have hld := norm_logDeriv_LFunction_quarter_sharp ψ hprim hψ hPrimLine y
    calc ‖deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          (‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ * x ^ (1 / 4 : ℝ))
        ≤ ((7 / 2 : ℝ) * Real.log (f : ℝ) + 220 + 23 * Real.log (5 + |y|)) *
          (‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ * x ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hld (by positivity)
      _ = x ^ (1 / 4 : ℝ) *
          (((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ +
            23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) := by ring
  have hint_le : ‖∫ y : ℝ in -T'..T',
      (-(deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y : ℝ in -T'..T', x ^ (1 / 4 : ℝ) *
        (((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ +
          23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : -T' ≤ T')).trans ?_
    exact intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T' ≤ T')
      (hcont_lhs.norm.intervalIntegrable _ _)
      ((continuous_const.mul (hcont1.add hcont2)).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
  have h1 := integral_norm_mellinCesaro_quarter_le hT'
  have h2 := integral_log_mul_norm_mellinCesaro_quarter_le hT'
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  have hsum_le : ((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) *
      (∫ y : ℝ in -T'..T', ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖) +
      23 * (∫ y : ℝ in -T'..T', Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖) ≤
      ((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * 9 + 23 * 26 := by
    have ha := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ (7 / 2 : ℝ) * Real.log (f : ℝ) + 220)
    linarith
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hdiv6 : (((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * 9 + 23 * 26) / (2 * Real.pi) ≤
      6 * Real.log (f : ℝ) + 450 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in -T'..T', _‖
      ≤ (1 / (2 * Real.pi)) * (x ^ (1 / 4 : ℝ) * (((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * 9 + 23 * 26)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))) (by positivity)
    _ = ((((7 / 2 : ℝ) * Real.log (f : ℝ) + 220) * 9 + 23 * 26) / (2 * Real.pi)) * x ^ (1 / 4 : ℝ) := by ring
    _ ≤ (6 * Real.log (f : ℝ) + 450) * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hdiv6 (by positivity)

/-- Sharp quarter-line left-edge bound for `riemannZeta` with `ordCesaroWeight`:
`≤ 480 * x ^ (1/4)`. -/
private lemma left_edge_bound_zeta_cesaro_sharp
    (hRH : CitedPremises.RiemannZetaZerosOnLine) {x T' : ℝ} (hx : 0 < x) (hT' : 1 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
        (-(deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      480 * x ^ (1 / 4 : ℝ) := by
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  have hne_q : ∀ y : ℝ, riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) ≠ 0 := fun y h0 => by
    have hnt : ¬ ∃ n : ℕ, (1 / 4 : ℂ) + (y : ℂ) * I = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩; have := congrArg Complex.re hn; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hne1 : (1 / 4 : ℂ) + (y : ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this
    have := hRH _ h0 hnt hne1; simp at this
  have hcont_lhs : Continuous (fun y : ℝ =>
      (-(deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) /
          riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)) := by
    have hs : Continuous (fun y : ℝ => (1 / 4 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hZ : Continuous (fun y : ℝ => riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (analyticOn_riemannZeta _ (fun h => by have := congrArg Complex.re h; simp at this)).continuousAt.comp
          hs.continuousAt
    have hdZ : Continuous (fun y : ℝ => deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (analyticOn_riemannZeta _ (fun h => by have := congrArg Complex.re h; simp at this)).deriv.continuousAt.comp
          hs.continuousAt
    have hw : Continuous (fun y : ℝ => ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (differentiableAt_ordCesaroWeight hx (by simp)).continuousAt.comp hs.continuousAt
    exact ((hdZ.div hZ hne_q).neg).mul hw
  have hcont1 : Continuous (fun y : ℝ => (250 : ℝ) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖) :=
    continuous_const.mul continuous_norm_mellinCesaro_quarter
  have hcont2 : Continuous (fun y : ℝ =>
      23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) :=
    continuous_const.mul ((Continuous.log (f := fun y : ℝ => 5 + |y|)
      (continuous_const.add continuous_abs) (fun y => by positivity)).mul continuous_norm_mellinCesaro_quarter)
  have hpt : ∀ y ∈ Set.Icc (-T') T',
      ‖(-(deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I))) *
          ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
        x ^ (1 / 4 : ℝ) *
          ((250 : ℝ) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ +
            23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) := fun y _ => by
    rw [norm_mul, norm_neg, norm_ordCesaroWeight hx]
    have hre : ((1 / 4 : ℂ) + (y : ℂ) * I).re = 1 / 4 := by simp
    rw [hre]
    have hld := norm_logDeriv_zeta_quarter_sharp hRH y
    calc ‖deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I)‖ *
          (‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ * x ^ (1 / 4 : ℝ))
        ≤ (250 + 23 * Real.log (5 + |y|)) *
          (‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ * x ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right hld (by positivity)
      _ = x ^ (1 / 4 : ℝ) *
          ((250 : ℝ) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ +
            23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) := by ring
  have hint_le : ‖∫ y : ℝ in -T'..T',
      (-(deriv riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I) /
          riemannZeta ((1 / 4 : ℂ) + (y : ℂ) * I))) *
        ordCesaroWeight x ((1 / 4 : ℂ) + (y : ℂ) * I)‖ ≤
      ∫ y : ℝ in -T'..T', x ^ (1 / 4 : ℝ) *
        ((250 : ℝ) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖ +
          23 * (Real.log (5 + |y|) * ‖mellinCesaro ((1 / 4 : ℂ) + (y : ℂ) * I)‖)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith : -T' ≤ T')).trans ?_
    exact intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T' ≤ T')
      (hcont_lhs.norm.intervalIntegrable _ _)
      ((continuous_const.mul (hcont1.add hcont2)).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
  have h1 := integral_norm_mellinCesaro_quarter_le hT'
  have h2 := integral_log_mul_norm_mellinCesaro_quarter_le hT'
  have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hdiv6 : ((250 : ℝ) * 9 + 23 * 26) / (2 * Real.pi) ≤ 480 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in -T'..T', _‖
      ≤ (1 / (2 * Real.pi)) * (x ^ (1 / 4 : ℝ) * (250 * 9 + 23 * 26)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)
    _ = (((250 : ℝ) * 9 + 23 * 26) / (2 * Real.pi)) * x ^ (1 / 4 : ℝ) := by ring
    _ ≤ 480 * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hdiv6 (by positivity)

/-- Horizontal edge difference bound for `ordCesaroWeight` on `[1/4, 3/2]`. -/
private lemma horiz_diff_bound_cesaro_local (g : ℂ → ℂ) (C : ℝ) {x T' : ℝ} {M : ℕ}
    (hx : 0 < x) (hM : 2 ≤ M) (hTM1 : (M : ℝ) ≤ T') (hC : 0 ≤ C)
    (hbd : ∀ xr yr : ℝ, 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
      ‖g ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ C * (M : ℝ)) :
    ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) *
          ordCesaroWeight x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + (T' : ℂ) * I)) *
          ordCesaroWeight x ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤
      ((5 / 4 : ℝ) * C * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by lia)
  have hnorm_fac : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hsingle : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
      ‖∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + (yr : ℂ) * I)) *
          ordCesaroWeight x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        (5 / 4 : ℝ) * (C * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / (M : ℝ)) := fun yr hyr => by
    have hyr_abs : (M : ℝ) ≤ |yr| := by
      rcases hyr with rfl | rfl
      · exact hTM1.trans (le_abs_self _)
      · rw [abs_neg]; exact hTM1.trans (le_abs_self _)
    have hpt : ∀ xr ∈ Set.uIoc (1 / 4 : ℝ) (3 / 2),
        ‖(-g ((xr : ℂ) + (yr : ℂ) * I)) * ordCesaroWeight x ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          C * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / (M : ℝ) := fun xr hxr => by
      rw [Set.uIoc_of_le (by norm_num)] at hxr
      rw [norm_mul, norm_neg, norm_ordCesaroWeight hx]
      have hre : ((xr : ℂ) + (yr : ℂ) * I).re = xr := by simp
      rw [hre]
      have hg := hbd xr yr hxr.1.le hxr.2 hyr
      have hm : ‖mellinCesaro ((xr : ℂ) + (yr : ℂ) * I)‖ ≤ 1 / (M : ℝ) ^ 2 := by
        unfold mellinCesaro
        rw [norm_div, norm_one, norm_mul]
        have h1 : (M : ℝ) ≤ ‖(xr : ℂ) + (yr : ℂ) * I‖ :=
          hyr_abs.trans (by simpa using Complex.abs_im_le_norm ((xr : ℂ) + (yr : ℂ) * I))
        have h2 : (M : ℝ) ≤ ‖((xr : ℂ) + (yr : ℂ) * I) + 1‖ :=
          hyr_abs.trans (by simpa using Complex.abs_im_le_norm (((xr : ℂ) + (yr : ℂ) * I) + 1))
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      have hx_le : x ^ xr ≤ max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) := by
        rcases le_or_gt 1 x with hx1 | hx1
        · exact (Real.rpow_le_rpow_of_exponent_le hx1 hxr.2).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hxr.1.le).trans (le_max_left _ _)
      have hprod : ‖mellinCesaro ((xr : ℂ) + (yr : ℂ) * I)‖ * x ^ xr ≤
          (1 / (M : ℝ) ^ 2) * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) :=
        mul_le_mul hm hx_le (by positivity) (by positivity)
      calc ‖g ((xr : ℂ) + (yr : ℂ) * I)‖ * (‖mellinCesaro ((xr : ℂ) + (yr : ℂ) * I)‖ * x ^ xr)
          ≤ (C * (M : ℝ)) * ((1 / (M : ℝ) ^ 2) * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ))) :=
            mul_le_mul hg hprod (by positivity) (by positivity)
        _ = C * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / (M : ℝ) := by field_simp [hM_pos.ne']
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show |(3 / 2 : ℝ) - 1 / 4| = 5 / 4 by norm_num] at h
    exact h.trans_eq (by ring)
  rw [norm_mul, hnorm_fac]
  have htri := norm_sub_le
    (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) *
      ordCesaroWeight x ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I))
    (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), (-g ((xr : ℂ) + (T' : ℂ) * I)) *
      ordCesaroWeight x ((xr : ℂ) + (T' : ℂ) * I))
  have h1 := hsingle (-T') (Or.inr rfl)
  have h2 := hsingle T' (Or.inl rfl)
  calc (1 / (2 * Real.pi)) * ‖_‖
      ≤ (1 / (2 * Real.pi)) * (2 * ((5 / 4 : ℝ) * (C * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / (M : ℝ)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((5 / 4 : ℝ) * C * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ) := by ring

/-- **Linear Weight Sharp Explicit Formula (Primitive `ψ ≠ 1`, `Re(s) = 3/2 → 1/4`)**:
for any `x > 0` and `ε > 0`, there exists a finite set `S` of critical zeros of `L(·, ψ)` with
`‖smoothedPsiChar cesaroKernel x ψ‖ ≤ (∑ ρ ∈ S, m_ρ / ‖ρ * (ρ + 1)‖) * √x + (6 * log f + 450) * x^(1/4) + ε`. -/
theorem norm_smoothedPsiChar_cesaro_le_zeroSum {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) ∧
      ‖smoothedPsiChar cesaroKernel x ψ‖ ≤
        (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) *
          Real.sqrt x + (6 * Real.log (f : ℝ) + 450) * x ^ (1 / 4 : ℝ) + ε := by
  classical
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  have hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    fun s hs0 hs1 hz => hPrimLine f ψ hprim s hs0 hs1 hz
  let FL : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)) * ordCesaroWeight x s
  have hgood : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 :=
    fun M hM => exists_good_shift_height_LFunction ψ hψ hLine (by exact_mod_cast hM)
  let Tseq : ℕ → ℝ := fun M => if hM : 2 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM
    · exact (Classical.choose_spec (hgood M hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  have hFL_int : Integrable (fun y : ℝ => FL ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have h1 := integrable_LSeries_ordCesaroWeight (↗ψ * ↗Λ)
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ (by simp; norm_num)) hx
    refine h1.congr (Eventually.of_forall fun y => ?_)
    have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
    dsimp [FL]; rw [LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction ψ hre]
  have htend_V1 : Tendsto (fun M : ℕ =>
      ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -Tseq M..Tseq M, FL ((3 / 2 : ℂ) + (y : ℂ) * I)‖)
      atTop (𝓝 ‖smoothedPsiChar cesaroKernel x ψ‖) := by
    have hv := smoothedPsiChar_cesaro_eq_vertical_integral ψ hx
    have heq_int : ∫ y : ℝ, FL ((3 / 2 : ℂ) + (y : ℂ) * I) =
        ∫ y : ℝ, (-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I) :=
      integral_congr_ae (Eventually.of_forall fun y => by dsimp [FL, ordCesaroWeight]; ring)
    have ht := ((intervalIntegral_tendsto_integral hFL_int hTseq_bot hTseq_top).const_mul
      (1 / (2 * (Real.pi : ℂ)))).norm
    rwa [heq_int, ← hv] at ht
  set C_hor : ℝ := 3000 * (Real.log (f : ℝ) + 16) ^ 2
  let errSeq : ℕ → ℝ := fun M =>
    ((5 / 4 : ℝ) * C_hor * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ)
  have htend_err : Tendsto errSeq atTop (𝓝 0) := by
    dsimp [errSeq]; exact tendsto_const_div_nat_zero' _
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp htend_V1) (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp htend_err) (ε / 2) (by linarith)
  set M : ℕ := max 2 (max M₁ M₂)
  have hM : 2 ≤ M := le_max_left _ _
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = Tseq M ∨ yr = -Tseq M) →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
    dsimp [Tseq]; simp only [hM, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_ge2 : 2 ≤ T' := le_trans (by exact_mod_cast hM) hTM1
  have hV1_close : ‖smoothedPsiChar cesaroKernel x ψ‖ ≤
      ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((3 / 2 : ℂ) + (y : ℂ) * I)‖ + ε / 2 := by
    have h := hM₁ M (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, abs_lt] at h; linarith
  have herr_small : errSeq M ≤ ε / 2 := by
    have h := hM₂ M (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [errSeq, C_hor]; positivity)] at h
    exact h.le
  let stripSpec := fun n : ℤ => local_expansion_LFunction_at_height ψ hψ ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_strip n := fun n ρ hb hz => by
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ DirichletCharacter.LFunction ψ ρ = 0)
  have hS_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 := fun ρ hρ => by
    have h := (Finset.mem_filter.mp hρ).2; exact ⟨h.1, h.2.2.2⟩
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (1 / 4 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ DirichletCharacter.LFunction ψ ρ = 0) := fun ρ => by
    constructor
    · intro hρ
      have h := (Finset.mem_filter.mp hρ).2
      exact ⟨by linarith [h.1], by linarith [h.1], h.2.1, h.2.2.1, h.2.2.2⟩
    · rintro ⟨hre1, _, him1, him2, hz⟩
      have hre_lt1 : ρ.re < 1 := by
        by_contra hge1
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (not_lt.mp hge1) hz
      have hhalf : ρ.re = 1 / 2 := hLine ρ (by linarith) hre_lt1 hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, ?_, ?_⟩, hhalf, him1, him2, hz⟩
      · simp only [Finset.mem_Icc]
        have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
        constructor
        · have : (-(M : ℤ) - 2 : ℝ) < (Int.floor ρ.im : ℝ) := by push_cast; linarith
          have hgtZ : -(M : ℤ) - 2 < Int.floor ρ.im := by exact_mod_cast this
          lia
        · have : (Int.floor ρ.im : ℝ) < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith
          have hltZ : Int.floor ρ.im < (M : ℤ) + 1 := by exact_mod_cast this
          lia
      · refine hZ_strip_mem (Int.floor ρ.im) ρ ?_ hz
        rw [Metric.mem_closedBall, Complex.dist_eq]
        have hre_sub : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).re = -(3 / 2 : ℝ) := by
          simp [hhalf]; norm_num
        have him_sub : |(ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
          simp only [sub_im, add_im, Complex.im_ofNat, zero_add, mul_im, ofReal_re, I_im, mul_one,
            ofReal_im, I_re, mul_zero, add_zero]
          have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
          rw [abs_le]; constructor <;> linarith
        have hsq : ‖ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hre_sub]
          have : ((ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            nlinarith [abs_le.mp him_sub]
          nlinarith
        exact le_of_sq_le_sq hsq (by norm_num)
  let res : ℂ → ℂ := fun p => -((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℂ) * ordCesaroWeight x p)
  have hrect_ne0 : ∀ s ∈ (Set.Icc (1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ),
      DirichletCharacter.LFunction ψ s ≠ 0 := by
    rintro s ⟨hsR, hsS⟩ h0
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1', hx2'⟩, ⟨hy1, hy2⟩⟩
    rcases eq_or_lt_of_le hx1' with hxeq1 | hxlt1
    · have := hLine s (by linarith) (by linarith) h0; linarith
    · rcases eq_or_lt_of_le hx2' with hxeq2 | hxlt2
      · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by linarith) h0
      · rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
        · have hh := (hTM_hor s.re (-T') hx1' hx2' (Or.inr rfl)).1
          have hs_bot : ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s := by apply Complex.ext <;> simp [← hyeq1]
          rw [hs_bot] at hh; exact hh h0
        · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
          · have hh := (hTM_hor s.re T' hx1' hx2' (Or.inl rfl)).1
            have hs_top : ((s.re : ℂ) + (T' : ℂ) * I) = s := by apply Complex.ext <;> simp [hyeq2]
            rw [hs_top] at hh; exact hh h0
          · exact hsS ((hS_iff s).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, h0⟩)
  have hFL_diff : DifferentiableOn ℂ FL
      ((Set.Icc (1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_zeros : Set ℂ)) := fun s hs => by
    have hne0 := hrect_ne0 s hs
    have hs_re : 0 < s.re := by
      have hmem := hs.1; rw [mem_reProdIm, Set.mem_Icc] at hmem; linarith [hmem.1.1]
    have hanL : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) s :=
      (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ s (Set.mem_univ s)
    exact (((hanL.deriv.differentiableAt.fun_div hanL.differentiableAt hne0).fun_neg).fun_mul
      (differentiableAt_ordCesaroWeight hx hs_re)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_zeros, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, FL s = res p / (s - p) + g s := fun p hp => by
    have hp_re : 0 < p.re := by linarith [(hS_crit p hp).1]
    have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) Set.univ :=
      (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd isOpen_univ
    have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, DirichletCharacter.LFunction ψ z = 0 := fun hev => by
      have hzero2 := hanL.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ p) hev (Set.mem_univ 2)
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by norm_num) hzero2
    obtain ⟨g₀, hg₀, hld⟩ := logDeriv_eq_order_div_add_analytic _ p (hanL p (Set.mem_univ p)) hnot_zero
    exact neg_mul_eq_residue_div_add_analytic hg₀ (analyticAt_ordCesaroWeight hx hp_re)
      (hld.mono fun _ hs => hs.2)
  have hres_eq := residue_rectangle_simple_poles FL (1 / 4) (3 / 2) (-T') T' S_zeros res
    (by norm_num) (by linarith)
    (fun p hp => by rcases (hS_iff p).mp hp with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hFL_diff hpoles
  have hshift := contour_vertical_shift_identity (1 / 4) (3 / 2) (-T') T' FL
    (∑ p ∈ S_zeros, res p) hres_eq
  have hR_bound : ‖∑ p ∈ S_zeros, res p‖ ≤
      (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) *
        Real.sqrt x := by
    calc ‖∑ p ∈ S_zeros, res p‖
        ≤ ∑ p ∈ S_zeros, ‖res p‖ := norm_sum_le _ _
      _ = (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) *
            Real.sqrt x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          dsimp [res]
          rw [norm_neg, norm_mul, Complex.norm_natCast, norm_ordCesaroWeight hx,
            (hS_crit ρ hρ).1, ← Real.sqrt_eq_rpow, mellinCesaro, norm_div, norm_one]
          ring
  have hV0_bound := left_edge_bound_LFunction_cesaro_sharp ψ hprim hψ hPrimLine hx (by linarith : 1 ≤ T')
  have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
    have hsq_le : (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 ≤
        (Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ) := by
      have h680 : Real.log 680 ≤ 8 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h8 := pow_le_pow_left₀ (by norm_num) h1 8
        rw [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * 1 = 8 by norm_num] at h8
        have : (680 : ℝ) ≤ (27 / 10 : ℝ) ^ (8 : ℕ) := by norm_num
        linarith
      have hM3 : Real.log ((M : ℝ) + 3) ≤ 8 * (M : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < ((M : ℝ) + 3) ^ (1 / 4 : ℝ) by positivity)
        rw [Real.log_rpow (by positivity)] at h1
        have h2 : ((M : ℝ) + 3) ^ (1 / 4 : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
          have h16 : (16 * (M : ℝ)) ^ (1 / 4 : ℝ) = 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
            have : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
            rw [this]
          exact (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans_eq h16
        linarith
      have hMq1 : 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
      have hL : Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) ≤
          (Real.log (f : ℝ) + 16) * (M : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        have : Real.log (f : ℝ) ≤ Real.log (f : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) :=
          le_mul_of_one_le_right hlogf_nn hMq1
        nlinarith
      have hlog_nn : 0 ≤ Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) :=
        add_nonneg hlogf_nn (Real.log_nonneg (by linarith))
      have hsq1 := pow_le_pow_left₀ hlog_nn hL 2
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity),
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at hsq1
      have hhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      exact hsq1.trans (mul_le_mul_of_nonneg_left hhalf (sq_nonneg _))
    dsimp [FL, errSeq, C_hor]
    refine horiz_diff_bound_cesaro_local
      (fun s => deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)
      (3000 * (Real.log (f : ℝ) + 16) ^ 2) hx hM hTM1 (by positivity) fun xr yr hx1' hx2' hyr => ?_
    exact ((hTM_hor xr yr hx1' hx2' hyr).2).trans
      (by calc 3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2
            ≤ 3000 * ((Real.log (f : ℝ) + 16) ^ 2 * (M : ℝ)) := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
          _ = (3000 * (Real.log (f : ℝ) + 16) ^ 2) * (M : ℝ) := by ring)
  have h14_cast : (((1 / 4 : ℝ) : ℂ)) = (1 / 4 : ℂ) := by norm_num
  have h32_cast : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [h14_cast, h32_cast] at hshift
  refine ⟨S_zeros, hS_crit, ?_⟩
  rw [hshift] at hV1_close
  have htri1 := norm_add_le
    ((∑ p ∈ S_zeros, res p) +
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((1 / 4 : ℂ) + (y : ℂ) * I))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I))))
  have htri2 := norm_add_le (∑ p ∈ S_zeros, res p)
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((1 / 4 : ℂ) + (y : ℂ) * I))
  dsimp [FL] at htri1 htri2 hV1_close hH_tot
  linarith

/-- **Linear Weight Sharp Explicit Formula (`riemannZeta`, `Re(s) = 3/2 → 1/4`)**:
for any `x > 0` and `ε > 0`, there exists a finite set `S` of critical zeros of `ζ` with
`|smoothedPsiAll cesaroKernel x - x / 2| ≤ (∑ ρ ∈ S, m_ρ / ‖ρ * (ρ + 1)‖) * √x + 480 * x^(1/4) + ε`. -/
theorem abs_smoothedPsiAll_cesaro_sub_half_le_zeroSum
    (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0) ∧
      |smoothedPsiAll cesaroKernel x - x / 2| ≤
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖) *
          Real.sqrt x + 480 * x ^ (1 / 4 : ℝ) + ε := by
  classical
  let FZ : ℂ → ℂ := fun s => (-(deriv riemannZeta s / riemannZeta s)) * ordCesaroWeight x s
  have hgood : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
            riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3000 * Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 :=
    fun M hM => exists_good_shift_height_zeta hRH (by exact_mod_cast hM)
  let Tseq : ℕ → ℝ := fun M => if hM : 2 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM
    · exact (Classical.choose_spec (hgood M hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  have hFZ_int : Integrable (fun y : ℝ => FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    have h1 := integrable_LSeries_ordCesaroWeight (↗Λ)
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; norm_num)) hx
    refine h1.congr (Eventually.of_forall fun y => ?_)
    have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
    dsimp [FZ]; rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, neg_div]
  have htend_V1 : Tendsto (fun M : ℕ =>
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -Tseq M..Tseq M, FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        ((x / 2 : ℝ) : ℂ)‖)
      atTop (𝓝 |smoothedPsiAll cesaroKernel x - x / 2|) := by
    have hv := smoothedPsiAll_cesaro_eq_vertical_integral hx
    have heq_int : ∫ y : ℝ, FZ ((3 / 2 : ℂ) + (y : ℂ) * I) =
        ∫ y : ℝ, (-(deriv riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((3 / 2 : ℂ) + (y : ℂ) * I))) *
          mellinCesaro ((3 / 2 : ℂ) + (y : ℂ) * I) *
          (x : ℂ) ^ ((3 / 2 : ℂ) + (y : ℂ) * I) :=
      integral_congr_ae (Eventually.of_forall fun y => by dsimp [FZ, ordCesaroWeight]; ring)
    have ht := (((intervalIntegral_tendsto_integral hFZ_int hTseq_bot hTseq_top).const_mul
      (1 / (2 * (Real.pi : ℂ)))).sub_const ((x / 2 : ℝ) : ℂ)).norm
    rw [heq_int, ← hv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht
    exact ht
  set C_hor : ℝ := 3000 * 676
  let errSeq : ℕ → ℝ := fun M =>
    ((5 / 4 : ℝ) * C_hor * max (x ^ (1 / 4 : ℝ)) (x ^ (3 / 2 : ℝ)) / Real.pi) / (M : ℝ)
  have htend_err : Tendsto errSeq atTop (𝓝 0) := by
    dsimp [errSeq]; exact tendsto_const_div_nat_zero' _
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp htend_V1) (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp htend_err) (ε / 2) (by linarith)
  set M : ℕ := max 2 (max M₁ M₂)
  have hM : 2 ≤ M := le_max_left _ _
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = Tseq M ∨ yr = -Tseq M) →
        riemannZeta ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv riemannZeta ((xr : ℂ) + (yr : ℂ) * I) /
            riemannZeta ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3000 * Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 := by
    dsimp [Tseq]; simp only [hM, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_ge2 : 2 ≤ T' := le_trans (by exact_mod_cast hM) hTM1
  have hV1_close : |smoothedPsiAll cesaroKernel x - x / 2| ≤
      ‖(1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) -
        ((x / 2 : ℝ) : ℂ)‖ + ε / 2 := by
    have h := hM₁ M (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, abs_lt] at h; linarith
  have herr_small : errSeq M ≤ ε / 2 := by
    have h := hM₂ M (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [errSeq, C_hor]; positivity)] at h
    exact h.le
  let stripSpec := fun n : ℤ => local_expansion_zeta_at_height ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      ρ ≠ 1 → riemannZeta ρ = 0 → ρ ∈ Z_strip n := fun n ρ hb hne1 hz => by
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hne1, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ riemannZeta ρ = 0)
  have hS_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0 := fun ρ hρ => by
    have h := (Finset.mem_filter.mp hρ).2; exact ⟨h.1, h.2.2.2⟩
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (1 / 4 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ≠ 1 ∧ riemannZeta ρ = 0) := fun ρ => by
    constructor
    · intro hρ
      have h := (Finset.mem_filter.mp hρ).2
      have hne1 : ρ ≠ 1 := fun h1 => by rw [h1] at h; norm_num at h
      exact ⟨by linarith [h.1], by linarith [h.1], h.2.1, h.2.2.1, hne1, h.2.2.2⟩
    · rintro ⟨hre1, _, him1, him2, hne1, hz⟩
      have hnot_triv : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩
        have hre := congrArg Complex.re hn; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hhalf : ρ.re = 1 / 2 := hRH ρ hz hnot_triv hne1
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, ?_, ?_⟩, hhalf, him1, him2, hz⟩
      · simp only [Finset.mem_Icc]
        have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
        constructor
        · have : (-(M : ℤ) - 2 : ℝ) < (Int.floor ρ.im : ℝ) := by push_cast; linarith
          have hgtZ : -(M : ℤ) - 2 < Int.floor ρ.im := by exact_mod_cast this
          lia
        · have : (Int.floor ρ.im : ℝ) < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith
          have hltZ : Int.floor ρ.im < (M : ℤ) + 1 := by exact_mod_cast this
          lia
      · refine hZ_strip_mem (Int.floor ρ.im) ρ ?_ hne1 hz
        rw [Metric.mem_closedBall, Complex.dist_eq]
        have hre_sub : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).re = -(3 / 2 : ℝ) := by
          simp [hhalf]; norm_num
        have him_sub : |(ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
          simp only [sub_im, add_im, Complex.im_ofNat, zero_add, mul_im, ofReal_re, I_im, mul_one,
            ofReal_im, I_re, mul_zero, add_zero]
          have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
          rw [abs_le]; constructor <;> linarith
        have hsq : ‖ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hre_sub]
          have : ((ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            nlinarith [abs_le.mp him_sub]
          nlinarith
        exact le_of_sq_le_sq hsq (by norm_num)
  have h1_notS : (1 : ℂ) ∉ S_zeros := fun h => ((hS_iff 1).mp h).2.2.2.2.1 rfl
  let S_poles : Finset ℂ := insert (1 : ℂ) S_zeros
  let res : ℂ → ℂ := fun p =>
    if p = 1 then ((x / 2 : ℝ) : ℂ)
    else -((analyticOrderNatAt riemannZeta p : ℂ) * ordCesaroWeight x p)
  have hrect_regular : ∀ s ∈ (Set.Icc (1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ),
      s ≠ 1 ∧ riemannZeta s ≠ 0 := by
    rintro s ⟨hsR, hsP⟩
    have hs1 : s ≠ 1 := fun h1 => hsP (by rw [h1]; exact Finset.mem_insert_self 1 S_zeros)
    refine ⟨hs1, fun h0 => ?_⟩
    have hsZ : s ∉ S_zeros := fun hz => hsP (Finset.mem_insert_of_mem hz)
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1', hx2'⟩, ⟨hy1, hy2⟩⟩
    rcases eq_or_lt_of_le hx1' with hxeq1 | hxlt1
    · have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩; have := congrArg Complex.re hn; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n]
      have := hRH s h0 hnt hs1; linarith
    · rcases eq_or_lt_of_le hx2' with hxeq2 | hxlt2
      · exact riemannZeta_ne_zero_of_one_lt_re (by linarith) h0
      · rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
        · have hh := (hTM_hor s.re (-T') hx1' hx2' (Or.inr rfl)).1
          have hs_bot : ((s.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = s := by apply Complex.ext <;> simp [← hyeq1]
          rw [hs_bot] at hh; exact hh h0
        · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
          · have hh := (hTM_hor s.re T' hx1' hx2' (Or.inl rfl)).1
            have hs_top : ((s.re : ℂ) + (T' : ℂ) * I) = s := by apply Complex.ext <;> simp [hyeq2]
            rw [hs_top] at hh; exact hh h0
          · exact hsZ ((hS_iff s).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, hs1, h0⟩)
  have hFZ_diff : DifferentiableOn ℂ FZ
      ((Set.Icc (1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ)) := fun s hs => by
    rcases hrect_regular s hs with ⟨hs1, hne0⟩
    have hs_re : 0 < s.re := by
      have hmem := hs.1; rw [mem_reProdIm, Set.mem_Icc] at hmem; linarith [hmem.1.1]
    have hanz : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
    exact (((hanz.deriv.differentiableAt.fun_div hanz.differentiableAt hne0).fun_neg).fun_mul
      (differentiableAt_ordCesaroWeight hx hs_re)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, FZ s = res p / (s - p) + g s := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hpZ
    · obtain ⟨g₁, hg₁, hpole1⟩ := neg_logDeriv_riemannZeta_near_one
      obtain ⟨G, hG, hev⟩ := pos_mul_eq_residue_div_add_analytic hg₁
        (analyticAt_ordCesaroWeight hx (by simp)) hpole1
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      dsimp [FZ, res]; simp only [↓reduceIte]
      rw [one_mul, ordCesaroWeight_one] at hs; exact hs
    · rcases (hS_iff p).mp hpZ with ⟨hp_re14, _, _, _, hp_ne1, _⟩
      have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, riemannZeta z = 0 := fun hev => by
        have hev1 : riemannZeta₁ =ᶠ[𝓝 p] 0 := by
          filter_upwards [hev, isOpen_ne.mem_nhds hp_ne1] with z hz hz1
          have h1 := riemannZeta_eq_inv_sub_mul hz1
          rw [hz, eq_comm, mul_eq_zero] at h1
          exact h1.resolve_left (inv_ne_zero (sub_ne_zero.mpr hz1))
        have han1 : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
          differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
        have h01 := han1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          convex_univ.isPreconnected (Set.mem_univ p) hev1 (Set.mem_univ (1 : ℂ))
        rw [riemannZeta₁_one, Pi.zero_apply] at h01
        exact one_ne_zero h01
      obtain ⟨g₀, hg₀, hld⟩ := logDeriv_eq_order_div_add_analytic _ p
        (analyticOn_riemannZeta p hp_ne1) hnot_zero
      obtain ⟨G, hG, hev⟩ := neg_mul_eq_residue_div_add_analytic hg₀
        (analyticAt_ordCesaroWeight hx (by linarith)) (hld.mono fun _ hs => hs.2)
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      simpa [FZ, res, hp_ne1] using hs
  have hres_eq := residue_rectangle_simple_poles FZ (1 / 4) (3 / 2) (-T') T' S_poles res
    (by norm_num) (by linarith)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hpZ
      · exact ⟨by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩
      · rcases (hS_iff p).mp hpZ with ⟨h1, h2, h3, h4, _, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hFZ_diff hpoles
  have hshift := contour_vertical_shift_identity (1 / 4) (3 / 2) (-T') T' FZ
    (∑ p ∈ S_poles, res p) hres_eq
  have hres_split : ∑ p ∈ S_poles, res p =
      ((x / 2 : ℝ) : ℂ) + ∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ) := by
    dsimp [S_poles]; rw [Finset.sum_insert h1_notS]
    congr 1
    · simp [res]
    · refine Finset.sum_congr rfl fun ρ hρ => by simp [res, ((hS_iff ρ).mp hρ).2.2.2.2.1]
  have hR_bound : ‖∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ)‖ ≤
      (∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖) * Real.sqrt x := by
    calc ‖∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ)‖
        ≤ ∑ ρ ∈ S_zeros, ‖-((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ)‖ := norm_sum_le _ _
      _ = (∑ ρ ∈ S_zeros, (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ * (ρ + 1)‖) * Real.sqrt x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ρ hρ => ?_
          rw [norm_neg, norm_mul, Complex.norm_natCast, norm_ordCesaroWeight hx,
            (hS_crit ρ hρ).1, ← Real.sqrt_eq_rpow, mellinCesaro, norm_div, norm_one]; ring
  have hV0_bound := left_edge_bound_zeta_cesaro_sharp hRH hx (by linarith : 1 ≤ T')
  have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
    have hsq_le : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ^ 2 ≤ 676 * (M : ℝ) := by
      have h1440 : Real.log 1440 ≤ 10 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h10 := pow_le_pow_left₀ (by norm_num) h1 10
        rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * 1 = 10 by norm_num] at h10
        have : (1440 : ℝ) ≤ (5 / 2 : ℝ) ^ (10 : ℕ) := by norm_num
        linarith
      have hM3 : Real.log ((M : ℝ) + 3) ≤ 8 * (M : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < ((M : ℝ) + 3) ^ (1 / 4 : ℝ) by positivity)
        rw [Real.log_rpow (by positivity)] at h1
        have h2 : ((M : ℝ) + 3) ^ (1 / 4 : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
          have h16 : (16 * (M : ℝ)) ^ (1 / 4 : ℝ) = 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
            have : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
              rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
            rw [this]
          exact (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)).trans_eq h16
        linarith
      have hMq1 : 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
      have hL : Real.log (1440 * ((M : ℝ) + 3) ^ 2) ≤ 26 * (M : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast; linarith
      have hlog_nn : 0 ≤ Real.log (1440 * ((M : ℝ) + 3) ^ 2) := Real.log_nonneg (by nlinarith)
      have hsq1 := pow_le_pow_left₀ hlog_nn hL 2
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul (by positivity),
        show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at hsq1
      have hhalf : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
      nlinarith
    dsimp [FZ, errSeq, C_hor]
    refine horiz_diff_bound_cesaro_local (fun s => deriv riemannZeta s / riemannZeta s) (3000 * 676)
      hx hM hTM1 (by norm_num) fun xr yr hx1' hx2' hyr => ?_
    exact ((hTM_hor xr yr hx1' hx2' hyr).2).trans (by linarith)
  have h14_cast : (((1 / 4 : ℝ) : ℂ)) = (1 / 4 : ℂ) := by norm_num
  have h32_cast : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [h14_cast, h32_cast] at hshift
  have hshift_sub :
      (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((3 / 2 : ℂ) + (y : ℂ) * I)) - ((x / 2 : ℝ) : ℂ) =
        (∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ)) +
        (1 / (2 * (Real.pi : ℂ))) * (∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I)) +
        (I / (2 * (Real.pi : ℂ))) *
          ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
           (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))) := by
    rw [hshift, hres_split]; ring
  refine ⟨S_zeros, hS_crit, ?_⟩
  rw [hshift_sub] at hV1_close
  have htri1 := norm_add_le
    ((∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ)) +
      (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (1 / 4 : ℝ)..(3 / 2), FZ ((xr : ℂ) + (T' : ℂ) * I))))
  have htri2 := norm_add_le
    (∑ ρ ∈ S_zeros, -((analyticOrderNatAt riemannZeta ρ : ℂ) * ordCesaroWeight x ρ))
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FZ ((1 / 4 : ℂ) + (y : ℂ) * I))
  dsimp [FZ] at htri1 htri2 hV1_close hH_tot
  linarith

/-! ## Section 6: Progression Reduction to Primitive Characters, Coprime Chain Removal & Exported Bounds -/

section
open scoped Classical

/-- Coprime-restricted smoothed character sum `∑_{1 ≤ n ≤ x, (n, K) = 1} χ(n) Λ(n) Φ(n / x)`. -/
def smoothedPsiCharCoprime (Φ : ℝ → ℝ) (x : ℝ) (K : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x),
    if Nat.Coprime n K then χ (n : ZMod d) * (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ) else 0

/-- Coprime-restricted smoothed arithmetic progression sum
`∑_{1 ≤ n ≤ x, (n, K) = 1, n ≡ r (mod d)} Λ(n) Φ(n / x)`. -/
def smoothedPsiAPCoprime (Φ : ℝ → ℝ) (x : ℝ) (K d r : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x),
    if Nat.Coprime n K ∧ n % d = r % d then Λ n * Φ ((n : ℝ) / x) else 0

/-- Exact bridge from `smoothedPsiAPCoprime` (`K = 1`, `r = N`) to the `Finset.range N` progression sum
used by `OrdinaryBudget.progressionSum`. -/
theorem smoothedPsiAPCoprime_one_eq_range_dvd (Φ : ℝ → ℝ) (hΦ1 : Φ 1 = 0) (N d : ℕ) :
    smoothedPsiAPCoprime Φ (N : ℝ) 1 d N =
      ∑ n ∈ (Finset.range N).filter (fun n => d ∣ N - n), Λ n * Φ ((n : ℝ) / (N : ℝ)) := by
  unfold smoothedPsiAPCoprime
  rw [Nat.floor_natCast]
  have hdvd_iff : ∀ n : ℕ, n ≤ N → (n % d = N % d ↔ d ∣ N - n) := fun n hn => by
    constructor
    · intro hmod
      have hle_div : n / d ≤ N / d := Nat.div_le_div_right hn
      refine ⟨N / d - n / d, ?_⟩
      have h1 := Nat.div_add_mod N d
      have h2 := Nat.div_add_mod n d
      have hmul : d * (N / d - n / d) = d * (N / d) - d * (n / d) := Nat.mul_sub_left_distrib d _ _
      lia
    · rintro ⟨k, hk⟩
      have hN : N = n + d * k := by lia
      rw [hN, Nat.add_mul_mod_self_left]
  rw [Finset.sum_filter]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    have hN_not : N ∉ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; lia
    have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia
    have h0_not : 0 ∉ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; lia
    rw [hIcc, Finset.sum_insert hN_not, hrange, Finset.sum_insert h0_not]
    have hN_term : (if Nat.Coprime N 1 ∧ N % d = N % d then Λ N * Φ ((N : ℝ) / (N : ℝ)) else 0) = 0 := by
      have hdiv : (N : ℝ) / (N : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr hN0)
      simp [hdiv, hΦ1]
    have h0_term : (if d ∣ N - 0 then Λ 0 * Φ (((0 : ℕ) : ℝ) / (N : ℝ)) else 0) = 0 := by
      simp
    rw [hN_term, h0_term, zero_add, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_le : n ≤ N := by have := (Finset.mem_Icc.mp hn).2; lia
    by_cases hd : d ∣ N - n
    · have hm : n % d = N % d := (hdvd_iff n hn_le).mpr hd
      simp [hd, hm]
    · have hm : ¬ n % d = N % d := fun h => hd ((hdvd_iff n hn_le).mp h)
      simp [hd, hm]

private lemma norm_char_inv_eq_one_of_isUnit {d : ℕ} (χ : DirichletCharacter ℂ d)
    {u : ZMod d} (hu : IsUnit u) : ‖(χ u)⁻¹‖ = 1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hmul : χ u * χ v = 1 := by rw [← map_mul, hv, map_one]
  have h1 : ‖χ u‖ * ‖χ v‖ = 1 := by rw [← norm_mul, hmul, norm_one]
  have hle1 : ‖χ u‖ ≤ 1 := χ.norm_le_one u
  have hle2 : ‖χ v‖ ≤ 1 := χ.norm_le_one v
  have heq : ‖χ u‖ = 1 := by nlinarith [norm_nonneg (χ u), norm_nonneg (χ v)]
  rw [norm_inv, heq, inv_one]

/-- Exact character-orthogonality decomposition of `smoothedPsiAPCoprime` for `(r, d) = 1`. -/
theorem smoothedPsiAPCoprime_eq_sum_characters {d : ℕ} [NeZero d] {r : ℕ}
    (hcop : Nat.Coprime r d) (Φ : ℝ → ℝ) (x : ℝ) (K : ℕ) :
    (smoothedPsiAPCoprime Φ x K d r : ℂ) =
      (1 / (Nat.totient d : ℂ)) *
        ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * smoothedPsiCharCoprime Φ x K χ := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hphi_ne : (Nat.totient d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
  have hr_unit : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hcop
  have htot : ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * smoothedPsiCharCoprime Φ x K χ =
      (Nat.totient d : ℂ) * (smoothedPsiAPCoprime Φ x K d r : ℂ) := by
    unfold smoothedPsiCharCoprime
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ n ∈ Finset.Icc 1 (Nat.floor x),
        (∑ χ : DirichletCharacter ℂ d,
          (χ (r : ZMod d))⁻¹ *
            if Nat.Coprime n K then χ (n : ZMod d) * (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ) else 0) =
        (Nat.totient d : ℂ) *
          (if Nat.Coprime n K ∧ n % d = r % d then (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ) else 0) := fun n _ => by
      by_cases hK : Nat.Coprime n K
      · simp only [eq_true hK, ↓reduceIte, true_and]
        have hfactor : ∑ χ : DirichletCharacter ℂ d,
              (χ (r : ZMod d))⁻¹ * (χ (n : ZMod d) * (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ)) =
            (∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * χ (n : ZMod d)) *
              ((Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun χ _ => by ring
        rw [hfactor]
        have hinv_eq : ∀ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ = χ ((r : ZMod d)⁻¹) := fun χ => by
          have h1 : χ (r : ZMod d) * χ ((r : ZMod d)⁻¹) = 1 := by
            rw [← map_mul, ZMod.mul_inv_of_unit _ hr_unit, map_one]
          calc (χ (r : ZMod d))⁻¹
              = (χ (r : ZMod d))⁻¹ * (χ (r : ZMod d) * χ ((r : ZMod d)⁻¹)) := by rw [h1, mul_one]
            _ = ((χ (r : ZMod d))⁻¹ * χ (r : ZMod d)) * χ ((r : ZMod d)⁻¹) := by ring
            _ = χ ((r : ZMod d)⁻¹) := by rw [inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one h1), one_mul]
        simp_rw [hinv_eq]
        have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (n := d)
          (a := (r : ZMod d)) hr_unit (n : ZMod d)
        rw [horth]
        have hiff : (r : ZMod d) = (n : ZMod d) ↔ n % d = r % d := by
          rw [ZMod.natCast_eq_natCast_iff', eq_comm]
        by_cases hm : n % d = r % d
        · simp [hiff.mpr hm, hm]
        · simp [mt hiff.mp hm, hm]
      · simp only [hK, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    unfold smoothedPsiAPCoprime
    push_cast
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
  rw [htot, ← mul_assoc, one_div_mul_cancel hphi_ne, one_mul]

/-- For `χ = 1`, `smoothedPsiChar Φ x χ.primitiveCharacter = (smoothedPsiAll Φ x : ℂ)`. -/
lemma smoothedPsiChar_primitive_one_eq_all {d : ℕ} [NeZero d] (Φ : ℝ → ℝ) (x : ℝ) :
    smoothedPsiChar Φ x (1 : DirichletCharacter ℂ d).primitiveCharacter =
      (smoothedPsiAll Φ x : ℂ) := by
  unfold smoothedPsiChar smoothedPsiAll
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  have hc1 : (1 : DirichletCharacter ℂ d).conductor = 1 := DirichletCharacter.conductor_one
  have hval : (1 : DirichletCharacter ℂ d).primitiveCharacter (n : ZMod (1 : DirichletCharacter ℂ d).conductor) = 1 := by
    have hsub : Subsingleton (ZMod (1 : DirichletCharacter ℂ d).conductor) := hc1 ▸ inferInstance
    rw [Subsingleton.elim (n : ZMod (1 : DirichletCharacter ℂ d).conductor) 1, map_one]
  rw [hval, mul_one]

/-- Per-prime prime-power sum bound: `∑_{n ∈ Icc 1 ⌊x⌋, n.minFac = p ∧ IsPrimePow n} Λ n ≤ Real.log x`. -/
private lemma sum_vonMangoldt_primePow_fixed_prime_le {x : ℝ} (hx1 : 1 ≤ x) {p : ℕ} (hp : p.Prime) :
    ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => n.minFac = p ∧ IsPrimePow n), Λ n ≤
      Real.log x := by
  set Lmax : ℕ := Nat.log p (Nat.floor x)
  have hsub : (Finset.Icc 1 (Nat.floor x)).filter (fun n => n.minFac = p ∧ IsPrimePow n) ⊆
      (Finset.Icc 1 Lmax).image (fun k => p ^ k) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hmin, hpp⟩
    rcases (isPrimePow_nat_iff n).mp hpp with ⟨q, k, hq, hk, hqk⟩
    have hq_eq : q = p := by
      have hmin_dvd : n.minFac ∣ q ^ k := hqk ▸ Nat.minFac_dvd n
      have hp_dvd_q : p ∣ q := hp.dvd_of_dvd_pow (hmin ▸ hmin_dvd)
      exact ((Nat.prime_dvd_prime_iff_eq hp hq).mp hp_dvd_q).symm
    rcases hq_eq with rfl
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, ?_⟩, hqk⟩
    have hpk_le : q ^ k ≤ Nat.floor x := hqk ▸ (Finset.mem_Icc.mp hnI).2
    exact Nat.le_log_of_pow_le hp.one_lt hpk_le
  have hle1 : ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => n.minFac = p ∧ IsPrimePow n), Λ n ≤
      ∑ n ∈ (Finset.Icc 1 Lmax).image (fun k => p ^ k), Λ n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hinj : Set.InjOn (fun k : ℕ => p ^ k) (Finset.Icc 1 Lmax : Set ℕ) := fun k₁ _ k₂ _ heq =>
    Nat.pow_right_injective hp.two_le heq
  rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq => hinj hk₁ hk₂ heq)] at hle1
  have hval : ∑ k ∈ Finset.Icc 1 Lmax, Λ (p ^ k) = (Lmax : ℝ) * Real.log (p : ℝ) := by
    have hconst : ∀ k ∈ Finset.Icc 1 Lmax, Λ (p ^ k) = Real.log (p : ℝ) := fun k hk => by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; lia
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk0, ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hval] at hle1
  have hpow_le : (p : ℝ) ^ Lmax ≤ x := by
    have hfl_pos : 0 < Nat.floor x := Nat.floor_pos.mpr hx1
    have h1 : p ^ Lmax ≤ Nat.floor x := Nat.pow_log_le_self p hfl_pos.ne'
    have h2 : (p : ℝ) ^ Lmax ≤ (Nat.floor x : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le (by linarith))
  have hp_posR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog_le : (Lmax : ℝ) * Real.log (p : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (pow_pos hp_posR Lmax) hpow_le
    rwa [Real.log_pow] at h
  exact hle1.trans hlog_le

/-- **Coprime & Primitive-Conductor Prime-Power Chain Removal**:
for any kernel `0 ≤ Φ ≤ Φ_max`, `1 ≤ x`, `K ≠ 0`, `d ≠ 0`, and `χ : DirichletCharacter ℂ d`:
`‖smoothedPsiCharCoprime Φ x K χ - smoothedPsiChar Φ x χ.primitiveCharacter‖ ≤ Φ_max * Real.log x * (K.primeFactors ∪ d.primeFactors).card`. -/
theorem norm_smoothedPsiCharCoprime_sub_primitive_le
    {Φ : ℝ → ℝ} {Φ_max : ℝ} (hΦ_nn : ∀ u, 0 ≤ Φ u) (hΦ_le : ∀ u, Φ u ≤ Φ_max)
    {x : ℝ} (hx1 : 1 ≤ x) {K d : ℕ} (hK : K ≠ 0) [NeZero d] (χ : DirichletCharacter ℂ d) :
    ‖smoothedPsiCharCoprime Φ x K χ - smoothedPsiChar Φ x χ.primitiveCharacter‖ ≤
      Φ_max * Real.log x * (((K.primeFactors ∪ d.primeFactors).card : ℕ) : ℝ) := by
  have hd : d ≠ 0 := NeZero.ne d
  have hΦm_nn : 0 ≤ Φ_max := (hΦ_nn 0).trans (hΦ_le 0)
  have hdiff_eq : smoothedPsiCharCoprime Φ x K χ - smoothedPsiChar Φ x χ.primitiveCharacter =
      ∑ n ∈ Finset.Icc 1 (Nat.floor x),
        ((if Nat.Coprime n K then χ (n : ZMod d) else 0) -
          χ.primitiveCharacter (n : ZMod χ.conductor)) * (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ) := by
    unfold smoothedPsiCharCoprime smoothedPsiChar
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by push_cast; split_ifs <;> ring
  rw [hdiff_eq]
  set P : Finset ℕ := K.primeFactors ∪ d.primeFactors
  have hterm_le : ∀ n ∈ Finset.Icc 1 (Nat.floor x),
      ‖((if Nat.Coprime n K then χ (n : ZMod d) else 0) -
          χ.primitiveCharacter (n : ZMod χ.conductor)) * (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ)‖ ≤
        if n.minFac ∈ P ∧ IsPrimePow n then Φ_max * Λ n else 0 := fun n _ => by
    by_cases hpp : IsPrimePow n
    · rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, hqk⟩
      have hmin : n.minFac = p := by
        have hmin_dvd : n.minFac ∣ p ^ k := hqk ▸ Nat.minFac_dvd n
        have hp_dvd : n.minFac ∣ p := (Nat.minFac_prime (by
          have : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'; lia)).dvd_of_dvd_pow hmin_dvd
        exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime (by
          have : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk.ne'; lia)) hp).mp hp_dvd
      by_cases hpP : n.minFac ∈ P
      · simp only [hpP, hpp, and_self, ↓reduceIte]
        have hp_mem : p ∈ K.primeFactors ∪ d.primeFactors := hmin ▸ hpP
        have hzero_first : (if Nat.Coprime n K then χ (n : ZMod d) else 0) = 0 := by
          rcases Finset.mem_union.mp hp_mem with hpK | hpd
          · have hpdvdK : p ∣ K := (Nat.mem_primeFactors.mp hpK).2.1
            have hncop : ¬ Nat.Coprime n K := fun hc => by
              have h1 : p ∣ 1 := hc ▸ Nat.dvd_gcd (hqk ▸ dvd_pow_self p hk.ne') hpdvdK
              exact hp.ne_one (Nat.dvd_one.mp h1)
            simp [hncop]
          · have hpdvdd : p ∣ d := (Nat.mem_primeFactors.mp hpd).2.1
            have hncop : ¬ IsCoprime (n : ℤ) (d : ℤ) := fun hc => by
              have hcN : Nat.Coprime n d := Nat.isCoprime_iff_coprime.mp hc
              have h1 : p ∣ 1 := hcN ▸ Nat.dvd_gcd (hqk ▸ dvd_pow_self p hk.ne') hpdvdd
              exact hp.ne_one (Nat.dvd_one.mp h1)
            have hχ0 : χ (n : ZMod d) = 0 := by
              have h := (χ.apply_eq_zero_iff (a := (n : ℤ))).mpr hncop
              simpa only [Int.cast_natCast] using h
            simp [hχ0]
        rw [hzero_first, zero_sub, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          Real.norm_of_nonneg (hΦ_nn _)]
        have h1 : ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ ≤ 1 := χ.primitiveCharacter.norm_le_one _
        have h2 := hΦ_le ((n : ℝ) / x)
        calc ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ * Λ n * Φ ((n : ℝ) / x)
            ≤ 1 * Λ n * Φ_max :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 ArithmeticFunction.vonMangoldt_nonneg) h2
                (hΦ_nn _) (by positivity)
          _ = Φ_max * Λ n := by ring
      · simp only [hpP, hpp, false_and, ↓reduceIte]
        have hp_notP : p ∉ K.primeFactors ∪ d.primeFactors := hmin ▸ hpP
        have hnpK : ¬ p ∣ K := fun h => hp_notP (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, h, hK⟩))
        have hnpd : ¬ p ∣ d := fun h => hp_notP (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, h, hd⟩))
        have hcopK : Nat.Coprime n K := hqk ▸ (hp.coprime_iff_not_dvd.mpr hnpK).pow_left k
        have hcopd : Nat.Coprime n d := hqk ▸ (hp.coprime_iff_not_dvd.mpr hnpd).pow_left k
        have hprim_eq : χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod d) := by
          have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ)) (Nat.isCoprime_iff_coprime.mpr hcopd)
          simpa only [Int.cast_natCast] using h
        simp only [eq_true hcopK, ↓reduceIte]
        rw [hprim_eq, sub_self, zero_mul, zero_mul, norm_zero]
    · have hΛ0 : Λ n = 0 := by rw [ArithmeticFunction.vonMangoldt_apply]; simp [hpp]
      simp [hpp, hΛ0]
  have hsum1 : ‖∑ n ∈ Finset.Icc 1 (Nat.floor x),
        ((if Nat.Coprime n K then χ (n : ZMod d) else 0) -
          χ.primitiveCharacter (n : ZMod χ.conductor)) * (Λ n : ℂ) * (Φ ((n : ℝ) / x) : ℂ)‖ ≤
      ∑ n ∈ Finset.Icc 1 (Nat.floor x), if n.minFac ∈ P ∧ IsPrimePow n then Φ_max * Λ n else 0 :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
  have hgroup : (∑ n ∈ Finset.Icc 1 (Nat.floor x), if n.minFac ∈ P ∧ IsPrimePow n then Φ_max * Λ n else 0) =
      ∑ p ∈ P, Φ_max * ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => n.minFac = p ∧ IsPrimePow n), Λ n := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hpp : IsPrimePow n
    · by_cases hmem : n.minFac ∈ P
      · simp only [hmem, hpp, and_self, ↓reduceIte, and_true]
        rw [Finset.sum_ite_eq P n.minFac (fun _ => Φ_max * Λ n)]
        simp [hmem]
      · simp only [hmem, hpp, ↓reduceIte, and_true]
        rw [Finset.sum_ite_eq P n.minFac (fun _ => Φ_max * Λ n)]
        simp [hmem]
    · simp [hpp]
  rw [hgroup] at hsum1
  have hboundP : ∑ p ∈ P, Φ_max *
        ∑ n ∈ (Finset.Icc 1 (Nat.floor x)).filter (fun n => n.minFac = p ∧ IsPrimePow n), Λ n ≤
      ∑ _p ∈ P, Φ_max * Real.log x := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := by
      rcases Finset.mem_union.mp hp with hpK | hpd
      · exact (Nat.mem_primeFactors.mp hpK).1
      · exact (Nat.mem_primeFactors.mp hpd).1
    exact mul_le_mul_of_nonneg_left (sum_vonMangoldt_primePow_fixed_prime_le hx1 hp_prime) hΦm_nn
  rw [Finset.sum_const, nsmul_eq_mul] at hboundP
  exact hsum1.trans (hboundP.trans_eq (by ring))

/-- Elementary distinct-prime-factor count bound: `m.primeFactors.card ≤ 2 * Real.log m` for `m ≥ 1`. -/
lemma primeFactors_card_le_two_mul_log {m : ℕ} (hm : 0 < m) :
    (m.primeFactors.card : ℝ) ≤ 2 * Real.log (m : ℝ) := by
  have h2pow : 2 ^ m.primeFactors.card ≤ m := by
    calc 2 ^ m.primeFactors.card
        = ∏ _p ∈ m.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have hR : (2 : ℝ) ^ m.primeFactors.card ≤ (m : ℝ) := by exact_mod_cast h2pow
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m.primeFactors.card) hR
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) m.primeFactors.card]

/-- Elementary exponential lower bound: `44000 ≤ Real.exp ((4283 / 100) / 4)`. -/
private lemma exp_42p83_div_4_ge : (44000 : ℝ) ≤ Real.exp ((4283 / 100 : ℝ) / 4) := by
  have h1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h10 : (2718 / 1000 : ℝ) ^ (10 : ℕ) ≤ Real.exp (10 : ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num) h1 10
    rwa [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * 1 = 10 by norm_num] at h
  have hrem : (2 : ℝ) ≤ Real.exp (7075 / 10000 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (x := (7075 / 10000 : ℝ)) (by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have hsplit : (4283 / 100 : ℝ) / 4 = 10 + 7075 / 10000 := by norm_num
  rw [hsplit, Real.exp_add]
  have hprod : (44000 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (10 : ℕ) * 2 := by norm_num
  have hmul := mul_le_mul h10 hrem (by norm_num) (Real.exp_pos 10).le
  linarith

private lemma exp_quarter_ge_linear {LN : ℝ} (hLN : 4283 / 100 ≤ LN) :
    44000 + 11000 * (LN - 4283 / 100) ≤ Real.exp (LN / 4) := by
  set u : ℝ := LN - 4283 / 100
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hsplit : LN / 4 = (4283 / 100 : ℝ) / 4 + u / 4 := by dsimp [u]; ring
  rw [hsplit, Real.exp_add]
  have h1 := exp_42p83_div_4_ge
  have h2 : 1 + u / 4 ≤ Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
  have hmul := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  linarith

private lemma quad_tail_le_half {LN : ℝ} (hLN : 4283 / 100 ≤ LN) :
    (LN + 70) * Real.exp (-LN / 4) ≤ 1 / 2 := by
  have h1 := exp_quarter_ge_linear hLN
  rw [show -LN / 4 = -(LN / 4) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith

private lemma lin_tail_le_div_1600 {LN : ℝ} (hLN : 4283 / 100 ≤ LN) :
    (6 * LN + 480) * Real.exp (-LN / 4) ≤ LN / 1600 := by
  have h1 := exp_quarter_ge_linear hLN
  rw [show -LN / 4 = -(LN / 4) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  nlinarith

private lemma lin_chains_le_div_1600 {LN : ℝ} (hLN : 4283 / 100 ≤ LN) :
    LN * (2 * LN + 16) ≤ (LN / 1600) * Real.exp (LN / 2) := by
  have h1 := exp_quarter_ge_linear hLN
  have hsq : (44000 + 11000 * (LN - 4283 / 100)) ^ 2 ≤ Real.exp (LN / 2) := by
    have h2 : Real.exp (LN / 4) ^ 2 = Real.exp (LN / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [← h2]
    exact pow_le_pow_left₀ (by linarith) h1 2
  nlinarith

private lemma nat_rpow_neg_quarter_eq_exp {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (-(1 / 4 : ℝ)) = Real.exp (-Real.log (N : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.rpow_def_of_pos hN_pos]; congr 1; ring

private lemma nat_rpow_quarter_eq_sqrt_mul_exp {N : ℕ} (hN : 0 < N) :
    (N : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (N : ℝ) * Real.exp (-Real.log (N : ℝ) / 4) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN_pos, Real.rpow_def_of_pos hN_pos, ← Real.exp_add]
  congr 1; ring

private lemma sqrt_mul_exp_neg_half_ge_one {N : ℕ} {a : ℝ} (hN : 0 < N) (ha : a ≤ Real.log (N : ℝ)) :
    1 ≤ Real.sqrt (N : ℝ) * Real.exp (-a / 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN_pos, ← Real.exp_add]
  exact Real.one_le_exp (by linarith)

/-- **Individual Character Quadratic Explicit Formula Error Bound (`fin:18`, eq. 30)**:
for any `d ≥ 1`, `χ : DirichletCharacter ℂ d`, `K ≥ 1`, `42.83 ≤ a ≤ Real.log N ≤ b`, `Real.log d ≤ Real.log N`:
- for `χ ≠ 1`: `‖smoothedPsiCharCoprime ordQuadKernel N K χ‖ ≤ √N * ((50/193) * log χ.conductor - 1/16 + extra + extraChains)`;
- for `χ = 1`: `‖smoothedPsiCharCoprime ordQuadKernel N K χ - N/6‖ ≤ √N * (3/5 - 115/386 + extra + extraChains)`. -/
theorem quad_primitive_char_error_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N K d : ℕ} [NeZero d] (hK : K ≠ 0) {a b : ℝ}
    (ha42 : 4283 / 100 ≤ a) (haN : a ≤ Real.log (N : ℝ)) (hNb : Real.log (N : ℝ) ≤ b)
    (hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ))
    (χ : DirichletCharacter ℂ d) :
    ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
      Real.sqrt (N : ℝ) *
        ((if χ = 1 then (3 / 5 : ℝ) - 115 / 386
          else (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) +
          (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  have hLN42 : 4283 / 100 ≤ Real.log (N : ℝ) := ha42.trans haN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    by_contra hlt
    push Not at hlt
    rcases eq_or_ne N 0 with rfl | hN0
    · simp at hLN42; linarith
    · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN0)
      linarith
  have hN_pos : 0 < N := by exact_mod_cast (show (0 : ℝ) < (N : ℝ) by linarith)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hchain := norm_smoothedPsiCharCoprime_sub_primitive_le
    ordQuadKernel_nonneg ordQuadKernel_le_quarter hN1 hK χ
  have hcard_union : ((K.primeFactors ∪ d.primeFactors).card : ℝ) ≤
      (K.primeFactors.card : ℝ) + (d.primeFactors.card : ℝ) := by
    exact_mod_cast Finset.card_union_le K.primeFactors d.primeFactors
  have hcard_K : (K.primeFactors.card : ℝ) ≤ 16 + ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
    have : K.primeFactors.card ≤ 16 + (K.primeFactors.card - 16) := by lia
    exact_mod_cast this
  have hcard_d : (d.primeFactors.card : ℝ) ≤ 2 * b :=
    (primeFactors_card_le_two_mul_log hd_pos).trans (by linarith)
  have hchain_le : ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ -
        smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter‖ ≤
      (1 / 4 : ℝ) * b * (2 * b + 16) + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
    have h1 : (1 / 4 : ℝ) * Real.log (N : ℝ) * ((K.primeFactors ∪ d.primeFactors).card : ℝ) ≤
        (1 / 4 : ℝ) * b * (2 * b + 16 + ((K.primeFactors.card - 16 : ℕ) : ℝ)) := by
      refine mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    linarith
  have hfac1 : 1 ≤ Real.sqrt (N : ℝ) * Real.exp (-a / 2) := sqrt_mul_exp_neg_half_ge_one hN_pos haN
  have htail_le : (Real.log (N : ℝ) + 70) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
    rw [nat_rpow_neg_quarter_eq_exp hN_pos]; exact quad_tail_le_half hLN42
  have hextra_cover :
      (1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) ≤
        Real.sqrt (N : ℝ) * ((3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by
    have hbase : (1 / 4 : ℝ) * b * (2 * b + 16) + 1 ≤ 3 * b ^ 2 + 30 * b + 50 := by nlinarith
    have hnn_ex : 0 ≤ (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
      have : 0 ≤ b := by linarith
      positivity
    have hcomb : (1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) ≤
        (3 * b ^ 2 + 30 * b + 50 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) * 1 := by linarith
    calc _ ≤ (3 * b ^ 2 + 30 * b + 50 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) *
              (Real.sqrt (N : ℝ) * Real.exp (-a / 2)) :=
            hcomb.trans (mul_le_mul_of_nonneg_left hfac1 (by nlinarith))
      _ = Real.sqrt (N : ℝ) * ((3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
            (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by ring
  by_cases hχ1 : χ = 1
  · subst hχ1
    simp only [↓reduceIte]
    have hprim_all : smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ d).primitiveCharacter =
        (smoothedPsiAll ordQuadKernel (N : ℝ) : ℂ) := smoothedPsiChar_primitive_one_eq_all _ _
    have htri : ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K (1 : DirichletCharacter ℂ d) - ((N : ℝ) / 6 : ℂ)‖ ≤
        ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K (1 : DirichletCharacter ℂ d) -
          smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ d).primitiveCharacter‖ +
        |smoothedPsiAll ordQuadKernel (N : ℝ) - (N : ℝ) / 6| := by
      have h := norm_add_le
        (smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K (1 : DirichletCharacter ℂ d) -
          smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ d).primitiveCharacter)
        (smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ d).primitiveCharacter - ((N : ℝ) / 6 : ℂ))
      rw [sub_add_sub_cancel] at h
      have hcast : smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ d).primitiveCharacter - ((N : ℝ) / 6 : ℂ) =
          ((smoothedPsiAll ordQuadKernel (N : ℝ) - (N : ℝ) / 6 : ℝ) : ℂ) := by
        rw [hprim_all]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h
      exact h
    have hmain : |smoothedPsiAll ordQuadKernel (N : ℝ) - (N : ℝ) / 6| ≤
        (3 / 5 - 115 / 386 : ℝ) * Real.sqrt (N : ℝ) + 70 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨S, hS, hbd⟩ := abs_smoothedPsiAll_ordQuad_sub_sixth_le_zeroSum hRH hN_posR hε
      have hz := quad_zero_sum_bound_zeta hRH S hS
      have hmul := mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg (N : ℝ))
      linarith
    have h70 : 70 * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      have : 0 ≤ Real.log (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
      linarith
    linarith
  · simp only [hχ1, ↓reduceIte, sub_zero]
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hψ_ne1 : χ.primitiveCharacter ≠ 1 := fun h1 => by
      have hc1 : χ.conductor = 1 := by
        have := congrArg DirichletCharacter.conductor h1
        rw [χ.primitiveCharacter_isPrimitive, DirichletCharacter.conductor_one] at this
        exact this
      exact hχ1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc1)
    have htri := norm_add_le
      (smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ -
        smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter)
      (smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter)
    rw [sub_add_cancel] at htri
    have hmain : ‖smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter‖ ≤
        ((50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) * Real.sqrt (N : ℝ) +
          (1 / 2 : ℝ) + (Real.log (χ.conductor : ℝ) + 70) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨S, hS, hbd⟩ := norm_smoothedPsiChar_ordQuad_le_zeroSum
        χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hψ_ne1 hPrimLine hN_posR hε
      have hz := quad_zero_sum_bound_primitive χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hψ_ne1 hPrimLine S hS
      have hmul := mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg (N : ℝ))
      have hite : (if χ.primitiveCharacter (-1) = 1 then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
        split_ifs <;> norm_num
      linarith
    have hcond_le : Real.log (χ.conductor : ℝ) ≤ Real.log (N : ℝ) :=
      (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
        (by exact_mod_cast Nat.le_of_dvd hd_pos χ.conductor_dvd_level)).trans hdN
    have htail_cond : (Real.log (χ.conductor : ℝ) + 70) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans htail_le
    linarith

/-- **All-Character Average Quadratic Explicit Formula Error Bound (`fin:9`, eq. 16 — `beta_zero_bound`)**:
for any odd `M ≥ 1`, `K ≥ 1`, `42.83 ≤ a ≤ Real.log N ≤ b`, `Real.log M ≤ Real.log N`:
`(1 / φ(M)) * ∑ χ mod M, ‖smoothedPsiCharCoprime ordQuadKernel N K χ - δ_{χ=1} * (N / 6)‖ ≤
  √N * (max (3/5) ((50/193)*log M - 115/386 + (3/5)*exp(-log M / 2)) + (3*b^2 + 30*b + 50)*exp(-a/2) + (1/4)*b*(ω(K)-16)_+*exp(-a/2))`. -/
theorem quad_character_avg_error_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N K M : ℕ} [NeZero M] (hM_odd : Odd M) (hK : K ≠ 0) {a b : ℝ}
    (ha42 : 4283 / 100 ≤ a) (haN : a ≤ Real.log (N : ℝ)) (hNb : Real.log (N : ℝ) ≤ b)
    (hMN : Real.log (M : ℝ) ≤ Real.log (N : ℝ)) :
    (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
      Real.sqrt (N : ℝ) *
        (max (3 / 5 : ℝ) ((50 / 193 : ℝ) * Real.log (M : ℝ) - 115 / 386 +
            (3 / 5 : ℝ) * Real.exp (-Real.log (M : ℝ) / 2)) +
          (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by
  classical
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  have hLN42 : 4283 / 100 ≤ Real.log (N : ℝ) := ha42.trans haN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    by_contra hlt; push Not at hlt
    rcases eq_or_ne N 0 with rfl | hN0
    · simp at hLN42; linarith
    · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN0)
      linarith
  have hN_pos : 0 < N := by exact_mod_cast (show (0 : ℝ) < (N : ℝ) by linarith)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hphi_pos : (0 : ℝ) < (Nat.totient M : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM_pos)
  have hcard_univ : ((Finset.univ : Finset (DirichletCharacter ℂ M)).card : ℝ) = (Nat.totient M : ℝ) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have htail_le : (Real.log (N : ℝ) + 70) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
    rw [nat_rpow_neg_quarter_eq_exp hN_pos]; exact quad_tail_le_half hLN42
  have hfac1 : 1 ≤ Real.sqrt (N : ℝ) * Real.exp (-a / 2) := sqrt_mul_exp_neg_half_ge_one hN_pos haN
  have hcard_K : (K.primeFactors.card : ℝ) ≤ 16 + ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
    have : K.primeFactors.card ≤ 16 + (K.primeFactors.card - 16) := by lia
    exact_mod_cast this
  have hcard_M : (M.primeFactors.card : ℝ) ≤ 2 * b :=
    (primeFactors_card_le_two_mul_log hM_pos).trans (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hper_ex : ∀ χ : DirichletCharacter ℂ M,
      ∃ S : Finset ℂ,
        (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0) ∧
        ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
          (∑ ρ ∈ S, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt (N : ℝ) +
            ((1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) + ε := by
    intro χ
    have hchain := norm_smoothedPsiCharCoprime_sub_primitive_le
      ordQuadKernel_nonneg ordQuadKernel_le_quarter hN1 hK χ
    have hcard_union : ((K.primeFactors ∪ M.primeFactors).card : ℝ) ≤
        (K.primeFactors.card : ℝ) + (M.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_union_le K.primeFactors M.primeFactors
    have hchain_le : ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ -
          smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter‖ ≤
        (1 / 4 : ℝ) * b * (2 * b + 16) + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
      have h1 : (1 / 4 : ℝ) * Real.log (N : ℝ) * ((K.primeFactors ∪ M.primeFactors).card : ℝ) ≤
          (1 / 4 : ℝ) * b * (2 * b + 16 + ((K.primeFactors.card - 16 : ℕ) : ℝ)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      linarith
    by_cases hχ1 : χ = 1
    · subst hχ1
      obtain ⟨S, hS, hbd⟩ := abs_smoothedPsiAll_ordQuad_sub_sixth_le_zeroSum hRH hN_posR hε
      have hL1 : primitiveLFunction (1 : DirichletCharacter ℂ M) = riemannZeta :=
        primitiveLFunction_one_eq_riemannZeta
      refine ⟨S, fun ρ hρ => by simpa [hL1] using hS ρ hρ, ?_⟩
      rw [hL1]; simp only [↓reduceIte]
      have hprim_all := smoothedPsiChar_primitive_one_eq_all (d := M) ordQuadKernel (N : ℝ)
      have htri := norm_add_le
        (smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K (1 : DirichletCharacter ℂ M) -
          smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ M).primitiveCharacter)
        (smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ M).primitiveCharacter - ((N : ℝ) / 6 : ℂ))
      rw [sub_add_sub_cancel] at htri
      have hcast : smoothedPsiChar ordQuadKernel (N : ℝ) (1 : DirichletCharacter ℂ M).primitiveCharacter - ((N : ℝ) / 6 : ℂ) =
          ((smoothedPsiAll ordQuadKernel (N : ℝ) - (N : ℝ) / 6 : ℝ) : ℂ) := by
        rw [hprim_all]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs] at htri
      have h70 : 70 * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
        have : 0 ≤ Real.log (N : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
        linarith
      linarith
    · have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      have hψ_ne1 : χ.primitiveCharacter ≠ 1 := fun h1 => by
        have hc1 : χ.conductor = 1 := by
          have := congrArg DirichletCharacter.conductor h1
          rw [χ.primitiveCharacter_isPrimitive, DirichletCharacter.conductor_one] at this; exact this
        exact hχ1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc1)
      obtain ⟨S, hS, hbd⟩ := norm_smoothedPsiChar_ordQuad_le_zeroSum
        χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hψ_ne1 hPrimLine hN_posR hε
      refine ⟨S, hS, ?_⟩
      simp only [hχ1, ↓reduceIte, sub_zero]
      have htri := norm_add_le
        (smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ -
          smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter)
        (smoothedPsiChar ordQuadKernel (N : ℝ) χ.primitiveCharacter)
      rw [sub_add_cancel] at htri
      have hcond_le : Real.log (χ.conductor : ℝ) ≤ Real.log (N : ℝ) :=
        (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
          (by exact_mod_cast Nat.le_of_dvd hM_pos χ.conductor_dvd_level)).trans hMN
      have htail_cond : (Real.log (χ.conductor : ℝ) + 70) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans htail_le
      have hite : (if χ.primitiveCharacter (-1) = 1 then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
        split_ifs <;> norm_num
      change _ ≤ (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) ρ : ℝ) /
        ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt (N : ℝ) + _ + ε
      linarith
  let S : DirichletCharacter ℂ M → Finset ℂ := fun χ => Classical.choose (hper_ex χ)
  have hS_crit : ∀ χ : DirichletCharacter ℂ M, ∀ ρ ∈ S χ, ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0 :=
    fun χ => (Classical.choose_spec (hper_ex χ)).1
  have hS_bd : ∀ χ : DirichletCharacter ℂ M,
      ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
        (∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt (N : ℝ) +
          ((1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) + ε :=
    fun χ => (Classical.choose_spec (hper_ex χ)).2
  have hsum := Finset.sum_le_sum fun χ (_ : χ ∈ Finset.univ) => hS_bd χ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, hcard_univ] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (Nat.totient M : ℝ))
  have havg_simp : (1 / (Nat.totient M : ℝ)) *
      (((∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
          (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt (N : ℝ)) +
        (Nat.totient M : ℝ) * ((1 / 4 : ℝ) * b * (2 * b + 16) + 1 +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) +
        (Nat.totient M : ℝ) * ε) =
      ((1 / (Nat.totient M : ℝ)) *
        ∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
          (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖(ρ + 1) * (ρ + 2)‖) * Real.sqrt (N : ℝ) +
      ((1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) + ε := by
    field_simp [hphi_pos.ne']
  rw [havg_simp] at hmul
  have hz_avg := quad_zero_sum_avg_bound_odd hGRH hM_odd S hS_crit
  have hz_mul := mul_le_mul_of_nonneg_right hz_avg (Real.sqrt_nonneg (N : ℝ))
  have hextra_cover :
      (1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) ≤
        Real.sqrt (N : ℝ) * ((3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by
    have hbase : (1 / 4 : ℝ) * b * (2 * b + 16) + 1 ≤ 3 * b ^ 2 + 30 * b + 50 := by nlinarith
    have hnn_ex : 0 ≤ (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
      have : 0 ≤ b := by linarith
      positivity
    have hcomb : (1 / 4 : ℝ) * b * (2 * b + 16) + 1 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) ≤
        (3 * b ^ 2 + 30 * b + 50 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) * 1 := by linarith
    calc _ ≤ (3 * b ^ 2 + 30 * b + 50 + (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ)) *
              (Real.sqrt (N : ℝ) * Real.exp (-a / 2)) :=
            hcomb.trans (mul_le_mul_of_nonneg_left hfac1 (by nlinarith))
      _ = Real.sqrt (N : ℝ) * ((3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
            (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by ring
  linarith

/-- **Quadratic Weight Arithmetic Progression Error Bound (`fin:9`, eq. 16)**:
for any odd `d ≥ 1`, `(r, d) = 1`, `K ≥ 1`, `42.83 ≤ a ≤ Real.log N ≤ b`, `Real.log d ≤ Real.log N`:
`|smoothedPsiAPCoprime ordQuadKernel N K d r - (N / 6) / φ(d)| ≤
  √N * (max (3/5) ((50/193)*log d - 115/386 + (3/5)*exp(-log d / 2)) + (3*b^2 + 30*b + 50)*exp(-a/2) + (1/4)*b*(ω(K)-16)_+*exp(-a/2))`. -/
theorem quad_progression_error_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N K d r : ℕ} [NeZero d] (hd_odd : Odd d) (hcop : Nat.Coprime r d) (hK : K ≠ 0) {a b : ℝ}
    (ha42 : 4283 / 100 ≤ a) (haN : a ≤ Real.log (N : ℝ)) (hNb : Real.log (N : ℝ) ≤ b)
    (hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ)) :
    |smoothedPsiAPCoprime ordQuadKernel (N : ℝ) K d r - ((N : ℝ) / 6) / (Nat.totient d : ℝ)| ≤
      Real.sqrt (N : ℝ) *
        (max (3 / 5 : ℝ) ((50 / 193 : ℝ) * Real.log (d : ℝ) - 115 / 386 +
            (3 / 5 : ℝ) * Real.exp (-Real.log (d : ℝ) / 2)) +
          (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
  have hr_unit : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hcop
  have horth := smoothedPsiAPCoprime_eq_sum_characters hcop ordQuadKernel (N : ℝ) K
  have hsub : ((smoothedPsiAPCoprime ordQuadKernel (N : ℝ) K d r - ((N : ℝ) / 6) / (Nat.totient d : ℝ) : ℝ) : ℂ) =
      (1 / (Nat.totient d : ℂ)) *
        ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ *
          (smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)) := by
    have hsplit : ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ *
          (smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)) =
        (∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ) -
          ((N : ℝ) / 6 : ℂ) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      have h1 : ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0) =
          ((1 : DirichletCharacter ℂ d) (r : ZMod d))⁻¹ * ((N : ℝ) / 6 : ℂ) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro χ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ 1) h
      have h1val : (1 : DirichletCharacter ℂ d) (r : ZMod d) = 1 := MulChar.one_apply hr_unit
      rw [h1, h1val, inv_one, one_mul]
    rw [hsplit]
    push_cast
    rw [horth]
    ring
  have hnorm_le : |smoothedPsiAPCoprime ordQuadKernel (N : ℝ) K d r - ((N : ℝ) / 6) / (Nat.totient d : ℝ)| ≤
      (1 / (Nat.totient d : ℝ)) *
        ∑ χ : DirichletCharacter ℂ d,
          ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hsub, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)) (by positivity)
    rw [norm_mul, norm_char_inv_eq_one_of_isUnit χ hr_unit, one_mul]
  exact hnorm_le.trans (quad_character_avg_error_bound hGRH hd_odd hK ha42 haN hNb hdN)

/-- Plain (`K = 1`, no extra chains) quadratic arithmetic progression error bound matching `OrdinaryBudget`. -/
theorem quad_progression_error_bound_plain
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N d r : ℕ} [NeZero d] (hd_odd : Odd d) (hcop : Nat.Coprime r d) {a b : ℝ}
    (ha42 : 4283 / 100 ≤ a) (haN : a ≤ Real.log (N : ℝ)) (hNb : Real.log (N : ℝ) ≤ b)
    (hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ)) :
    |smoothedPsiAPCoprime ordQuadKernel (N : ℝ) 1 d r - ((N : ℝ) / 6) / (Nat.totient d : ℝ)| ≤
      Real.sqrt (N : ℝ) *
        (max (3 / 5 : ℝ) ((50 / 193 : ℝ) * Real.log (d : ℝ) - 115 / 386 +
            (3 / 5 : ℝ) * Real.exp (-Real.log (d : ℝ) / 2)) +
          (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2)) := by
  have h := quad_progression_error_bound hGRH hd_odd hcop one_ne_zero ha42 haN hNb hdN
  simpa using h

/-- **Folded-Block Prime-Power Character-Average Quadratic Bound (`qPrimBaseReal` + `(50/193)*log d`)**:
for an odd prime `q ∈ (e^lo, e^hi]` (`0 < lo`), `1 ≤ pPower`, `d ≥ 1` coprime to `q`, `M = q ^ pPower * d`,
matching `PrimeGridSoundness.qPrimBaseReal` and `OrdinaryBudget.ProgressionBoundHyp` (`md = 2`). -/
theorem quad_folded_block_char_avg_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N K q pPower d : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hpP : 1 ≤ pPower)
    [NeZero d] (hcop_qd : Nat.Coprime q d) (hK : K ≠ 0) {lo hi a b : ℝ}
    (hlo_pos : 0 < lo) (hq_lo : Real.exp lo < (q : ℝ)) (hq_hi : (q : ℝ) ≤ Real.exp hi)
    (ha42 : 4283 / 100 ≤ a) (haN : a ≤ Real.log (N : ℝ)) (hNb : Real.log (N : ℝ) ≤ b)
    (hMN : Real.log ((q ^ pPower * d : ℕ) : ℝ) ≤ Real.log (N : ℝ)) :
    let M := q ^ pPower * d
    (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
      Real.sqrt (N : ℝ) *
        (max 0 ((50 / 193 : ℝ) * ((pPower : ℝ) * hi) - 1 / 16 +
            (3 / 5 : ℝ) * Real.exp (-((pPower : ℝ) * lo)) / (1 - Real.exp (-lo))) +
          (50 / 193 : ℝ) * Real.log (d : ℝ) +
          (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
          (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) := by
  classical
  intro M
  have hM_pos : 0 < M := mul_pos (pow_pos hq.pos _) (Nat.pos_of_ne_zero (NeZero.ne d))
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hphi_pos : (0 : ℝ) < (Nat.totient M : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM_pos)
  have hcard_univ : ((Finset.univ : Finset (DirichletCharacter ℂ M)).card : ℝ) = (Nat.totient M : ℝ) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hper := fun χ : DirichletCharacter ℂ M =>
    quad_primitive_char_error_bound hGRH (N := N) (K := K) (d := M) hK ha42 haN hNb hMN χ
  have hsum := Finset.sum_le_sum fun χ (_ : χ ∈ Finset.univ) => hper χ
  -- Bound `log χ.conductor ≤ pPower * hi + log d` for each `χ ≠ 1`
  have hlog_M_le : Real.log (M : ℝ) ≤ (pPower : ℝ) * hi + Real.log (d : ℝ) := by
    have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have hM_cast : (M : ℝ) = (q : ℝ) ^ pPower * (d : ℝ) := by dsimp [M]; push_cast; rfl
    rw [hM_cast, Real.log_mul (pow_pos hq_posR _).ne' hd_posR.ne', Real.log_pow]
    have hlog_q : Real.log (q : ℝ) ≤ hi := (Real.log_le_iff_le_exp hq_posR).mpr hq_hi
    have hmul := mul_le_mul_of_nonneg_left hlog_q (Nat.cast_nonneg (α := ℝ) pPower)
    linarith
  have hpos_slope : 0 ≤ (50 / 193 : ℝ) * ((pPower : ℝ) * hi) - 1 / 16 + (50 / 193 : ℝ) * Real.log (d : ℝ) := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by lia)
    have hexp_hi : (3 : ℝ) ≤ Real.exp hi := hq3.trans hq_hi
    have hhi_ge : (1 : ℝ) ≤ hi := by
      rw [← Real.exp_le_exp]
      have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      linarith
    have hpP_R : (1 : ℝ) ≤ (pPower : ℝ) := by exact_mod_cast hpP
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ d))
    nlinarith
  -- Bound `(3/5) / φ(M) ≤ (3/5) * exp(-pPower * lo) / (1 - exp(-lo))`
  have hphi_M_ge : Real.exp ((pPower : ℝ) * lo) * (1 - Real.exp (-lo)) ≤ (Nat.totient M : ℝ) := by
    have hcop_pow : Nat.Coprime (q ^ pPower) d := hcop_qd.pow_left pPower
    have hphi_mul : Nat.totient M = Nat.totient (q ^ pPower) * Nat.totient d :=
      Nat.totient_mul hcop_pow
    have hphi_d : 1 ≤ Nat.totient d := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    have hphi_ge : Nat.totient (q ^ pPower) ≤ Nat.totient M := by
      rw [hphi_mul]; exact Nat.le_mul_of_pos_right _ hphi_d
    have hphi_qp : Nat.totient (q ^ pPower) = q ^ (pPower - 1) * (q - 1) :=
      Nat.totient_prime_pow hq (by lia)
    have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
    have hqp_R : (Nat.totient (q ^ pPower) : ℝ) = (q : ℝ) ^ pPower * (1 - (q : ℝ)⁻¹) := by
      rw [hphi_qp]
      have hq1 : 1 ≤ q := hq.one_le
      have hcast : ((q ^ (pPower - 1) * (q - 1) : ℕ) : ℝ) = (q : ℝ) ^ (pPower - 1) * ((q : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one]
      rw [hcast]
      have hpow_eq : (q : ℝ) ^ pPower = (q : ℝ) ^ (pPower - 1) * (q : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hpP]
      rw [hpow_eq]; field_simp [hq_posR.ne']
    have hpow_lo : Real.exp ((pPower : ℝ) * lo) ≤ (q : ℝ) ^ pPower := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos lo).le hq_lo.le pPower
    have hinv_le : (q : ℝ)⁻¹ ≤ Real.exp (-lo) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos lo) hq_lo.le
    have h1_sub_pos : 0 < 1 - Real.exp (-lo) := by
      have : Real.exp (-lo) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have h1_sub_le : 1 - Real.exp (-lo) ≤ 1 - (q : ℝ)⁻¹ := by linarith
    have hphi_R : (Nat.totient (q ^ pPower) : ℝ) ≤ (Nat.totient M : ℝ) := by exact_mod_cast hphi_ge
    calc Real.exp ((pPower : ℝ) * lo) * (1 - Real.exp (-lo))
        ≤ (q : ℝ) ^ pPower * (1 - (q : ℝ)⁻¹) :=
          mul_le_mul hpow_lo h1_sub_le h1_sub_pos.le (pow_nonneg hq_posR.le _)
      _ = (Nat.totient (q ^ pPower) : ℝ) := hqp_R.symm
      _ ≤ (Nat.totient M : ℝ) := hphi_R
  have h1_sub_pos : 0 < 1 - Real.exp (-lo) := by
    have : Real.exp (-lo) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hprinc_term : (3 / 5 : ℝ) / (Nat.totient M : ℝ) ≤
      (3 / 5 : ℝ) * Real.exp (-((pPower : ℝ) * lo)) / (1 - Real.exp (-lo)) := by
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 5)
      (mul_pos (Real.exp_pos _) h1_sub_pos) hphi_M_ge
    refine hdiv.trans_eq ?_
    rw [Real.exp_neg ((pPower : ℝ) * lo)]; field_simp [(Real.exp_pos ((pPower : ℝ) * lo)).ne', h1_sub_pos.ne']
  -- Sum the main-term part over `χ : DirichletCharacter ℂ M`
  set A : ℝ := (50 / 193 : ℝ) * ((pPower : ℝ) * hi) - 1 / 16 + (50 / 193 : ℝ) * Real.log (d : ℝ)
  set E : ℝ := (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
    (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)
  have hterm_chi : ∀ χ : DirichletCharacter ℂ M,
      (if χ = 1 then (3 / 5 : ℝ) - 115 / 386
       else (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) ≤
        (if χ = 1 then (3 / 5 : ℝ) else A) := fun χ => by
    split_ifs
    · norm_num
    · have hc_le : Real.log (χ.conductor : ℝ) ≤ Real.log (M : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
          (by exact_mod_cast Nat.le_of_dvd hM_pos χ.conductor_dvd_level)
      dsimp [A]; linarith
  have hsum_main : (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) else A) ≤
      (3 / 5 : ℝ) / (Nat.totient M : ℝ) + A := by
    have hsplit : ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) else A) =
        (3 / 5 : ℝ) + ((Nat.totient M : ℝ) - 1) * A := by
      have h1 : ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) else A) =
          ∑ χ : DirichletCharacter ℂ M, (A + if χ = 1 then (3 / 5 : ℝ) - A else 0) :=
        Finset.sum_congr rfl fun χ _ => by split_ifs <;> ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_univ]
      have hite : ∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) - A else 0) = (3 / 5 : ℝ) - A := by simp
      rw [hite]; ring
    rw [hsplit]
    have heq : (1 / (Nat.totient M : ℝ)) * ((3 / 5 : ℝ) + ((Nat.totient M : ℝ) - 1) * A) =
        (3 / 5 : ℝ) / (Nat.totient M : ℝ) + A - A / (Nat.totient M : ℝ) := by
      field_simp [hphi_pos.ne']; ring
    rw [heq]
    have hnn : 0 ≤ A / (Nat.totient M : ℝ) := div_nonneg hpos_slope hphi_pos.le
    linarith
  have hsum_bd : (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
      Real.sqrt (N : ℝ) * (((3 / 5 : ℝ) / (Nat.totient M : ℝ) + A) + E) := by
    have hle1 : ∑ χ : DirichletCharacter ℂ M,
          ‖smoothedPsiCharCoprime ordQuadKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 6 : ℂ) else 0)‖ ≤
        Real.sqrt (N : ℝ) * ((∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) else A)) +
          (Nat.totient M : ℝ) * E) := by
      refine hsum.trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have hrewrite : ∑ χ : DirichletCharacter ℂ M,
            ((if χ = 1 then (3 / 5 : ℝ) - 115 / 386
              else (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) + E) =
          (∑ χ : DirichletCharacter ℂ M,
            if χ = 1 then (3 / 5 : ℝ) - 115 / 386
            else (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) + (Nat.totient M : ℝ) * E := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_univ]
      have hreg : ∑ χ : DirichletCharacter ℂ M,
            ((if χ = 1 then (3 / 5 : ℝ) - 115 / 386
              else (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) +
              (3 * b ^ 2 + 30 * b + 50) * Real.exp (-a / 2) +
              (1 / 4 : ℝ) * b * ((K.primeFactors.card - 16 : ℕ) : ℝ) * Real.exp (-a / 2)) =
          ∑ χ : DirichletCharacter ℂ M,
            ((if χ = 1 then (3 / 5 : ℝ) - 115 / 386
              else (50 / 193 : ℝ) * Real.log (χ.conductor : ℝ) - 1 / 16) + E) :=
        Finset.sum_congr rfl fun χ _ => by dsimp [E]; ring
      rw [hreg, hrewrite]
      linarith [Finset.sum_le_sum fun χ (_ : χ ∈ Finset.univ) => hterm_chi χ]
    have hmul := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 1 / (Nat.totient M : ℝ))
    have hdist : (1 / (Nat.totient M : ℝ)) *
        (Real.sqrt (N : ℝ) * ((∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) else A)) +
          (Nat.totient M : ℝ) * E)) =
        Real.sqrt (N : ℝ) * ((1 / (Nat.totient M : ℝ)) *
          (∑ χ : DirichletCharacter ℂ M, (if χ = 1 then (3 / 5 : ℝ) else A)) + E) := by
      field_simp [hphi_pos.ne']
    rw [hdist] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
  refine hsum_bd.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hmax := le_max_right (0 : ℝ) ((50 / 193 : ℝ) * ((pPower : ℝ) * hi) - 1 / 16 +
    (3 / 5 : ℝ) * Real.exp (-((pPower : ℝ) * lo)) / (1 - Real.exp (-lo)))
  dsimp [A, E] at hmax ⊢
  linarith

/-- **All-Character Average Linear Explicit Formula Error Bound (`fin:1`, eq. 15 — `linearOrdCoeffHi`)**:
for any odd `M ≥ 1`, `K ≥ 1`, `42.83 ≤ Real.log N`, `Real.log M ≤ Real.log N`:
`(1 / φ(M)) * ∑ χ mod M, ‖smoothedPsiCharCoprime cesaroKernel N K χ - δ_{χ=1} * (N / 2)‖ ≤
  √N * (max (3127 / 500) ((43 / 80) * Real.log M) + Real.log N / 800) + Real.log N * (ω(K) - 16)_+`. -/
theorem linear_character_avg_error_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N K M : ℕ} [NeZero M] (hM_odd : Odd M) (hK : K ≠ 0)
    (hLN42 : 4283 / 100 ≤ Real.log (N : ℝ))
    (hMN : Real.log (M : ℝ) ≤ Real.log (N : ℝ)) :
    (1 / (Nat.totient M : ℝ)) *
      ∑ χ : DirichletCharacter ℂ M,
        ‖smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0)‖ ≤
      Real.sqrt (N : ℝ) * (max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (M : ℝ)) + Real.log (N : ℝ) / 800) +
        Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
  classical
  have hPrimLine := CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    by_contra hlt; push Not at hlt
    rcases eq_or_ne N 0 with rfl | hN0
    · simp at hLN42; linarith
    · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN0)
      linarith
  have hN_pos : 0 < N := by exact_mod_cast (show (0 : ℝ) < (N : ℝ) by linarith)
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hphi_pos : (0 : ℝ) < (Nat.totient M : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM_pos)
  have hcard_univ : ((Finset.univ : Finset (DirichletCharacter ℂ M)).card : ℝ) = (Nat.totient M : ℝ) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have htail_le : (6 * Real.log (N : ℝ) + 480) * (N : ℝ) ^ (1 / 4 : ℝ) ≤
      Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 1600) := by
    rw [nat_rpow_quarter_eq_sqrt_mul_exp hN_pos]
    have h := lin_tail_le_div_1600 hLN42
    calc (6 * Real.log (N : ℝ) + 480) * (Real.sqrt (N : ℝ) * Real.exp (-Real.log (N : ℝ) / 4))
        = Real.sqrt (N : ℝ) * ((6 * Real.log (N : ℝ) + 480) * Real.exp (-Real.log (N : ℝ) / 4)) := by ring
      _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 1600) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
  have hchains_le : Real.log (N : ℝ) * (2 * Real.log (N : ℝ) + 16) ≤
      Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 1600) := by
    have h := lin_chains_le_div_1600 hLN42
    have hsqrt_eq : Real.exp (Real.log (N : ℝ) / 2) = Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN_posR]; congr 1; ring
    rw [hsqrt_eq] at h; linarith
  have hcard_K : (K.primeFactors.card : ℝ) ≤ 16 + ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
    have : K.primeFactors.card ≤ 16 + (K.primeFactors.card - 16) := by lia
    exact_mod_cast this
  have hcard_M : (M.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) :=
    (primeFactors_card_le_two_mul_log hM_pos).trans (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hper_ex : ∀ χ : DirichletCharacter ℂ M,
      ∃ S : Finset ℂ,
        (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0) ∧
        ‖smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0)‖ ≤
          (∑ ρ ∈ S, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) * Real.sqrt (N : ℝ) +
            Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 800) +
            Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ) + ε := by
    intro χ
    have hchain := norm_smoothedPsiCharCoprime_sub_primitive_le
      cesaroKernel_nonneg cesaroKernel_le_one hN1 hK χ
    have hcard_union : ((K.primeFactors ∪ M.primeFactors).card : ℝ) ≤
        (K.primeFactors.card : ℝ) + (M.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_union_le K.primeFactors M.primeFactors
    have hchain_le : ‖smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ -
          smoothedPsiChar cesaroKernel (N : ℝ) χ.primitiveCharacter‖ ≤
        Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 1600) +
          Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
      have h1 : 1 * Real.log (N : ℝ) * ((K.primeFactors ∪ M.primeFactors).card : ℝ) ≤
          Real.log (N : ℝ) * (2 * Real.log (N : ℝ) + 16 + ((K.primeFactors.card - 16 : ℕ) : ℝ)) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    by_cases hχ1 : χ = 1
    · subst hχ1
      obtain ⟨S, hS, hbd⟩ := abs_smoothedPsiAll_cesaro_sub_half_le_zeroSum hRH hN_posR hε
      have hL1 : primitiveLFunction (1 : DirichletCharacter ℂ M) = riemannZeta :=
        primitiveLFunction_one_eq_riemannZeta
      refine ⟨S, fun ρ hρ => by simpa [hL1] using hS ρ hρ, ?_⟩
      rw [hL1]; simp only [↓reduceIte]
      have hprim_all := smoothedPsiChar_primitive_one_eq_all (d := M) cesaroKernel (N : ℝ)
      have htri := norm_add_le
        (smoothedPsiCharCoprime cesaroKernel (N : ℝ) K (1 : DirichletCharacter ℂ M) -
          smoothedPsiChar cesaroKernel (N : ℝ) (1 : DirichletCharacter ℂ M).primitiveCharacter)
        (smoothedPsiChar cesaroKernel (N : ℝ) (1 : DirichletCharacter ℂ M).primitiveCharacter - ((N : ℝ) / 2 : ℂ))
      rw [sub_add_sub_cancel] at htri
      have hcast : smoothedPsiChar cesaroKernel (N : ℝ) (1 : DirichletCharacter ℂ M).primitiveCharacter - ((N : ℝ) / 2 : ℂ) =
          ((smoothedPsiAll cesaroKernel (N : ℝ) - (N : ℝ) / 2 : ℝ) : ℂ) := by
        rw [hprim_all]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs] at htri
      have h480 : 480 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 1600) := by
        have : 0 ≤ 6 * Real.log (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
        linarith
      linarith
    · have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      have hψ_ne1 : χ.primitiveCharacter ≠ 1 := fun h1 => by
        have hc1 : χ.conductor = 1 := by
          have := congrArg DirichletCharacter.conductor h1
          rw [χ.primitiveCharacter_isPrimitive, DirichletCharacter.conductor_one] at this; exact this
        exact hχ1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc1)
      obtain ⟨S, hS, hbd⟩ := norm_smoothedPsiChar_cesaro_le_zeroSum
        χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hψ_ne1 hPrimLine hN_posR hε
      refine ⟨S, hS, ?_⟩
      simp only [hχ1, ↓reduceIte, sub_zero]
      have htri := norm_add_le
        (smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ -
          smoothedPsiChar cesaroKernel (N : ℝ) χ.primitiveCharacter)
        (smoothedPsiChar cesaroKernel (N : ℝ) χ.primitiveCharacter)
      rw [sub_add_cancel] at htri
      have hcond_le : Real.log (χ.conductor : ℝ) ≤ Real.log (N : ℝ) :=
        (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
          (by exact_mod_cast Nat.le_of_dvd hM_pos χ.conductor_dvd_level)).trans hMN
      have htail_cond : (6 * Real.log (χ.conductor : ℝ) + 450) * (N : ℝ) ^ (1 / 4 : ℝ) ≤
          Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 1600) :=
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans htail_le
      change _ ≤ (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) ρ : ℝ) /
        ‖ρ * (ρ + 1)‖) * Real.sqrt (N : ℝ) + _ + _ + ε
      linarith
  let S : DirichletCharacter ℂ M → Finset ℂ := fun χ => Classical.choose (hper_ex χ)
  have hS_crit : ∀ χ : DirichletCharacter ℂ M, ∀ ρ ∈ S χ, ρ.re = 1 / 2 ∧ primitiveLFunction χ ρ = 0 :=
    fun χ => (Classical.choose_spec (hper_ex χ)).1
  have hS_bd : ∀ χ : DirichletCharacter ℂ M,
      ‖smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0)‖ ≤
        (∑ ρ ∈ S χ, (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) * Real.sqrt (N : ℝ) +
          (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 800) +
            Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ)) + ε := fun χ => by
    linarith [(Classical.choose_spec (hper_ex χ)).2]
  have hsum := Finset.sum_le_sum fun χ (_ : χ ∈ Finset.univ) => hS_bd χ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, hcard_univ] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (Nat.totient M : ℝ))
  have havg_simp : (1 / (Nat.totient M : ℝ)) *
      (((∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
          (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) * Real.sqrt (N : ℝ)) +
        (Nat.totient M : ℝ) * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 800) +
          Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ)) +
        (Nat.totient M : ℝ) * ε) =
      ((1 / (Nat.totient M : ℝ)) *
        ∑ χ : DirichletCharacter ℂ M, ∑ ρ ∈ S χ,
          (analyticOrderNatAt (primitiveLFunction χ) ρ : ℝ) / ‖ρ * (ρ + 1)‖) * Real.sqrt (N : ℝ) +
      (Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 800) +
        Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ)) + ε := by
    field_simp [hphi_pos.ne']
  rw [havg_simp] at hmul
  have hz_avg := lin_zero_sum_avg_bound_odd hGRH hM_odd S hS_crit
  have hz_mul := mul_le_mul_of_nonneg_right hz_avg (Real.sqrt_nonneg (N : ℝ))
  linarith

/-- **Linear Weight Arithmetic Progression Error Bound (`fin:1`, eq. 1 & 15 — `linearOrdCoeffHi`)**:
for any odd `d ≥ 1`, `(r, d) = 1`, `K ≥ 1`, `42.83 ≤ Real.log N`, `Real.log d ≤ Real.log N`:
`|smoothedPsiAPCoprime cesaroKernel N K d r - (N / 2) / φ(d)| ≤
  √N * (max (3127 / 500) ((43 / 80) * Real.log d) + Real.log N / 800) + Real.log N * (ω(K) - 16)_+`. -/
theorem linear_progression_error_bound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N K d r : ℕ} [NeZero d] (hd_odd : Odd d) (hcop : Nat.Coprime r d) (hK : K ≠ 0)
    (hLN42 : 4283 / 100 ≤ Real.log (N : ℝ))
    (hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ)) :
    |smoothedPsiAPCoprime cesaroKernel (N : ℝ) K d r - ((N : ℝ) / 2) / (Nat.totient d : ℝ)| ≤
      Real.sqrt (N : ℝ) * (max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (d : ℝ)) + Real.log (N : ℝ) / 800) +
        Real.log (N : ℝ) * ((K.primeFactors.card - 16 : ℕ) : ℝ) := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
  have hr_unit : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hcop
  have horth := smoothedPsiAPCoprime_eq_sum_characters hcop cesaroKernel (N : ℝ) K
  have hsub : ((smoothedPsiAPCoprime cesaroKernel (N : ℝ) K d r - ((N : ℝ) / 2) / (Nat.totient d : ℝ) : ℝ) : ℂ) =
      (1 / (Nat.totient d : ℂ)) *
        ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ *
          (smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0)) := by
    have hsplit : ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ *
          (smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0)) =
        (∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ) -
          ((N : ℝ) / 2 : ℂ) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      congr 1
      have h1 : ∑ χ : DirichletCharacter ℂ d, (χ (r : ZMod d))⁻¹ * (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0) =
          ((1 : DirichletCharacter ℂ d) (r : ZMod d))⁻¹ * ((N : ℝ) / 2 : ℂ) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro χ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ 1) h
      have h1val : (1 : DirichletCharacter ℂ d) (r : ZMod d) = 1 := MulChar.one_apply hr_unit
      rw [h1, h1val, inv_one, one_mul]
    rw [hsplit]
    push_cast
    rw [horth]
    ring
  have hnorm_le : |smoothedPsiAPCoprime cesaroKernel (N : ℝ) K d r - ((N : ℝ) / 2) / (Nat.totient d : ℝ)| ≤
      (1 / (Nat.totient d : ℝ)) *
        ∑ χ : DirichletCharacter ℂ d,
          ‖smoothedPsiCharCoprime cesaroKernel (N : ℝ) K χ - (if χ = 1 then ((N : ℝ) / 2 : ℂ) else 0)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hsub, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)) (by positivity)
    rw [norm_mul, norm_char_inv_eq_one_of_isUnit χ hr_unit, one_mul]
  exact hnorm_le.trans (linear_character_avg_error_bound hGRH hd_odd hK hLN42 hdN)

/-- Plain (`K = 1`, no extra chains) linear arithmetic progression error bound matching `CertTypes.linearOrdCoeffHi`
and `OrdinaryBudget.progressionRem .linear N d`! -/
theorem linear_progression_error_bound_plain
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {N d r : ℕ} [NeZero d] (hd_odd : Odd d) (hcop : Nat.Coprime r d)
    (hLN42 : 4283 / 100 ≤ Real.log (N : ℝ))
    (hdN : Real.log (d : ℝ) ≤ Real.log (N : ℝ)) :
    |smoothedPsiAPCoprime cesaroKernel (N : ℝ) 1 d r - ((N : ℝ) / 2) / (Nat.totient d : ℝ)| ≤
      Real.sqrt (N : ℝ) * (max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * Real.log (d : ℝ)) + Real.log (N : ℝ) / 800) := by
  have h := linear_progression_error_bound hGRH hd_odd hcop one_ne_zero hLN42 hdN
  simpa using h

end

end
end BuchstabSwitchingK2.FiniteSlabs
