import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.FiniteFixedNonunitMangoldt

/-!
Cut premise 1/3 of `L-goldbach-cut-bd6e4b66b25b700fab02fa07` (route `explicit-sieve-analytic-inputs`,
program `grh`): unsmoothing of the smoothed explicit formula in arithmetic progressions.

Method.  The smoothing kernel `phi δ` is `1` on `(-∞, -δ]`, decreases to `0` on `[-δ, δ]` and is
`0` afterwards, so it is nonnegative and at most `1`; with `y = x * exp δ` it is `1` on every
`n ≤ x`.  Hence the unsmoothed sum over the class `a mod q` up to `x` is at most the smoothed sum
up to `exp δ * y = x * exp (2δ)`.  Character orthogonality mod `q` rewrites that smoothed sum as
`φ(q)⁻¹` times the sum over all characters mod `q` of `χ (a⁻¹)` times the smoothed twisted sum.
The principal character contributes at most `ψ(⌊x exp 2δ⌋)`, bounded by Schoenfeld under GRH
(`Conjectures.Goldbach.RhSchoenfeldPsi`), which is where the term `x (e^{2δ} - 1) + √(x e^{2δ})
log²(x e^{2δ}) / (8π)` comes from.  Every nonprincipal `χ` is compared with its primitive
counterpart `χ*` mod `d = conductor χ` (necessarily `d ≥ 3`, since a character mod `2` is trivial):
the hypothesis bounds the smoothed sum of `χ*` by `x6`, and the Euler-factor loss between `χ` and
`χ*` is at most `ω(q) log (x e^{2δ})` (the weighted form of
`Conjectures.Goldbach.GmPrimitiveEulerLoss`, from `Conjectures.Goldbach.FiniteFixedNonunitMangoldt`).
-/

namespace Conjectures.Cuts.Taskf8b7a35e43dca1173178b2b6_aux

/-- The smoothing kernel of the hypothesis. -/
noncomputable def phi (δ w : ℝ) : ℝ :=
  if w ≤ -δ then 1 else if w ≤ 0 then 1 - (w + δ) ^ 2 / (2 * δ ^ 2)
  else if w < δ then (δ - w) ^ 2 / (2 * δ ^ 2) else 0

theorem phi_nonneg {δ : ℝ} (hδ : 0 < δ) (w : ℝ) : 0 ≤ phi δ w := by
  unfold phi
  split_ifs
  · norm_num
  · have h : (w + δ) ^ 2 ≤ δ ^ 2 := by nlinarith
    have h2 : 0 < 2 * δ ^ 2 := by positivity
    have h3 : (w + δ) ^ 2 / (2 * δ ^ 2) ≤ 1 := by
      rw [div_le_one h2]; linarith
    linarith
  · positivity
  · norm_num

theorem phi_le_one {δ : ℝ} (hδ : 0 < δ) (w : ℝ) : phi δ w ≤ 1 := by
  unfold phi
  split_ifs
  · norm_num
  · have h : 0 ≤ (w + δ) ^ 2 / (2 * δ ^ 2) := by positivity
    linarith
  · have h : (δ - w) ^ 2 ≤ δ ^ 2 := by nlinarith
    have h2 : 0 < 2 * δ ^ 2 := by positivity
    have h3 : (δ - w) ^ 2 / (2 * δ ^ 2) ≤ 1 := by
      rw [div_le_one h2]; linarith
    linarith
  · norm_num

theorem phi_eq_one {δ w : ℝ} (hw : w ≤ -δ) : phi δ w = 1 := by
  unfold phi
  simp [hw]

theorem zmod_two_eq (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

theorem char_two_eq_one (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  refine MulChar.ext' fun a => ?_
  rcases zmod_two_eq a with rfl | rfl
  · rw [MulChar.map_zero, MulChar.map_zero]
  · rw [MulChar.map_one, MulChar.map_one]

theorem conductor_two_eq_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (h : χ.conductor = 2) : χ = 1 := by
  have h0 := h
  have hft : χ.FactorsThrough 2 := by
    have h := DirichletCharacter.factorsThrough_conductor χ
    rwa [h0] at h
  rcases hft with ⟨hd, χ₀, hχ⟩
  have hχ₀ : χ₀ = 1 := char_two_eq_one χ₀
  rw [hχ₀, DirichletCharacter.changeLevel_one] at hχ
  exact hχ

theorem conductor_ge_three {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    3 ≤ χ.conductor := by
  have h0 : χ.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero χ
  have h1 : χ.conductor ≠ 1 := fun h => hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  have h2 : χ.conductor ≠ 2 := fun h => hχ (conductor_two_eq_one χ h)
  omega

end Conjectures.Cuts.Taskf8b7a35e43dca1173178b2b6_aux

theorem Conjectures.Cuts.Taskf8b7a35e43dca1173178b2b6 :
    (∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) → ∀ (x2 : ℝ) (x3 x4 : ℕ) (x5 x6 : ℝ), (100 : ℝ) ≤ x2 → (3 : ℕ) ≤ x3 → x4.Coprime x3 → ↑x3 ^ (2 : ℕ) < x2 → (0 : ℝ) < x5 → x5 ≤ (1 / 10 : ℝ) → (∀ (x13 : ℕ) (x14 : DirichletCharacter ℂ x13), x13 ∣ x3 → (3 : ℕ) ≤ x13 → x14.IsPrimitive → ‖∑ x18 ∈ Finset.Icc (1 : ℕ) ⌊Real.exp x5 * (x2 * Real.exp x5)⌋₊, ↑(ArithmeticFunction.vonMangoldt x18 * (fun (x19 : ℝ) => if x19 ≤ -x5 then (1 : ℝ) else if x19 ≤ (0 : ℝ) then (1 : ℝ) - (x19 + x5) ^ (2 : ℕ) / ((2 : ℝ) * x5 ^ (2 : ℕ)) else if x19 < x5 then (x5 - x19) ^ (2 : ℕ) / ((2 : ℝ) * x5 ^ (2 : ℕ)) else (0 : ℝ)) (Real.log (↑x18 / (x2 * Real.exp x5)))) * x14 ↑x18‖ ≤ x6) → ∑ x14 ∈ Finset.Icc (1 : ℕ) ⌊x2⌋₊ with x14 ≡ x4 [MOD x3], ArithmeticFunction.vonMangoldt x14 - x2 / ↑x3.totient ≤ (x2 * (Real.exp ((2 : ℝ) * x5) - (1 : ℝ)) + √(x2 * Real.exp ((2 : ℝ) * x5)) * Real.log (x2 * Real.exp ((2 : ℝ) * x5)) ^ (2 : ℕ) / ((8 : ℝ) * Real.pi)) / ↑x3.totient + ((1 : ℝ) - (1 : ℝ) / ↑x3.totient) * (↑x3.primeFactors.card * Real.log (x2 * Real.exp ((2 : ℝ) * x5)) + x6) := by
  intro hGRH X q a δ B hX hq hcop _hsq hδ _hδ10 hsm
  haveI : NeZero q := ⟨by omega⟩
  have hq1 : 1 ≤ q := by omega
  have hXpos : 0 < X := by linarith
  have hexp1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ.le
  set y : ℝ := X * Real.exp δ with hy_def
  set M : ℕ := ⌊Real.exp δ * y⌋₊ with hM_def
  have hy : 0 < y := by dsimp only [y]; positivity
  have hYeq : Real.exp δ * y = X * Real.exp (2 * δ) := by
    dsimp only [y]
    rw [show (2 : ℝ) * δ = δ + δ by ring, Real.exp_add]
    ring
  have hXle : X ≤ Real.exp δ * y := by
    dsimp only [y]
    nlinarith [Real.exp_pos δ, hXpos, hexp1]
  have hMge : ⌊X⌋₊ ≤ M := Nat.floor_mono hXle
  have hM100 : 100 ≤ M := le_trans (Nat.le_floor hX) hMge
  have hM1 : 1 ≤ M := by omega
  have hMle : (M : ℝ) ≤ X * Real.exp (2 * δ) := by
    have : (M : ℝ) ≤ Real.exp δ * y := Nat.floor_le (by positivity)
    linarith [hYeq]
  have hYpos : 0 < X * Real.exp (2 * δ) := by positivity
  have hYge1 : 1 ≤ X * Real.exp (2 * δ) := by
    have : 1 ≤ Real.exp (2 * δ) := Real.one_le_exp (by linarith)
    nlinarith
  -- the weight and the smoothed twisted sums
  let W : ℕ → ℝ := fun n =>
    (ArithmeticFunction.vonMangoldt n : ℝ) *
      Conjectures.Cuts.Taskf8b7a35e43dca1173178b2b6_aux.phi δ (Real.log ((n : ℝ) / y))
  let S : DirichletCharacter ℂ q → ℂ := fun χ =>
    ∑ n ∈ Finset.Icc 1 M, (W n : ℂ) * χ (n : ZMod q)
  have hsm' : ∀ (d : ℕ) (χ' : DirichletCharacter ℂ d), d ∣ q → 3 ≤ d → χ'.IsPrimitive →
      ‖∑ n ∈ Finset.Icc 1 M, (W n : ℂ) * χ' (n : ZMod d)‖ ≤ B := by
    intro d χ' hd h3 hp
    have h := hsm d χ' hd h3 hp
    exact h
  have hWnonneg : ∀ n, 0 ≤ W n := fun n =>
    mul_nonneg (by exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg)
      (Conjectures.Cuts.Taskf8b7a35e43dca1173178b2b6_aux.phi_nonneg hδ _)
  have hWle : ∀ n, W n ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := by
    intro n
    have hΛ : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := by
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
    have hφ := Conjectures.Cuts.Taskf8b7a35e43dca1173178b2b6_aux.phi_le_one hδ
      (Real.log ((n : ℝ) / y))
    dsimp only [W]
    nlinarith
  -- the kernel is 1 on n ≤ x
  have hphi1 : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊X⌋₊ →
      Conjectures.Cuts.Taskf8b7a35e43dca1173178b2b6_aux.phi δ (Real.log ((n : ℝ) / y)) = 1 := by
    intro n hn1 hnX
    have hnXR : (n : ℝ) ≤ X := le_trans (by exact_mod_cast hnX) (Nat.floor_le hXpos.le)
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hlogy : Real.log y = Real.log X + δ := by
      dsimp only [y]
      rw [Real.log_mul hXpos.ne' (Real.exp_ne_zero δ), Real.log_exp]
    have hlog : Real.log ((n : ℝ) / y) = Real.log (n : ℝ) - Real.log X - δ := by
      rw [Real.log_div hnpos.ne' hy.ne', hlogy]
      ring
    have hle : Real.log (n : ℝ) ≤ Real.log X := Real.log_le_log hnpos hnXR
    rw [hlog]
    exact Conjectures.Cuts.Taskf8b7a35e43dca1173178b2b6_aux.phi_eq_one (by linarith)
  -- step 1 : unsmoothing
  have hstep1 : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊ with n ≡ a [MOD q],
        (ArithmeticFunction.vonMangoldt n : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 M with n ≡ a [MOD q], W n := by
    have hconv : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊ with n ≡ a [MOD q],
          (ArithmeticFunction.vonMangoldt n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊ with n ≡ a [MOD q], W n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := Finset.mem_filter.mp hn
      have h1 := (Finset.mem_Icc.mp hn'.1).1
      have h2 := (Finset.mem_Icc.mp hn'.1).2
      dsimp only [W]
      rw [hphi1 n h1 h2, mul_one]
    rw [hconv]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn'.1).1,
        le_trans (Finset.mem_Icc.mp hn'.1).2 hMge⟩, hn'.2⟩
    · intro n _hn _
      exact hWnonneg n
  -- step 2 : character orthogonality mod q
  have hqtot : 0 < q.totient := Nat.totient_pos.mpr (by omega)
  have haunit : IsUnit ((a : ℕ) : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact hcop
  let u : (ZMod q)ˣ := haunit.unit
  have hu : (u : ZMod q) = ((a : ℕ) : ZMod q) := haunit.unit_spec
  have hva : ((↑(u⁻¹) : ZMod q)) * ((a : ℕ) : ZMod q) = 1 := by
    have h : ((↑(u⁻¹) : ZMod q)) * ((a : ℕ) : ZMod q) = ((↑(u⁻¹ * u) : ZMod q)) := by
      rw [Units.val_mul, hu]
    rw [h, inv_mul_cancel, Units.val_one]
  have hper : ∀ n : ℕ, (∑ χ : DirichletCharacter ℂ q,
        χ ((↑(u⁻¹) : ZMod q)) * ((W n : ℂ) * χ (n : ZMod q))) =
      if Nat.ModEq q n a then (W n : ℂ) * (q.totient : ℂ) else 0 := by
    intro n
    have h1 : (∑ χ : DirichletCharacter ℂ q,
          χ ((↑(u⁻¹) : ZMod q)) * ((W n : ℂ) * χ (n : ZMod q))) =
        (W n : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          χ ((↑(u⁻¹) : ZMod q)) * χ (n : ZMod q) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun χ _ => by ring
    have h2 : (∑ χ : DirichletCharacter ℂ q,
          χ ((↑(u⁻¹) : ZMod q)) * χ (n : ZMod q)) =
        ∑ χ : DirichletCharacter ℂ q, χ (((↑(u⁻¹) : ZMod q)) * (n : ZMod q)) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [← map_mul]
    rw [h1, h2, DirichletCharacter.sum_characters_eq ℂ (((↑(u⁻¹) : ZMod q)) * (n : ZMod q))]
    by_cases h : Nat.ModEq q n a
    · have heq : ((a : ℕ) : ZMod q) = ((n : ℕ) : ZMod q) :=
        (ZMod.natCast_eq_natCast_iff a n q).mpr h.symm
      have hprod : ((↑(u⁻¹) : ZMod q)) * ((n : ℕ) : ZMod q) = 1 := by
        rw [← heq]; exact hva
      simp [h, hprod]
    · have hne : ((a : ℕ) : ZMod q) ≠ ((n : ℕ) : ZMod q) := fun he =>
        h ((ZMod.natCast_eq_natCast_iff a n q).mp he).symm
      have hprod : ((↑(u⁻¹) : ZMod q)) * ((n : ℕ) : ZMod q) ≠ 1 := by
        intro hh
        apply hne
        calc ((a : ℕ) : ZMod q) = ((a : ℕ) : ZMod q) * 1 := by ring
          _ = ((a : ℕ) : ZMod q) * (((↑(u⁻¹) : ZMod q)) * ((n : ℕ) : ZMod q)) := by rw [hh]
          _ = (((a : ℕ) : ZMod q) * ((↑(u⁻¹) : ZMod q))) * ((n : ℕ) : ZMod q) := by ring
          _ = ((n : ℕ) : ZMod q) := by
              rw [mul_comm ((a : ℕ) : ZMod q) ((↑(u⁻¹) : ZMod q)), hva, one_mul]
      simp [h, hprod]
  have horth : ((∑ n ∈ Finset.Icc 1 M with n ≡ a [MOD q], W n : ℝ) : ℂ) =
      ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ ((↑(u⁻¹) : ZMod q)) * S χ := by
    have hL : ((∑ n ∈ Finset.Icc 1 M with n ≡ a [MOD q], W n : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 M, if Nat.ModEq q n a then (W n : ℂ) else 0 := by
      rw [Complex.ofReal_sum, Finset.sum_filter]
    have hR : (∑ χ : DirichletCharacter ℂ q, χ ((↑(u⁻¹) : ZMod q)) * S χ) =
        ∑ n ∈ Finset.Icc 1 M, ∑ χ : DirichletCharacter ℂ q,
          χ ((↑(u⁻¹) : ZMod q)) * ((W n : ℂ) * χ (n : ZMod q)) := by
      simp only [S, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hper n]
    by_cases h : Nat.ModEq q n a
    · simp only [h, ↓reduceIte]
      have hφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hqtot.ne'
      have hcomm : (W n : ℂ) * (q.totient : ℂ) = (q.totient : ℂ) * (W n : ℂ) := mul_comm _ _
      rw [hcomm, ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]
    · simp [h]
  -- step 3 : separating the principal character
  have hsplit : (∑ χ : DirichletCharacter ℂ q, χ ((↑(u⁻¹) : ZMod q)) * S χ) =
      S 1 + ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ ((↑(u⁻¹) : ZMod q)) * S χ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
    have h1 : ((1 : DirichletCharacter ℂ q) ((↑(u⁻¹) : ZMod q))) = 1 := MulChar.one_apply_coe (u⁻¹)
    rw [h1, one_mul]
  -- step 4 : the principal character
  have hS1 : ‖S 1‖ ≤ ∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt n : ℝ) := by
    dsimp only [S]
    calc ‖∑ n ∈ Finset.Icc 1 M, (W n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)‖
        ≤ ∑ n ∈ Finset.Icc 1 M, ‖(W n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 M, W n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hWnonneg n)]
          have h2 := DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ q) (n : ZMod q)
          nlinarith [hWnonneg n]
      _ ≤ ∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt n : ℝ) :=
          Finset.sum_le_sum fun n _ => hWle n
  -- step 5 : every nonprincipal character
  have hSchi : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖S χ‖ ≤ (q.primeFactors.card : ℝ) * Real.log (X * Real.exp (2 * δ)) + B := by
    intro χ hχ
    set d : ℕ := χ.conductor with hd_def
    have hd_dvd : d ∣ q := DirichletCharacter.conductor_dvd_level χ
    have hd3 : 3 ≤ d :=
      Conjectures.Cuts.Taskf8b7a35e43dca1173178b2b6_aux.conductor_ge_three χ hχ
    have hprim : (χ.primitiveCharacter : DirichletCharacter ℂ d).IsPrimitive :=
      DirichletCharacter.primitiveCharacter_isPrimitive χ
    have hB : ‖∑ n ∈ Finset.Icc 1 M, (W n : ℂ) * χ.primitiveCharacter (n : ZMod d)‖ ≤ B :=
      hsm' d χ.primitiveCharacter hd_dvd hd3 hprim
    have hterm : ∀ n : ℕ,
        ‖(W n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod d))‖ ≤
          if ¬ Nat.Coprime n q then (ArithmeticFunction.vonMangoldt n : ℝ) else 0 := by
      intro n
      by_cases hc : Nat.Coprime n q
      · have heq : χ (n : ZMod q) = χ.primitiveCharacter (n : ZMod d) := by
          have h := DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ
            (Nat.isCoprime_iff_coprime.mpr hc)
          simpa only [Int.cast_natCast] using h.symm
        simp [hc, heq]
      · have hz : χ (n : ZMod q) = 0 := by
          simpa using (χ.apply_eq_zero_iff (n : ℤ)).2
            (fun h => hc (Nat.isCoprime_iff_coprime.mp h))
        simp only [hc]
        rw [hz, zero_sub, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (hWnonneg n)]
        calc W n * ‖χ.primitiveCharacter (n : ZMod d)‖
            ≤ W n * 1 :=
              mul_le_mul_of_nonneg_left (χ.primitiveCharacter.norm_le_one _) (hWnonneg n)
          _ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := by linarith [hWle n]
    have hdiff : S χ - ∑ n ∈ Finset.Icc 1 M, (W n : ℂ) * χ.primitiveCharacter (n : ZMod d) =
        ∑ n ∈ Finset.Icc 1 M,
          (W n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod d)) := by
      dsimp only [S]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hloss : ‖S χ - ∑ n ∈ Finset.Icc 1 M, (W n : ℂ) * χ.primitiveCharacter (n : ZMod d)‖ ≤
        (q.primeFactors.card : ℝ) * Real.log (X * Real.exp (2 * δ)) := by
      rw [hdiff]
      calc ‖∑ n ∈ Finset.Icc 1 M,
              (W n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod d))‖
          ≤ ∑ n ∈ Finset.Icc 1 M,
              ‖(W n : ℂ) * (χ (n : ZMod q) - χ.primitiveCharacter (n : ZMod d))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 M,
              (if ¬ Nat.Coprime n q then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) :=
            Finset.sum_le_sum fun n _ => hterm n
        _ = ∑ n ∈ (Finset.Icc 1 M).filter (fun n => ¬ Nat.Coprime n q),
              (ArithmeticFunction.vonMangoldt n : ℝ) := (Finset.sum_filter _ _).symm
        _ ≤ ∑ n ∈ (Finset.range (M + 1)).filter (fun n => ¬ Nat.Coprime n q),
              (ArithmeticFunction.vonMangoldt n : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun _ _ _ => by exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg)
            intro n hn
            have hn' := Finset.mem_filter.mp hn
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn'.1; omega), hn'.2⟩
        _ ≤ (q.primeFactors.card : ℝ) * Real.log (M : ℝ) :=
            Conjectures.Goldbach.FiniteFixedNonunitMangoldt q M hq1 hM1
        _ ≤ (q.primeFactors.card : ℝ) * Real.log (X * Real.exp (2 * δ)) :=
            mul_le_mul_of_nonneg_left
              (Real.log_le_log (by exact_mod_cast hM1) hMle) (Nat.cast_nonneg _)
    have hdecomp : S χ = (∑ n ∈ Finset.Icc 1 M, (W n : ℂ) * χ.primitiveCharacter (n : ZMod d)) +
        (S χ - ∑ n ∈ Finset.Icc 1 M, (W n : ℂ) * χ.primitiveCharacter (n : ZMod d)) := by ring
    rw [hdecomp]
    have hfin := (norm_add_le _ _).trans (add_le_add hB hloss)
    linarith
  -- step 6 : assembling the sum over the nonprincipal characters
  have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card = q.totient - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast hqtot
  have hφne : (q.totient : ℝ) ≠ 0 := hφ.ne'
  have hE : ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ ((↑(u⁻¹) : ZMod q)) * S χ‖ ≤
      ((q.totient : ℝ) - 1) * ((q.primeFactors.card : ℝ) * Real.log (X * Real.exp (2 * δ)) + B) := by
    calc ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            χ ((↑(u⁻¹) : ZMod q)) * S χ‖
        ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            ‖χ ((↑(u⁻¹) : ZMod q)) * S χ‖ := norm_sum_le _ _
      _ ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            ((q.primeFactors.card : ℝ) * Real.log (X * Real.exp (2 * δ)) + B) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hχne : χ ≠ 1 := Finset.ne_of_mem_erase hχ
          have h1 : ‖χ ((↑(u⁻¹) : ZMod q)) * S χ‖ ≤ ‖S χ‖ := by
            rw [norm_mul]
            have h2 := DirichletCharacter.norm_le_one χ ((↑(u⁻¹) : ZMod q))
            have h3 : 0 ≤ ‖S χ‖ := norm_nonneg _
            nlinarith
          exact h1.trans (hSchi χ hχne)
      _ = (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) *
            ((q.primeFactors.card : ℝ) * Real.log (X * Real.exp (2 * δ)) + B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((q.totient : ℝ) - 1) *
            ((q.primeFactors.card : ℝ) * Real.log (X * Real.exp (2 * δ)) + B) := by
          rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
  -- step 7 : the smoothed sum in the class
  have hT : (∑ n ∈ Finset.Icc 1 M with n ≡ a [MOD q], W n) ≤
      ((q.totient : ℝ))⁻¹ * (∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt n : ℝ)) +
      ((q.totient : ℝ))⁻¹ * ((q.totient : ℝ) - 1) *
        ((q.primeFactors.card : ℝ) * Real.log (X * Real.exp (2 * δ)) + B) := by
    have hTnn : 0 ≤ ∑ n ∈ Finset.Icc 1 M with n ≡ a [MOD q], W n :=
      Finset.sum_nonneg fun n _ => hWnonneg n
    calc (∑ n ∈ Finset.Icc 1 M with n ≡ a [MOD q], W n)
        = ‖((∑ n ∈ Finset.Icc 1 M with n ≡ a [MOD q], W n : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hTnn]
      _ = ‖((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
            χ ((↑(u⁻¹) : ZMod q)) * S χ‖ := by rw [horth]
      _ = ((q.totient : ℝ))⁻¹ * ‖∑ χ : DirichletCharacter ℂ q,
            χ ((↑(u⁻¹) : ZMod q)) * S χ‖ := by
            have hnorm : ‖((q.totient : ℂ))⁻¹‖ = ((q.totient : ℝ))⁻¹ := by
              rw [norm_inv, ← Complex.ofReal_natCast, Complex.norm_real,
                Real.norm_of_nonneg (Nat.cast_nonneg (q.totient))]
            rw [norm_mul, hnorm]
      _ ≤ ((q.totient : ℝ))⁻¹ * (‖S 1‖ + ‖∑ χ ∈
            (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
            χ ((↑(u⁻¹) : ZMod q)) * S χ‖) := by
            rw [hsplit]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hφ.le)
      _ ≤ ((q.totient : ℝ))⁻¹ * ((∑ n ∈ Finset.Icc 1 M,
            (ArithmeticFunction.vonMangoldt n : ℝ)) + ((q.totient : ℝ) - 1) *
            ((q.primeFactors.card : ℝ) * Real.log (X * Real.exp (2 * δ)) + B)) :=
            mul_le_mul_of_nonneg_left (add_le_add hS1 hE) (inv_nonneg.mpr hφ.le)
      _ = _ := by ring
  -- step 8 : Schoenfeld for the principal character
  have hRH : ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hne
    have h := hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hne)
    rwa [DirichletCharacter.LFunction_modOne_eq] at h
  have hpsi : (∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt n : ℝ)) ≤
      X * Real.exp (2 * δ) + Real.sqrt (X * Real.exp (2 * δ)) *
        (Real.log (X * Real.exp (2 * δ))) ^ 2 / (8 * Real.pi) := by
    have hM100R : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM100
    have hsch := Conjectures.Goldbach.RhSchoenfeldPsi hRH (M : ℝ) (by linarith)
    simp only [Nat.floor_natCast] at hsch
    have h1 : (∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt n : ℝ)) ≤
        (M : ℝ) + Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ 2 / (8 * Real.pi) := by
      have := (abs_le.mp hsch).2
      linarith
    have hlogle : Real.log (M : ℝ) ≤ Real.log (X * Real.exp (2 * δ)) :=
      Real.log_le_log (by exact_mod_cast hM1) hMle
    have hsq : (Real.log (M : ℝ)) ^ 2 ≤ (Real.log (X * Real.exp (2 * δ))) ^ 2 := by
      have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
      nlinarith
    have hsqrt : Real.sqrt (M : ℝ) ≤ Real.sqrt (X * Real.exp (2 * δ)) := Real.sqrt_le_sqrt hMle
    have hprod : Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ 2 ≤
        Real.sqrt (X * Real.exp (2 * δ)) * (Real.log (X * Real.exp (2 * δ))) ^ 2 :=
      mul_le_mul hsqrt hsq (sq_nonneg _) (Real.sqrt_nonneg _)
    have h8pi : (0 : ℝ) < 8 * Real.pi := by positivity
    have hdiv : Real.sqrt (M : ℝ) * (Real.log (M : ℝ)) ^ 2 / (8 * Real.pi) ≤
        Real.sqrt (X * Real.exp (2 * δ)) * (Real.log (X * Real.exp (2 * δ))) ^ 2 /
          (8 * Real.pi) := div_le_div_of_nonneg_right hprod h8pi.le
    linarith
  -- step 9 : conclusion
  have hident : ((q.totient : ℝ))⁻¹ * ((q.totient : ℝ) - 1) = 1 - 1 / (q.totient : ℝ) := by
    field_simp [hφne]
  have hrew : ((q.totient : ℝ))⁻¹ * (X * Real.exp (2 * δ) + Real.sqrt (X * Real.exp (2 * δ)) *
        (Real.log (X * Real.exp (2 * δ))) ^ 2 / (8 * Real.pi)) - X / (q.totient : ℝ) =
      (X * (Real.exp (2 * δ) - 1) + Real.sqrt (X * Real.exp (2 * δ)) *
        (Real.log (X * Real.exp (2 * δ))) ^ 2 / (8 * Real.pi)) / (q.totient : ℝ) := by
    have h8pi : (8 : ℝ) * Real.pi ≠ 0 := by positivity
    field_simp [hφne, h8pi]; ring
  have hφinv : 0 ≤ ((q.totient : ℝ))⁻¹ := inv_nonneg.mpr hφ.le
  calc (∑ n ∈ Finset.Icc 1 ⌊X⌋₊ with n ≡ a [MOD q], (ArithmeticFunction.vonMangoldt n : ℝ)) -
        X / (q.totient : ℝ)
      ≤ (∑ n ∈ Finset.Icc 1 M with n ≡ a [MOD q], W n) - X / (q.totient : ℝ) := by
          linarith [hstep1]
    _ ≤ ((q.totient : ℝ))⁻¹ * (X * Real.exp (2 * δ) + Real.sqrt (X * Real.exp (2 * δ)) *
          (Real.log (X * Real.exp (2 * δ))) ^ 2 / (8 * Real.pi)) +
        ((q.totient : ℝ))⁻¹ * ((q.totient : ℝ) - 1) *
          ((q.primeFactors.card : ℝ) * Real.log (X * Real.exp (2 * δ)) + B) -
        X / (q.totient : ℝ) := by
          have hle : ((q.totient : ℝ))⁻¹ *
              (∑ n ∈ Finset.Icc 1 M, (ArithmeticFunction.vonMangoldt n : ℝ)) ≤
              ((q.totient : ℝ))⁻¹ * (X * Real.exp (2 * δ) + Real.sqrt (X * Real.exp (2 * δ)) *
                (Real.log (X * Real.exp (2 * δ))) ^ 2 / (8 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hpsi hφinv
          linarith [hT]
    _ = (((q.totient : ℝ))⁻¹ * (X * Real.exp (2 * δ) + Real.sqrt (X * Real.exp (2 * δ)) *
          (Real.log (X * Real.exp (2 * δ))) ^ 2 / (8 * Real.pi)) - X / (q.totient : ℝ)) +
        ((q.totient : ℝ))⁻¹ * ((q.totient : ℝ) - 1) *
          ((q.primeFactors.card : ℝ) * Real.log (X * Real.exp (2 * δ)) + B) := by ring
    _ = (X * (Real.exp (2 * δ) - 1) + Real.sqrt (X * Real.exp (2 * δ)) *
          (Real.log (X * Real.exp (2 * δ))) ^ 2 / (8 * Real.pi)) / (q.totient : ℝ) +
        ((1 : ℝ) - 1 / (q.totient : ℝ)) *
          ((q.primeFactors.card : ℝ) * Real.log (X * Real.exp (2 * δ)) + B) := by
          rw [hrew, hident]
