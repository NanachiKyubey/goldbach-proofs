import Goldbach.DoubleSieve5ShortMomentAux
import Goldbach.SieveRangeLevelsAuxFourier
import Mathlib.NumberTheory.Harmonic.Bounds

/-! K3H (1), the fourth moment of short rational fractions over every residue. -/

namespace Goldbach

open Finset DS5Plan
open scoped Classical

noncomputable section

namespace DoubleSieve5ShortMoment

private lemma sum_character {q : ℕ} [NeZero q] (a : ZMod q) :
    (∑ v : ZMod q, ZMod.stdAddChar (v * a)) = if a = 0 then (q : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha, ZMod.card]
  · simp only [if_neg ha, mul_comm _ a]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q ha)

private lemma neg_mem_shortNumerators {K : ℕ} {j : ℤ} (hj : j ∈ shortNumerators K) :
    -j ∈ shortNumerators K := by
  have h := mem_Icc.mp hj
  exact mem_Icc.mpr ⟨by omega, by omega⟩

private lemma conj_shortFractionSum {q : ℕ} [NeZero q] (F : ℝ) (K : ℕ)
    (c : ℕ → ℤ → ℂ) (v : ZMod q) :
    starRingEnd ℂ (shortFractionSum F K c v) =
      shortFractionSum F K (fun n j => starRingEnd ℂ (c n (-j))) v := by
  simp only [shortFractionSum, map_sum, map_mul, ← AddChar.map_neg_eq_conj]
  refine sum_congr rfl fun n _ => ?_
  refine sum_nbij' (fun j : ℤ => -j) (fun j => -j)
    (fun _ => neg_mem_shortNumerators) (fun _ => neg_mem_shortNumerators)
    (fun j _ => neg_neg j) (fun j _ => neg_neg j) ?_
  intro j _
  simp only [neg_neg, Int.cast_neg, mul_neg, neg_mul]

/-- Additive orthogonality gives a count of zero sums of four fractions.
The two conjugated factors use the same numerator interval after reflection. -/
private lemma moment_le_count {q : ℕ} [NeZero q] (F : ℝ) (K : ℕ)
    (c : ℕ → ℤ → ℂ) {U : ℝ} (hc : ∀ n j, ‖c n j‖ ≤ U) :
    (∑ v : ZMod q, ‖shortFractionSum F K c v‖ ^ 4) ≤
      (q : ℝ) * U ^ 4 * ∑ n ∈ denominatorTuples q F, ((solutions q K n).card : ℝ) := by
  let w (i : Fin 4) (n : ℕ) (j : ℤ) : ℂ :=
    if i.val < 2 then c n j else starRingEnd ℂ (c n (-j))
  have hw (i : Fin 4) (n : ℕ) (j : ℤ) : ‖w i n j‖ ≤ U := by
    dsimp [w]
    split_ifs
    · exact hc n j
    · simpa only [Complex.norm_conj] using hc n (-j)
  have hexpand (v : ZMod q) :
      ((‖shortFractionSum F K c v‖ : ℝ) : ℂ) ^ 4 =
        ∑ n ∈ denominatorTuples q F, ∑ j ∈ numeratorTuples K,
          (∏ i, w i (n i) (j i)) * ZMod.stdAddChar (v * frequency n j) := by
    calc
      _ = ∏ i, shortFractionSum F K (w i) v := by
        rw [Fin.prod_univ_four]
        norm_num [w, ← conj_shortFractionSum]
        calc
          _ = (((‖shortFractionSum F K c v‖ : ℝ) : ℂ) ^ 2) ^ 2 := by ring
          _ = _ := by rw [← Complex.mul_conj']; ring
      _ = _ := by
        simp only [shortFractionSum, prod_univ_sum, denominatorTuples, numeratorTuples]
        refine sum_congr rfl fun n _ => sum_congr rfl fun j _ => ?_
        rw [prod_mul_distrib]
        congr 1
        rw [frequency, mul_sum, Fin.sum_univ_four, Fin.prod_univ_four]
        simp only [AddChar.map_add_eq_mul, mul_assoc]
  have horth :
      (∑ v : ZMod q, ((‖shortFractionSum F K c v‖ : ℝ) : ℂ) ^ 4) =
        ∑ n ∈ denominatorTuples q F, ∑ j ∈ solutions q K n, (q : ℂ) * ∏ i, w i (n i) (j i) := by
    simp only [hexpand]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_comm]
    calc
      _ = ∑ j ∈ numeratorTuples K, (∏ i, w i (n i) (j i)) *
          (if frequency (q := q) n j = 0 then (q : ℂ) else 0) := by
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_sum, sum_character]
      _ = _ := by
        rw [solutions, sum_filter]
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> simp [mul_comm]
  calc
    _ = (∑ v : ZMod q, ((‖shortFractionSum F K c v‖ : ℝ) : ℂ) ^ 4).re := by
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]
    _ ≤ ∑ n ∈ denominatorTuples q F, ∑ _j ∈ solutions q K n, (q : ℝ) * U ^ 4 := by
      rw [horth]
      simp only [Complex.re_sum]
      refine sum_le_sum fun n _ => sum_le_sum fun j _ => (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_natCast, norm_prod]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ ∏ _i : Fin 4, U := prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hw i _ _)
        _ = _ := by simp
    _ = _ := by simp [mul_sum, nsmul_eq_mul, mul_comm]

private lemma harmonic_divisor_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      (∑ l ∈ Icc 1 M, (l.divisors.card : ℝ) ^ 4 / l) ≤ C * (M : ℝ) ^ δ := by
  let η := δ / 5
  have hη : 0 < η := by positivity
  obtain ⟨M₀, hM₀, hdiv⟩ := sr_divisor_budget_of η hη
  have hM₀pos : (0 : ℝ) < M₀ := by exact_mod_cast (by omega : 0 < M₀)
  refine ⟨(1 + 1 / η) * (M₀ : ℝ) ^ δ, by positivity, ?_⟩
  intro M hM
  let T := max M₀ M
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast hM.trans (le_max_right M₀ M)
  have hT0 : (0 : ℝ) < T := zero_lt_one.trans_le hT
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hMT : (M : ℝ) ≤ T := Nat.cast_le.mpr (le_max_right M₀ M)
  have hTη : 1 ≤ (T : ℝ) ^ η := Real.one_le_rpow hT hη.le
  have hτ (l : ℕ) (hl : l ∈ Icc 1 M) : (l.divisors.card : ℝ) ≤ (T : ℝ) ^ η :=
    hdiv T (le_max_left _ _) l (mem_Icc.mp hl).1
      ((mem_Icc.mp hl).2.trans ((le_max_right M₀ M).trans (by omega)))
  have hharm : (∑ l ∈ Icc 1 M, (l : ℝ)⁻¹) ≤ 1 + Real.log (T : ℝ) := by
    have hcast : (harmonic M : ℝ) = ∑ l ∈ Icc 1 M, (l : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [← hcast]
    exact (harmonic_le_one_add_log M).trans (add_le_add_right (Real.log_le_log hMpos hMT) 1)
  have hlog : 1 + Real.log (T : ℝ) ≤ (1 + 1 / η) * (T : ℝ) ^ η := by
    rw [add_mul, one_mul, one_div_mul_eq_div]
    exact add_le_add hTη (Real.log_le_rpow_div hT0.le hη)
  have hpow : ((T : ℝ) ^ η) ^ 4 * (T : ℝ) ^ η = (T : ℝ) ^ δ := by
    rw [← Real.rpow_mul_natCast hT0.le, ← Real.rpow_add hT0]
    congr 1
    dsimp [η]
    ring
  calc
    _ ≤ ∑ l ∈ Icc 1 M, ((T : ℝ) ^ η) ^ 4 * (l : ℝ)⁻¹ := by
      refine sum_le_sum fun l hl => ?_
      rw [← div_eq_mul_inv]
      gcongr
      exact hτ l hl
    _ ≤ ((T : ℝ) ^ η) ^ 4 * (1 + Real.log (T : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hharm (by positivity)
    _ ≤ ((T : ℝ) ^ η) ^ 4 * ((1 + 1 / η) * (T : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (1 + 1 / η) * (((T : ℝ) ^ η) ^ 4 * (T : ℝ) ^ η) := by ring
    _ = (1 + 1 / η) * (T : ℝ) ^ δ := by rw [hpow]
    _ ≤ (1 + 1 / η) * ((M₀ : ℝ) * M) ^ δ := by
      have hTle : T ≤ M₀ * M := max_le (Nat.le_mul_of_pos_right _ (by omega))
        (Nat.le_mul_of_pos_left _ (by omega))
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hTle) hδ.le) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring

private lemma denominator_sums_le (q : ℕ) {F : ℝ} (hF : 0 < F) :
    let s := denominatorTuples q F
    let R := (8 * F) ^ 4
    (∑ n ∈ s, (∏ i, (n i : ℝ)) / commonDenominator n) ≤
      R * (∑ l ∈ Icc 1 ⌊R⌋₊, (l.divisors.card : ℝ) ^ 4 / l) ∧
    (∑ n ∈ s, ∏ i, (n i : ℝ)) ≤ R ^ 2 := by
  let s := denominatorTuples q F
  let R := (8 * F) ^ 4
  change (∑ n ∈ s, (∏ i, (n i : ℝ)) / commonDenominator n) ≤ _ ∧
    (∑ n ∈ s, ∏ i, (n i : ℝ)) ≤ _
  have hprod (n : Fin 4 → ℕ) (hn : n ∈ s) : (∏ i, (n i : ℝ)) ≤ R := by
    calc
      _ ≤ ∏ _i : Fin 4, 8 * F := prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ =>
        ((mem_shortDenominators hF.le).mp (Fintype.mem_piFinset.mp hn i)).2.1)
      _ = R := by simp [R]
  have hmaps : ∀ n ∈ s, commonDenominator n ∈ Icc 1 ⌊R⌋₊ := by
    intro n hn
    have hpos (i : Fin 4) : 0 < n i := Nat.cast_pos.mp (hF.trans_le
      ((mem_shortDenominators hF.le).mp (Fintype.mem_piFinset.mp hn i)).1)
    refine mem_Icc.mpr ⟨commonDenominator_pos hpos, Nat.le_floor ?_⟩
    have hdvd : commonDenominator n ∣ ∏ i, n i := univ.lcm_dvd_prod n
    have hle := Nat.le_of_dvd (Finset.prod_pos fun i _ => hpos i) hdvd
    exact (show (commonDenominator n : ℝ) ≤ ∏ i, (n i : ℝ) by exact_mod_cast hle).trans
      (hprod n hn)
  have hcount (l : ℕ) (hl : l ∈ Icc 1 ⌊R⌋₊) :
      ((s.filter fun n => commonDenominator n = l).card : ℝ) ≤ (l.divisors.card : ℝ) ^ 4 := by
    have hsub : (s.filter fun n => commonDenominator n = l) ⊆
        Fintype.piFinset (fun _ : Fin 4 => l.divisors) := by
      intro n hn
      have he := (mem_filter.mp hn).2
      refine Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨?_, by
        have := (mem_Icc.mp hl).1
        omega⟩
      exact he ▸ Finset.dvd_lcm (mem_univ i)
    calc
      _ ≤ ((Fintype.piFinset (fun _ : Fin 4 => l.divisors)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      _ = _ := by simp
  have hshort : (shortDenominators q F).card ≤ ⌊8 * F⌋₊ := by
    calc
      _ ≤ (Icc 1 ⌊8 * F⌋₊).card := card_le_card fun n hn => by
        obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
        have hlo : 1 ≤ ⌈F⌉₊ := Nat.ceil_pos.mpr hF
        exact mem_Icc.mpr ⟨hlo.trans hn₁, hn₂⟩
      _ = _ := by simp [Nat.card_Icc]
  have hs : (s.card : ℝ) ≤ R := by
    calc
      _ = ((shortDenominators q F).card : ℝ) ^ 4 := by simp [s, denominatorTuples]
      _ ≤ R := pow_le_pow_left₀ (Nat.cast_nonneg _) ((Nat.cast_le.mpr hshort).trans
        (Nat.floor_le (by positivity))) _
  constructor
  · rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
    refine sum_le_sum fun l hl => ?_
    calc
      _ ≤ ∑ _n ∈ s.filter (fun n => commonDenominator n = l), R / (l : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn, he⟩ := mem_filter.mp hn
        rw [he]
        exact div_le_div_of_nonneg_right (hprod n hn) (Nat.cast_nonneg _)
      _ = ((s.filter fun n => commonDenominator n = l).card : ℝ) * (R / (l : ℝ)) := by
        simp [nsmul_eq_mul]
      _ ≤ (l.divisors.card : ℝ) ^ 4 * (R / (l : ℝ)) :=
        mul_le_mul_of_nonneg_right (hcount l hl) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ ∑ _n ∈ s, R := sum_le_sum hprod
      _ = (s.card : ℝ) * R := by simp [nsmul_eq_mul]
      _ ≤ R * R := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by ring

end DoubleSieve5ShortMoment

open DoubleSieve5ShortMoment

/-- The elementary short-fraction fourth moment of K3H (1). The modulus can be
composite, and the denominator interval may contain (1). -/
theorem ds5_short_fourth_moment : DS5Plan.shortFourthMoment := by
  intro ε K₀ hε hK₀
  let δ := ε / (4 * K₀)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨A, hA, hdiv⟩ := harmonic_divisor_bound δ hδ
  let C₀ := A * (4096 : ℝ) ^ δ
  let C := max (4096 * C₀) (4 * (4096 : ℝ) ^ 2)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C, (by positivity : 0 < 4096 * C₀).trans_le (le_max_left _ _), ?_⟩
  intro N q _ F K c U hN hq _ hF hpoly _ _ hU hc
  have hx : 1 ≤ x N := by unfold x; exact_mod_cast (by omega : 1 ≤ N)
  have hq0 : 0 < q := by omega
  have hF0 : 0 < F := by linarith
  let R := (8 * F) ^ 4
  let H := 1 + 2 * (K : ℝ) / F
  let s := denominatorTuples q F
  have hR : R = 4096 * F ^ 4 := by dsimp [R]; ring
  have hR1 : 1 ≤ R := by
    simpa [R] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith : (1 : ℝ) ≤ 8 * F) 4
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hxε : 1 ≤ x N ^ ε := Real.one_le_rpow hx hε.le
  have hMpoly : (⌊R⌋₊ : ℝ) ≤ 4096 * x N ^ (4 * K₀) := by
    calc
      _ ≤ R := Nat.floor_le (zero_le_one.trans hR1)
      _ = 4096 * F ^ 4 := hR
      _ ≤ 4096 * (x N ^ K₀) ^ 4 := by gcongr
      _ = _ := by rw [← Real.rpow_mul_natCast (zero_le_one.trans hx), Nat.cast_ofNat, mul_comm K₀]
  have hδexp : (4 * K₀) * δ = ε := by
    dsimp [δ]
    have : K₀ ≠ 0 := by linarith
    field_simp
  have hharm : (∑ l ∈ Icc 1 ⌊R⌋₊, (l.divisors.card : ℝ) ^ 4 / l) ≤ C₀ * x N ^ ε := by
    calc
      _ ≤ A * (⌊R⌋₊ : ℝ) ^ δ := hdiv _ (Nat.floor_pos.mpr hR1)
      _ ≤ A * (4096 * x N ^ (4 * K₀)) ^ δ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hMpoly hδ.le) hA.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_mul (zero_le_one.trans hx), hδexp]
        exact (mul_assoc _ _ _).symm
  obtain ⟨hA₁, hA₂⟩ := denominator_sums_le q hF0
  have hcount : (∑ n ∈ s, ((solutions q K n).card : ℝ)) ≤
      H ^ 4 * (R * (C₀ * x N ^ ε) + 8 * K / F * (R ^ 2 / q)) := by
    calc
      _ ≤ ∑ n ∈ s, H ^ 4 * ((∏ i, (n i : ℝ)) / commonDenominator n +
          (8 * K / F) * (∏ i, (n i : ℝ)) / q) := by
        refine sum_le_sum fun n hn => ?_
        have hmem (i : Fin 4) := (mem_shortDenominators hF0.le).mp (Fintype.mem_piFinset.mp hn i)
        exact card_solutions_le hq0 hF0 (fun i => (hmem i).1) (fun i => (hmem i).2.2) K
      _ = H ^ 4 * ((∑ n ∈ s, (∏ i, (n i : ℝ)) / commonDenominator n) +
          (8 * K / F) * ((∑ n ∈ s, ∏ i, (n i : ℝ)) / q)) := by
        rw [← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum, mul_div_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine add_le_add (hA₁.trans (mul_le_mul_of_nonneg_left hharm (by positivity))) ?_
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA₂ (Nat.cast_nonneg _))
          (by positivity)
  have hdiag : R * (C₀ * x N ^ ε) ≤ C * F ^ 4 * H * x N ^ ε := by
    calc
      _ = (4096 * C₀) * F ^ 4 * x N ^ ε := by rw [hR]; ring
      _ ≤ C * F ^ 4 * x N ^ ε := by gcongr; exact le_max_left _ _
      _ = (C * F ^ 4) * 1 * x N ^ ε := by rw [mul_one]
      _ ≤ _ := by gcongr
  have hoff : (8 * K / F) * (R ^ 2 / q) ≤ C * F ^ 4 * H * (F ^ 4 / q) * x N ^ ε := by
    calc
      _ ≤ (4 * H) * (R ^ 2 / q) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          8 * (K : ℝ) / F = 4 * (2 * K / F) := by ring
          _ ≤ 4 * H := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by norm_num)
      _ = (4 * (4096 : ℝ) ^ 2) * F ^ 4 * H * (F ^ 4 / q) := by rw [hR]; ring
      _ ≤ C * F ^ 4 * H * (F ^ 4 / q) := by gcongr; exact le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hxε
  calc
    _ ≤ (q : ℝ) * U ^ 4 * ∑ n ∈ s, ((solutions q K n).card : ℝ) := moment_le_count F K c hc
    _ ≤ (q : ℝ) * U ^ 4 * (H ^ 4 * (R * (C₀ * x N ^ ε) + (8 * K / F) * (R ^ 2 / q))) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ ≤ (q : ℝ) * U ^ 4 * (H ^ 4 *
        (C * F ^ 4 * H * x N ^ ε + C * F ^ 4 * H * (F ^ 4 / q) * x N ^ ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hdiag hoff)
        (by positivity)) (by positivity)
    _ = _ := by change _ = C * q * F ^ 4 * H ^ 5 * (1 + F ^ 4 / q) * U ^ 4 * x N ^ ε; ring

/-- Restriction to the full unit set, as used before the spectrum restriction
in Theorem 1B. -/
theorem ds5_short_fourth_moment_units :
    ∀ ε K₀ : ℝ, 0 < ε → 1 ≤ K₀ → ∃ C : ℝ, 0 < C ∧
      ∀ (N q : ℕ) [NeZero q] (F : ℝ) (K : ℕ) (c : ℕ → ℤ → ℂ) (U : ℝ),
        2 ≤ N → 2 ≤ q → (q : ℝ) ≤ x N ^ K₀ → 1 / 2 ≤ F → F ≤ x N ^ K₀ →
        1 ≤ K → (K : ℝ) ≤ x N ^ K₀ → 0 ≤ U → (∀ n k, ‖c n k‖ ≤ U) →
        (∑ v : (ZMod q)ˣ, ‖shortFractionSum F K c (v : ZMod q)‖ ^ 4) ≤
          C * q * F ^ 4 * (1 + 2 * K / F) ^ 5 * (1 + F ^ 4 / q) * U ^ 4 * x N ^ ε := by
  intro ε K₀ hε hK₀
  obtain ⟨C, hC, hbound⟩ := ds5_short_fourth_moment ε K₀ hε hK₀
  refine ⟨C, hC, ?_⟩
  intro N q _ F K c U hN hq hqK hF hpoly hK hKpoly hU hc
  let s := (univ : Finset (ZMod q)ˣ).image (Units.val : (ZMod q)ˣ → ZMod q)
  calc
    _ = ∑ v ∈ s, ‖shortFractionSum F K c v‖ ^ 4 := by
      dsimp only [s]
      rw [sum_image (fun _ _ _ _ he => Units.val_injective he)]
    _ ≤ ∑ v : ZMod q, ‖shortFractionSum F K c v‖ ^ 4 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ _ := hbound N q F K c U hN hq hqK hF hpoly hK hKpoly hU hc

end
end Goldbach
