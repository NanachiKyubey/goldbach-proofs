import Mathlib
import Conjectures.Goldbach.BinaryShiftExceptionUnion

/-!
Adapted from Conjectures.Goldbach.BinaryShiftExceptionUnion: the windowed weighted
convolution, the Vaughan-Bessel minor-arc fourth moment and the major-arc floor are
reused, with the exceptional predicate replaced by the absence of a representation as
a sum of two primes that are 5 modulo 6. The reduction of a sum of two primes
congruent to 4 modulo 6 is adapted from Conjectures.Cuts.Taskd8191ca6fc2821beada95a69.
-/

namespace Conjectures.Cuts.Task23a5382105584658b7d20d80_aux

open Finset Filter MeasureTheory
open GoldbachSmoothWindow GoldbachPrincipalSeries
open GoldbachPolynomialMinor205 (series wave scale)
open GoldbachMovingWindows (primeLog primeLog_energy)
open GoldbachWeightedException (primeWeight primeSeries integrand majorCoefficient
  minorCoefficient cutoff)
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open scoped Topology

noncomputable section

/-- The set of indices of the first summand of a representation of `m` as a sum of
two primes congruent to 5 modulo 6. -/
def fiveFive (m : ℕ) : Finset ℕ :=
  {x8 ∈ Finset.range (m / 6) | Nat.Prime (6 * x8 + 5) ∧ Nat.Prime (6 * (m / 6 - 1 - x8) + 5)}

/-- A prime above 3 is 1 or 5 modulo 6. -/
private theorem residues_mod_six (k : ℕ) (odd : k % 2 = 1) (h3 : ¬ 3 ∣ k) :
    k % 6 = 1 ∨ k % 6 = 5 := by
  have ho : (k % 6) % 2 = 1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)]
  have ht : (k % 6) % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
    exact fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have bound := Nat.mod_lt k (by decide : 0 < 6)
  interval_cases h : k % 6 <;> simp_all

/-- Two primes summing to 4 modulo 6 are both 5 modulo 6, unless one of them is 3. -/
private theorem mod_six_reduction {M p q : ℕ} (hM : 1 ≤ M) (hp : p.Prime) (hq : q.Prime)
    (hs : p + q = 6 * M + 4) :
    p = 3 ∨ q = 3 ∨ ∃ a b : ℕ, p = 6 * a + 5 ∧ q = 6 * b + 5 ∧ a + b + 1 = M := by
  by_cases h3p : p = 3
  · exact Or.inl h3p
  by_cases h3q : q = 3
  · exact Or.inr (Or.inl h3q)
  right; right
  have oddp := hp.eq_two_or_odd
  have oddq := hq.eq_two_or_odd
  have p3 : ¬ 3 ∣ p := fun hd => h3p (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm
  have q3 : ¬ 3 ∣ q := fun hd => h3q (((Nat.dvd_prime hq).mp hd).resolve_left (by decide)).symm
  have rp := residues_mod_six p (by omega) p3
  have rq := residues_mod_six q (by omega) q3
  have sumres : (p % 6 + q % 6) % 6 = 4 := by rw [← Nat.add_mod, hs]; omega
  have modp : p % 6 = 5 := by rcases rp with h | h <;> rcases rq with j | j <;> simp_all
  have modq : q % 6 = 5 := by rcases rq with j | j <;> simp_all
  exact ⟨p / 6, q / 6, by omega, by omega, by omega⟩

/-- A target congruent to 4 modulo 6 with two prime summands above 3 has a
representation by two primes congruent to 5 modulo 6. -/
private theorem mem_fiveFive {m i j : ℕ} (hm6 : m % 6 = 4) (he : i + j = m)
    (hi : i.Prime) (hj : j.Prime) (hi3 : 3 < i) (hj3 : 3 < j) : i / 6 ∈ fiveFive m := by
  have hm : m = 6 * (m / 6) + 4 := by
    have := Nat.div_add_mod m 6
    omega
  have hM : 1 ≤ m / 6 := by omega
  rcases mod_six_reduction hM hi hj (by omega) with h | h | ⟨a, b, ha, hb, hab⟩
  · omega
  · omega
  · have hdiv : i / 6 = a := by omega
    have hsub : m / 6 - 1 - a = b := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · rw [hdiv, ← ha]
      exact hi
    · rw [hdiv, hsub, ← hb]
      exact hj

section

variable [GoldbachMajorCutoff]

private theorem smooth_weight_variation : ∃ K : ℝ, 0 ≤ K ∧ ∀ X : ℕ, 0 < X →
    totalVariation (fun j => scaledWeight (X : ℝ) (j : ℝ)) (2 * X) ≤ 4 * K := by
  obtain ⟨M, hM, hderiv⟩ := weight_derivative_bound 1
  refine ⟨M, hM, ?_⟩
  intro X hX
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  have hLip (x y : ℝ) : |weight y - weight x| ≤ M * |y - x| := by
    have hb (t : ℝ) : ‖deriv weight t‖ ≤ M := by
      simpa only [iteratedDeriv_one] using hderiv t
    simpa only [Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (weight_smooth (n := 1)).differentiable (by norm_num) t)
      (fun t _ => hb t) (Set.mem_univ x) (Set.mem_univ y)
  have h0 : scaledWeight (X : ℝ) ((0 : ℕ) : ℝ) = 0 := by
    apply weight_zero
    left
    norm_num
  have h2 : scaledWeight (X : ℝ) ((2 * X : ℕ) : ℝ) = 0 := by
    apply weight_zero
    right
    push_cast
    exact (le_div_iff₀ hXR).mpr (by linarith)
  have hs (j : ℕ) :
      |scaledWeight (X : ℝ) ((j + 1 : ℕ) : ℝ) - scaledWeight (X : ℝ) (j : ℝ)| ≤ M / (X : ℝ) := by
    unfold scaledWeight
    have he : ((j + 1 : ℕ) : ℝ) / (X : ℝ) - (j : ℝ) / (X : ℝ) = 1 / (X : ℝ) := by
      push_cast
      rw [← sub_div]
      ring
    simpa only [he, abs_of_pos (one_div_pos.mpr hXR), mul_one_div] using
      hLip ((j : ℝ) / (X : ℝ)) (((j + 1 : ℕ) : ℝ) / (X : ℝ))
  unfold totalVariation
  dsimp only
  rw [h0, h2, abs_zero, zero_add, add_zero]
  calc
    _ ≤ ∑ _j ∈ Finset.range (2 * X), M / (X : ℝ) := Finset.sum_le_sum fun j _ => hs j
    _ = 2 * M := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp
    _ ≤ _ := by linarith

private theorem weight_energy (X : ℕ) :
    (∑ k ∈ Finset.range (4 * X + 1), (primeWeight X k) ^ 2) ≤
      Real.log 4 * ((4 * X : ℕ) : ℝ) * Real.log ((4 * X : ℕ) : ℝ) := by
  refine (Finset.sum_le_sum (g := fun k => (primeLog k) ^ 2) fun k _ => ?_).trans
    (primeLog_energy (4 * X))
  obtain ⟨hl, hu⟩ := weight_range ((k : ℝ) / (X : ℝ))
  rw [primeWeight, mul_pow]
  have hw : (scaledWeight (X : ℝ) (k : ℝ)) ^ 2 ≤ 1 := by
    simpa only [scaledWeight, one_pow] using pow_le_pow_left₀ hl hu 2
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg (primeLog k))

private theorem weight_variation : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X →
    GoldbachNarrowMajor.abelVariation X (2 * X - 1)
       (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ)) ≤ C := by
  obtain ⟨K, hK, hvar⟩ := smooth_weight_variation
  refine ⟨1 + 4 * K, by positivity, ?_⟩
  intro X hX
  let w (k : ℕ) := scaledWeight (X : ℝ) (k : ℝ)
  have hw (k : ℕ) : 0 ≤ w k ∧ w k ≤ 1 := weight_range ((k : ℝ) / (X : ℝ))
  have hsub : Finset.Ioc X (2 * X - 1 - 1) ⊆ Finset.range (2 * X) := by
    intro k hk
    have hh := (mem_Ioc.mp hk).2
    exact mem_range.mpr (by omega)
  have hterm (k : ℕ) : ‖((w k : ℝ) : ℂ) - ((w (k + 1) : ℝ) : ℂ)‖ = |w (k + 1) - w k| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  change ‖(w (2 * X - 1) : ℂ)‖ + ∑ j ∈ Finset.Ioc X (2 * X - 1 - 1),
    ‖(w j : ℂ) - (w (j + 1) : ℂ)‖ ≤ 1 + 4 * K
  simp_rw [hterm]
  refine add_le_add ?_ ?_
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _).1]
    exact (hw _).2
  · apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
    have hh := hvar X hX
    change |w 0| + (∑ j ∈ Finset.range (2 * X), |w (j + 1) - w j|) + |w (2 * X)| ≤ 4 * K at hh
    linarith only [hh, abs_nonneg (w 0), abs_nonneg (w (2 * X))]

private theorem arc_measurable (X : ℕ) :
    MeasurableSet (GoldbachNarrowMajor.arcs (4 * X) (cutoff X)) :=
  GoldbachEstermann.measurable_block_arcs (cutoff X) (4 * X)

private theorem integrand_continuous (X m : ℕ) : Continuous (integrand X m) := by
  unfold integrand primeSeries series wave
  fun_prop

/-- With windowed weights every pair of summands is a pair of primes above 3, so a
target congruent to 4 modulo 6 without a 5 modulo 6 representation has no pair at all. -/
private theorem coefficients_cancel {X m : ℕ} (hX : 3 ≤ X) (hm6 : m % 6 = 4)
    (hm : fiveFive m = ∅) :
    majorCoefficient X m + minorCoefficient X m = 0 := by
  have hpairs (i j : ℕ) (he : i + j = m) : primeWeight X i * primeWeight X j = 0 := by
    by_contra hne
    have hni : primeWeight X i ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have hnj : primeWeight X j ≠ 0 := fun h => hne (by rw [h, mul_zero])
    have hiP : i.Prime := by
      by_contra h
      apply hni
      simp [primeWeight, primeLog, h]
    have hjP : j.Prime := by
      by_contra h
      apply hnj
      simp [primeWeight, primeLog, h]
    have hiX : X < i := by
      have h1 : ¬ (i ≤ X ∨ 2 * X ≤ i) := by
        intro h
        apply hni
        simp [primeWeight, GoldbachWeightedException.support (X := X) (k := i) (by omega) h]
      omega
    have hjX : X < j := by
      have h1 : ¬ (j ≤ X ∨ 2 * X ≤ j) := by
        intro h
        apply hnj
        simp [primeWeight, GoldbachWeightedException.support (X := X) (k := j) (by omega) h]
      omega
    have hmem := mem_fiveFive hm6 he hiP hjP (by omega) (by omega)
    rw [hm] at hmem
    exact Finset.notMem_empty _ hmem
  have hz : (∫ t in (0 : ℝ)..1, integrand X m t) = 0 :=
    WindowBessel.ExceptionalCoefficients.zero_from_pairs (primeWeight X) m (4 * X) hpairs
  rw [GoldbachWeightedException.major_eq_indicator]
  exact (WindowBessel.ExceptionalCoefficients.indicator_integral_split
    (arc_measurable X) ((integrand_continuous X m).intervalIntegrable 0 1)).trans hz

private theorem minor_fourth_moment : ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ M : ℕ,
    let n : ℕ := 4 * X
    (∑ m ∈ Finset.range M, ‖minorCoefficient X m‖ ^ 2) ≤
      (D * (100000 * Real.log n ^ 4 * scale n (cutoff X))) ^ 2 *
        (Real.log 4 * (n : ℝ) * Real.log n) := by
  obtain ⟨D, hD, hvar⟩ := weight_variation
  obtain ⟨N, hN⟩ := eventually_atTop.1 GoldbachNarrowMajor.weighted_minor_prefix
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop (max N (2 ^ 200))] with X hX
  intro M
  let n := 4 * X
  let P := cutoff X
  have hX0 : 0 < X := by
    have h := (le_max_right N (2 ^ 200)).trans hX
    exact (by positivity : 0 < (2 ^ 200 : ℕ)).trans_le h
  have hn : 2 ^ 200 ≤ n := ((le_max_right N _).trans hX).trans (by dsimp [n]; omega)
  have hnN : N ≤ n := ((le_max_left N _).trans hX).trans (by dsimp [n]; omega)
  obtain ⟨hP, _, _, hPn, _⟩ := GoldbachWeightedException.chosen_cutoff_bounds (X := X) hn
  have hPN : P ≤ n := by change 2 * P ≤ n at hPn; omega
  have hP' : 1 ≤ P := hP
  let B := 100000 * Real.log (n : ℝ) ^ 4 * scale n P
  have hB : 0 ≤ B := by unfold B scale; positivity
  have hminor : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ GoldbachNarrowMajor.arcs n P →
      ‖series n (primeWeight X) t‖ ≤ D * B := by
    intro t ht hnot
    change ‖primeSeries X t‖ ≤ D * B
    rw [GoldbachWeightedException.primeSeries_eq_block hX0]
    have hab : X < 2 * X - 1 := by
      have h : 2 ≤ X := (by norm_num : 2 ≤ 2 ^ (200 : ℕ)).trans ((le_max_right N _).trans hX)
      omega
    have h := hN n hnN P hP' hPN t ht hnot X (2 * X - 1) hab (by dsimp [n]; omega)
      (fun k => (scaledWeight (X : ℝ) (k : ℝ) : ℂ))
    exact h.trans (mul_le_mul_of_nonneg_right (hvar X hX0) hB)
  exact (WindowBessel.minorFourthMoment n M (primeWeight X) (GoldbachNarrowMajor.arcs n P)
    (D * B) (arc_measurable X) (mul_nonneg hD.le hB) hminor).trans
      (mul_le_mul_of_nonneg_left (weight_energy X) (sq_nonneg _))

private theorem scale_sq_le {n P : ℕ} (hn : 0 < (n : ℝ)) (hP : 0 < (P : ℝ)) :
    (scale n P) ^ 2 ≤ 2 * ((n : ℝ) * ((n : ℝ) / P + (n : ℝ) ^ (3 / 5 : ℝ))) := by
  let u := (n : ℝ) / Real.sqrt P
  let v := (n : ℝ) ^ (4 / 5 : ℝ)
  have hu : u ^ 2 = (n : ℝ) * ((n : ℝ) / P) := by
    dsimp [u]; rw [div_pow, Real.sq_sqrt hP.le]; ring
  have hv : v ^ 2 = (n : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) := by
    dsimp [v]; rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_one_add' hn.le (by norm_num)]
    norm_num
  change (u + v) ^ 2 ≤ _
  calc (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith only [sq_nonneg (u - v)]
       _ = _ := by rw [hu, hv]; ring

private theorem scale_budget {n P : ℕ} (hn : 0 < n) (hP : 1 ≤ P)
    (hcut : (n : ℝ) ^ (203 / 1000 : ℝ) ≤ 2 * (P : ℝ)) :
    (scale n P) ^ 2 ≤ 2 * (n : ℝ) * (3 * (n : ℝ) ^ (797 / 1000 : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hq : (n : ℝ) / P ≤ 2 * (n : ℝ) ^ (797 / 1000 : ℝ) := by
    apply (div_le_iff₀ hP0).mpr
    have h := mul_le_mul_of_nonneg_left hcut (Real.rpow_nonneg hn0.le (797 / 1000 : ℝ))
    rw [← Real.rpow_add hn0, show (797 / 1000 : ℝ) + 203 / 1000 = 1 by norm_num,
      Real.rpow_one] at h
    linarith only [h]
  have hterms : (n : ℝ) / P + (n : ℝ) ^ (3 / 5 : ℝ) ≤ 3 * (n : ℝ) ^ (797 / 1000 : ℝ) := by
    linarith only [hq, Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (3 / 5 : ℝ) ≤ 797 / 1000)]
  calc
    _ ≤ 2 * ((n : ℝ) * ((n : ℝ) / P + (n : ℝ) ^ (3 / 5 : ℝ))) :=
      scale_sq_le hn0 hP0
    _ = 2 * (n : ℝ) * ((n : ℝ) / P + (n : ℝ) ^ (3 / 5 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hterms (by positivity)

/-- The exceptional targets of this file: even, 4 modulo 6, with no representation
as a sum of two primes congruent to 5 modulo 6. -/
def myException (m : ℕ) : Prop := Even m ∧ m % 6 = 4 ∧ fiveFive m = ∅

instance : DecidablePred myException := fun m =>
  inferInstanceAs (Decidable (Even m ∧ m % 6 = 4 ∧ fiveFive m = ∅))

theorem central_count_outside (B : ℕ → Finset ℕ)
    (H : GoldbachWeightedException.MajorFloorOutside B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (((GoldbachCenterWindows.centralWindow X).filter
        (fun m => myException m ∧ m ∉ B X)).card : ℝ) ≤
        C * (X : ℝ) ^ (319 / 400 : ℝ) := by
  obtain ⟨c, hc, hmajor⟩ := H
  obtain ⟨D, hD, hmoment⟩ := minor_fourth_moment
  let C : ℝ := (96 * (D * 100000) ^ 2 * Real.log 4 * 3 ^ 9 * (4 : ℝ) ^ (797 / 1000 : ℝ)) / c ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hs := ((isLittleO_log_rpow_rpow_atTop (9 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2000)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hmajor, hmoment, hs, eventually_ge_atTop (2 ^ 200 : ℕ)] with X hmaj hmoment hlog hX
  let n := 4 * X
  let P := cutoff X
  let E := (GoldbachCenterWindows.centralWindow X).filter (fun m => myException m ∧ m ∉ B X)
  have hX2 : 2 ≤ X := (by norm_num : 2 ≤ 2 ^ (200 : ℕ)).trans hX
  have hXR : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hn : 2 ^ 200 ≤ n := hX.trans (by dsimp [n]; omega)
  have hn0 : 0 < n := by dsimp [n]; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnX : (n : ℝ) = 4 * (X : ℝ) := by simp [n]
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  have hlognX : Real.log (n : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    rw [hnX, Real.log_mul (by norm_num) hXR.ne']
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    rw [hlog4]
    have hX2R : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2R]
  obtain ⟨hP, _, _, _, _⟩ := GoldbachWeightedException.chosen_cutoff_bounds (X := X) hn
  have hcut : (n : ℝ) ^ (203 / 1000 : ℝ) ≤ 2 * (P : ℝ) := GoldbachMajorCutoff.lower X hn
  have hE : E ⊆ Finset.range (n + 1) := by
    intro m hm
    obtain ⟨hhi, _⟩ := mem_filter.mp hm
    have hi := (GoldbachCenterWindows.mem_centralWindow.mp hhi).2
    exact mem_range.mpr (by dsimp [n]; omega)
  have hterm (m : ℕ) (hm : m ∈ E) : c * (X : ℝ) ≤ ‖minorCoefficient X m‖ := by
    obtain ⟨hcen, hE, hnot⟩ := mem_filter.mp hm
    have he := hE.1
    have hmod := hE.2.1
    have hrep := hE.2.2
    have hX3 : 3 ≤ X := (by norm_num : 3 ≤ 2 ^ (200 : ℕ)).trans hX
    have hmaj' := hmaj m hcen he hnot
    have hzero := congrArg Complex.re (coefficients_cancel (X := X) hX3 hmod hrep)
    simp only [Complex.add_re, Complex.zero_re] at hzero
    have hnrm := (abs_le.mp (Complex.abs_re_le_norm (minorCoefficient X m))).1
    linarith only [hmaj', hzero, hnrm]
  have he : (E.card : ℝ) * (c * (X : ℝ)) ^ 2 ≤
      (D * (100000 * Real.log (n : ℝ) ^ 4 * scale n P)) ^ 2 *
        (Real.log 4 * (n : ℝ) * Real.log (n : ℝ)) := calc
    _ = ∑ _m ∈ E, (c * (X : ℝ)) ^ 2 := by simp
    _ ≤ ∑ m ∈ E, ‖minorCoefficient X m‖ ^ 2 := Finset.sum_le_sum fun m hm =>
      pow_le_pow_left₀ (by positivity) (hterm m hm) 2
    _ ≤ ∑ m ∈ Finset.range (n + 1), ‖minorCoefficient X m‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hmoment (n + 1)
  have hbudget : (D * (100000 * Real.log (n : ℝ) ^ 4 * scale n P)) ^ 2 *
        (Real.log 4 * (n : ℝ) * Real.log (n : ℝ)) ≤
      (C * (Real.log X) ^ 9 * (X : ℝ) ^ (797 / 1000 : ℝ)) * (c * (X : ℝ)) ^ 2 := calc
    _ = ((D * 100000) ^ 2 * Real.log 4 * (n : ℝ) * Real.log (n : ℝ) ^ 9) * (scale n P) ^ 2 := by ring
    _ ≤ ((D * 100000) ^ 2 * Real.log 4 * (n : ℝ) * Real.log (n : ℝ) ^ 9) *
        (2 * (n : ℝ) * (3 * (n : ℝ) ^ (797 / 1000 : ℝ))) :=
      mul_le_mul_of_nonneg_left (scale_budget hn0 hP hcut) (by positivity)
    _ = ((6 * (D * 100000) ^ 2 * Real.log 4 * (n : ℝ) ^ 2) * (n : ℝ) ^ (797 / 1000 : ℝ)) *
        Real.log (n : ℝ) ^ 9 := by ring
    _ ≤ ((6 * (D * 100000) ^ 2 * Real.log 4 * (n : ℝ) ^ 2) * (n : ℝ) ^ (797 / 1000 : ℝ)) *
        (3 * Real.log (X : ℝ)) ^ 9 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlogn hlognX 9) (by positivity)
    _ = _ := by
      rw [hnX, Real.mul_rpow (by norm_num) hXR.le]
      dsimp [C]
      field_simp
      ring
  have hcount := le_of_mul_le_mul_right (he.trans hbudget) (sq_pos_of_pos (mul_pos hc hXR))
  have hlog' : (Real.log (X : ℝ)) ^ 9 ≤ (X : ℝ) ^ (1 / 2000 : ℝ) := by
    simpa only [Function.comp_apply, Real.rpow_natCast, Real.norm_eq_abs, Real.rpow_ofNat,
      abs_of_nonneg (Real.rpow_nonneg hXR.le _), abs_of_nonneg (pow_nonneg hlogX _), one_mul] using hlog
  refine hcount.trans ?_
  calc
    _ ≤ C * (X : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (797 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog' hC.le) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hXR]; norm_num

theorem dyadic_count_with_exception_floor (B : ℕ → Finset ℕ)
    (H : GoldbachWeightedException.MajorFloorOutside B)
    {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ᶠ X : ℕ in atTop, ((B X).card : ℝ) ≤ K * (X : ℝ) ^ (319 / 400 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℕ in atTop,
      (((Finset.Icc Z (2 * Z)).filter myException).card : ℝ) ≤ C * (Z : ℝ) ^ (319 / 400 : ℝ) := by
  obtain ⟨C, hC, hcen⟩ := central_count_outside B H
  have hcen' : ∀ᶠ X : ℕ in atTop,
      (((GoldbachCenterWindows.centralWindow X).filter myException).card : ℝ) ≤
        (C + K) * (X : ℝ) ^ (319 / 400 : ℝ) := by
    filter_upwards [hcen, hB] with X h₁ h₂
    let A := (GoldbachCenterWindows.centralWindow X).filter myException
    let F := (GoldbachCenterWindows.centralWindow X).filter
      (fun m => myException m ∧ m ∉ B X)
    have hsub : A ⊆ F ∪ B X := by
      intro m hm
      obtain ⟨hwindow, hE⟩ := mem_filter.mp hm
      by_cases hb : m ∈ B X
      · exact mem_union_right _ hb
      · exact mem_union_left _ (mem_filter.mpr ⟨hwindow, hE, hb⟩)
    have hcard : (A.card : ℝ) ≤ (F.card : ℝ) + (B X).card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    exact hcard.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hcen'
  have hm : 0 < C + K := add_pos_of_pos_of_nonneg hC hK
  refine ⟨3 * (C + K), by positivity, eventually_atTop.2 ?_⟩
  exact ⟨max 100 (3 * N + 1), GoldbachCenterWindows.dyadic_count_of_central_bound myException
    hm.le (by norm_num) N hN⟩


end

end

/-- A concrete cutoff instance for the declarations that need one before the
separated cutoff is chosen. -/
theorem portable_nominal_cutoff_bounds (X : ℕ) (hX : 2 ^ 200 ≤ 4 * X) :
    let x := (((4 * X : ℕ) : ℝ))
    let y := x ^ (41 / 200 : ℝ)
    x ^ (203 / 1000 : ℝ) ≤ 2 * (⌊y⌋₊ : ℝ) ∧ x ^ (1 / 5 : ℝ) ≤ (⌊y⌋₊ : ℝ) ∧ (⌊y⌋₊ : ℝ) ≤ y := by
  intro x y
  have hXr : (2 : ℝ) ^ 200 ≤ x := by
    change (2 : ℝ) ^ 200 ≤ ((4 * X : ℕ) : ℝ)
    exact_mod_cast hX
  have hx1 : 1 ≤ x := (show (1 : ℝ) ≤ (2 : ℝ) ^ 200 by norm_num).trans hXr
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have ha := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 200) hXr
    (by norm_num : (0 : ℝ) ≤ 1 / 200)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at ha
  norm_num at ha
  have hm : 2 * x ^ (1 / 5 : ℝ) ≤ y := calc
    _ ≤ x ^ (1 / 200 : ℝ) * x ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = y := by rw [← Real.rpow_add hx0]; norm_num [y]
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0.le _
  have h1 : 1 ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hfloor : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hpow : x ^ (203 / 1000 : ℝ) ≤ y := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  refine ⟨hpow.trans ?_, ?_, Nat.floor_le hy0⟩
  · linarith only [hfloor, hm, h1]
  · linarith only [hfloor, hm, h1]

end Conjectures.Cuts.Task23a5382105584658b7d20d80_aux

theorem Conjectures.Cuts.Task23a5382105584658b7d20d80 :
    let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime ((6 : ℕ) * x1 + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x1 + (7 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x1 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x1 + (3 : ℕ)); ∃ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 ∧ x2 < (1 : ℝ) ∧ (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, ↑{x7 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x7 % (6 : ℕ) = (4 : ℕ) ∧ {x8 ∈ Finset.range (x7 / (6 : ℕ)) | Nat.Prime ((6 : ℕ) * x8 + (5 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * (x7 / (6 : ℕ) - (1 : ℕ) - x8) + (5 : ℕ))} = ∅ ∧ ¬x1 (x7 / (6 : ℕ))}.card ≤ x3 * ↑x5 ^ ((1 : ℝ) - x2) := by
  intro x1
  let nominal : GoldbachMajorCutoff :=
    ⟨fun X => ⌊((4 * X : ℕ) : ℝ) ^ (41 / 200 : ℝ)⌋₊,
     fun X hX =>
       (Conjectures.Cuts.Task23a5382105584658b7d20d80_aux.portable_nominal_cutoff_bounds X hX).1,
     fun X hX =>
       (Conjectures.Cuts.Task23a5382105584658b7d20d80_aux.portable_nominal_cutoff_bounds X hX).2.1,
     fun X hX =>
       (Conjectures.Cuts.Task23a5382105584658b7d20d80_aux.portable_nominal_cutoff_bounds X hX).2.2⟩
  letI : GoldbachMajorCutoff := nominal
  obtain ⟨θ, hθ, hθ₁, hClass⟩ :=
    GoldbachSignedPairs.fixedModulusClassBound_via_public_square
  have hε : 0 < (1 - θ) / 40 := div_pos (sub_pos.mpr hθ₁) (by norm_num)
  obtain ⟨L, hL, hLBound⟩ := GoldbachSignedPairs.exists_uniform_gap_cap hε
  obtain ⟨C0, η, hη, hSep⟩ := GoldbachSignedPairs.exists_majorCutoff_separated L
  letI : GoldbachMajorCutoff := C0
  have hCap := hLBound.mono (fun X h => h C0)
  obtain ⟨B, D, c, hD, hc, hCount, hFloor⟩ :=
    GoldbachSignedPairs.signed_floor_from_fixed_modulus_bound hθ hθ₁ hClass hη hL hSep hCap
  have hMS : GoldbachWeightedException.MajorFloorOutside B := by
    refine ⟨c / 2, by positivity, ?_⟩
    filter_upwards [hFloor, GoldbachWeightedMajorResidual.signed_coefficient_error_le_eventually
      GoldbachWeightedMajorResidual.shortNearArcCorrection
      GoldbachWeightedMajorResidual.continuous_shortNearArcCorrection
      GoldbachWeightedMajorResidual.short_near_model_remainder_log_saving hc] with X hf herr
    intro m hm he hB
    have hs : c * (X : ℝ) ≤ (GoldbachWeightedMajorResidual.signedModelCoefficient
        GoldbachWeightedMajorResidual.shortNearArcCorrection X m).re := hf m hm he hB
    have hd := herr m
    have hreal := (abs_le.mp (Complex.abs_re_le_norm
      (GoldbachWeightedException.majorCoefficient X m -
        GoldbachWeightedMajorResidual.signedModelCoefficient
          GoldbachWeightedMajorResidual.shortNearArcCorrection X m))).1
    simp only [Complex.sub_re] at hreal
    linarith only [hs, hd, hreal]
  obtain ⟨C1, hC1, hDy⟩ :=
    Conjectures.Cuts.Task23a5382105584658b7d20d80_aux.dyadic_count_with_exception_floor B hMS hD hCount
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hDy
  refine ⟨1 / 20, C1, by norm_num, by norm_num, by positivity, max N 1, ?_⟩
  intro x5 hx5
  have hN5 : N ≤ x5 := le_of_max_le_left hx5
  have h15 : 1 ≤ x5 := le_of_max_le_right hx5
  have hsub : ∀ n ∈ ({x7 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x7 % (6 : ℕ) = (4 : ℕ) ∧
      {x8 ∈ Finset.range (x7 / (6 : ℕ)) | Nat.Prime ((6 : ℕ) * x8 + (5 : ℕ)) ∧
        Nat.Prime ((6 : ℕ) * (x7 / (6 : ℕ) - (1 : ℕ) - x8) + (5 : ℕ))} = ∅ ∧
      ¬x1 (x7 / (6 : ℕ))} : Finset ℕ),
      n ∈ (Finset.Icc x5 (2 * x5)).filter
        Conjectures.Cuts.Task23a5382105584658b7d20d80_aux.myException := by
    intro n hn
    obtain ⟨hnI, hmod, hE, _⟩ := Finset.mem_filter.mp hn
    have hemp : Conjectures.Cuts.Task23a5382105584658b7d20d80_aux.fiveFive n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      exact Finset.eq_empty_iff_forall_notMem.mp hE y (Finset.mem_filter.mpr hy')
    have heven : Even n := by
      rw [Nat.even_iff]
      rw [← Nat.mod_mod_of_dvd n (by decide : 2 ∣ 6), hmod]
    have hmy : Conjectures.Cuts.Task23a5382105584658b7d20d80_aux.myException n :=
      ⟨heven, hmod, hemp⟩
    exact Finset.mem_filter.mpr ⟨hnI, hmy⟩
  have hcard : (({x7 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x7 % (6 : ℕ) = (4 : ℕ) ∧
      {x8 ∈ Finset.range (x7 / (6 : ℕ)) | Nat.Prime ((6 : ℕ) * x8 + (5 : ℕ)) ∧
        Nat.Prime ((6 : ℕ) * (x7 / (6 : ℕ) - (1 : ℕ) - x8) + (5 : ℕ))} = ∅ ∧
      ¬x1 (x7 / (6 : ℕ))} : Finset ℕ).card : ℝ) ≤
      (((Finset.Icc x5 (2 * x5)).filter
        Conjectures.Cuts.Task23a5382105584658b7d20d80_aux.myException).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hrw : (1 : ℝ) - 1 / 20 = 19 / 20 := by norm_num
  rw [hrw]
  calc
    _ ≤ (((Finset.Icc x5 (2 * x5)).filter
        Conjectures.Cuts.Task23a5382105584658b7d20d80_aux.myException).card : ℝ) := hcard
    _ ≤ C1 * (x5 : ℝ) ^ (319 / 400 : ℝ) := hN x5 hN5
    _ ≤ C1 * (x5 : ℝ) ^ (19 / 20 : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h15) (by norm_num)
