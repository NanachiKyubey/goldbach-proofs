import Goldbach.SieveRange2Mean

/-! Prime reciprocal windows against a shifted continuous weight, uniformly in the shift. -/

namespace Goldbach.SieveRange3Mean

open Finset Filter MeasureTheory
open GoldbachBridge.RoughReflection
open SieveRange2Mean (primeExponent primeExponent_lt_iff primeExponent_le_iff le_primeExponent_iff)
open scoped Classical Interval Topology

noncomputable section

lemma window_add {X : ℕ} {a b c : ℝ} (hX : 1 ≤ x X)
    (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    (∑ q ∈ primeReciprocalWindow X a b, f q) + (∑ q ∈ primeReciprocalWindow X b c, f q) =
      ∑ q ∈ primeReciprocalWindow X a c, f q := by
  have hdisj : Disjoint (primeReciprocalWindow X a b) (primeReciprocalWindow X b c) := by
    rw [disjoint_left]
    intro q hq₁ hq₂
    exact (mem_primeReciprocalWindow.mp hq₂).1.not_ge (mem_primeReciprocalWindow.mp hq₁).2.1
  have hunion : primeReciprocalWindow X a b ∪ primeReciprocalWindow X b c =
      primeReciprocalWindow X a c := by
    ext q
    simp only [mem_union, mem_primeReciprocalWindow]
    constructor
    · rintro (⟨hlo, hhi, hp⟩ | ⟨hlo, hhi, hp⟩)
      · exact ⟨hlo, hhi.trans (Real.rpow_le_rpow_of_exponent_le hX hbc), hp⟩
      · exact ⟨(Real.rpow_le_rpow_of_exponent_le hX hab).trans_lt hlo, hhi, hp⟩
    · rintro ⟨hlo, hhi, hp⟩
      by_cases hq : (q : ℝ) ≤ x X ^ b
      · exact Or.inl ⟨hlo, hq, hp⟩
      · exact Or.inr ⟨lt_of_not_ge hq, hhi, hp⟩
  rw [← sum_union hdisj, hunion]

lemma window_partition {X : ℕ} (hX : 1 ≤ x X) (f : ℕ → ℝ)
    {p : ℕ → ℝ} (hp : Monotone p) (N : ℕ) :
    (∑ i ∈ range N, ∑ q ∈ primeReciprocalWindow X (p i) (p (i + 1)), f q) =
      ∑ q ∈ primeReciprocalWindow X (p 0) (p N), f q := by
  induction N with
  | zero => simp [primeReciprocalWindow]
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i => ∑ q ∈ primeReciprocalWindow X (p i) (p (i + 1)), f q) n,
      ih, window_add hX (hp (Nat.zero_le n)) (hp (Nat.le_succ n))]

lemma abs_sum_sub_le' {ι : Type*} {s : Finset ι} {f g w : ι → ℝ}
    (h : ∀ i ∈ s, |f i - g i| ≤ w i) :
    |(∑ i ∈ s, f i) - (∑ i ∈ s, g i)| ≤ ∑ i ∈ s, w i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

/-- The weighted prime window, uniformly over a compact range of shifts. -/
lemma window_uniform {a b : ℝ} (ha : 0 < a) (hab : a < b) {G : ℝ → ℝ} (hG : Continuous G)
    (s₁ s₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ s ∈ Set.Icc s₁ s₂,
      |(∑ q ∈ primeReciprocalWindow X a b, G (s - primeExponent X q) / q) -
        ∫ u in a..b, G (s - u) / u| ≤ ε := by
  let K := Set.Icc (s₁ - b) (s₂ - a)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image (hG.continuousOn.abs)
  let M := max M₀ 0
  have hM : ∀ v ∈ K, |G v| ≤ M := fun v hv => (hM₀ ⟨v, hv, rfl⟩).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  let Ml := Real.log (b / a)
  have hMl : 0 < Ml := Real.log_pos ((one_lt_div ha).mpr hab)
  have hmass := prime_reciprocal_window_tendsto ha hab
  have hI : (∫ v in a..b, v⁻¹) = Ml := integral_inv_of_pos ha (ha.trans hab)
  let η := ε / (3 * (Ml + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hG.continuousOn) η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hN₀ : (0 : ℝ) < N := (div_pos (sub_pos.mpr hab) hδ).trans hN
  let d := (b - a) / (N : ℝ)
  have hd : 0 < d := div_pos (sub_pos.mpr hab) hN₀
  have hdδ : d < δ := (div_lt_iff₀ hN₀).mpr (by
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hN)
  let p (i : ℕ) : ℝ := a + (i : ℝ) * d
  have hp₀ : p 0 = a := by simp [p]
  have hpN : p N = b := by
    dsimp [p, d]
    rw [mul_div_cancel₀ _ hN₀.ne']
    ring
  have hmono : StrictMono p := by
    intro i j hij
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hd)
  have hsub (i : ℕ) (hi : i < N) : Set.Icc (p i) (p (i + 1)) ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (hp₀ ▸ hmono.monotone (Nat.zero_le i)) (hpN ▸ hmono.monotone hi)
  have hshift {s v : ℝ} (hs : s ∈ Set.Icc s₁ s₂) (hv : v ∈ Set.Icc a b) : s - v ∈ K :=
    ⟨by linarith [hs.1, hv.2], by linarith [hs.2, hv.1]⟩
  have hosc (i : ℕ) (hi : i < N) {s : ℝ} (hs : s ∈ Set.Icc s₁ s₂) (v : ℝ)
      (hv : v ∈ Set.Icc (p i) (p (i + 1))) : |G (s - v) - G (s - p i)| ≤ η := by
    have hleft : p i ∈ Set.Icc (p i) (p (i + 1)) := ⟨le_rfl, hmono.monotone (Nat.le_succ i)⟩
    have hv' : dist (s - v) (s - p i) < δ := by
      rw [Real.dist_eq, show s - v - (s - p i) = -(v - p i) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hv.1)]
      calc
        _ ≤ p (i + 1) - p i := sub_le_sub_right hv.2 _
        _ = d := by simp only [p, Nat.cast_add, Nat.cast_one]; ring
        _ < δ := hdδ
    simpa only [Real.dist_eq] using
      (hδG _ (hshift hs (hsub i hi hv)) _ (hshift hs (hsub i hi hleft)) hv').le
  let J (i : ℕ) := ∫ v in p i..p (i + 1), v⁻¹
  let S (X : ℕ) (i : ℕ) := ∑ q ∈ primeReciprocalWindow X (p i) (p (i + 1)), (q : ℝ)⁻¹
  have hp_pos (i : ℕ) : 0 < p i := ha.trans_le (hp₀ ▸ hmono.monotone (Nat.zero_le i))
  have hstep : Tendsto (fun X : ℕ => ∑ i ∈ range N, |S X i - J i|) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ i ∈ range N, |J i - J i| by simp]
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.abs
    apply Tendsto.sub_const
    simp only [S, J, integral_inv_of_pos (hp_pos i) (hp_pos (i + 1))]
    simpa only [one_div] using prime_reciprocal_window_tendsto (hp_pos i) (hmono (Nat.lt_succ_self i))
  have hIntInv (i : ℕ) : IntervalIntegrable (fun v : ℝ => v⁻¹) volume (p i) (p (i + 1)) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (hmono.monotone (Nat.le_succ i))
    exact continuousOn_id.inv₀ (fun v hv => ((hp_pos i).trans_le hv.1).ne')
  have hIntG (s : ℝ) (i : ℕ) :
      IntervalIntegrable (fun v => G (s - v) / v) volume (p i) (p (i + 1)) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (hmono.monotone (Nat.le_succ i))
    exact ((hG.comp (continuous_const.sub continuous_id)).continuousOn).div continuousOn_id
      (fun v hv => ((hp_pos i).trans_le hv.1).ne')
  have hJ : (∑ i ∈ range N, J i) = Ml := by
    rw [show (∑ i ∈ range N, J i) = ∫ v in p 0..p N, v⁻¹ from
      intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hIntInv i), hp₀, hpN, hI]
  have hIntApprox {s : ℝ} (hs : s ∈ Set.Icc s₁ s₂) :
      |(∫ u in a..b, G (s - u) / u) - (∑ i ∈ range N, G (s - p i) * J i)| ≤ η * Ml := by
    have hpart := intervalIntegral.sum_integral_adjacent_intervals (n := N)
      (fun i (_ : i < N) => hIntG s i)
    rw [hp₀, hpN] at hpart
    rw [← hpart, ← hJ, mul_sum]
    apply abs_sum_sub_le'
    intro i hi
    have hi' := mem_range.mp hi
    have hle := hmono.monotone (Nat.le_succ i)
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hIntG s i) ((hIntInv i).const_mul _)]
    refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hle ((hIntG s i).sub ((hIntInv i).const_mul _)).abs
      ((hIntInv i).const_mul _)
    intro v hv
    have hv₀ : 0 ≤ v⁻¹ := inv_nonneg.mpr ((hp_pos i).le.trans hv.1)
    rw [div_eq_mul_inv, ← sub_mul, abs_mul, abs_of_nonneg hv₀]
    exact mul_le_mul_of_nonneg_right (hosc i hi' hs v hv) hv₀
  filter_upwards [eventually_gt_atTop (1 : ℕ), hmass.eventually_lt_const (lt_add_one Ml),
    hstep.eventually_lt_const (show (0 : ℝ) < ε / (3 * (M + 1)) by positivity)] with X hX hMX hSX
  intro s hs
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hWinApprox : |(∑ q ∈ primeReciprocalWindow X a b, G (s - primeExponent X q) / q) -
      (∑ i ∈ range N, G (s - p i) * S X i)| ≤
        η * (∑ q ∈ primeReciprocalWindow X a b, (q : ℝ)⁻¹) := by
    have hpart (f : ℕ → ℝ) := window_partition hx.le f hmono.monotone N
    simp only [hp₀, hpN] at hpart
    rw [← hpart (fun q => G (s - primeExponent X q) / q), ← hpart (fun q => (q : ℝ)⁻¹), mul_sum]
    apply abs_sum_sub_le'
    intro i hi
    rw [mul_sum, mul_sum]
    apply abs_sum_sub_le'
    intro q hq
    obtain ⟨hlo, hhi, hpq⟩ := mem_primeReciprocalWindow.mp hq
    have hv : primeExponent X q ∈ Set.Icc (p i) (p (i + 1)) :=
      ⟨((primeExponent_lt_iff hx hpq.pos).mpr hlo).le, (primeExponent_le_iff hx hpq.pos).mpr hhi⟩
    rw [div_eq_mul_inv, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_right (hosc i (mem_range.mp hi) hs _ hv) (by positivity)
  have hCell : |(∑ i ∈ range N, G (s - p i) * S X i) - (∑ i ∈ range N, G (s - p i) * J i)| ≤
      ε / 3 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range N, |G (s - p i) * S X i - G (s - p i) * J i|
        ≤ ∑ i ∈ range N, M * |S X i - J i| := by
          refine sum_le_sum fun i hi => ?_
          rw [← mul_sub, abs_mul]
          have hpi : p i ∈ Set.Icc a b :=
            hsub i (mem_range.mp hi) ⟨le_rfl, hmono.monotone (Nat.le_succ i)⟩
          exact mul_le_mul_of_nonneg_right (hM _ (hshift hs hpi)) (abs_nonneg _)
      _ = M * ∑ i ∈ range N, |S X i - J i| := (mul_sum _ _ _).symm
      _ ≤ (M + 1) * (ε / (3 * (M + 1))) := by
          apply mul_le_mul (by linarith) hSX.le (sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
      _ = ε / 3 := by field_simp
  have hbudget : η * (Ml + 1) = ε / 3 := by
    dsimp [η]
    field_simp
  have hIntBudget : η * Ml ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left (lt_add_one Ml).le hη.le).trans_eq hbudget
  have hWinBudget : η * (∑ q ∈ primeReciprocalWindow X a b, (q : ℝ)⁻¹) ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hMX.le) hη.le).trans_eq hbudget
  have h1 := hWinApprox.trans hWinBudget
  have h3 := (hIntApprox hs).trans hIntBudget
  have key : (∑ q ∈ primeReciprocalWindow X a b, G (s - primeExponent X q) / q) -
      ∫ u in a..b, G (s - u) / u =
      ((∑ q ∈ primeReciprocalWindow X a b, G (s - primeExponent X q) / q) -
        ∑ i ∈ range N, G (s - p i) * S X i) +
      ((∑ i ∈ range N, G (s - p i) * S X i) - ∑ i ∈ range N, G (s - p i) * J i) -
      ((∫ u in a..b, G (s - u) / u) - ∑ i ∈ range N, G (s - p i) * J i) := by ring
  rw [key]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ |(∑ q ∈ primeReciprocalWindow X a b, G (s - primeExponent X q) / q) -
          ∑ i ∈ range N, G (s - p i) * S X i| +
        |(∑ i ∈ range N, G (s - p i) * S X i) - ∑ i ∈ range N, G (s - p i) * J i| +
        |(∫ u in a..b, G (s - u) / u) - ∑ i ∈ range N, G (s - p i) * J i| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add h1 hCell) h3
    _ = ε := by ring

end
end Goldbach.SieveRange3Mean
