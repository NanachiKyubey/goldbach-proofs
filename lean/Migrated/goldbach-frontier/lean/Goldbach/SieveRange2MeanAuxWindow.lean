import Goldbach.SieveRange2Defs
import GoldbachPrimeReciprocalWindow

/-! Integration of continuous functions against the prime reciprocal power windows. -/

namespace Goldbach.SieveRange2Mean

open Finset Filter MeasureTheory
open GoldbachBridge.RoughReflection
open scoped Classical Interval Topology

noncomputable section

def primeExponent (X q : ℕ) : ℝ := Real.log (q : ℝ) / Real.log (x X)

lemma primeExponent_lt_iff {X q : ℕ} {v : ℝ} (hX : 1 < x X) (hq : 0 < q) :
    v < primeExponent X q ↔ x X ^ v < (q : ℝ) := by
  rw [primeExponent, lt_div_iff₀ (Real.log_pos hX), ← Real.log_rpow (by positivity : 0 < x X)]
  exact Real.log_lt_log_iff (Real.rpow_pos_of_pos (by positivity) _) (Nat.cast_pos.mpr hq)

lemma primeExponent_le_iff {X q : ℕ} {v : ℝ} (hX : 1 < x X) (hq : 0 < q) :
    primeExponent X q ≤ v ↔ (q : ℝ) ≤ x X ^ v := by
  rw [← not_lt, ← not_lt, primeExponent_lt_iff hX hq]

lemma le_primeExponent_iff {X q : ℕ} {v : ℝ} (hX : 1 < x X) (hq : 0 < q) :
    v ≤ primeExponent X q ↔ x X ^ v ≤ (q : ℝ) := by
  rw [primeExponent, le_div_iff₀ (Real.log_pos hX), ← Real.log_rpow (by positivity : 0 < x X)]
  exact Real.log_le_log_iff (Real.rpow_pos_of_pos (by positivity) _) (Nat.cast_pos.mpr hq)

private lemma sum_window_add {X : ℕ} {a b c : ℝ} (hX : 1 ≤ x X)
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

private lemma sum_window_partition {X : ℕ} (hX : 1 ≤ x X) (f : ℕ → ℝ)
    {p : ℕ → ℝ} (hp : Monotone p) (N : ℕ) :
    (∑ i ∈ range N, ∑ q ∈ primeReciprocalWindow X (p i) (p (i + 1)), f q) =
      ∑ q ∈ primeReciprocalWindow X (p 0) (p N), f q := by
  induction N with
  | zero => simp [primeReciprocalWindow]
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i => ∑ q ∈ primeReciprocalWindow X (p i) (p (i + 1)), f q) n,
      ih, sum_window_add hX (hp (Nat.zero_le n)) (hp (Nat.le_succ n))]

private lemma abs_sum_sub_le {ι : Type*} {s : Finset ι} {f g w : ι → ℝ}
    (h : ∀ i ∈ s, |f i - g i| ≤ w i) :
    |(∑ i ∈ s, f i) - (∑ i ∈ s, g i)| ≤ ∑ i ∈ s, w i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

private lemma window_cell_error {X : ℕ} {a b η : ℝ} {g : ℝ → ℝ} (hX : 1 < x X)
    (hosc : ∀ v ∈ Set.Icc a b, |g v - g a| ≤ η) :
    |(∑ q ∈ primeReciprocalWindow X a b, g (primeExponent X q) / q) -
      g a * (∑ q ∈ primeReciprocalWindow X a b, (q : ℝ)⁻¹)| ≤
      η * (∑ q ∈ primeReciprocalWindow X a b, (q : ℝ)⁻¹) := by
  rw [mul_sum, mul_sum]
  apply abs_sum_sub_le
  intro q hq
  obtain ⟨hlo, hhi, hp⟩ := mem_primeReciprocalWindow.mp hq
  have hv : primeExponent X q ∈ Set.Icc a b :=
    ⟨((primeExponent_lt_iff hX hp.pos).mpr hlo).le, (primeExponent_le_iff hX hp.pos).mpr hhi⟩
  rw [div_eq_mul_inv, ← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_right (hosc _ hv) (by positivity)

private lemma integral_cell_error {a b η : ℝ} {g : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hg : IntervalIntegrable (fun v => g v / v) volume a b)
    (hi : IntervalIntegrable (fun v : ℝ => v⁻¹) volume a b)
    (hosc : ∀ v ∈ Set.Icc a b, |g v - g a| ≤ η) :
    |(∫ v in a..b, g v / v) - g a * (∫ v in a..b, v⁻¹)| ≤ η * (∫ v in a..b, v⁻¹) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hg (hi.const_mul _)]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab (hg.sub (hi.const_mul _)).abs (hi.const_mul _)
  intro v hv
  have hv₀ : 0 ≤ v⁻¹ := inv_nonneg.mpr (ha.le.trans hv.1)
  rw [div_eq_mul_inv, ← sub_mul, abs_mul, abs_of_nonneg hv₀]
  exact mul_le_mul_of_nonneg_right (hosc v hv) hv₀

/-- The weighted limit on a half-open power window, from uniform continuity and fixed cells. -/
lemma weighted_window_tendsto {a b : ℝ} (ha : 0 < a) (hab : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    Tendsto (fun X : ℕ => ∑ q ∈ primeReciprocalWindow X a b, g (primeExponent X q) / q)
      atTop (𝓝 (∫ v in a..b, g v / v)) := by
  let M := Real.log (b / a)
  have hM : 0 < M := Real.log_pos ((one_lt_div ha).mpr hab)
  have hmass := prime_reciprocal_window_tendsto ha hab
  have hI : (∫ v in a..b, v⁻¹) = M := integral_inv_of_pos ha (ha.trans hab)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (3 * (M + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) η hη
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
  have hosc (i : ℕ) (hi : i < N) (v : ℝ) (hv : v ∈ Set.Icc (p i) (p (i + 1))) :
      |g v - g (p i)| ≤ η := by
    have hv' : dist v (p i) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
      calc
        _ ≤ p (i + 1) - p i := sub_le_sub_right hv.2 _
        _ = d := by simp only [p, Nat.cast_add, Nat.cast_one]; ring
        _ < δ := hdδ
    have hleft : p i ∈ Set.Icc (p i) (p (i + 1)) := ⟨le_rfl, hmono.monotone (Nat.le_succ i)⟩
    simpa only [Real.dist_eq] using (hδg v (hsub i hi hv) (p i) (hsub i hi hleft) hv').le
  let J (i : ℕ) := ∫ v in p i..p (i + 1), v⁻¹
  let S (X : ℕ) (i : ℕ) := ∑ q ∈ primeReciprocalWindow X (p i) (p (i + 1)), (q : ℝ)⁻¹
  have hp_pos (i : ℕ) : 0 < p i := ha.trans_le (hp₀ ▸ hmono.monotone (Nat.zero_le i))
  have hstep : Tendsto (fun X : ℕ => ∑ i ∈ range N, g (p i) * S X i) atTop
      (𝓝 (∑ i ∈ range N, g (p i) * J i)) := by
    apply tendsto_finsetSum
    intro i _
    simp only [J, integral_inv_of_pos (hp_pos i) (hp_pos (i + 1))]
    simpa only [S, one_div] using
      (prime_reciprocal_window_tendsto (hp_pos i) (hmono (Nat.lt_succ_self i))).const_mul (g (p i))
  have hIntInv (i : ℕ) : IntervalIntegrable (fun v : ℝ => v⁻¹) volume (p i) (p (i + 1)) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (hmono.monotone (Nat.le_succ i))
    exact continuousOn_id.inv₀ (fun v hv => ((hp_pos i).trans_le hv.1).ne')
  have hIntG (i : ℕ) (hi : i < N) :
      IntervalIntegrable (fun v => g v / v) volume (p i) (p (i + 1)) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (hmono.monotone (Nat.le_succ i))
    exact (hg.mono (hsub i hi)).div continuousOn_id (fun v hv => ((hp_pos i).trans_le hv.1).ne')
  have hJ : (∑ i ∈ range N, J i) = M := by
    rw [show (∑ i ∈ range N, J i) = ∫ v in p 0..p N, v⁻¹ from
      intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hIntInv i), hp₀, hpN, hI]
  have hIntApprox : |(∫ v in a..b, g v / v) - (∑ i ∈ range N, g (p i) * J i)| ≤ η * M := by
    have hpart := intervalIntegral.sum_integral_adjacent_intervals hIntG
    rw [hp₀, hpN] at hpart
    rw [← hpart, ← hJ, mul_sum]
    apply abs_sum_sub_le
    intro i hi
    exact integral_cell_error (hp_pos i) (hmono.monotone (Nat.le_succ i)) (hIntG i (mem_range.mp hi))
      (hIntInv i) (hosc i (mem_range.mp hi))
  filter_upwards [eventually_gt_atTop (1 : ℕ), hmass.eventually_lt_const (lt_add_one M),
    Metric.tendsto_nhds.mp hstep (ε / 3) (by positivity)] with X hX hMX hSX
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hWinApprox : |(∑ q ∈ primeReciprocalWindow X a b, g (primeExponent X q) / q) -
      (∑ i ∈ range N, g (p i) * S X i)| ≤ η * (∑ q ∈ primeReciprocalWindow X a b, (q : ℝ)⁻¹) := by
    have hpart (f : ℕ → ℝ) := sum_window_partition hx.le f hmono.monotone N
    simp only [hp₀, hpN] at hpart
    rw [← hpart (fun q => g (primeExponent X q) / q), ← hpart (fun q => (q : ℝ)⁻¹), mul_sum]
    apply abs_sum_sub_le
    intro i hi
    exact window_cell_error hx (hosc i (mem_range.mp hi))
  have hbudget : η * (M + 1) = ε / 3 := by
    dsimp [η]
    field_simp
  have hIntBudget : η * M ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left (lt_add_one M).le hη.le).trans_eq hbudget
  have hWinBudget : η * (∑ q ∈ primeReciprocalWindow X a b, (q : ℝ)⁻¹) ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left (by simpa only [one_div] using hMX.le) hη.le).trans_eq hbudget
  refine (dist_triangle4 _ (∑ i ∈ range N, g (p i) * S X i) (∑ i ∈ range N, g (p i) * J i) _).trans_lt ?_
  rw [Real.dist_eq] at hSX
  rw [dist_comm (∑ i ∈ range N, g (p i) * J i)]
  simp only [Real.dist_eq]
  linarith only [hWinApprox.trans hWinBudget, hSX, hIntApprox.trans hIntBudget]

end
end Goldbach.SieveRange2Mean
