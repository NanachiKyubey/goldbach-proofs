import Goldbach.DoubleSieve5PerronAuxBounds
import Goldbach.DoubleSieve5PerronAuxWeights
import Goldbach.PowerSavingDefs

/-! The masked smooth-side estimate for Theorem 1B, with the principal
coprimality density subtracted on the same real interval. -/

open Complex DirichletCharacter Finset MeasureTheory Set
open scoped Classical

namespace Goldbach
namespace DS5Perron

noncomputable def mellin (u t : ℝ) : ℂ := e (t * Real.log u / (2 * Real.pi))

theorem mellin_eq_powerTwist {u : ℝ} (hu : 0 < u) (t : ℝ) :
    mellin u t = powerTwist t u := by
  rw [mellin, e, powerTwist, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'), ← ofReal_log hu.le]
  congr 1
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ]

theorem mellin_eq_normalized_power {u D : ℝ} (hu : 0 < u) (hD : 0 < D) (t : ℝ) :
    mellin (u / D) t = (powerTwist t D)⁻¹ * powerTwist t u := by
  rw [mellin_eq_powerTwist (div_pos hu hD), powerTwist, powerTwist, powerTwist,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hu hD).ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hD.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hu.ne'),
    ← ofReal_log (div_pos hu hD).le, ← ofReal_log hD.le, ← ofReal_log hu.le,
    Real.log_div hu.ne' hD.ne', ← exp_neg, ← exp_add]
  congr 1
  push_cast
  ring

/-- Enlarging the level to the least common multiple imposes precisely the
additional coprimality mask on each coefficient. -/
theorem changeLevel_lcm_apply {q v : ℕ} [NeZero q] [NeZero (q.lcm v)]
    (χ : DirichletCharacter ℂ q) (n : ℕ) :
    changeLevel (Nat.dvd_lcm_left q v) χ (n : ZMod (q.lcm v)) =
      if n.Coprime v then χ (n : ZMod q) else 0 := by
  by_cases hu : n.Coprime (q.lcm v)
  · have hcv := hu.coprime_dvd_right (Nat.dvd_lcm_right q v)
    rw [if_pos hcv]
    have h := changeLevel_eq_cast_of_dvd' χ (Nat.dvd_lcm_left q v)
      (Nat.isCoprime_iff_coprime.mpr hu)
    simpa only [Int.cast_natCast] using h
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n (q.lcm v)).mp hu)]
    by_cases hv : n.Coprime v
    · rw [if_pos hv, MulChar.map_nonunit _]
      refine mt (ZMod.isUnit_iff_coprime n q).mp fun hc => ?_
      exact hu ((Nat.coprime_mul_iff_right.mpr ⟨hc, hv⟩).coprime_dvd_right (Nat.lcm_dvd_mul q v))
    · rw [if_neg hv]

private theorem sqrt_two_mul_le (D : ℝ) : Real.sqrt (2 * D) ≤ 2 * Real.sqrt D := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)

end DS5Perron

open DS5Perron in
/-- Uniform smooth-side estimate under Dirichlet GRH. The endpoints are
real and the sampled interval is `(l,h]`. The weight can be `1` or
`log (d*u)` on the divided coordinate. -/
theorem ds5_smooth_twist (H : DirichletLZerosOnLine) (ε B : ℝ) (hε : 0 < ε) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (X q v d : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (useLog : Bool) (D l h t : ℝ),
      3 ≤ X → (q : ℝ) ≤ x X ^ B → 1 ≤ v → (v : ℝ) ≤ x X ^ B →
      1 ≤ d → (d : ℝ) ≤ x X ^ B → 1 / 2 ≤ D → D ≤ l → l ≤ h → h ≤ 2 * D →
      h ≤ x X ^ B → |t| ≤ x X ^ B →
      ‖(∑ n ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun n : ℕ => l < (n : ℝ) ∧ n.Coprime v),
          (if useLog then (Real.log ((d : ℝ) * n) : ℂ) else 1) *
            χ (n : ZMod q) * e (t * Real.log ((n : ℝ) / D) / (2 * Real.pi))) -
        (if χ = 1 then
          (((Nat.totient (q.lcm v) : ℝ) / q.lcm v : ℝ) : ℂ) *
            (∫ u in l..h, (if useLog then (Real.log ((d : ℝ) * u) : ℂ) else 1) *
              e (t * Real.log (u / D) / (2 * Real.pi)))
         else 0)‖ ≤ C * Real.sqrt D * x X ^ ε := by
  let α : ℝ := ε / (4 * B)
  have hB0 : 0 < B := by linarith
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨C, hC, hpre⟩ := prefix_bound H hα
  refine ⟨(3 + 4 / α) * (2 * C), by positivity, ?_⟩
  intro X q v d _ χ useLog D l h t hX hq hv hvX hd hdX hD hDl hlh hhD hhX htX
  let M : ℝ := x X ^ (2 * B)
  let Q : ℕ := q.lcm v
  let : NeZero Q := ⟨(Nat.lcm_pos (Nat.pos_of_ne_zero (NeZero.ne q)) hv).ne'⟩
  let ψ := changeLevel (Nat.dvd_lcm_left q v) χ
  change ‖(∑ n ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun n : ℕ => l < (n : ℝ) ∧ n.Coprime v),
      smooth useLog ((d : ℝ) * n) * χ (n : ZMod q) * mellin ((n : ℝ) / D) t) -
    (if χ = 1 then density Q *
      (∫ u in l..h, smooth useLog ((d : ℝ) * u) * mellin (u / D) t) else 0)‖ ≤ _
  have hX1 : 1 ≤ x X := by rw [x]; exact_mod_cast (show 1 ≤ X by omega)
  have hX0 : 0 < x X := by linarith
  have hM : 1 ≤ M := Real.one_le_rpow hX1 (by positivity)
  have hXM : x X ^ B ≤ M := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hQ : (Q : ℝ) ≤ M := calc
    _ ≤ (q : ℝ) * v := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) hv) (Nat.lcm_dvd_mul q v)
    _ ≤ x X ^ B * x X ^ B := mul_le_mul hq hvX (Nat.cast_nonneg _) (by positivity)
    _ = M := by rw [← Real.rpow_add hX0, show B + B = 2 * B by ring]
  have hD0 : 0 < D := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpref (u : ℝ) (hu : u ∈ Set.Icc l h) :
      ‖prefixSum ψ t u - centerCoeff ψ * densityPrimitive t u‖ ≤
        (2 * C) * Real.sqrt D * M ^ α := by
    have hDu := hDl.trans hu.1
    have hS : Real.sqrt u ≤ 2 * Real.sqrt D :=
      (Real.sqrt_le_sqrt (hu.2.trans hhD)).trans (DS5Perron.sqrt_two_mul_le D)
    calc
      _ ≤ C * Real.sqrt u * M ^ α :=
        hpre M hM Q ψ t u hQ (htX.trans hXM) (hD.trans hDu) ((hu.2.trans hhX).trans hXM)
      _ ≤ C * (2 * Real.sqrt D) * M ^ α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hC.le) (by positivity)
      _ = _ := by ring
  have hweighted := weighted_interval_of_prefix ψ useLog hM hd1 (hdX.trans hXM) hD hDl hlh hhD
    (hhX.trans hXM) (by positivity) hpref
  have hLm : 3 + 4 * Real.log M ≤ (3 + 4 / α) * M ^ α := by
    have h := Real.log_le_rpow_div (x := M) (ε := α) (by linarith) hα
    have hPow : 1 ≤ M ^ α := Real.one_le_rpow hM hα.le
    calc
      _ ≤ 3 * M ^ α + 4 * (M ^ α / α) :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left h (by norm_num))
      _ = _ := by ring
  have hPowers : M ^ α * M ^ α = x X ^ ε := by
    rw [← Real.rpow_add (by linarith : 0 < M)]
    dsimp [M, α]
    rw [← Real.rpow_mul hX0.le]
    congr 1
    field_simp [hB0.ne']
    norm_num
  let ω : ℂ := (powerTwist t D)⁻¹
  have hω : ‖ω‖ = 1 := by rw [show ω = (powerTwist t D)⁻¹ by rfl, norm_inv, norm_powerTwist hD0, inv_one]
  have hI : (Finset.Icc 1 ⌊h⌋₊).filter (fun n : ℕ => l < (n : ℝ) ∧ n.Coprime v) =
      (Finset.Ioc ⌊l⌋₊ ⌊h⌋₊).filter (fun n : ℕ => n.Coprime v) := by
    rw [← interval_finset_eq (by linarith : 0 ≤ l), Finset.filter_filter]
  have hSum :
      (∑ n ∈ (Finset.Icc 1 ⌊h⌋₊).filter (fun n : ℕ => l < (n : ℝ) ∧ n.Coprime v),
        smooth useLog ((d : ℝ) * n) * χ (n : ZMod q) * mellin ((n : ℝ) / D) t) =
      ω * ∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊h⌋₊,
        smooth useLog ((d : ℝ) * n) * ψ (n : ZMod Q) * powerTwist t n := by
    rw [hI, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hn).1)
    change (if n.Coprime v then
        smooth useLog ((d : ℝ) * n) * χ (n : ZMod q) * mellin ((n : ℝ) / D) t else 0) =
      ω * (smooth useLog ((d : ℝ) * n) * changeLevel (Nat.dvd_lcm_left q v) χ (n : ZMod Q) * powerTwist t n)
    rw [changeLevel_lcm_apply, mellin_eq_normalized_power hn0 hD0]
    by_cases hv' : n.Coprime v
    · simp only [if_pos hv']
      dsimp [ω]
      ring
    · simp [hv']
  have hMain :
      (if χ = 1 then density Q *
        (∫ u in l..h, smooth useLog ((d : ℝ) * u) * mellin (u / D) t) else 0) =
      ω * (centerCoeff ψ *
        (∫ u in l..h, smooth useLog ((d : ℝ) * u) * powerTwist t u)) := by
    have hψ : ψ = 1 ↔ χ = 1 := changeLevel_eq_one_iff (Nat.dvd_lcm_left q v)
    by_cases hχ : χ = 1
    · have hint : (∫ u in l..h, smooth useLog ((d : ℝ) * u) * mellin (u / D) t) =
          ω * (∫ u in l..h, smooth useLog ((d : ℝ) * u) * powerTwist t u) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le hlh] at hu
        have hu0 : 0 < u := hD0.trans_le (hDl.trans hu.1)
        dsimp only
        rw [mellin_eq_normalized_power hu0 hD0]
        dsimp [ω]
        ring
      rw [if_pos hχ, centerCoeff, if_pos (hψ.mpr hχ), hint]
      ring
    · simp [hχ, centerCoeff, hψ]
  rw [hSum, hMain, ← mul_sub, _root_.norm_mul, hω, one_mul]
  calc
    _ ≤ (3 + 4 * Real.log M) * ((2 * C) * Real.sqrt D * M ^ α) := hweighted
    _ ≤ ((3 + 4 / α) * M ^ α) * ((2 * C) * Real.sqrt D * M ^ α) :=
      mul_le_mul_of_nonneg_right hLm (by positivity)
    _ = _ := by
      rw [← hPowers]
      ring

end Goldbach
