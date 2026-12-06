import Goldbach.SieveRangeDefs
import GRHCharacterSum
import GoldbachPrimeReciprocalWindow

/-! Prime inputs for the minorant. The principal GRH prefix is applied at the real
endpoint scale so that the same relative estimate works for every admissible slice. -/

namespace Goldbach

open Finset Filter
open scoped Classical Topology

noncomputable section

namespace SieveRangeMean

private lemma eventually_theta_error (H : DirichletLZerosOnLine) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u : ℝ in atTop, |Chebyshev.theta u - u| ≤ δ * u := by
  obtain ⟨K, hK, hprog⟩ := GoldbachBridge.GRHTransfer.vonMangoldt_progression_bound H
  have hscale : Tendsto (fun u : ℝ => 2 * u) atTop atTop :=
    (tendsto_id (α := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left (2 * (K + 2))).bound hδ
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (Real.tendsto_log_atTop.comp hscale).eventually_ge_atTop 1, hscale.eventually hsmall]
    with u hu hlog huSmall
  change 1 ≤ Real.log (2 * u) at hlog
  have hu₀ : 0 ≤ u := by linarith
  have hlogu : Real.log u ≤ Real.log (2 * u) := Real.log_le_log (by linarith) (by linarith)
  have hlogsq : Real.log (2 * u) ≤ Real.log (2 * u) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ Real.log (2 * u) by linarith)
      (sub_nonneg.mpr hlog)]
  have hψ : |Chebyshev.psi u - u| ≤ K * Real.sqrt u * Real.log (2 * u) ^ 2 := by
    have hI : Ioc 0 ⌊u⌋₊ = Icc 1 ⌊u⌋₊ := by
      ext n
      simp only [mem_Ioc, mem_Icc]
      omega
    have hf : (Icc 1 ⌊u⌋₊).filter (fun n => n ≡ 0 [MOD 1]) = Icc 1 ⌊u⌋₊ := by
      exact filter_true_of_mem fun n _ => by simp [Nat.ModEq, Nat.mod_one]
    simpa [Chebyshev.psi, hI, hf] using hprog 1 0 (Nat.coprime_one_right 0) u hu
  have hpow : |Chebyshev.theta u - Chebyshev.psi u| ≤
      2 * Real.sqrt u * Real.log (2 * u) ^ 2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi u))]
    exact (Chebyshev.psi_sub_theta_le (by linarith)).trans
      (mul_le_mul_of_nonneg_left (hlogu.trans hlogsq) (by positivity))
  change ‖(2 * (K + 2)) * Real.log (2 * u) ^ (2 : ℝ)‖ ≤
    δ * ‖(2 * u) ^ (1 / 2 : ℝ)‖ at huSmall
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    at huSmall
  have h₂ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hbudget : (K + 2) * Real.log (2 * u) ^ 2 ≤ δ * Real.sqrt u := by
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg u)) hδ.le
    linarith only [huSmall.trans h]
  calc
    |Chebyshev.theta u - u| ≤
        |Chebyshev.theta u - Chebyshev.psi u| + |Chebyshev.psi u - u| := abs_sub_le ..
    _ ≤ 2 * Real.sqrt u * Real.log (2 * u) ^ 2 +
        K * Real.sqrt u * Real.log (2 * u) ^ 2 := add_le_add hpow hψ
    _ = Real.sqrt u * ((K + 2) * Real.log (2 * u) ^ 2) := by ring
    _ ≤ Real.sqrt u * (δ * Real.sqrt u) := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = δ * u := by rw [mul_left_comm, Real.mul_self_sqrt hu₀]

private lemma floor_slice_endpoint (X m k : ℕ) :
    ⌊x X / ((m : ℝ) * k)⌋₊ = X / m / k := by
  rw [← div_div, Nat.floor_div_natCast, x, Nat.floor_div_eq_div]

private lemma slice_theta (X k : ℕ) :
    (∑ q ∈ srPrimeSlice X k, Real.log q) =
      Chebyshev.theta (x X / (2 * k)) - Chebyshev.theta (x X / (4 * k)) := by
  have hfloor₂ := floor_slice_endpoint X 2 k
  have hfloor₄ := floor_slice_endpoint X 4 k
  norm_num only [Nat.cast_ofNat] at hfloor₂ hfloor₄
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, hfloor₂, hfloor₄]
  have hle : X / 4 / k ≤ X / 2 / k := Nat.div_le_div_right (by omega)
  have hsplit : Nat.primesLE (X / 2 / k) \ Nat.primesLE (X / 4 / k) = srPrimeSlice X k := by
    apply Finset.ext
    intro q
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    simp only [srPrimeSlice, mem_filter, mem_Ioc]
    by_cases hp : q.Prime <;> simp [hp, and_comm]
  rw [← sum_sdiff_eq_sub (Nat.primesLE_mono hle), hsplit]

private lemma eventually_slice_theta (H : DirichletLZerosOnLine) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ x X ^ (2 / 3 : ℝ) →
      (31 / 32 : ℝ) * (x X / (4 * k)) ≤ ∑ q ∈ srPrimeSlice X k, Real.log q ∧
      (∑ q ∈ srPrimeSlice X k, Real.log q) ≤ (21 / 20 : ℝ) * (x X / (4 * k)) := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (eventually_theta_error H (δ := 1 / 128) (by norm_num))
  have ht : Tendsto (fun X : ℕ => x X ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (3 : ℕ), ht.eventually_ge_atTop (4 * U)] with X hX hXL
  intro k hk hkle
  let A := x X / (4 * (k : ℝ))
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hA : 0 < A := by dsimp [A]; positivity
  have hlow : x X ^ (1 / 3 : ℝ) ≤ 4 * A := by
    have he : 4 * A = x X / k := by dsimp [A]; field_simp
    rw [he, le_div_iff₀ hk₀]
    calc
      _ ≤ x X ^ (1 / 3 : ℝ) * x X ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hkle (by positivity)
      _ = x X := by rw [← Real.rpow_add hx]; norm_num
  have hUB : U ≤ 2 * A := by linarith only [hlow, hXL, hA]
  have hUA : U ≤ A := by linarith only [hlow, hXL]
  have hB : x X / (2 * (k : ℝ)) = 2 * A := by
    dsimp [A]
    field_simp
    ring
  have hlo := abs_le.mp (hU A hUA)
  have hhi := abs_le.mp (hU (2 * A) hUB)
  rw [slice_theta, hB]
  constructor <;> linarith only [hlo.1, hlo.2, hhi.1, hhi.2, hA]

private lemma eventually_slice_mass (H : DirichletLZerosOnLine) :
    ∀ᶠ X : ℕ in atTop,
      (31 / 32 : ℝ) * (x X / 4) ≤ Real.log (x X) * (srPrimeSlice X 1).card ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ x X ^ (2 / 3 : ℝ) →
        Real.log (x X) * (srPrimeSlice X k).card ≤ (7 / 2 : ℝ) * (x X / (4 * k)) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (3 : ℕ), ht.eventually_ge_atTop 90,
    eventually_slice_theta H] with X hX hlog htheta
  change 90 ≤ Real.log (x X) at hlog
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx : 0 < x X := zero_lt_one.trans_le hx₁
  constructor
  · have hkmax : (1 : ℝ) ≤ x X ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow hx₁ (by norm_num)
    have h := (htheta 1 le_rfl (by simpa only [Nat.cast_one] using hkmax)).1
    calc
      _ ≤ ∑ q ∈ srPrimeSlice X 1, Real.log q := by simpa using h
      _ ≤ ∑ _q ∈ srPrimeSlice X 1, Real.log (x X) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hqi, hp⟩ := mem_filter.mp hq
        have hqX := (mem_Ioc.mp hqi).2.trans
          ((Nat.div_le_self (X / 2) 1).trans (Nat.div_le_self X 2))
        exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hqX)
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  · intro k hk hkle
    have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hlogk := Real.log_le_log hk₀ hkle
    rw [Real.log_rpow hx] at hlogk
    have hlog₄ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    have hlogA : (3 / 10 : ℝ) * Real.log (x X) ≤ Real.log (x X / (4 * k)) := by
      rw [Real.log_div hx.ne' (by positivity), Real.log_mul (by norm_num) hk₀.ne']
      linarith only [hlogk, hlog₄, hlog]
    have hcard : (3 / 10 : ℝ) * (Real.log (x X) * (srPrimeSlice X k).card) ≤
        ∑ q ∈ srPrimeSlice X k, Real.log q := calc
      _ = ∑ _q ∈ srPrimeSlice X k, (3 / 10 : ℝ) * Real.log (x X) := by
        rw [sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        refine sum_le_sum fun q hq => hlogA.trans ?_
        have hfloor := (mem_Ioc.mp (mem_filter.mp hq).1).1
        rw [← floor_slice_endpoint X 4 k] at hfloor
        exact Real.log_le_log (by positivity) (Nat.lt_of_floor_lt hfloor).le
    linarith only [hcard.trans (htheta k hk hkle).2]

private lemma eventually_two_mark_bound :
    ∀ᶠ X : ℕ in atTop,
      Real.log (x X) * (((X / 2).sqrt.primeCounting : ℝ) ^ 2) ≤ (x X / 4) / 32 := by
  have hs : Tendsto (fun X : ℕ => Real.sqrt (x X)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 8192,
    hs.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)] with X hlog hcount
  change 8192 ≤ Real.log (x X) at hlog
  have hlog₀ : 0 < Real.log (x X) := by linarith
  have hx : 0 ≤ x X := Nat.cast_nonneg _
  have hJ : (X / 2).sqrt ≤ ⌊Real.sqrt (x X)⌋₊ := by
    apply (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr
    apply Real.le_sqrt_of_sq_le
    change ((X / 2).sqrt : ℝ) ^ 2 ≤ (X : ℝ)
    exact_mod_cast (Nat.sqrt_le' (X / 2)).trans (Nat.div_le_self X 2)
  have hlog₄ : Real.log 4 + 1 ≤ 4 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hπ : ((X / 2).sqrt.primeCounting : ℝ) ≤ 8 * Real.sqrt (x X) / Real.log (x X) := calc
    _ ≤ (⌊Real.sqrt (x X)⌋₊.primeCounting : ℝ) :=
      Nat.cast_le.mpr (Nat.monotone_primeCounting hJ)
    _ ≤ (Real.log 4 + 1) * Real.sqrt (x X) / Real.log (Real.sqrt (x X)) := hcount
    _ ≤ 4 * Real.sqrt (x X) / (Real.log (x X) / 2) := by
      rw [Real.log_sqrt hx]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlog₄ (by positivity))
        (by positivity)
    _ = _ := by ring
  calc
    _ ≤ Real.log (x X) * (8 * Real.sqrt (x X) / Real.log (x X)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hπ 2) hlog₀.le
    _ = 64 * x X / Real.log (x X) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hx]
      field_simp [hlog₀.ne']
      ring
    _ ≤ 64 * x X / 8192 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog
    _ = _ := by ring

open GoldbachBridge.RoughReflection

private lemma eventually_harmonic_le {b c : ℝ} (hb : 1 / 4 < b)
    (hc : Real.log (b / (1 / 4)) < c) :
    ∀ᶠ X : ℕ in atTop, srHarm X b ≤ c := by
  let A (X : ℕ) := x X ^ (1 / 4 : ℝ)
  have ht : Tendsto A atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsum := (prime_reciprocal_window_tendsto
    (by norm_num : (0 : ℝ) < 1 / 4) hb).add ht.inv_tendsto_atTop
  rw [add_zero] at hsum
  filter_upwards [eventually_ge_atTop (3 : ℕ), hsum.eventually_lt_const hc] with X hX hsumX
  let W := primeReciprocalWindow X (1 / 4) b
  have hA : 0 < A X := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hAZ : A X ≤ (⌈A X⌉₊ : ℝ) := Nat.le_ceil _
  have hsub : srPrimeBand X b ⊆ insert ⌈A X⌉₊ W := by
    intro q hq
    obtain ⟨hqi, hp⟩ := mem_filter.mp hq
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hqi
    by_cases hqA : q = ⌈A X⌉₊
    · simp [hqA]
    · apply mem_insert_of_mem
      have hqlt : ⌈A X⌉₊ < q := lt_of_le_of_ne hlo (Ne.symm hqA)
      exact mem_primeReciprocalWindow.mpr ⟨hAZ.trans_lt (Nat.cast_lt.mpr hqlt),
        (Nat.le_floor_iff (by positivity)).mp hhi, hp⟩
  have hAZinv : (⌈A X⌉₊ : ℝ)⁻¹ ≤ (A X)⁻¹ := inv_anti₀ hA hAZ
  calc
    srHarm X b ≤ ∑ q ∈ insert ⌈A X⌉₊ W, (q : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (∑ q ∈ W, (q : ℝ)⁻¹) + (A X)⁻¹ := by
      by_cases h : ⌈A X⌉₊ ∈ W
      · rw [insert_eq_of_mem h]
        exact le_add_of_nonneg_right (by positivity)
      · rw [sum_insert h, add_comm]
        exact add_le_add le_rfl hAZinv
    _ ≤ c := by simpa only [W, Pi.add_apply, Pi.inv_apply, one_div] using hsumX.le

end SieveRangeMean

open SieveRangeMean

/-- The five prime estimates used to budget the mean of the signed minorant. -/
theorem sr_prime_inputs_of : sr_prime_inputs := by
  intro H
  have hlog₁ : Real.log ((1 / 3 : ℝ) / (1 / 4)) < 3 / 10 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    linarith only [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10)]
  have hlog₂ : Real.log ((3 / 8 : ℝ) / (1 / 4)) < 5 / 12 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    linarith only [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 12)]
  have hevent : ∀ᶠ X : ℕ in atTop, 3 ≤ X ∧
      (31 / 32 : ℝ) * (x X / 4) ≤ Real.log (x X) * (srPrimeSlice X 1).card ∧
      Real.log (x X) * (((X / 2).sqrt.primeCounting : ℝ) ^ 2) ≤ (x X / 4) / 32 ∧
      (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ x X ^ (2 / 3 : ℝ) →
        Real.log (x X) * (srPrimeSlice X k).card ≤ (7 / 2 : ℝ) * (x X / (4 * k))) ∧
      srHarm X (1 / 3) ≤ 3 / 10 ∧ srHarm X (3 / 8) ≤ 5 / 12 := by
    filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_slice_mass H, eventually_two_mark_bound,
      eventually_harmonic_le (by norm_num) hlog₁, eventually_harmonic_le (by norm_num) hlog₂]
      with X hX hs hm h₁ h₂
    exact ⟨hX, hs.1, hm, hs.2, h₁, h₂⟩
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hevent
  exact ⟨X₁, (hX₁ X₁ le_rfl).1, fun X hX => (hX₁ X hX).2⟩

end
end Goldbach
