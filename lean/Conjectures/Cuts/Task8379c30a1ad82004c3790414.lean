import Mathlib
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio

open Finset Real
open ErdosStraus.PrimeEstimates.Mertens

namespace FareyFactorRectangleVolume

private def middleInterval (n : ℕ) : Finset ℕ := Icc ((n+2)/3) ((2*n)/3)

private noncomputable def sieveVolume (n z : ℕ) : ℝ :=
  ((middleInterval n).card : ℝ) * (n.totient : ℝ) / n *
    ∏ p ∈ ((Icc 2 z).filter Nat.Prime).filter (fun p => ¬p ∣ n), (1 - 2/(p : ℝ))

private theorem log_two_root_factor {p : ℕ} (hp : 3 ≤ p) :
    -(2 / (p : ℝ)) - 12 / (p : ℝ)^2 ≤ Real.log (1 - 2 / (p : ℝ)) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  let t : ℝ := 2 / p
  have ht : 0 ≤ t := by positivity
  have htmax : t ≤ 2 / 3 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpR
  have htpos : 0 < 1 - t := by linarith
  have hinv : (1 - t)⁻¹ ≤ 1 + t + 3 * t^2 := by
    rw [inv_le_iff_one_le_mul₀ htpos]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 2 - 3 * t by linarith)]
  have hlow := Real.one_sub_inv_le_log_of_pos htpos
  have hpoly : -t - 3 * t^2 ≤ Real.log (1-t) := by linarith
  calc
    _ = -t - 3 * t^2 := by dsimp [t]; ring
    _ ≤ _ := hpoly

private noncomputable def oddPrimeProduct (n : ℕ) : ℝ :=
  ∏ p ∈ (primesUpTo n).filter (fun p => 3 ≤ p), (1 - 2 / (p : ℝ))

private theorem odd_prime_product_lower :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 3 ≤ n →
      c / (Real.log n)^2 ≤ oddPrimeProduct n := by
  obtain ⟨C, hC, hMertens⟩ := mertensSecond
  let K : ℝ := ∑' p : ℕ, 1 / (p : ℝ)^2
  let A : ℝ := -2 * (mertensSecondConstant + C / Real.log 3) - 12 * K
  refine ⟨Real.exp A, Real.exp_pos _, fun n hn => ?_⟩
  let s := (primesUpTo n).filter (fun p => 3 ≤ p)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog_cmp : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  have hlog : 0 < Real.log n := hlog3.trans_le hlog_cmp
  have hreciprocal : (∑ p ∈ s, 1 / (p : ℝ)) ≤
      Real.log (Real.log n) + mertensSecondConstant + C / Real.log 3 := by
    have hsubset : s ⊆ primesUpTo n := filter_subset _ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun (p : ℕ) _ _ => show 0 ≤ 1 / (p : ℝ) by positivity)
    have h := hMertens (n : ℝ) (by linarith)
    rw [Nat.floor_natCast] at h
    have hCdiv := div_le_div_of_nonneg_left hC.le hlog3 hlog_cmp
    unfold primeReciprocalSum at h
    linarith [le_trans (le_abs_self _) h]
  have hsum_square : (∑ p ∈ s, 1 / (p : ℝ)^2) ≤ K := by
    exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).sum_le_tsum _
      (fun _ _ => by positivity)
  have hpos : ∀ p ∈ s, 0 < 1 - 2 / (p : ℝ) := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2
    exact sub_pos.mpr ((div_lt_one (by linarith)).2 (by linarith))
  have hprod : 0 < oddPrimeProduct n := Finset.prod_pos hpos
  have hbound : A - 2 * Real.log (Real.log n) ≤ Real.log (oddPrimeProduct n) := by
    change _ ≤ Real.log (∏ p ∈ s, (1 - 2 / (p : ℝ)))
    rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
    calc
      _ ≤ -2 * (∑ p ∈ s, 1 / (p : ℝ)) - 12 * (∑ p ∈ s, 1 / (p : ℝ)^2) := by
        dsimp [A]
        linarith
      _ = ∑ p ∈ s, (-(2 / (p : ℝ)) - 12 / (p : ℝ)^2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun _ hp => log_two_root_factor (mem_filter.mp hp).2
  have h := Real.exp_le_exp.mpr hbound
  rw [Real.exp_log hprod, Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hlog,
    ← pow_two] at h
  exact h

private theorem volume_ge_product {n z : ℕ} (hn : 64 ≤ n) (he : Even n) (hz : z ≤ n) :
    ((middleInterval n).card : ℝ) * ((1 / 2 : ℝ) * oddPrimeProduct n) ≤
      sieveVolume n z := by
  let P := primesUpTo n
  let T := n.primeFactors
  let U := ((Icc 2 z).filter Nat.Prime).filter fun p => ¬p ∣ n
  let f : ℕ → ℝ := fun p => if p ∣ n then 1 - 1/(p:ℝ) else 1 - 2/(p:ℝ)
  let g : ℕ → ℝ := fun p => if p = 2 then 1/2 else 1 - 2/(p:ℝ)
  have h2 : 2 ∣ n := even_iff_two_dvd.mp he
  have hT : T ⊆ P := fun p hp => mem_primesUpTo.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
  have hU : U ⊆ P := fun p hp => mem_primesUpTo.mpr
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2, ((mem_Icc.mp (mem_filter.mp
      (mem_filter.mp hp).1).1).2).trans hz⟩
  have hdisj : Disjoint T U := Finset.disjoint_left.mpr
    fun _ ht hu => (mem_filter.mp hu).2 (Nat.dvd_of_mem_primeFactors ht)
  have hTprod : (∏ p ∈ T, f p) = ∏ p ∈ T, (1 - (p : ℝ)⁻¹) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    simp [f, Nat.dvd_of_mem_primeFactors hp, one_div]
  have hUprod : (∏ p ∈ U, f p) = ∏ p ∈ U, (1 - 2 / (p : ℝ)) := by
    exact Finset.prod_congr rfl fun p hp => by simp [f, (mem_filter.mp hp).2]
  have hbase : (∏ p ∈ P, g p) = (1/2:ℝ) * oddPrimeProduct n := by
    have htwo : 2 ∈ P := mem_primesUpTo.mpr ⟨Nat.prime_two, by omega⟩
    have hrest : P.erase 2 = P.filter (fun p => 3 ≤ p) := by
      ext p
      simp only [mem_erase, mem_filter]
      constructor
      · rintro ⟨hne, hp⟩
        have hp2 := (mem_primesUpTo.mp hp).1.two_le
        exact ⟨hp, by omega⟩
      · rintro ⟨hp, hp3⟩
        exact ⟨by omega, hp⟩
    have hg : g 2 = (1/2 : ℝ) := by simp [g]
    rw [← Finset.mul_prod_erase P g htwo, hrest, hg]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by simp [g, (show p ≠ 2 by
      have := (mem_filter.mp hp).2
      omega)]
  have hf {p : ℕ} (hp : p ∈ P) : 0 ≤ g p ∧ g p ≤ f p ∧ f p ≤ 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesUpTo.mp hp).1.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    by_cases h : p = 2
    · subst p
      norm_num [g, f, h2]
    · have hdiv : 2 / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr hp2
      have hinv : (0 : ℝ) ≤ 1 / p := by positivity
      have hge : (1 : ℝ) / p ≤ 2 / p := div_le_div_of_nonneg_right (by norm_num) hp0.le
      rw [show g p = 1 - 2 / (p : ℝ) by simp [g, h]]
      by_cases hdvd : p ∣ n
      · rw [show f p = 1 - 1 / (p : ℝ) by simp [f, hdvd]]
        exact ⟨sub_nonneg.mpr hdiv, sub_le_sub_left hge _, sub_le_self _ hinv⟩
      · rw [show f p = 1 - 2 / (p : ℝ) by simp [f, hdvd]]
        exact ⟨sub_nonneg.mpr hdiv, le_rfl, sub_le_self _ (by positivity)⟩
  have hprod : (1 / 2 : ℝ) * oddPrimeProduct n ≤ (∏ p ∈ T ∪ U, f p) := by
    rw [← hbase]
    calc
      _ ≤ ∏ p ∈ P, f p := Finset.prod_le_prod₀ (fun p hp => (hf hp).1) fun p hp => (hf hp).2.1
      _ ≤ _ := by
        apply Finset.prod_le_prod_of_subset_of_le_one₀ (union_subset hT hU)
        · exact fun p hp => (hf hp).1.trans (hf hp).2.1
        · exact fun p hp _ => (hf hp).2.2
  rw [Finset.prod_union hdisj, hTprod, hUprod] at hprod
  have htot : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ T, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun a : ℚ => (a : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using h
  unfold sieveVolume
  rw [htot]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  calc
    _ ≤ ((middleInterval n).card : ℝ) *
        ((∏ p ∈ T, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ U, (1 - 2 / (p : ℝ))) :=
      mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    _ = _ := by
      change _ = _ * (_ * _) / _ * (∏ p ∈ U, _)
      field_simp

theorem sieveVolume_lower :
    ∃ c > (0 : ℝ), ∀ n z : ℕ, 64 ≤ n → Even n → z ≤ n →
      c * (n : ℝ) / (Real.log n)^2 ≤ sieveVolume n z := by
  obtain ⟨c, hc, hlower⟩ := odd_prime_product_lower
  refine ⟨c/8, by positivity, fun n z hn he hz => ?_⟩
  have hsize : (n : ℝ)/4 ≤ (middleInterval n).card := by
    rw [middleInterval, Nat.card_Icc]
    have hm : n ≤ 4 * (2*n/3 + 1 - (n+2)/3) := by omega
    have h := (show (n : ℝ) ≤ 4 * ((2*n/3 + 1 - (n+2)/3 : ℕ) : ℝ) by exact_mod_cast hm)
    linarith
  have h := hlower n (by omega)
  have hn0 : 0 ≤ (n : ℝ) / 4 := by positivity
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<n))
  calc
    _ = ((n : ℝ)/4) * ((1/2:ℝ) * (c/(Real.log n)^2)) := by ring
    _ ≤ ((middleInterval n).card : ℝ) * ((1/2:ℝ) * oddPrimeProduct n) := by
      refine mul_le_mul hsize (mul_le_mul_of_nonneg_left h (by norm_num)) ?_ (Nat.cast_nonneg _)
      positivity
    _ ≤ _ := volume_ge_product hn he hz

/-- The cube-root sieve volume controls the normalized rectangle count. -/
theorem rectangle_volume :
    (let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3)
     let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime
     let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n *
       ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ))
     let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊
     ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ n ≥ T, Even n →
       (n : ℝ)+1 ≤ C*(Real.log ((n : ℝ)+2))^2*V n (Z₁ n)) := by
  dsimp only
  obtain ⟨c, hc, h⟩ := sieveVolume_lower
  refine ⟨2/c, by positivity, 64, ?_⟩
  intro n hn he
  let z := ⌊(n : ℝ)^(1/3:ℝ)⌋₊
  change (n : ℝ)+1 ≤ (2/c)*(Real.log ((n : ℝ)+2))^2*sieveVolume n z
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by
    exact_mod_cast (by omega : 1 < n))
  have hz : z ≤ n := by
    have hp : (n : ℝ)^(1/3:ℝ) ≤ n := by
      calc
        _ ≤ (n : ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hnOne (by norm_num)
        _ = _ := Real.rpow_one _
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (n : ℝ)^(1/3:ℝ))).trans hp
  have hraw := h n z hn he hz
  have hpos : 0 ≤ sieveVolume n z := (by
    positivity : 0 ≤ c*(n : ℝ)/(Real.log (n : ℝ))^2).trans hraw
  have hmain := (div_le_iff₀ (pow_pos hlog 2)).mp hraw
  have hlogLe : Real.log (n : ℝ) ≤ Real.log ((n : ℝ)+2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hsq := pow_le_pow_left₀ hlog.le hlogLe 2
  calc
    _ ≤ 2*(n : ℝ) := by linarith
    _ = (2/c)*(c*(n : ℝ)) := by field_simp
    _ ≤ (2/c)*(sieveVolume n z*(Real.log (n : ℝ))^2) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ ≤ (2/c)*(sieveVolume n z*(Real.log ((n : ℝ)+2))^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hpos) (by positivity)
    _ = _ := by ring

end FareyFactorRectangleVolume

theorem Conjectures.Cuts.Task8379c30a1ad82004c3790414 : (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, Even x7 → (↑x7 : ℝ) + (1 : ℝ) ≤ x5 * Real.log ((↑x7 : ℝ) + (2 : ℝ)) ^ (2 : ℕ) * x3 x7 (x4 x7)) := by
  exact FareyFactorRectangleVolume.rectangle_volume
