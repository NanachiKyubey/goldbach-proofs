import GoldbachBridge.TwoResidueEnergy
import GoldbachBridge.GoldbachRoughRows

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

def doubleRoughConstant (K : ℝ) : ℝ := 4*(288*K^2+16)

/-- Every central double-rough row avoids the two target residues when the
sieve endpoint is strictly below the minimum size of its prime factors. -/
private theorem double_rough_subset {Y y : ℕ} {K : ℝ} (hy : 12 ≤ Y)
    (hK : 0 < K) (hcut : 2*K*Real.log y ≤ Real.log Y) :
    centralDoubleRoughRows Y K ⊆ twoResidueSurvivors Y Y (sievingOddPrimes y) := by
  intro m hm
  obtain ⟨hcentral,h₁,h₂⟩ := mem_filter.mp hm
  have hlo : Y ≤ 3*m := (mem_filter.mp hcentral).2.1
  have hhi : 3*m ≤ 2*Y := (mem_filter.mp hcentral).2.2
  have hmY : m ≤ Y := (central_reflect Y m hcentral).1
  have hL := Real.log_pos (show (1:ℝ) < Y by exact_mod_cast (show 1 < Y by omega))
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  intro p hp
  have hpr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hpy := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
  have hlogp := Real.log_le_log (Nat.cast_pos.mpr hpr.pos : (0:ℝ) < p)
    (Nat.cast_le.mpr hpy : (p:ℝ) ≤ y)
  have small : K*Real.log p < Real.log Y := by
    linarith only [hcut,hL,mul_le_mul_of_nonneg_left hlogp hK.le]
  have avoid {n : ℕ} (hr : roughAtTarget Y K n) (hn : n ≠ 0) : ¬ p ∣ n := by
    intro hd
    exact (small.not_ge (hr p (Nat.mem_primeFactors.mpr ⟨hpr,hd,hn⟩)))
  refine ⟨fun h => avoid h₁ (by omega) (Nat.dvd_of_mod_eq_zero h),?_⟩
  intro h
  exact avoid h₂ (by omega) ((Nat.modEq_iff_dvd' hmY).mp h)

/-- Uniform upper bound at a prescribed even target for *all* its central
double-rough decompositions. The scale includes the target's own Euler factors. -/
theorem central_double_rough_rows_bound {Y : ℕ} {K : ℝ}
    (hK : 32 ≤ K) (hL : 4*K ≤ Real.log Y) (he : Even Y) :
    ((centralDoubleRoughRows Y K).card : ℝ) ≤ doubleRoughConstant K * goldbachCentralScale Y := by
  obtain ⟨y,hy,hlo,hhi,herr⟩ := double_rough_sifting_cutoff hK hL
  have hY := twelve_le_of_log_large hK hL
  have hKp : 0 < K := by linarith
  have hlog : 0 < Real.log (Y:ℝ) := by linarith
  have hly : 0 < Real.log (y:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  let M := oddPrimeMultiplier Y
  have hM : 1 ≤ M := one_le_oddPrimeMultiplier Y
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hcount := (Nat.cast_le (α := ℝ)).mpr (card_le_card (double_rough_subset hY hKp hhi))
  have hsieve := two_residue_interval_bound Y Y y (by omega) hy
  have hmain : 18*M*Y/(Real.log y)^2 ≤ 288*K^2*(M*Y)/(Real.log Y)^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hly) (sq_pos_of_pos hlog)).mpr
    have hs := pow_le_pow_left₀ hlog.le hlo 2
    nlinarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 18*M*Y)]
  have err : (y:ℝ)^32 ≤ 16*(M*Y)/(Real.log Y)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
    exact herr.trans (by linarith only [mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg Y : (0:ℝ) ≤ Y)])
  have htarget : M*Y/(Real.log Y)^2 ≤ 4*goldbachCentralScale Y :=
    (div_le_iff₀ (sq_pos_of_pos hlog)).mpr (target_multiplier_le_central_scale hY he)
  calc _ ≤ ((twoResidueSurvivors Y Y (sievingOddPrimes y)).card:ℝ) := hcount
       _ ≤ 18*M*Y/(Real.log y)^2 + (y:ℝ)^32 := hsieve
       _ ≤ 288*K^2*(M*Y)/(Real.log Y)^2 + 16*(M*Y)/(Real.log Y)^2 := add_le_add hmain err
       _ = (288*K^2+16)*(M*Y/(Real.log Y)^2) := by ring
       _ ≤ (288*K^2+16)*(4*goldbachCentralScale Y) :=
         mul_le_mul_of_nonneg_left htarget (by positivity)
       _ = _ := by unfold doubleRoughConstant; ring

/-- Upper bound for the actual number of ordered prime pairs in the central
third, at every even target with log Y at least 128. -/
theorem central_goldbach_count_uniform_upper {Y : ℕ} (hL : 128 ≤ Real.log Y) (he : Even Y) :
    reflectedSum Y primeIndicator primeIndicator ≤ 1179712 * goldbachCentralScale Y := by
  have hK : (32:ℝ) ≤ 32 := le_rfl
  have hL' : 4*(32:ℝ) ≤ Real.log Y := by linarith
  have hY := twelve_le_of_log_large hK hL'
  let P := (central Y).filter fun m : ℕ => m.Prime ∧ (Y-m).Prime
  have heq : reflectedSum Y primeIndicator primeIndicator = P.card := by
    calc _ = ∑ m ∈ central Y, if m.Prime ∧ (Y-m).Prime then (1:ℝ) else 0 := by
           apply sum_congr rfl
           intro m _
           by_cases hm : m.Prime <;> by_cases hp : (Y-m).Prime <;> simp [primeIndicator,hm,hp]
         _ = _ := by rw [← sum_filter]; simp [P]
  have sub : P ⊆ centralDoubleRoughRows Y 32 := by
    intro m hm
    obtain ⟨hc,hp,hq⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hc, central_prime_rough hY (by norm_num) hc hp,
      central_prime_rough hY (by norm_num) (central_reflect Y m hc).2 hq⟩
  rw [heq]
  have bound := (Nat.cast_le.mpr (card_le_card sub)).trans (central_double_rough_rows_bound hK hL' he)
  norm_num [doubleRoughConstant] at bound
  exact bound

end GoldbachBridge.RoughReflection
