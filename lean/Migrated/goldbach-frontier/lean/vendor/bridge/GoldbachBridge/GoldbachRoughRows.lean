import GoldbachBridge.RankSevenCrossingMass

namespace GoldbachBridge.RoughReflection

open Finset
open scoped Classical

/-- All prime factors of a summand are at least the target to the power 1/K.
The inequality is written in logarithms to preserve endpoints. -/
def roughAtTarget (Y : ℕ) (K : ℝ) (m : ℕ) : Prop :=
  ∀ p ∈ m.primeFactors, Real.log Y ≤ K*Real.log p

/-- Central decompositions of Y for which both integers have only large prime
factors. Each row is identified by its first, ordered summand. -/
noncomputable def centralDoubleRoughRows (Y : ℕ) (K : ℝ) : Finset ℕ :=
  (central Y).filter fun m => roughAtTarget Y K m ∧ roughAtTarget Y K (Y-m)

theorem goldbachCentralScale_nonneg (Y : ℕ) : 0 ≤ goldbachCentralScale Y := by
  have ht : 0 ≤ twinPrimeProduct := by linarith [twin_prime_product_bounds.2.1]
  have hM : 0 ≤ oddPrimeMultiplier Y := zero_le_one.trans (one_le_oddPrimeMultiplier Y)
  unfold goldbachCentralScale
  split_ifs <;> positivity

theorem central_log_le_twice {Y m : ℕ} (hy : 12 ≤ Y) (hm : m ∈ central Y) :
    Real.log Y ≤ 2*Real.log m := by
  have hthird : Y ≤ 3*m := (mem_filter.mp hm).2.1
  have hm3 : 3 ≤ m := by omega
  have hsq : Y ≤ m^2 := hthird.trans (by simpa [pow_two] using Nat.mul_le_mul_right m hm3)
  have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < Y) : (0:ℝ) < Y)
    (by exact_mod_cast hsq : (Y:ℝ) ≤ (m:ℝ)^2)
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

theorem central_prime_rough {Y m : ℕ} {K : ℝ} (hY : 12 ≤ Y) (hK : 2 ≤ K)
    (hm : m ∈ central Y) (hp : m.Prime) : roughAtTarget Y K m := by
  intro q hq
  rw [hp.primeFactors, mem_singleton] at hq
  rw [hq]
  exact (central_log_le_twice hY hm).trans
    (mul_le_mul_of_nonneg_right hK (Real.log_natCast_nonneg _))

/-- Comparison with the actual central Goldbach scale, preserving the local
multiplier from the prime divisors of Y on both sides. -/
theorem target_multiplier_le_central_scale {Y : ℕ} (hY : 12 ≤ Y) (he : Even Y) :
    oddPrimeMultiplier Y * (Y:ℝ) ≤ 4*goldbachCentralScale Y*(Real.log Y)^2 := by
  have hset : Icc ((Y+2)/3) (2*Y/3) ⊆ central Y := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    simp only [central, mem_filter, mem_range]
    omega
  have hcard := card_le_card hset
  rw [Nat.card_Icc] at hcard
  have hc : (Y:ℝ) ≤ 4*((central Y).card:ℝ) := by
    exact_mod_cast (show Y ≤ 4*(central Y).card by omega)
  have hL := Real.log_pos (show (1:ℝ) < Y by exact_mod_cast (show 1 < Y by omega))
  obtain ⟨_,ht,_⟩ := twin_prime_product_bounds
  have hM : 0 ≤ oddPrimeMultiplier Y := zero_le_one.trans (one_le_oddPrimeMultiplier Y)
  rw [goldbachCentralScale, if_pos he]
  field_simp
  have h := mul_le_mul_of_nonneg_left hc hM
  have hpos := mul_nonneg hM (Nat.cast_nonneg (central Y).card : (0:ℝ) ≤ _)
  nlinarith only [h, mul_nonneg (by linarith : 0 ≤ 2*twinPrimeProduct-1) hpos]

theorem twelve_le_of_log_large {Y : ℕ} {K : ℝ} (hK : 32 ≤ K) (hL : 4*K ≤ Real.log Y) :
    12 ≤ Y := by
  have hY : 0 < Y := by
    by_contra! h
    have hz : Y=0 := by omega
    simp [hz] at hL
    linarith
  exact_mod_cast (show (12:ℝ) ≤ Y by
    linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hY : (0:ℝ) < Y)])

/-- An integer sifting endpoint strictly below the allowed prime factors. Its
32nd power can be absorbed at the binary-prime scale, uniformly in K. -/
theorem double_rough_sifting_cutoff {Y : ℕ} {K : ℝ} (hK : 32 ≤ K)
    (hL : 4*K ≤ Real.log Y) :
    ∃ y : ℕ, 3 ≤ y ∧ Real.log Y ≤ 4*K*Real.log y ∧ 2*K*Real.log y ≤ Real.log Y ∧
      (y:ℝ)^32*(Real.log Y)^2 ≤ 16*Y := by
  let L := Real.log Y
  have hKp : 0 < K := by linarith
  have hLp : 0 < L := by dsimp [L]; linarith
  let a := L/(2*K)
  have ha : 2 ≤ a := (le_div_iff₀ (by positivity : 0 < 2*K)).mpr (by dsimp [L]; linarith)
  let y := ⌊Real.exp a⌋₊
  have hy : 3 ≤ y := (Nat.le_floor_iff (Real.exp_pos a).le).mpr
    (by norm_num; linarith [Real.add_one_le_exp a])
  have hyp : (0:ℝ) < y := Nat.cast_pos.mpr (by omega)
  have hleft : Real.log y ≤ a := (Real.log_le_iff_le_exp hyp).mpr (Nat.floor_le (Real.exp_pos _).le)
  have hright : a ≤ Real.log 2 + Real.log y := by
    rw [← Real.log_mul (by norm_num) hyp.ne']
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have hl : Real.exp a < (y:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [show (3:ℝ) ≤ y by exact_mod_cast hy]
  have ha₂ : a ≤ 2*Real.log y := by linarith [Real.log_two_lt_d9]
  have haid : (2*K)*a = L := by dsimp [a]; field_simp
  have hlo := mul_le_mul_of_nonneg_left ha₂ (by positivity : 0 ≤ 2*K)
  have hhi := mul_le_mul_of_nonneg_left hleft (by positivity : 0 ≤ 2*K)
  rw [haid] at hlo hhi
  have h32 : 32*Real.log y ≤ L/2 := by
    linarith [mul_le_mul_of_nonneg_right hK (Real.log_natCast_nonneg y)]
  have hp : (y:ℝ)^32 ≤ Real.exp (L/2) := by
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    exact h32
  have hle : (L/4)^2 ≤ (Real.exp (L/4))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith [Real.add_one_le_exp (L/4)]
  have hhalf : (Real.exp (L/4))^2 = Real.exp (L/2) := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  rw [hhalf] at hle
  have hLsq : L^2 ≤ 16*Real.exp (L/2) := by linarith
  have hY : 0 < Y := by have := twelve_le_of_log_large hK hL; omega
  refine ⟨y,hy,by linarith,hhi,?_⟩
  calc (y:ℝ)^32*L^2 ≤ Real.exp (L/2)*(16*Real.exp (L/2)) :=
         mul_le_mul hp hLsq (sq_nonneg _) (Real.exp_pos _).le
       _ = 16*Real.exp L := by rw [← mul_left_comm, ← Real.exp_add]; ring_nf
       _ = _ := by rw [show Real.exp L = Y from Real.exp_log (Nat.cast_pos.mpr hY)]

end GoldbachBridge.RoughReflection
