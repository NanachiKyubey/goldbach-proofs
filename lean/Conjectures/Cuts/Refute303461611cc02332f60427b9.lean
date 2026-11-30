import Mathlib
import Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieve

namespace Refute303461611cc02332f60427b9Aux

open Finset Filter
open Conjectures.QuadraticPrimes.SwitchedCofactorSmallSieveAux
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open OAI.Problem337

private theorem finite_upper_one (N y z : ℕ) (hz : 1 ≤ z) :
    (((range N).filter fun t => (wheel y).Coprime (4 * t ^ 2 + 1)).card : ℝ) ≤
      (N : ℝ) / GoldbachSelberg.denominator 2 (wheel y) z + (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 := by
  let s := sieve N 1 0 y
  have hP := wheel_sq y
  have hf := wheel_factors y
  have hrem (d : ℕ) [NeZero d] (hd : d ∣ wheel y) :
      |s.rem d| ≤ goldbachSieveRootCount 2 d := by
    have sub := Nat.primeFactors_mono hd hP.ne_zero
    rw [hf] at sub
    have H := affine_discrepancy N 1 0 d (hP.squarefree_of_dvd hd)
      (fun q hq => (mem_split (sub hq)).2.2) (Nat.coprime_one_left d)
    dsimp only [s, sieve]
    rw [PrimePairSieve.imageSieve_rem, card_range, goldbachSieveDensity_apply]
    convert H using 2 <;> ring
  have hh := SelbergOptimal.siftedSum_le_log_error s hz (by
    intro a ha b hb
    letI : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
    letI : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
    letI : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
    have ha' : a ∣ wheel y := Nat.dvd_of_mem_divisors ha
    have hb' : b ∣ wheel y := Nat.dvd_of_mem_divisors hb
    apply (hrem _ (Nat.lcm_dvd ha' hb')).trans
    exact_mod_cast (goldbachSieveRootCount_lcm_le 2 a b).trans (Nat.mul_le_mul
      (goldbachSieveRootCount_le_two_pow 2 a (hP.squarefree_of_dvd ha'))
      (goldbachSieveRootCount_le_two_pow 2 b (hP.squarefree_of_dvd hb'))))
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator 2 (wheel y) z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro d _
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  rw [hnorm] at hh
  dsimp only [s, sieve] at hh
  rw [PrimePairSieve.imageSieve_siftedSum] at hh
  have hval : (fun t : ℕ => value 1 0 t) = (fun t : ℕ => 4 * t ^ 2 + 1) := by
    funext t
    simp [value]
  simpa only [PrimePairSieve.imageSieve, card_range, hval] using hh

private theorem quad_prime_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      (((range n).filter fun k => Nat.Prime (4 * k ^ 2 + 1)).card : ℝ) ≤
        C * (n : ℝ) / Real.log (n : ℝ) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 CentralSelberg.scales
  have logEv := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  obtain ⟨L, hL⟩ := eventually_atTop.1 logEv
  let A : ℝ := eulerConstant
  have hA : 0 < A := eulerConstant_pos
  refine ⟨96 * A + 18, by positivity, max 4 (max M L), le_max_left _ _, ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hMn : M ≤ n := (le_max_left M L).trans ((le_max_right 4 _).trans hn)
  have hLn : L ≤ n := (le_max_right M L).trans ((le_max_right 4 _).trans hn)
  have hlog : 1 ≤ Real.log (n : ℝ) := hL n hLn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  obtain ⟨y, hy, hny, herr⟩ := hM n hMn
  let z := y ^ 8
  let E : ℝ := (z : ℝ) ^ 2 * (1 + Real.log (z : ℝ)) ^ 4
  have hz : 1 ≤ z := Nat.one_le_pow _ _ (by omega : 0 < y)
  have hE : 0 ≤ E := by
    have : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast hz)
    dsimp [E]
    positivity
  have hEy_nonneg : 0 ≤ E + (y : ℝ) := by positivity
  have hEy2 : (E + (y : ℝ)) * (Real.log (n : ℝ)) ^ 2 ≤ 18 * (n : ℝ) := by
    have hle : E + (y : ℝ) ≤ E + 2 * (y : ℝ) := by linarith [show (0 : ℝ) ≤ (y : ℝ) by positivity]
    have hcast : E + 2 * (y : ℝ) =
        (((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log (y ^ 8 : ℕ)) ^ 4 + 2 * (y : ℝ)) := by
      dsimp [E, z]
    rw [← hcast] at herr
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans herr
  have hEy : (E + (y : ℝ)) * Real.log (n : ℝ) ≤ 18 * (n : ℝ) := by
    have hsq : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
      rw [sq]
      exact le_mul_of_one_le_right hlog_pos.le hlog
    exact (mul_le_mul_of_nonneg_left hsq hEy_nonneg).trans hEy2
  let D := GoldbachSelberg.denominator 2 (wheel y) z
  have hD : 0 < D := GoldbachSelberg.denominator_pos 2 _ (dvd_refl _) (wheel_sq y) hz
  have hret := split_retained 2 y (dvd_refl _) hy
  have heul : (2 / 3 : ℝ) * Real.log ((y : ℝ) + 1) ≤ A * splitMass 2 y := euler_lower y
  have hDA : (2 / 3 : ℝ) * Real.log ((y : ℝ) + 1) ≤ A * (2 * D) :=
    heul.trans (mul_le_mul_of_nonneg_left hret hA.le)
  have hnD : Real.log (n : ℝ) ≤ (96 * A) * D := by
    dsimp only [D, z] at hDA ⊢
    linarith only [hDA, hny]
  have hmain : ((n : ℝ) / D) * Real.log (n : ℝ) ≤ (96 * A) * (n : ℝ) := by
    have H := mul_le_mul_of_nonneg_left hnD (show 0 ≤ (n : ℝ) / D by positivity)
    convert H using 1
    field_simp
  have hsub : ((range n).filter fun k => Nat.Prime (4 * k ^ 2 + 1)) ⊆
      range y ∪ ((range n).filter fun k => (wheel y).Coprime (4 * k ^ 2 + 1)) := by
    intro k hk
    obtain ⟨hkn, hkp⟩ := mem_filter.mp hk
    by_cases hky : k < y
    · exact mem_union_left _ (mem_range.mpr hky)
    · refine mem_union_right _ (mem_filter.mpr ⟨hkn, ?_⟩)
      unfold wheel
      rw [Nat.coprime_prod_left_iff]
      intro q hq
      have hqp := (mem_split hq).1
      have hqy := (mem_split hq).2.1
      apply hqp.coprime_iff_not_dvd.mpr
      intro hdvd
      have heq := (Nat.prime_dvd_prime_iff_eq hqp hkp).mp hdvd
      have hkge : y ≤ k := Nat.le_of_not_lt hky
      nlinarith
  have hcard_nat : ((range n).filter fun k => Nat.Prime (4 * k ^ 2 + 1)).card ≤
      y + ((range n).filter fun k => (wheel y).Coprime (4 * k ^ 2 + 1)).card := by
    calc ((range n).filter fun k => Nat.Prime (4 * k ^ 2 + 1)).card
        ≤ (range y ∪ ((range n).filter fun k => (wheel y).Coprime (4 * k ^ 2 + 1))).card :=
          card_le_card hsub
      _ ≤ (range y).card + ((range n).filter fun k => (wheel y).Coprime (4 * k ^ 2 + 1)).card :=
          card_union_le _ _
      _ = y + _ := by rw [card_range]
  have hcard : (((range n).filter fun k => Nat.Prime (4 * k ^ 2 + 1)).card : ℝ) ≤
      (y : ℝ) + ((n : ℝ) / D + E) := by
    have h1 : (((range n).filter fun k => Nat.Prime (4 * k ^ 2 + 1)).card : ℝ) ≤
        (y : ℝ) + (((range n).filter fun k => (wheel y).Coprime (4 * k ^ 2 + 1)).card : ℝ) := by
      exact_mod_cast hcard_nat
    have h2 := finite_upper_one n y z hz
    linarith only [h1, h2]
  have hmul : (((range n).filter fun k => Nat.Prime (4 * k ^ 2 + 1)).card : ℝ) * Real.log (n : ℝ) ≤
      (96 * A + 18) * (n : ℝ) := by
    have h3 := mul_le_mul_of_nonneg_right hcard hlog_pos.le
    nlinarith only [h3, hmain, hEy]
  exact (le_div_iff₀ hlog_pos).mpr hmul

private theorem centralBinom_le_dyadic (n : ℕ) (hn : 4 ≤ n) :
    Nat.centralBinom n ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        (2 * n) ^ (Finset.filter Nat.Prime (Finset.Ioc n (2 * n))).card := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  have n_large : 2 < n := by omega
  let f : ℕ → ℕ := fun x => x ^ (Nat.centralBinom n).factorization x
  have hsplit : Finset.range (2 * n + 1) =
      Finset.range (2 * n / 3 + 1) ∪ Finset.Ioc (2 * n / 3) (2 * n) := by
    ext x
    simp only [mem_union, mem_range, mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range (2 * n / 3 + 1)) (Finset.Ioc (2 * n / 3) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_range] at hx1
    rw [mem_Ioc] at hx2
    omega
  have hprod_all : Nat.centralBinom n =
      (∏ x ∈ Finset.range (2 * n / 3 + 1), f x) * (∏ x ∈ Finset.Ioc (2 * n / 3) (2 * n), f x) := by
    rw [← Finset.prod_union hdisj, ← hsplit]
    exact n.prod_pow_factorization_centralBinom.symm
  have hleft : ∏ x ∈ Finset.range (2 * n / 3 + 1), f x ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    let S := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
    have hS : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h
      dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
    rw [← hS, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply Nat.mul_le_mul
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega)
      have hcardIcc : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc]
        omega
      rw [Finset.prod_const]
      refine Nat.pow_le_pow_right n2_pos ((Finset.card_le_card fun x hx => ?_).trans hcardIcc.le)
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(mem_filter.mp h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := mem_filter.mp hp
        refine (Nat.pow_le_pow_right (mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (mem_filter.mp hp).2.one_lt.le
  have hright : ∏ x ∈ Finset.Ioc (2 * n / 3) (2 * n), f x ≤
      (2 * n) ^ (Finset.filter Nat.Prime (Finset.Ioc n (2 * n))).card := by
    have hsub_eq : ∏ x ∈ Finset.filter Nat.Prime (Finset.Ioc n (2 * n)), f x =
        ∏ x ∈ Finset.Ioc (2 * n / 3) (2 * n), f x := by
      refine Finset.prod_subset (fun x hx => ?_) (fun x hx hnx => ?_)
      · obtain ⟨hIoc, _⟩ := mem_filter.mp hx
        obtain ⟨h1, h2⟩ := mem_Ioc.mp hIoc
        exact mem_Ioc.mpr ⟨by omega, h2⟩
      · dsimp only [f]
        by_cases hxp : Nat.Prime x
        · have hxn : x ≤ n := by
            by_contra hgt
            apply hnx
            exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, (mem_Ioc.mp hx).2⟩, hxp⟩
          have h2x : 2 * n < 3 * x := by
            have := (mem_Ioc.mp hx).1
            omega
          rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hxn h2x, pow_zero]
        · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hxp, pow_zero]
    rw [← hsub_eq]
    calc ∏ x ∈ Finset.filter Nat.Prime (Finset.Ioc n (2 * n)), f x
        ≤ ∏ _x ∈ Finset.filter Nat.Prime (Finset.Ioc n (2 * n)), (2 * n) := by
          refine Finset.prod_le_prod' fun p hp => ?_
          obtain ⟨hIoc, hpP⟩ := mem_filter.mp hp
          obtain ⟨hnp, hp2n⟩ := mem_Ioc.mp hIoc
          have hsqrt : 2 * n < p ^ 2 := by nlinarith
          have hfac : (Nat.centralBinom n).factorization p ≤ 1 :=
            Nat.factorization_choose_le_one (by simpa [sq] using hsqrt)
          calc p ^ (Nat.centralBinom n).factorization p
              ≤ p ^ 1 := Nat.pow_le_pow_right hpP.one_lt.le hfac
            _ = p := pow_one p
            _ ≤ 2 * n := hp2n
      _ = (2 * n) ^ (Finset.filter Nat.Prime (Finset.Ioc n (2 * n))).card := Finset.prod_const _
  rw [hprod_all]
  exact Nat.mul_le_mul hleft hright

private theorem dyadic_prime_lower :
    ∃ N₁ : ℕ, 4 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      (n : ℝ) / (8 * Real.log (n : ℝ)) ≤
        ((Finset.filter Nat.Prime (Finset.Ioc n (2 * n))).card : ℝ) := by
  have hlo : (fun x : ℝ => Real.log (2 * x)) =o[atTop] (fun x : ℝ => x ^ (1 / 4 : ℝ)) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
    have h2 : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have h3 := h1.comp_tendsto h2
    have h4 : (fun x : ℝ => (2 * x) ^ (1 / 4 : ℝ)) =O[atTop] (fun x : ℝ => x ^ (1 / 4 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (1 / 4 : ℝ)) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          Real.norm_of_nonneg (Real.rpow_nonneg hx _),
          Real.mul_rpow (by norm_num) hx]
    exact h3.trans_isBigO h4
  have hbound1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (hlo.bound (show (0 : ℝ) < 1 by norm_num))
  have hpow : ∀ᶠ n : ℕ in atTop, (2 * (n : ℝ)) ^ (3 / 4 : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
    have hq : Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (hq.eventually_ge_atTop (20 : ℝ)), eventually_ge_atTop 4] with n hn20 hn4
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hmul : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hrpow : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hn0]
      norm_num
    have h34 : (2 * (n : ℝ)) ^ (3 / 4 : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hn0.le]
      exact mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hn0.le _)
    have h20 : 20 * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn20 (Real.rpow_nonneg hn0.le (3 / 4 : ℝ))
      linarith [hrpow]
    linarith
  have hloglin : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
      (show (0 : ℝ) < 1 / 10 by norm_num)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1, eventually_ge_atTop 4] with n hn hn4
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Real.norm_of_nonneg (Real.log_nonneg hn1), Real.rpow_one,
        Real.norm_of_nonneg (by positivity)] at hn
    exact hn
  have hev : ∀ᶠ n : ℕ in atTop,
      4 ≤ n ∧ Real.log (2 * (n : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧
      (2 * (n : ℝ)) ^ (3 / 4 : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) ∧
      Real.log (n : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 4, hbound1, hpow, hloglin] with n hn4 h1 h2 h3
    refine ⟨hn4, ?_, h2, h3⟩
    have hn1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    rw [Real.norm_of_nonneg (Real.log_nonneg hn1),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul] at h1
    exact h1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hev
  refine ⟨max 4 N₁, le_max_left _ _, ?_⟩
  intro n hn
  obtain ⟨hn4, hlog2n_le, hpow_le, hlogn_le⟩ := hN₁ n ((le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h2n0 : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog2n_pos : 0 < Real.log (2 * (n : ℝ)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 * n by omega))
  have hcb_lo : (4 : ℕ) ^ n < n * Nat.centralBinom n := Nat.four_pow_lt_mul_centralBinom n hn4
  have hcb_hi := centralBinom_le_dyadic n hn4
  have hnat_ineq : (4 : ℕ) ^ n ≤
      n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        (2 * n) ^ (Finset.filter Nat.Prime (Finset.Ioc n (2 * n))).card) :=
    hcb_lo.le.trans (Nat.mul_le_mul_left n hcb_hi)
  have hreal_ineq : ((4 : ℝ) ^ n) ≤
      (n : ℝ) * (((2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3)) *
        (2 * (n : ℝ)) ^ (Finset.filter Nat.Prime (Finset.Ioc n (2 * n))).card) := by
    exact_mod_cast hnat_ineq
  have hlog_ineq := Real.log_le_log (by positivity) hreal_ineq
  have hLHS : Real.log ((4 : ℝ) ^ n) = (n : ℝ) * Real.log 4 := by
    rw [Real.log_pow]
  have hRHS : Real.log ((n : ℝ) * (((2 * (n : ℝ)) ^ Nat.sqrt (2 * n) * (4 : ℝ) ^ (2 * n / 3)) *
        (2 * (n : ℝ)) ^ (Finset.filter Nat.Prime (Finset.Ioc n (2 * n))).card)) =
      Real.log (n : ℝ) + (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) +
        ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 +
        ((Finset.filter Nat.Prime (Finset.Ioc n (2 * n))).card : ℝ) * Real.log (2 * (n : ℝ)) := by
    rw [Real.log_mul hn0.ne' (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  rw [hLHS, hRHS] at hlog_ineq
  have hdiv3 : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    have hnat3 : 3 * (2 * n / 3) ≤ 2 * n := Nat.mul_div_le (2 * n) 3
    have h3 : (3 : ℝ) * ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hnat3
    linarith
  have hlog4_ge : (138 / 100 : ℝ) ≤ Real.log 4 := by
    have h2 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h2, Real.log_pow]
    linarith [Real.log_two_gt_d9]
  have hsqrt_le : (Nat.sqrt (2 * n) : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt ((2 * n : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
    simpa [Nat.cast_mul] using h1
  have hsqrt_mul : (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
    have hstep1 : (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * (n : ℝ)) ≤
        (2 * (n : ℝ)) ^ (1 / 2 : ℝ) * (2 * (n : ℝ)) ^ (1 / 4 : ℝ) := by
      have h14 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hn0.le (by linarith) (by norm_num)
      exact mul_le_mul hsqrt_le (hlog2n_le.trans h14) hlog2n_pos.le (Real.rpow_nonneg h2n0.le _)
    have hstep2 : (2 * (n : ℝ)) ^ (1 / 2 : ℝ) * (2 * (n : ℝ)) ^ (1 / 4 : ℝ) =
        (2 * (n : ℝ)) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add h2n0]
      norm_num
    linarith
  have hmain : (1 / 4 : ℝ) * (n : ℝ) ≤
      ((Finset.filter Nat.Prime (Finset.Ioc n (2 * n))).card : ℝ) * Real.log (2 * (n : ℝ)) := by
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h1 : ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 ≤ (2 * (n : ℝ) / 3) * Real.log 4 :=
      mul_le_mul_of_nonneg_right hdiv3 hlog4_pos.le
    nlinarith
  have hlog2n_le_two : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    have hle : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      nlinarith
    have h1 := Real.log_le_log h2n0 hle
    rw [Real.log_pow] at h1
    simpa using h1
  have hcard_mul : (1 / 4 : ℝ) * (n : ℝ) ≤
      ((Finset.filter Nat.Prime (Finset.Ioc n (2 * n))).card : ℝ) * (2 * Real.log (n : ℝ)) :=
    hmain.trans (mul_le_mul_of_nonneg_left hlog2n_le_two (Nat.cast_nonneg _))
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.log (n : ℝ))]
  linarith

end Refute303461611cc02332f60427b9Aux

theorem Conjectures.Cuts.Refute303461611cc02332f60427b9 : ¬ (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), (1000 : ℕ) < x3 → ∃ (x5 : ℕ), x3 < x5 ∧ x1 * (↑(Finset.filter Nat.Prime (Finset.Ioc x5 ((2 : ℕ) * x5))).card * ↑{x6 ∈ Finset.range ((2 : ℕ) * x5) | x6 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x5}.card) ≤ ∑ x6 ∈ Finset.Ioc x5 ((2 : ℕ) * x5) with Nat.Prime x6, ∑ x7 ∈ Finset.range ((2 : ℕ) * x5) with x7 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x5, if x7 ^ (2 : ℕ) + (1 : ℕ) = x6 then ↑x6 else (0 : ℝ)) := by
  intro hstmt
  obtain ⟨C, hC, N₀, hN₀4, hquad⟩ := Refute303461611cc02332f60427b9Aux.quad_prime_upper
  obtain ⟨N₁, hN₁4, hdyad⟩ := Refute303461611cc02332f60427b9Aux.dyadic_prime_lower
  let x1 : ℝ := 64 * C + 1
  have hx1 : (0 : ℝ) < x1 := by dsimp [x1]; positivity
  let x3 : ℕ := max 1001 (max N₁ ((N₀ + 2) ^ 2))
  have hx3 : 1000 < x3 := by
    have : 1001 ≤ x3 := le_max_left _ _
    omega
  obtain ⟨x5, hx5_gt, hineq⟩ := hstmt x1 hx1 x3 hx3
  have hx5_1001 : 1001 < x5 := lt_of_le_of_lt (le_max_left _ _) hx5_gt
  have hx5_N1 : N₁ ≤ x5 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx5_gt.le
  have hx5_N0sq : (N₀ + 2) ^ 2 ≤ x5 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx5_gt.le
  let P := Finset.filter Nat.Prime (Finset.Ioc x5 (2 * x5))
  let S := (Finset.range (2 * x5)).filter (fun x6 => x6 ^ 2 + 1 < 2 * x5)
  let M := Nat.sqrt (2 * x5)
  have hM_ge : N₀ + 2 ≤ M := by
    rw [Nat.le_sqrt]
    nlinarith
  have hM_pos : 4 ≤ M := by omega
  have hS_ge_M : M ≤ S.card := by
    have hsub : Finset.range M ⊆ S := by
      intro k hk
      rw [Finset.mem_range] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · have : M * M ≤ 2 * x5 := Nat.sqrt_le (2 * x5)
        nlinarith
      · have hMsq : M * M ≤ 2 * x5 := Nat.sqrt_le (2 * x5)
        nlinarith
    calc M = (Finset.range M).card := (Finset.card_range M).symm
      _ ≤ S.card := Finset.card_le_card hsub
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have : 0 < S.card := by omega
    exact_mod_cast this
  have hx5_pos : (0 : ℝ) < (x5 : ℝ) := by exact_mod_cast (show 0 < x5 by omega)
  have hlogx5_pos : 0 < Real.log (x5 : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x5 by omega))
  have hlogM_pos : 0 < Real.log ((M + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < M + 1 by omega))
  have hRHS_bound :
      (∑ x6 ∈ P, ∑ x7 ∈ S, if x7 ^ 2 + 1 = x6 then (x6 : ℝ) else (0 : ℝ)) ≤
        (2 * (x5 : ℝ)) * (((Finset.range (M + 1)).filter (fun k => Nat.Prime (4 * k ^ 2 + 1))).card : ℝ) := by
    rw [Finset.sum_comm]
    let T := S.filter (fun x7 => Nat.Prime (x7 ^ 2 + 1) ∧ x5 < x7 ^ 2 + 1)
    have hterm : ∀ x7 ∈ S,
        (∑ x6 ∈ P, if x7 ^ 2 + 1 = x6 then (x6 : ℝ) else (0 : ℝ)) ≤
          if x7 ∈ T then (2 * (x5 : ℝ)) else 0 := by
      intro x7 hx7
      have hinner : (∑ x6 ∈ P, if x7 ^ 2 + 1 = x6 then (x6 : ℝ) else (0 : ℝ)) =
          if x7 ^ 2 + 1 ∈ P then ((x7 ^ 2 + 1 : ℕ) : ℝ) else 0 := by
        rw [Finset.sum_ite_eq]
      rw [hinner]
      by_cases hmem : x7 ^ 2 + 1 ∈ P
      · have hmem' := Finset.mem_filter.mp hmem
        have hIoc := Finset.mem_Ioc.mp hmem'.1
        have hx7T : x7 ∈ T := Finset.mem_filter.mpr ⟨hx7, hmem'.2, hIoc.1⟩
        rw [if_pos hmem, if_pos hx7T]
        exact_mod_cast hIoc.2
      · rw [if_neg hmem]
        split_ifs <;> positivity
    have hsum1 : (∑ x7 ∈ S, ∑ x6 ∈ P, if x7 ^ 2 + 1 = x6 then (x6 : ℝ) else (0 : ℝ)) ≤
        (2 * (x5 : ℝ)) * (T.card : ℝ) := by
      calc (∑ x7 ∈ S, ∑ x6 ∈ P, if x7 ^ 2 + 1 = x6 then (x6 : ℝ) else (0 : ℝ))
          ≤ ∑ x7 ∈ S, if x7 ∈ T then (2 * (x5 : ℝ)) else 0 := Finset.sum_le_sum hterm
        _ = (T.card : ℝ) * (2 * (x5 : ℝ)) := by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                Finset.sum_const, nsmul_eq_mul]
        _ = (2 * (x5 : ℝ)) * (T.card : ℝ) := mul_comm _ _
    have hTcard : T.card ≤ ((Finset.range (M + 1)).filter (fun k => Nat.Prime (4 * k ^ 2 + 1))).card := by
      refine Finset.card_le_card_of_injOn (fun x7 => x7 / 2) ?_ ?_
      · intro x7 hx7
        obtain ⟨hx7S, hpr, hgt⟩ := Finset.mem_filter.mp hx7
        have hlt2x : x7 ^ 2 + 1 < 2 * x5 := (Finset.mem_filter.mp hx7S).2
        have heven : Even x7 := by
          rcases Nat.even_or_odd x7 with he | ⟨k, rfl⟩
          · exact he
          · exfalso
            have hdvd : 2 ∣ (2 * k + 1) ^ 2 + 1 := ⟨2 * k ^ 2 + 2 * k + 1, by ring⟩
            have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp hdvd
            omega
        obtain ⟨k, hk⟩ := heven
        have hdiv : x7 / 2 = k := by omega
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        dsimp only
        rw [hdiv]
        refine ⟨?_, ?_⟩
        · have hMsucc : 2 * x5 < (M + 1) * (M + 1) := Nat.lt_succ_sqrt (2 * x5)
          nlinarith
        · have h4 : 4 * k ^ 2 + 1 = x7 ^ 2 + 1 := by subst hk; ring
          rwa [h4]
      · intro a ha b hb hab
        obtain ⟨_, hpra, hgta⟩ := Finset.mem_filter.mp ha
        obtain ⟨_, hprb, hgtb⟩ := Finset.mem_filter.mp hb
        have hevena : Even a := by
          rcases Nat.even_or_odd a with he | ⟨k, rfl⟩
          · exact he
          · exfalso
            have hdvd : 2 ∣ (2 * k + 1) ^ 2 + 1 := ⟨2 * k ^ 2 + 2 * k + 1, by ring⟩
            have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpra).mp hdvd
            omega
        have hevenb : Even b := by
          rcases Nat.even_or_odd b with he | ⟨k, rfl⟩
          · exact he
          · exfalso
            have hdvd : 2 ∣ (2 * k + 1) ^ 2 + 1 := ⟨2 * k ^ 2 + 2 * k + 1, by ring⟩
            have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprb).mp hdvd
            omega
        obtain ⟨ka, hka⟩ := hevena
        obtain ⟨kb, hkb⟩ := hevenb
        change a / 2 = b / 2 at hab
        omega
    have hTcardR : (T.card : ℝ) ≤
        (((Finset.range (M + 1)).filter (fun k => Nat.Prime (4 * k ^ 2 + 1))).card : ℝ) := by
      exact_mod_cast hTcard
    exact hsum1.trans (mul_le_mul_of_nonneg_left hTcardR (by positivity))
  have hqM := hquad (M + 1) (by omega)
  have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 * (S.card : ℝ) := by
    have : M + 1 ≤ 2 * S.card := by omega
    exact_mod_cast this
  have hlogx5_le : Real.log (x5 : ℝ) ≤ 2 * Real.log ((M + 1 : ℕ) : ℝ) := by
    have hx5_lt : (x5 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : 2 * x5 < (M + 1) * (M + 1) := Nat.lt_succ_sqrt (2 * x5)
      have h2 : x5 ≤ (M + 1) ^ 2 := by nlinarith
      exact_mod_cast h2
    have h1 := Real.log_le_log hx5_pos hx5_lt
    rw [Real.log_pow] at h1
    simpa using h1
  have hRHS_final :
      (∑ x6 ∈ P, ∑ x7 ∈ S, if x7 ^ 2 + 1 = x6 then (x6 : ℝ) else (0 : ℝ)) ≤
        (8 * C) * (x5 : ℝ) * (S.card : ℝ) / Real.log (x5 : ℝ) := by
    have hstep1 : (((Finset.range (M + 1)).filter (fun k => Nat.Prime (4 * k ^ 2 + 1))).card : ℝ) ≤
        (4 * C) * (S.card : ℝ) / Real.log (x5 : ℝ) := by
      have hdiv_le : ((M + 1 : ℕ) : ℝ) / Real.log ((M + 1 : ℕ) : ℝ) ≤
          (4 * (S.card : ℝ)) / Real.log (x5 : ℝ) := by
        rw [div_le_div_iff₀ hlogM_pos hlogx5_pos]
        nlinarith [hM1_le, hlogx5_le]
      calc (((Finset.range (M + 1)).filter (fun k => Nat.Prime (4 * k ^ 2 + 1))).card : ℝ)
          ≤ C * ((M + 1 : ℕ) : ℝ) / Real.log ((M + 1 : ℕ) : ℝ) := hqM
        _ = C * (((M + 1 : ℕ) : ℝ) / Real.log ((M + 1 : ℕ) : ℝ)) := by ring
        _ ≤ C * ((4 * (S.card : ℝ)) / Real.log (x5 : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv_le hC.le
        _ = (4 * C) * (S.card : ℝ) / Real.log (x5 : ℝ) := by ring
    calc (∑ x6 ∈ P, ∑ x7 ∈ S, if x7 ^ 2 + 1 = x6 then (x6 : ℝ) else (0 : ℝ))
        ≤ (2 * (x5 : ℝ)) * (((Finset.range (M + 1)).filter (fun k => Nat.Prime (4 * k ^ 2 + 1))).card : ℝ) :=
          hRHS_bound
      _ ≤ (2 * (x5 : ℝ)) * ((4 * C) * (S.card : ℝ) / Real.log (x5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep1 (by positivity)
      _ = (8 * C) * (x5 : ℝ) * (S.card : ℝ) / Real.log (x5 : ℝ) := by ring
  have hLHS_lower :
      (x1 / 8) * (x5 : ℝ) * (S.card : ℝ) / Real.log (x5 : ℝ) ≤
        x1 * ((P.card : ℝ) * (S.card : ℝ)) := by
    have hP_lo : (x5 : ℝ) / (8 * Real.log (x5 : ℝ)) ≤ (P.card : ℝ) := hdyad x5 hx5_N1
    have h1 := mul_le_mul_of_nonneg_right hP_lo hS_pos.le
    have h2 := mul_le_mul_of_nonneg_left h1 hx1.le
    calc (x1 / 8) * (x5 : ℝ) * (S.card : ℝ) / Real.log (x5 : ℝ)
        = x1 * ((x5 : ℝ) / (8 * Real.log (x5 : ℝ)) * (S.card : ℝ)) := by ring
      _ ≤ x1 * ((P.card : ℝ) * (S.card : ℝ)) := h2
  have hstrict : (8 * C) * (x5 : ℝ) * (S.card : ℝ) / Real.log (x5 : ℝ) <
      (x1 / 8) * (x5 : ℝ) * (S.card : ℝ) / Real.log (x5 : ℝ) := by
    have hcoeff : 8 * C < x1 / 8 := by dsimp [x1]; linarith
    have hpos : 0 < (x5 : ℝ) * (S.card : ℝ) / Real.log (x5 : ℝ) := by positivity
    have h := mul_lt_mul_of_pos_right hcoeff hpos
    simpa only [mul_div_assoc, mul_assoc] using h
  have hineq' : x1 * ((P.card : ℝ) * (S.card : ℝ)) ≤
      ∑ x6 ∈ P, ∑ x7 ∈ S, if x7 ^ 2 + 1 = x6 then (x6 : ℝ) else (0 : ℝ) := hineq
  linarith
