import Mathlib
import Conjectures.TwinPrimes.WindowBridge
import Conjectures.TwinPrimes.DivisorBridge
import Conjectures.TwinPrimes.EnergyBridgeV2
import Conjectures.Cuts.Taske724d7d203de1af512de02c5

-- Adapted from the verified full-interval reverse Chen proof
-- Conjectures.Cuts.Taske724d7d203de1af512de02c5 (Apache-2.0) to the short window (X, 51X/50).

namespace Conjectures.Cuts.Task4e595b01f8da47d089ce9482_aux

open scoped BigOperators
open Classical
open Filter
open GoldbachRoughFifth
open OAI.LargePrimeGaps
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple

/-! ### Short-window geometry and definitions -/

def winU (X : ℕ) : ℕ := (51 * X - 1) / 50

noncomputable def winH (X : ℕ) : ℝ := ((winU X : ℕ) : ℝ) - (X : ℝ)

noncomputable def winZ (X : ℕ) : ℕ := Taske724d7d203de1af512de02c5_z (winU X)

noncomputable def winRoot (X : ℕ) : ℕ := Taske724d7d203de1af512de02c5_root (winU X)

noncomputable def winLevel (X : ℕ) : ℕ := Taske724d7d203de1af512de02c5_level (winU X)

noncomputable def winW (X : ℕ) : ℕ := Taske724d7d203de1af512de02c5_w (winU X)

noncomputable def winRough (X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (winU X)).filter fun n =>
    (n + 2).Prime ∧ ∀ p ∈ n.primeFactors, winZ X ≤ p

noncomputable def winGood (X : ℕ) : Finset ℕ :=
  (winRough X).filter fun n =>
    n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q

noncomputable def winShifted (X p : ℕ) : Finset ℕ :=
  (winRough X).filter fun n => p ∣ n

noncomputable def winTripleRaw (X : ℕ) : Finset ℕ :=
  (Finset.Ioc X (winU X)).filter fun n =>
    ∃ p1 p2 p3 : ℕ, p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
      winZ X ≤ p1 ∧ p1 ≤ winRoot X ∧ winRoot X < p2 ∧ p2 ≤ p3 ∧ n = p1 * p2 * p3

noncomputable def winTriple (X : ℕ) : Finset ℕ :=
  (winTripleRaw X).filter fun n => (n + 2).Prime

lemma winU_ge (X : ℕ) (hX : 1 ≤ X) : X ≤ winU X := by
  unfold winU
  omega

lemma winU_mul_lt (X : ℕ) (hX : 1 ≤ X) : 50 * winU X < 51 * X := by
  unfold winU
  omega

lemma winU_mul_ge (X : ℕ) (hX : 1 ≤ X) : 51 * X ≤ 50 * winU X + 50 := by
  unfold winU
  omega

lemma le_winU_iff {X n : ℕ} (hX : 1 ≤ X) : n ≤ winU X ↔ 50 * n < 51 * X := by
  unfold winU
  omega

lemma winU_le_two_mul (X : ℕ) (hX : 1 ≤ X) : winU X ≤ 2 * X := by
  have := winU_mul_lt X hX
  omega

lemma winU_div_two_le (X : ℕ) (hX : 1 ≤ X) : winU X / 2 ≤ X := by
  have := winU_mul_lt X hX
  omega

lemma tendsto_winU : Tendsto winU atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop 1] with X hX
  exact winU_ge X hX

lemma winH_nonneg (X : ℕ) (hX : 1 ≤ X) : 0 ≤ winH X := by
  unfold winH
  have : (X : ℝ) ≤ (winU X : ℝ) := Nat.cast_le.mpr (winU_ge X hX)
  linarith

lemma winH_ge_X_div_51 (X : ℕ) (hX : 3000 ≤ X) : (X : ℝ) / 51 ≤ winH X := by
  unfold winH
  have h := winU_mul_ge X (by omega)
  have hR : 51 * (X : ℝ) ≤ 50 * (winU X : ℝ) + 50 := by exact_mod_cast h
  have hXR : (3000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  linarith

lemma winH_ge_U_div_52 (X : ℕ) (hX : 3000 ≤ X) : (winU X : ℝ) / 52 ≤ winH X := by
  unfold winH
  have h1 : 50 * (winU X : ℝ) < 51 * (X : ℝ) := by exact_mod_cast winU_mul_lt X (by omega)
  have h2 : 51 * (X : ℝ) ≤ 50 * (winU X : ℝ) + 50 := by exact_mod_cast winU_mul_ge X (by omega)
  have hXR : (3000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  linarith

lemma winH_le_U (X : ℕ) : winH X ≤ (winU X : ℝ) := by
  unfold winH
  have : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  linarith

lemma winH_pos (X : ℕ) (hX : 3000 ≤ X) : 0 < winH X := by
  have h := winH_ge_X_div_51 X hX
  have hXR : (3000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  linarith

lemma win_half_U_le_X (X : ℕ) (hX : 1 ≤ X) : (winU X : ℝ) / 2 ≤ (X : ℝ) := by
  have h1 : 50 * (winU X : ℝ) < 51 * (X : ℝ) := by exact_mod_cast winU_mul_lt X hX
  linarith

lemma mem_target_window_of_Ioc {X n : ℕ} (hX : 1 ≤ X) (hn : n ∈ Finset.Ioc X (winU X)) :
    n ∈ (Finset.range (2 * X + 1)).filter (fun n => X < n ∧ 50 * n < 51 * X) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
  have h50 : 50 * n < 51 * X := (le_winU_iff hX).mp hhi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlo, h50⟩

/-! ### Section 1: Lower sieve bound `win_A1_lower` on `(X, winU X]` -/

noncomputable def winA1L (X : ℕ) : ℕ := X + 2
noncomputable def winA1U (X : ℕ) : ℕ := winU X + 2

noncomputable def winA1Sieve (X : ℕ) : BoundingSieve where
  support := ((Finset.Ioc (winA1L X) (winA1U X)).filter Nat.Prime).image (fun p => p - 2)
  prodPrimes := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winZ X)
  prodPrimes_squarefree := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_squarefree _
  weights := fun n => Real.log ((n + 2 : ℕ) : ℝ)
  weights_nonneg := fun n => Real.log_natCast_nonneg _
  totalMass := ((winA1U X : ℕ) : ℝ) - ((winA1L X : ℕ) : ℝ)
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime := by
    intro q hq _
    rw [progressionDensity_prime hq]
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
    exact div_pos one_pos (by linarith)
  nu_lt_one_of_prime := by
    intro q hq hdiv
    have hmem : q ∈ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddPrimes (winZ X) := by
      rw [← Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_factors]
      exact Nat.mem_primeFactors.mpr ⟨hq, hdiv,
        (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_squarefree _).ne_zero⟩
    have h3 : 3 ≤ q := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_mem_oddPrimes hmem).2.1
    rw [progressionDensity_prime hq]
    have h2 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h3
    exact (div_lt_one (by linarith)).mpr (by linarith)

lemma winA1_totalMass (X : ℕ) : (winA1Sieve X).totalMass = winH X := by
  change ((winU X + 2 : ℕ) : ℝ) - ((X + 2 : ℕ) : ℝ) = ((winU X : ℕ) : ℝ) - (X : ℝ)
  push_cast
  ring

lemma winA1_shift_injOn (X : ℕ) :
    Set.InjOn (fun p : ℕ => p - 2)
      (↑((Finset.Ioc (winA1L X) (winA1U X)).filter Nat.Prime) : Set ℕ) := by
  intro p hp q hq heq
  have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
  have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2.two_le
  dsimp only at heq
  omega

lemma winA1_multSum {X : ℕ} (hX : 12 ≤ X) (d : ℕ) :
    (winA1Sieve X).multSum d = bvAPMass bvPrimeWeight (winA1L X) (winA1U X) d 2 := by
  classical
  change (∑ n ∈ ((Finset.Ioc (winA1L X) (winA1U X)).filter Nat.Prime).image (fun p => p - 2),
      if d ∣ n then Real.log ((n + 2 : ℕ) : ℝ) else 0) = _
  rw [Finset.sum_image (winA1_shift_injOn X)]
  unfold bvAPMass bvPrimeWeight
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp2 : 2 ≤ p := by
    have := (Finset.mem_Ioc.mp hp).1
    unfold winA1L at this
    omega
  have hiff := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_shifted_divisibility_iff (d := d) hp2
  rw [Nat.sub_add_cancel hp2]
  by_cases hprime : p.Prime <;> by_cases hmod : p % d = 2 % d
  · simp [hprime, hmod, hiff.mpr hmod]
  · simp [hprime, hmod, show ¬ d ∣ p - 2 from fun h => hmod (hiff.mp h)]
  · simp [hprime, hmod]
  · simp [hprime, hmod]

lemma winA1_rem {X : ℕ} (hX : 12 ≤ X) (d : ℕ) :
    (winA1Sieve X).rem d =
      bvAPMass bvPrimeWeight (winA1L X) (winA1U X) d 2 -
        (((winA1U X : ℕ) : ℝ) - ((winA1L X : ℕ) : ℝ)) / (d.totient : ℝ) := by
  rw [BoundingSieve.rem, winA1_multSum hX d]
  change bvAPMass bvPrimeWeight (winA1L X) (winA1U X) d 2 -
      ((d.totient : ℝ))⁻¹ * (((winA1U X : ℕ) : ℝ) - ((winA1L X : ℕ) : ℝ)) = _
  rw [inv_mul_eq_div]

lemma winA1_dist (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (∑ d ∈ (Finset.Icc 1 (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_D (winU X))).filter
          (fun d => d ∣ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winZ X)),
        |(winA1Sieve X).rem d|) ≤
        C * ((winU X + 2 : ℕ) : ℝ) * (Real.log ((winU X + 2 : ℕ) : ℝ)) ^ (-A) := by
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf (999 / 2000) A (by norm_num) hA
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hBV)
  have hpp_ev := tendsto_winU.eventually (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_pp_cost A hA)
  have hD_ev := tendsto_winU.eventually Taske724d7d203de1af512de02c5_chen_A1_lower_aux_D_le_rpow
  refine ⟨2 * M * 2 ^ A + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3 * T + 20), hpp_ev, hD_ev] with X hX hcost hDlev
  let U := winU X
  let N := U + 2
  let l := winA1L X
  let u := winA1U X
  let P := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winZ X)
  let D := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_D U
  let G := (Finset.Icc 1 D).filter (fun d => d ∣ P)
  let b := fun (y d : ℕ) =>
    |bvAPMass ArithmeticFunction.vonMangoldt 0 y d 2 - (y : ℝ) / d.totient|
  have hcop : (2 : ℕ).Coprime P :=
    Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_coprime_two (winZ X)
  have hXU : X ≤ U := winU_ge X (by omega)
  have hU2X : U ≤ 2 * X := winU_le_two_mul X (by omega)
  have hUdiv : U / 2 ≤ X := winU_div_two_le X (by omega)
  have hlu : l ≤ u := by dsimp [l, u, winA1L, winA1U]; omega
  have huN : u ≤ N := le_rfl
  have hNpos : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlNp := Real.log_pos hNpos
  have hl_ge_half : Taske724d7d203de1af512de02c5_chen_A1_lower_aux_l U ≤ l := by
    dsimp [l, winA1L, Taske724d7d203de1af512de02c5_chen_A1_lower_aux_l]
    omega
  have hDl : (D : ℝ) ≤ (l : ℝ) ^ (999 / 2000 : ℝ) :=
    hDlev.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hl_ge_half) (by norm_num))
  have hDu : (D : ℝ) ≤ (u : ℝ) ^ (999 / 2000 : ℝ) :=
    hDl.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlu) (by norm_num))
  have hend (y : ℕ) (hyT : T ≤ y) (h4y : 4 ≤ y) (hNy : N ≤ 4 * y) (hyN : y ≤ N)
      (hDy : (D : ℝ) ≤ (y : ℝ) ^ (999 / 2000 : ℝ)) :
      (∑ d ∈ G, b y d) ≤ M * (N : ℝ) * (2 ^ A * (Real.log (N : ℝ)) ^ (-A)) := by
    apply (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_prefix_bound hcop hDy).trans
    apply (hT y hyT).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hyN) hM.le)
      (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_log_compare h4y hNy (by omega) A hA)
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ y))) _)
      (by positivity)
  have hl := hend l (by dsimp [l, winA1L]; omega) (by dsimp [l, winA1L]; omega)
    (by dsimp [l, N, winA1L]; omega) (by dsimp [l, N, winA1L]; omega) hDl
  have hu := hend u (by dsimp [u, winA1U]; omega) (by dsimp [u, winA1U]; omega)
    (by dsimp [u, N, winA1U]; omega) huN hDu
  have hpp : ((G.card : ℝ) * (Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ))) ≤
      (1 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
    apply le_trans _ (hcost D hDu)
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (Chebyshev.theta_le_psi _))
    exact_mod_cast ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by simp [Nat.card_Icc] : (Finset.Icc 1 D).card = D) : G.card ≤ D)
  have hs := Finset.sum_le_sum (s := G) (fun d _ => bvAPMass_prime_error_from_prefix hlu huN d 2
    (fun y => (y : ℝ) / d.totient))
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← sub_div] at hs
  have hrem : (∑ d ∈ G, |(winA1Sieve X).rem d|) ≤
      ∑ d ∈ G, |bvAPMass bvPrimeWeight l u d 2 - ((u : ℝ) - l) / d.totient| := by
    refine Finset.sum_le_sum fun d _ => ?_
    rw [winA1_rem (by omega : 12 ≤ X) d]
  refine hrem.trans (hs.trans ((add_le_add (add_le_add hu hl) hpp).trans_eq ?_))
  rw [Real.rpow_neg hlNp.le]
  ring

lemma winA1_sifted_le_card {X : ℕ} (hX : 12 ≤ X) :
    (winA1Sieve X).siftedSum ≤
      ((winRough X).card : ℝ) * Real.log ((winU X + 2 : ℕ) : ℝ) := by
  classical
  let P := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winZ X)
  let T := ((Finset.Ioc (winA1L X) (winA1U X)).filter Nat.Prime).image (fun p => p - 2)
  have hsum : (winA1Sieve X).siftedSum =
      ∑ n ∈ T.filter (fun n => Nat.Coprime P n), Real.log ((n + 2 : ℕ) : ℝ) := by
    change (∑ n ∈ T, if Nat.Coprime P n then Real.log ((n + 2 : ℕ) : ℝ) else 0) = _
    rw [Finset.sum_filter]
  have hsub : T.filter (fun n => Nat.Coprime P n) ⊆ winRough X := by
    intro n hn
    obtain ⟨hmem, hcop⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    have hI := Finset.mem_Ioc.mp hpI
    have hp2 : 2 ≤ p := hpP.two_le
    have hpl : winA1L X < p := hI.1
    have hpu : p ≤ winA1U X := hI.2
    rw [winRough, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · dsimp [winA1L] at hpl; omega
    · dsimp [winA1U] at hpu; omega
    · have : p - 2 + 2 = p := by omega
      rw [this]; exact hpP
    · intro q hq
      have hq' := Nat.mem_primeFactors.mp hq
      by_contra hlt
      have hqlt : q < winZ X := by omega
      have hp3 : 3 ≤ p := by dsimp [winA1L] at hpl; omega
      have hpodd : Odd p := hpP.odd_of_ne_two (by omega)
      have hqne2 : q ≠ 2 := by
        intro hq2
        have hd2 : 2 ∣ p - 2 := hq2 ▸ hq'.2.1
        have hmod0 : (p - 2) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd2
        have hmod1 : p % 2 = 1 := Nat.odd_iff.mp hpodd
        omega
      have hq3 : 3 ≤ q := by have := hq'.1.two_le; omega
      have hmemq : q ∈ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddPrimes (winZ X) := by
        rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddPrimes, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hq3, by omega⟩, hq'.1⟩
      have hdvdP : q ∣ P := by
        rw [← Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_factors] at hmemq
        exact Nat.dvd_of_mem_primeFactors hmemq
      have hd : q ∣ Nat.gcd P (p - 2) := Nat.dvd_gcd hdvdP hq'.2.1
      rw [hcop] at hd
      have := Nat.le_of_dvd zero_lt_one hd
      omega
  rw [hsum]
  calc
    _ ≤ ∑ _ ∈ T.filter (fun n => Nat.Coprime P n), Real.log ((winU X + 2 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hmem, _⟩ := Finset.mem_filter.mp hn
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
      have hI := Finset.mem_Ioc.mp hpI
      rw [Nat.sub_add_cancel hpP.two_le]
      exact Real.log_le_log (by exact_mod_cast hpP.pos) (by
        have : p ≤ winA1U X := hI.2
        dsimp [winA1U] at this
        exact_mod_cast this)
    _ = ((T.filter (fun n => Nat.Coprime P n)).card : ℝ) * Real.log ((winU X + 2 : ℕ) : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card hsub)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ winU X + 2)))

theorem win_A1_lower :
    ∀ᶠ X : ℕ in atTop,
      (1 - Taske724d7d203de1af512de02c5_slack) * Taske724d7d203de1af512de02c5_a1 *
        winH X * Taske724d7d203de1af512de02c5_V (winZ X) / Real.log (winU X : ℝ) ≤
      ((winRough X).card : ℝ) := by
  have hslack : 0 < Taske724d7d203de1af512de02c5_slack := by
    unfold Taske724d7d203de1af512de02c5_slack; norm_num
  have ha1 : 0 < Taske724d7d203de1af512de02c5_a1 := by
    unfold Taske724d7d203de1af512de02c5_a1
    have h1 : 0 < Real.log (3 - 8 * Taske724d7d203de1af512de02c5_slack) :=
      Real.log_pos (by unfold Taske724d7d203de1af512de02c5_slack; norm_num)
    have h2 : 0 < 4 - 8 * Taske724d7d203de1af512de02c5_slack := by
      unfold Taske724d7d203de1af512de02c5_slack; norm_num
    positivity
  obtain ⟨K, hK, hlocal⟩ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_local
  obtain ⟨c, hc, hVlower⟩ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_lower
  let ρ := Taske724d7d203de1af512de02c5_a1 * Taske724d7d203de1af512de02c5_slack / 4
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨D₀, hdens⟩ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_density K hK ρ hρ
  obtain ⟨C, hC, hdist⟩ := winA1_dist 3 (by norm_num)
  have hlog2 : ∀ᶠ X : ℕ in atTop,
      Real.log 2 ≤ (Taske724d7d203de1af512de02c5_slack / 4) * Real.log (winU X : ℝ) := by
    have h := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp tendsto_winU)).eventually_ge_atTop
        (4 * Real.log 2 / Taske724d7d203de1af512de02c5_slack)
    filter_upwards [h] with X hX
    have h1 : 4 * Real.log 2 ≤ Real.log (winU X : ℝ) * Taske724d7d203de1af512de02c5_slack :=
      (div_le_iff₀ hslack).mp hX
    linarith
  have hpow : ∀ᶠ X : ℕ in atTop,
      (Real.log (winU X : ℝ)) ^ (-2 : ℝ) ≤ ρ * c / (104 * C) := by
    have hlog : Tendsto (fun X : ℕ => Real.log (winU X : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_winU)
    have h2 : Tendsto (fun X : ℕ => (Real.log (winU X : ℝ)) ^ (2 : ℕ)) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hlog
    filter_upwards [h2.eventually_ge_atTop (104 * C / (ρ * c)), eventually_ge_atTop 2]
      with X hX hX2
    have hU2 : 2 ≤ winU X := le_trans hX2 (winU_ge X (by omega))
    have hlogU : 0 < Real.log (winU X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < winU X))
    rw [Real.rpow_neg hlogU.le, Real.rpow_two]
    have hρc : 0 < ρ * c := by positivity
    have h104C : 0 < 104 * C := by positivity
    have hb : 0 < (Real.log (winU X : ℝ)) ^ 2 := by positivity
    have h1 : 104 * C ≤ ρ * c * (Real.log (winU X : ℝ)) ^ 2 := by
      have h1' := (div_le_iff₀ hρc).mp hX
      linarith [mul_comm (Real.log (winU X : ℝ) ^ 2) (ρ * c)]
    have h2 : 104 * C / (Real.log (winU X : ℝ)) ^ 2 ≤ ρ * c := (div_le_iff₀ hb).mpr h1
    rw [div_eq_mul_inv] at h2
    refine (le_div_iff₀ h104C).mpr ?_
    linarith
  have herr : ∀ᶠ X : ℕ in atTop,
      C * ((winU X + 2 : ℕ) : ℝ) * (Real.log ((winU X + 2 : ℕ) : ℝ)) ^ (-3 : ℝ) ≤
        ρ * winH X * Taske724d7d203de1af512de02c5_V (winZ X) := by
    filter_upwards [hpow, eventually_ge_atTop 3000] with X hp hX3000
    let U := winU X
    have hU1000 : 1000 ≤ U := le_trans (by omega) (winU_ge X (by omega))
    have hz3 : 3 ≤ winZ X :=
      (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds hU1000).1
    have hzU : ((winZ X : ℕ) : ℝ) ≤ (U : ℝ) := by
      unfold winZ Taske724d7d203de1af512de02c5_z
      have h := Nat.ceil_le.mpr (by
        calc (U : ℝ) ^ (1 / 8 : ℝ) ≤ (U : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ U)) (by norm_num)
          _ = (U : ℝ) := Real.rpow_one U)
      exact_mod_cast h
    have hlogU : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
    have hlogzU : Real.log ((winZ X : ℕ) : ℝ) ≤ Real.log (U : ℝ) :=
      Real.log_le_log (by positivity) hzU
    have hV : c / Real.log (U : ℝ) ≤ Taske724d7d203de1af512de02c5_V (winZ X) := by
      have hlogzpos : 0 < Real.log ((winZ X : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < winZ X))
      exact (div_le_div_of_nonneg_left hc.le hlogzpos hlogzU).trans (hVlower (winZ X) hz3)
    have hkey : 104 * C * (Real.log (U : ℝ)) ^ (-3 : ℝ) ≤ ρ * c / Real.log (U : ℝ) := by
      have hp' : (Real.log (U : ℝ)) ^ (-2 : ℝ) * (104 * C) ≤ ρ * c :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < 104 * C)).mp hp
      calc
        104 * C * (Real.log (U : ℝ)) ^ (-3 : ℝ)
            = 104 * C * ((Real.log (U : ℝ)) ^ (-2 : ℝ) * (Real.log (U : ℝ)) ^ (-1 : ℝ)) := by
              rw [← Real.rpow_add hlogU]; norm_num
        _ = ((Real.log (U : ℝ)) ^ (-2 : ℝ) * (104 * C)) * (Real.log (U : ℝ)) ^ (-1 : ℝ) := by ring
        _ ≤ ρ * c * (Real.log (U : ℝ)) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right hp' (Real.rpow_nonneg hlogU.le _)
        _ = ρ * c / Real.log (U : ℝ) := by rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    have hL : C * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-3 : ℝ) ≤
        2 * C * (U : ℝ) * (Real.log (U : ℝ)) ^ (-3 : ℝ) := by
      have h1 : ((U + 2 : ℕ) : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast (by omega : U + 2 ≤ 2 * U)
      have h2 : Real.log (U : ℝ) ≤ Real.log ((U + 2 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : U ≤ U + 2))
      have h3 : (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-3 : ℝ) ≤ (Real.log (U : ℝ)) ^ (-3 : ℝ) :=
        Taske724d7d203de1af512de02c5_chen_A1_lower_aux_rpow_neg_three_le hlogU h2
      calc
        C * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-3 : ℝ)
            ≤ C * (2 * (U : ℝ)) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-3 : ℝ) := by gcongr
        _ ≤ C * (2 * (U : ℝ)) * (Real.log (U : ℝ)) ^ (-3 : ℝ) := by gcongr
        _ = 2 * C * (U : ℝ) * (Real.log (U : ℝ)) ^ (-3 : ℝ) := by ring
    have hH : (U : ℝ) / 52 ≤ winH X := winH_ge_U_div_52 X hX3000
    calc
      C * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-3 : ℝ)
          ≤ 2 * C * (U : ℝ) * (Real.log (U : ℝ)) ^ (-3 : ℝ) := hL
      _ = (104 * C * (Real.log (U : ℝ)) ^ (-3 : ℝ)) * ((U : ℝ) / 52) := by ring
      _ ≤ (ρ * c / Real.log (U : ℝ)) * winH X :=
          mul_le_mul hkey hH (by positivity) (by positivity)
      _ = (ρ * winH X) * (c / Real.log (U : ℝ)) := by ring
      _ ≤ (ρ * winH X) * Taske724d7d203de1af512de02c5_V (winZ X) :=
          mul_le_mul_of_nonneg_left hV (mul_nonneg hρ.le (winH_nonneg X (by omega)))
      _ = ρ * winH X * Taske724d7d203de1af512de02c5_V (winZ X) := by ring
  filter_upwards [hdist, herr, hlog2, eventually_ge_atTop (max (D₀ ^ 8) (max D₀ 3000))]
    with X hdist_X herr_X hlog2_X hX
  let U := winU X
  have hXU : X ≤ U := winU_ge X (by omega)
  have hU8 : D₀ ^ 8 ≤ U := le_trans (le_max_left _ _) (hX.trans hXU)
  have h1000 : 1000 ≤ U := by omega
  let S := winA1Sieve X
  let P := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winZ X)
  let D := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_D U
  let zc := ⌈((D : ℕ) : ℝ) ^ (1 / Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0)⌉₊
  have hz3 : 3 ≤ winZ X := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds h1000).1
  have hzle : winZ X ≤ zc := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_D_cutoff h1000
  have hzc2 : 2 ≤ zc := le_trans (by omega) hzle
  have hP0 : P ≠ 0 := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_squarefree _).ne_zero
  have hDfac : ∀ p ∈ P.primeFactors, p < D := fun p hp =>
    Taske724d7d203de1af512de02c5_chen_A1_lower_aux_D_gt_factors h1000 hp
  have hD0' : D₀ ≤ D := by
    have hz8 : (D₀ : ℝ) ≤ (U : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 : (D₀ : ℝ) ^ (8 : ℕ) ≤ (U : ℝ) := by exact_mod_cast hU8
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      have h3 : ((D₀ : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = (D₀ : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one]
      rw [h3] at h2
      exact h2
    have hzD : D₀ ≤ winZ X := by
      unfold winZ Taske724d7d203de1af512de02c5_z
      exact_mod_cast hz8.trans (Nat.le_ceil _)
    exact hzD.trans (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_le_D h1000)
  have hCert := lowerRosserWeight_certificate
    (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_squarefree _) hP0 hDfac
  have hFin := mainSum_sub_lowerErrSum_le_siftedSum (S := S) D (lowerRosserWeight P D) hCert
    (lowerRosserWeight_hasLowerLevelSupport P D)
  have hLocS : HasDimensionOneLocalProductBound S K := hlocal U
  have hMain : S.mainSum (lowerRosserWeight P D) =
      lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S zc) := by
    have h1 : S.mainSum (lowerRosserWeight P D) =
        lowerRosserSetDensitySum S.nu D S.prodPrimes.primeFactors :=
      mainSum_lowerRosserWeight_eq_setDensitySum S D
    have h2 : suzukiSupportedBelow S zc = S.prodPrimes.primeFactors :=
      Taske724d7d203de1af512de02c5_chen_A1_lower_aux_supportedBelow (x := U) hzle
    rw [h1, h2]
  have hDens : (Taske724d7d203de1af512de02c5_a1 - ρ) *
      Taske724d7d203de1af512de02c5_V (winZ X) ≤
      lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S zc) := by
    have h0 := hdens D hD0' S hLocS hzc2
    dsimp only at h0
    have hVprod : suzukiVProduct S ((zc : ℕ) : ℝ) = Taske724d7d203de1af512de02c5_V (winZ X) :=
      Taske724d7d203de1af512de02c5_chen_A1_lower_aux_VProduct (x := U) hzle
    rw [show ⌈((D : ℕ) : ℝ) ^ (1 / Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0)⌉₊ = zc from rfl,
      hVprod, Taske724d7d203de1af512de02c5_chen_A1_lower_aux_lowerFactor_eq] at h0
    exact h0
  have hErr : lowerErrSum S D (lowerRosserWeight P D) ≤
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ P), |S.rem d| := by
    have hSub : P.divisors.filter (fun d => d < D) ⊆
        (Finset.Icc 1 D).filter (fun d => d ∣ P) := by
      intro d hd
      obtain ⟨hDiv, hLt⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hDiv, hLt.le⟩,
          Nat.dvd_of_mem_divisors hDiv⟩
    calc
      _ ≤ ∑ d ∈ P.divisors.filter (fun d => d < D), |S.rem d| :=
        Finset.sum_le_sum fun d _ =>
          mul_le_of_le_one_left (abs_nonneg _) (abs_lowerRosserWeight_le_one P D d)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => abs_nonneg _)
  have hHnn : 0 ≤ winH X := winH_nonneg X (by omega)
  have hKey : winH X * ((Taske724d7d203de1af512de02c5_a1 - ρ) *
        Taske724d7d203de1af512de02c5_V (winZ X)) -
      C * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-3 : ℝ) ≤ S.siftedSum := by
    have h1 : winH X * ((Taske724d7d203de1af512de02c5_a1 - ρ) *
        Taske724d7d203de1af512de02c5_V (winZ X)) ≤
        S.totalMass * S.mainSum (lowerRosserWeight P D) := by
      rw [winA1_totalMass, hMain]
      exact mul_le_mul_of_nonneg_left hDens hHnn
    have h2 : lowerErrSum S D (lowerRosserWeight P D) ≤
        C * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-3 : ℝ) :=
      hErr.trans hdist_X
    linarith [hFin]
  have hSift := winA1_sifted_le_card (by omega : 12 ≤ X)
  have hVpos : 0 < Taske724d7d203de1af512de02c5_V (winZ X) :=
    Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_pos hz3
  have hC' : Taske724d7d203de1af512de02c5_a1 * (1 - Taske724d7d203de1af512de02c5_slack / 2) *
      winH X * Taske724d7d203de1af512de02c5_V (winZ X) ≤
      ((winRough X).card : ℝ) * Real.log ((U + 2 : ℕ) : ℝ) := by
    have hId : winH X * ((Taske724d7d203de1af512de02c5_a1 - ρ) *
          Taske724d7d203de1af512de02c5_V (winZ X)) -
        ρ * winH X * Taske724d7d203de1af512de02c5_V (winZ X) =
        Taske724d7d203de1af512de02c5_a1 * (1 - Taske724d7d203de1af512de02c5_slack / 2) *
          winH X * Taske724d7d203de1af512de02c5_V (winZ X) := by
      dsimp [ρ]; ring
    linarith [hKey.trans hSift, herr_X, hId]
  have hKnn : 0 ≤ Taske724d7d203de1af512de02c5_a1 * winH X *
      Taske724d7d203de1af512de02c5_V (winZ X) :=
    mul_nonneg (mul_nonneg ha1.le hHnn) hVpos.le
  have hE : (1 - Taske724d7d203de1af512de02c5_slack) * Taske724d7d203de1af512de02c5_a1 *
      winH X * Taske724d7d203de1af512de02c5_V (winZ X) *
      (1 + Taske724d7d203de1af512de02c5_slack / 4) ≤
      Taske724d7d203de1af512de02c5_a1 * (1 - Taske724d7d203de1af512de02c5_slack / 2) *
        winH X * Taske724d7d203de1af512de02c5_V (winZ X) := by
    have h1 : (1 - Taske724d7d203de1af512de02c5_slack) *
        (1 + Taske724d7d203de1af512de02c5_slack / 4) ≤
        1 - Taske724d7d203de1af512de02c5_slack / 2 := by
      unfold Taske724d7d203de1af512de02c5_slack; norm_num
    calc
      _ = ((1 - Taske724d7d203de1af512de02c5_slack) *
            (1 + Taske724d7d203de1af512de02c5_slack / 4)) *
          (Taske724d7d203de1af512de02c5_a1 * winH X *
            Taske724d7d203de1af512de02c5_V (winZ X)) := by ring
      _ ≤ (1 - Taske724d7d203de1af512de02c5_slack / 2) *
          (Taske724d7d203de1af512de02c5_a1 * winH X *
            Taske724d7d203de1af512de02c5_V (winZ X)) :=
        mul_le_mul_of_nonneg_right h1 hKnn
      _ = _ := by ring
  have hlogU : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
  have hlog3 : Real.log ((U + 2 : ℕ) : ℝ) ≤
      (1 + Taske724d7d203de1af512de02c5_slack / 4) * Real.log (U : ℝ) := by
    have h1 : Real.log ((U + 2 : ℕ) : ℝ) ≤ Real.log (2 * (U : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : U + 2 ≤ 2 * U))
    have h2 : Real.log (2 * (U : ℝ)) = Real.log 2 + Real.log (U : ℝ) :=
      Real.log_mul (by norm_num) (by positivity)
    linarith [hlog2_X]
  have hF : (1 - Taske724d7d203de1af512de02c5_slack) * Taske724d7d203de1af512de02c5_a1 *
      winH X * Taske724d7d203de1af512de02c5_V (winZ X) *
      (1 + Taske724d7d203de1af512de02c5_slack / 4) ≤
      ((winRough X).card : ℝ) * Real.log (U : ℝ) *
        (1 + Taske724d7d203de1af512de02c5_slack / 4) := by
    calc
      _ ≤ Taske724d7d203de1af512de02c5_a1 * (1 - Taske724d7d203de1af512de02c5_slack / 2) *
          winH X * Taske724d7d203de1af512de02c5_V (winZ X) := hE
      _ ≤ ((winRough X).card : ℝ) * Real.log ((U + 2 : ℕ) : ℝ) := hC'
      _ ≤ ((winRough X).card : ℝ) *
          ((1 + Taske724d7d203de1af512de02c5_slack / 4) * Real.log (U : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = _ := by ring
  rw [div_le_iff₀ hlogU]
  exact le_of_mul_le_mul_right hF
    (by unfold Taske724d7d203de1af512de02c5_slack; norm_num)

/-! ### Section 3: Short-window triple count `win_triple_size` -/

lemma win_triple_count (X : ℕ) :
    ((winTripleRaw X).card : ℝ) ≤
      ∑ p1 ∈ (Finset.Icc (winZ X) (winRoot X)).filter Nat.Prime,
        ∑ p2 ∈ (Finset.Ioc (winRoot X)
            ⌊((winU X : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime,
          (((Finset.Ioc ⌊(X : ℝ) / ((p1 : ℝ) * (p2 : ℝ))⌋₊
              ⌊(winU X : ℝ) / ((p1 : ℝ) * (p2 : ℝ))⌋₊).filter Nat.Prime).card : ℝ) := by
  classical
  let U := winU X
  set P1 := (Finset.Icc (winZ X) (winRoot X)).filter Nat.Prime
  set P2 : ℕ → Finset ℕ := fun p1 =>
    (Finset.Ioc (winRoot X) ⌊((U : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime
  set N3 : ℕ → ℕ → Finset ℕ := fun p1 p2 =>
    (Finset.Ioc ⌊(X : ℝ) / ((p1 : ℝ) * (p2 : ℝ))⌋₊
      ⌊(U : ℝ) / ((p1 : ℝ) * (p2 : ℝ))⌋₊).filter Nat.Prime
  set S := P1.sigma (fun p1 => (P2 p1).sigma (fun p2 => N3 p1 p2))
  have hS : (S.card : ℝ) = ∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, ((N3 p1 p2).card : ℝ) := by
    simp [S, Finset.card_sigma, Nat.cast_sum]
  rw [← hS]
  have hmem : ∀ n ∈ winTripleRaw X, ∃ t ∈ S, t.1 * t.2.1 * t.2.2 = n := by
    intro n hn
    simp only [winTripleRaw, Finset.mem_filter, Finset.mem_Ioc] at hn
    rcases hn with ⟨⟨hn1, hn2⟩, p1, p2, p3, hp1, hp2, hp3, hz, hr1, hr2, h23, rfl⟩
    refine ⟨⟨p1, ⟨p2, p3⟩⟩, ?_, rfl⟩
    have hxle : (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hn2
    have hp23 : (p2 : ℝ) ≤ (p3 : ℝ) := by exact_mod_cast h23
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1.pos
    have hp2pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2.pos
    have hsq : (p2 : ℝ) ^ 2 ≤ (U : ℝ) / (p1 : ℝ) := by
      rw [le_div_iff₀ hp1pos]
      nlinarith
    have hp2le : (p2 : ℝ) ≤ ((U : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 : (p2 : ℝ) ≤ Real.sqrt ((U : ℝ) / (p1 : ℝ)) := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_eq_rpow] at h1
    have hxgt : (X : ℝ) < (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := by exact_mod_cast hn1
    have hP : (0 : ℝ) < (p1 : ℝ) * (p2 : ℝ) := mul_pos hp1pos hp2pos
    have hlo : (X : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) < (p3 : ℝ) := by
      rw [div_lt_iff₀ hP]; linarith
    have hhi : (p3 : ℝ) ≤ (U : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) := by
      rw [le_div_iff₀ hP]; linarith
    refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz, hr1⟩, hp1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hr2, Nat.le_floor hp2le⟩, hp2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hlo,
        Nat.le_floor hhi⟩, hp3⟩
  have hcard : (winTripleRaw X).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn
      (fun n => if h : n ∈ winTripleRaw X then Classical.choose (hmem n h) else ⟨0, ⟨0, 0⟩⟩) ?_ ?_
    · intro n hn
      have hn' : n ∈ winTripleRaw X := hn
      simp only [hn', ↓reduceDIte]
      exact (Classical.choose_spec (hmem n hn')).1
    · intro a ha b hb hab
      have ha' : a ∈ winTripleRaw X := ha
      have hb' : b ∈ winTripleRaw X := hb
      simp only [ha', hb', ↓reduceDIte] at hab
      have h1 := (Classical.choose_spec (hmem a ha')).2
      have h2 := (Classical.choose_spec (hmem b hb')).2
      rw [hab] at h1
      linarith
  exact_mod_cast hcard

lemma win_prime_interval_bound :
    ∃ K A0 : ℝ, 0 < K ∧ 8 ≤ A0 ∧ ∀ A B : ℝ, A0 ≤ A → A / 2 ≤ B → B ≤ A →
      (((Finset.Ioc ⌊B⌋₊ ⌊A⌋₊).filter Nat.Prime).card : ℝ) ≤
        (A - B) / Real.log A + K * A / (Real.log A) ^ 2 := by
  obtain ⟨M, Y0, hMpos, hY0, hpnt⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_pnt
  refine ⟨10 * M + 4, max (2 * Y0) 16, by positivity, le_trans (by norm_num) (le_max_right _ _),
    fun A B hA hBA hB_le_A => ?_⟩
  have hA16 : 16 ≤ A := le_trans (le_max_right _ _) hA
  have hApos : 0 < A := by linarith
  have hB8 : 8 ≤ B := by linarith
  have hBpos : 0 < B := by linarith
  have hAY0 : Y0 ≤ A := le_trans (by linarith) (le_trans (le_max_left _ _) hA)
  have hBY0 : Y0 ≤ B := by linarith [le_trans (le_max_left _ _) hA]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  have hlogA_ge2 : 2 * Real.log 2 ≤ Real.log A := by
    have h4 : (4 : ℝ) ≤ A := by linarith
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h4
    have h2 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hlogB_ge : Real.log A / 2 ≤ Real.log B := by
    have h1 : Real.log (A / 2) ≤ Real.log B := Real.log_le_log (by positivity) hBA
    rw [Real.log_div hApos.ne' two_ne_zero] at h1
    linarith
  have hlogB_le : Real.log B ≤ Real.log A := Real.log_le_log hBpos hB_le_A
  have hlogB_ge1 : 1 ≤ Real.log B := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log B :=
      Real.log_le_log (Real.exp_pos 1) (le_trans (by linarith [Real.exp_one_lt_d9]) hB8)
    rwa [Real.log_exp] at h1
  have hpsiA := (abs_le.mp (hpnt A hAY0)).2
  have hpsiB := (abs_le.mp (hpnt B hBY0)).1
  have hfl : ⌊B⌋₊ ≤ ⌊A⌋₊ := Nat.floor_mono hB_le_A
  have hsub : (Finset.Ioc ⌊B⌋₊ ⌊A⌋₊).filter Nat.Prime ⊆ Finset.Ioc ⌊B⌋₊ ⌊A⌋₊ :=
    Finset.filter_subset _ _
  have hsum_le : (((Finset.Ioc ⌊B⌋₊ ⌊A⌋₊).filter Nat.Prime).card : ℝ) * Real.log B ≤
      (∑ n ∈ Finset.Ioc 0 ⌊A⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ)) -
      (∑ n ∈ Finset.Ioc 0 ⌊B⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ)) := by
    have hsplit := Taske724d7d203de1af512de02c5_chen_triple_size_aux_sum_Ioc_sub
      (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) hfl
    rw [← hsplit]
    calc
      (((Finset.Ioc ⌊B⌋₊ ⌊A⌋₊).filter Nat.Prime).card : ℝ) * Real.log B
          = ∑ _p ∈ (Finset.Ioc ⌊B⌋₊ ⌊A⌋₊).filter Nat.Prime, Real.log B := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ (Finset.Ioc ⌊B⌋₊ ⌊A⌋₊).filter Nat.Prime,
            (ArithmeticFunction.vonMangoldt p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
            rw [ArithmeticFunction.vonMangoldt_apply_prime hpP]
            have hpB : B < (p : ℝ) := (Nat.floor_lt hBpos.le).mp (Finset.mem_Ioc.mp hpI).1
            exact Real.log_le_log hBpos hpB.le
      _ ≤ ∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊A⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hdiff : (∑ n ∈ Finset.Ioc 0 ⌊A⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ)) -
      (∑ n ∈ Finset.Ioc 0 ⌊B⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ)) ≤
      (A - B) + 5 * M * A / (Real.log A) ^ 2 := by
    have hAerr : M * A * (Real.log A) ^ (-(2 : ℝ)) = M * A / (Real.log A) ^ 2 := by
      rw [Real.rpow_neg hlogA.le, Real.rpow_two, div_eq_mul_inv]
    have hBerr : M * B * (Real.log B) ^ (-(2 : ℝ)) ≤ 4 * M * A / (Real.log A) ^ 2 := by
      rw [Real.rpow_neg hlogB.le, Real.rpow_two, ← div_eq_mul_inv]
      have hsq : (Real.log A / 2) ^ 2 ≤ (Real.log B) ^ 2 := by nlinarith
      calc M * B / (Real.log B) ^ 2
          ≤ M * A / (Real.log B) ^ 2 := by gcongr
        _ ≤ M * A / (Real.log A / 2) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
        _ = 4 * M * A / (Real.log A) ^ 2 := by field_simp; ring
    have hsum5 : M * A / (Real.log A) ^ 2 + 4 * M * A / (Real.log A) ^ 2 =
        5 * M * A / (Real.log A) ^ 2 := by ring
    linarith
  have hcard_div : (((Finset.Ioc ⌊B⌋₊ ⌊A⌋₊).filter Nat.Prime).card : ℝ) ≤
      (A - B) / Real.log B + (5 * M * A / (Real.log A) ^ 2) / Real.log B := by
    rw [← add_div, le_div_iff₀ hlogB]
    exact hsum_le.trans hdiff
  have h1 : (A - B) / Real.log B ≤ (A - B) / Real.log A + 4 * A / (Real.log A) ^ 2 := by
    have hdiff_inv : 1 / Real.log B - 1 / Real.log A ≤ 2 * Real.log 2 / (Real.log A) ^ 2 := by
      have hsub_log : Real.log A - Real.log B ≤ Real.log 2 := by
        have h1 : Real.log (A / 2) ≤ Real.log B := Real.log_le_log (by positivity) hBA
        rw [Real.log_div hApos.ne' two_ne_zero] at h1
        linarith
      have hEq : 1 / Real.log B - 1 / Real.log A =
          (Real.log A - Real.log B) / (Real.log A * Real.log B) := by
        field_simp [hlogA.ne', hlogB.ne']
      rw [hEq]
      calc (Real.log A - Real.log B) / (Real.log A * Real.log B)
          ≤ Real.log 2 / (Real.log A * Real.log B) :=
            div_le_div_of_nonneg_right hsub_log (by positivity)
        _ ≤ Real.log 2 / (Real.log A * (Real.log A / 2)) :=
            div_le_div_of_nonneg_left hlog2.le (by positivity)
              (mul_le_mul_of_nonneg_left hlogB_ge hlogA.le)
        _ = 2 * Real.log 2 / (Real.log A) ^ 2 := by field_simp
    have hAB0 : 0 ≤ A - B := sub_nonneg.mpr hB_le_A
    have hAB_le : A - B ≤ A := by linarith
    have hlog2_le : Real.log 2 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hstep : (A - B) * (1 / Real.log B - 1 / Real.log A) ≤ 4 * A / (Real.log A) ^ 2 := by
      calc (A - B) * (1 / Real.log B - 1 / Real.log A)
          ≤ A * (2 * Real.log 2 / (Real.log A) ^ 2) := by
            refine mul_le_mul hAB_le hdiff_inv ?_ hApos.le
            rw [sub_nonneg]
            exact one_div_le_one_div_of_le hlogB hlogB_le
        _ ≤ A * (4 / (Real.log A) ^ 2) := by gcongr; linarith
        _ = 4 * A / (Real.log A) ^ 2 := by ring
    linarith [show (A - B) * (1 / Real.log B - 1 / Real.log A) =
      (A - B) / Real.log B - (A - B) / Real.log A by ring]
  have h2 : (5 * M * A / (Real.log A) ^ 2) / Real.log B ≤ 10 * M * A / (Real.log A) ^ 2 := by
    have hnum : 0 ≤ 5 * M * A / (Real.log A) ^ 2 := by positivity
    calc (5 * M * A / (Real.log A) ^ 2) / Real.log B
        ≤ (5 * M * A / (Real.log A) ^ 2) / 1 :=
          div_le_div_of_nonneg_left hnum zero_lt_one hlogB_ge1
      _ = 5 * M * A / (Real.log A) ^ 2 := div_one _
      _ ≤ 10 * M * A / (Real.log A) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
  have hsumK : 4 * A / (Real.log A) ^ 2 + 10 * M * A / (Real.log A) ^ 2 =
      (10 * M + 4) * A / (Real.log A) ^ 2 := by ring
  linarith

theorem win_triple_size :
    ∀ᶠ X : ℕ in atTop,
      ((winTripleRaw X).card : ℝ) ≤
        (1 + Taske724d7d203de1af512de02c5_slack / 3) * Taske724d7d203de1af512de02c5_C *
          winH X / Real.log (winU X : ℝ) := by
  obtain ⟨c, hcpos, hM⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_mertens
  obtain ⟨K, A0, hKpos, hA0, hdy⟩ := win_prime_interval_bound
  have hc : 0 ≤ c := hcpos.le
  have hCpos : 0 < Taske724d7d203de1af512de02c5_C :=
    Taske724d7d203de1af512de02c5_chen_triple_size_aux_C_pos
  have hslack : 0 < Taske724d7d203de1af512de02c5_slack := by
    unfold Taske724d7d203de1af512de02c5_slack; norm_num
  set S0 := Real.log 4 + 2 * c / Real.log 2
  set E := (54 * c + 10) + S0 * (36 * c + 6) + 52 * 9 * K * S0 ^ 2
  have hlogt : Tendsto (fun X : ℕ => Real.log (winU X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_winU)
  have hR : Tendsto (fun X : ℕ => (winU X : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp tendsto_winU)
  have hEv : ∀ᶠ X : ℕ in atTop,
      3 * E / (Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_C) ≤
        Real.log (winU X : ℝ) := hlogt.eventually_ge_atTop _
  have hA0ev : ∀ᶠ X : ℕ in atTop, A0 ≤ (winU X : ℝ) ^ (1 / 3 : ℝ) :=
    hR.eventually_ge_atTop _
  filter_upwards [tendsto_winU.eventually Taske724d7d203de1af512de02c5_chen_triple_size_aux_facts,
    tendsto_winU.eventually (Taske724d7d203de1af512de02c5_chen_triple_size_aux_inner c _ hc hM),
    tendsto_winU.eventually (Taske724d7d203de1af512de02c5_chen_triple_size_aux_outer c _ hc hM),
    hEv, hA0ev, eventually_ge_atTop 3000]
    with X hx hinter houter hEx hA0x hX3000
  let x := winU X
  obtain ⟨hxpos, hL, hroot4, hz4, hrootle, hzle, hrootlog, hzlog, hzr⟩ := hx
  set L := Real.log (x : ℝ)
  have hLpos : 0 < L := by linarith
  have hHpos : 0 < winH X := winH_pos X hX3000
  have hHU : (x : ℝ) / 52 ≤ winH X := winH_ge_U_div_52 X hX3000
  set P1 := (Finset.Icc (Taske724d7d203de1af512de02c5_z x) (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime
  set P2 : ℕ → Finset ℕ := fun p1 =>
    (Finset.Ioc (Taske724d7d203de1af512de02c5_root x) ⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime
  set N3 : ℕ → ℕ → Finset ℕ := fun p1 p2 =>
    (Finset.Ioc ⌊(X : ℝ) / ((p1 : ℝ) * (p2 : ℝ))⌋₊
      ⌊(x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))⌋₊).filter Nat.Prime
  set M : ℕ → ℕ → ℝ := fun p1 p2 =>
    (winH X / ((p1 : ℝ) * (p2 : ℝ))) / Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)))
  set N : ℕ → ℕ → ℝ := fun p1 p2 =>
    K * ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) /
      (Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)))) ^ 2
  have hcount : ((winTripleRaw X).card : ℝ) ≤
      ∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, ((N3 p1 p2).card : ℝ) := win_triple_count X
  have hp1facts : ∀ p1 ∈ P1, Taske724d7d203de1af512de02c5_z x ≤ p1 ∧ p1 ≤ Taske724d7d203de1af512de02c5_root x ∧ p1.Prime := by
    intro p1 hp1
    rcases Finset.mem_filter.mp hp1 with ⟨h2, h3⟩
    rcases Finset.mem_Icc.mp h2 with ⟨h4, h5⟩
    exact ⟨h4, h5, h3⟩
  have hp2facts : ∀ p1 : ℕ, ∀ p2 ∈ P2 p1, Taske724d7d203de1af512de02c5_root x < p2 ∧
      p2 ≤ ⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ ∧ p2.Prime := by
    intro p1 p2 hp2
    rcases Finset.mem_filter.mp hp2 with ⟨h2, h3⟩
    rcases Finset.mem_Ioc.mp h2 with ⟨h4, h5⟩
    exact ⟨h4, h5, h3⟩
  have hkey : ∀ p1 ∈ P1, ∀ p2 ∈ P2 p1,
      (1 / 3 : ℝ) * L ≤ Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) := by
    intro p1 hp1 p2 hp2
    obtain ⟨hz1, hr1, hpr1⟩ := hp1facts p1 hp1
    obtain ⟨hr2, hb2, hpr2⟩ := hp2facts p1 p2 hp2
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hpr1.pos
    have hp2pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hpr2.pos
    have hp1le : (p1 : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := le_trans (by exact_mod_cast hr1) hrootle
    have hlogp1 : Real.log (p1 : ℝ) ≤ L / 3 := by
      have h1 : Real.log (p1 : ℝ) ≤ Real.log ((x : ℝ) ^ (1 / 3 : ℝ)) :=
        Real.log_le_log hp1pos hp1le
      have h2 : Real.log ((x : ℝ) ^ (1 / 3 : ℝ)) = (1 / 3 : ℝ) * L := Real.log_rpow hxpos _
      linarith
    have hp2le : (p2 : ℝ) ≤ ((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 : (p2 : ℝ) ≤ ((⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast hb2
      exact h1.trans (Nat.floor_le (by positivity))
    have hlogp2 : Real.log (p2 : ℝ) ≤ (1 / 2 : ℝ) * (L - Real.log (p1 : ℝ)) := by
      have h1 := Real.log_le_log hp2pos hp2le
      rw [Real.log_rpow (div_pos hxpos hp1pos), Real.log_div hxpos.ne' hp1pos.ne'] at h1
      linarith
    have hlogA : Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) =
        L - Real.log (p1 : ℝ) - Real.log (p2 : ℝ) := by
      rw [Real.log_div hxpos.ne' (mul_ne_zero hp1pos.ne' hp2pos.ne'),
        Real.log_mul hp1pos.ne' hp2pos.ne']
      dsimp only [L]; ring
    linarith
  have hA_ge : ∀ p1 ∈ P1, ∀ p2 ∈ P2 p1,
      (x : ℝ) ^ (1 / 3 : ℝ) ≤ (x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) := by
    intro p1 hp1 p2 hp2
    have h1 := hkey p1 hp1 p2 hp2
    have h2 : Real.log ((x : ℝ) ^ (1 / 3 : ℝ)) = (1 / 3 : ℝ) * L := Real.log_rpow hxpos _
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (hp1facts p1 hp1).2.2.pos
    have hp2pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast (hp2facts p1 p2 hp2).2.2.pos
    have hpos : (0 : ℝ) < (x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) :=
      div_pos hxpos (mul_pos hp1pos hp2pos)
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hxpos _) hpos).mp (by linarith)
  have hpoint : ∀ p1 ∈ P1, ∀ p2 ∈ P2 p1, ((N3 p1 p2).card : ℝ) ≤ M p1 p2 + N p1 p2 := by
    intro p1 hp1 p2 hp2
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (hp1facts p1 hp1).2.2.pos
    have hp2pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast (hp2facts p1 p2 hp2).2.2.pos
    have hPpos : (0 : ℝ) < (p1 : ℝ) * (p2 : ℝ) := mul_pos hp1pos hp2pos
    have h2 : A0 ≤ (x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) := le_trans hA0x (hA_ge p1 hp1 p2 hp2)
    have hBA : (x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) / 2 ≤ (X : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) := by
      have hhalf := win_half_U_le_X X (by omega)
      rw [div_div, mul_comm ((p1 : ℝ) * (p2 : ℝ)) 2, ← div_div]
      exact div_le_div_of_nonneg_right hhalf hPpos.le
    have hBleA : (X : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) ≤ (x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (winU_ge X (by omega))) hPpos.le
    have hdy' := hdy ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) ((X : ℝ) / ((p1 : ℝ) * (p2 : ℝ)))
      h2 hBA hBleA
    have hsub : (x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) - (X : ℝ) / ((p1 : ℝ) * (p2 : ℝ)) =
        winH X / ((p1 : ℝ) * (p2 : ℝ)) := by
      unfold winH; rw [sub_div]
    rw [hsub] at hdy'
    exact hdy'
  have hNpt : ∀ p1 ∈ P1, ∀ p2 ∈ P2 p1,
      N p1 p2 ≤ (9 * K * (x : ℝ) / L ^ 2) * ((1 / (p1 : ℝ)) * (1 / (p2 : ℝ))) := by
    intro p1 hp1 p2 hp2
    have h1 := hkey p1 hp1 p2 hp2
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast (hp1facts p1 hp1).2.2.pos
    have hp2pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast (hp2facts p1 p2 hp2).2.2.pos
    have hsq : (L / 3) ^ 2 ≤ (Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)))) ^ 2 := by nlinarith
    calc N p1 p2 ≤ K * ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))) / (L / 3) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = (9 * K * (x : ℝ) / L ^ 2) * ((1 / (p1 : ℝ)) * (1 / (p2 : ℝ))) := by
          field_simp; ring
  have hz1' : 1 ≤ Taske724d7d203de1af512de02c5_z x := by
    have h5 : (1 : ℝ) ≤ (Taske724d7d203de1af512de02c5_z x : ℝ) := by linarith [hz4]
    exact_mod_cast h5
  have hsumP1 : (∑ p1 ∈ P1, (1 : ℝ) / (p1 : ℝ)) ≤ S0 := by
    have h1 : P1 = (Finset.Ioc (Taske724d7d203de1af512de02c5_z x - 1) (Taske724d7d203de1af512de02c5_root x)).filter Nat.Prime := by
      ext p; simp only [P1, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h2, h3⟩, hp⟩; exact ⟨⟨by omega, h3⟩, hp⟩
      · rintro ⟨⟨h2, h3⟩, hp⟩; exact ⟨⟨by omega, h3⟩, hp⟩
    rw [h1]
    have hza : ((Taske724d7d203de1af512de02c5_z x - 1 : ℕ) : ℝ) = (Taske724d7d203de1af512de02c5_z x : ℝ) - 1 := by
      rw [Nat.cast_sub hz1', Nat.cast_one]
    have hlogb : Real.log ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ≤ L / 3 := by
      have h2 := Real.log_le_log (by linarith [hroot4]) hrootle
      rw [Real.log_rpow hxpos] at h2
      dsimp only [L]; linarith
    change Taske724d7d203de1af512de02c5_z x ≤ Taske724d7d203de1af512de02c5_root x at hzr
    refine Taske724d7d203de1af512de02c5_chen_triple_size_aux_recip c _ hc hM
      (Taske724d7d203de1af512de02c5_z x - 1) (Taske724d7d203de1af512de02c5_root x) ?_ (by omega) ?_
    · have h4 : (2 : ℝ) ≤ ((Taske724d7d203de1af512de02c5_z x - 1 : ℕ) : ℝ) := by rw [hza]; linarith [hz4]
      exact_mod_cast h4
    · rw [hza]; dsimp only [L] at hlogb; linarith [hzlog, hlogb]
  have hsumP2 : ∀ p1 ∈ P1, (∑ p2 ∈ P2 p1, (1 : ℝ) / (p2 : ℝ)) ≤ S0 := by
    intro p1 hp1
    obtain ⟨hz1, hr1, hpr1⟩ := hp1facts p1 hp1
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hpr1.pos
    have hp1le : (p1 : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := le_trans (by exact_mod_cast hr1) hrootle
    have hcube : ((x : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (x : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le,
        show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hprod : (p1 : ℝ) * ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ^ 2 ≤ (x : ℝ) := by
      have h1 : (p1 : ℝ) * ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ^ 2 ≤
          ((x : ℝ) ^ (1 / 3 : ℝ)) * ((x : ℝ) ^ (1 / 3 : ℝ)) ^ 2 :=
        mul_le_mul hp1le (pow_le_pow_left₀ (by linarith [hroot4]) hrootle 2) (by positivity) (by positivity)
      linarith [show ((x : ℝ) ^ (1 / 3 : ℝ)) * ((x : ℝ) ^ (1 / 3 : ℝ)) ^ 2 =
        ((x : ℝ) ^ (1 / 3 : ℝ)) ^ 3 by ring, hcube]
    have hsq : ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ^ 2 ≤ (x : ℝ) / (p1 : ℝ) := by
      rw [le_div_iff₀ hp1pos]; linarith
    have hrle : ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) ≤ ((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_eq_rpow] at h1
    have hbfloor : Taske724d7d203de1af512de02c5_root x ≤ ⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ := Nat.le_floor hrle
    have hroot2 : 2 ≤ Taske724d7d203de1af512de02c5_root x := by
      have h4 : (2 : ℝ) ≤ ((Taske724d7d203de1af512de02c5_root x : ℕ) : ℝ) := by linarith [hroot4]
      exact_mod_cast h4
    refine Taske724d7d203de1af512de02c5_chen_triple_size_aux_recip c _ hc hM
      (Taske724d7d203de1af512de02c5_root x) ⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ hroot2 hbfloor ?_
    have hbpos : (0 : ℝ) < ((⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < ⌊((x : ℝ) / (p1 : ℝ)) ^ (1 / 2 : ℝ)⌋₊)
    have h1 := Real.log_le_log hbpos (Nat.floor_le (by positivity))
    rw [Real.log_rpow (div_pos hxpos hp1pos), Real.log_div hxpos.ne' hp1pos.ne'] at h1
    have h3 : 0 ≤ Real.log (p1 : ℝ) := by
      have hp1_1 : (1 : ℝ) ≤ (p1 : ℝ) := by
        have : (Taske724d7d203de1af512de02c5_z x : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hz1
        linarith [hz4]
      exact Real.log_nonneg hp1_1
    linarith [hrootlog]
  have hM2 : (∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, M p1 p2) ≤
      winH X * (∑ p1 ∈ P1, (1 / (L - Real.log (p1 : ℝ))) *
        Real.log ((L - Real.log (p1 : ℝ) - L / 3) / (L / 3)) / (p1 : ℝ)) +
      winH X * ((36 * c + 6) / L ^ 2) * S0 := by
    have hstep1 : (∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, M p1 p2) =
        winH X * ∑ p1 ∈ P1, (1 / (p1 : ℝ)) *
          ∑ p2 ∈ P2 p1, 1 / ((p2 : ℝ) * Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ)))) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p1 hp1 => Finset.sum_congr rfl fun p2 hp2 => ?_
      dsimp only [M]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [hstep1]
    have hstep2 : (∑ p1 ∈ P1, (1 / (p1 : ℝ)) *
          ∑ p2 ∈ P2 p1, 1 / ((p2 : ℝ) * Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))))) ≤
        (∑ p1 ∈ P1, (1 / (L - Real.log (p1 : ℝ))) *
          Real.log ((L - Real.log (p1 : ℝ) - L / 3) / (L / 3)) / (p1 : ℝ)) +
        ((36 * c + 6) / L ^ 2) * S0 := by
      have hsum_in : (∑ p1 ∈ P1, (1 / (p1 : ℝ)) *
            ∑ p2 ∈ P2 p1, 1 / ((p2 : ℝ) * Real.log ((x : ℝ) / ((p1 : ℝ) * (p2 : ℝ))))) ≤
          ∑ p1 ∈ P1, (1 / (p1 : ℝ)) *
            ((1 / (L - Real.log (p1 : ℝ))) *
              Real.log ((L - Real.log (p1 : ℝ) - L / 3) / (L / 3)) +
            (36 * c + 6) / L ^ 2) := by
        refine Finset.sum_le_sum fun p1 hp1 => ?_
        obtain ⟨hz1, hr1, hpr1⟩ := hp1facts p1 hp1
        have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hpr1.pos
        exact mul_le_mul_of_nonneg_left (hinter p1 hz1 hr1) (by positivity)
      calc _ ≤ _ := hsum_in
        _ = (∑ p1 ∈ P1, (1 / (L - Real.log (p1 : ℝ))) *
              Real.log ((L - Real.log (p1 : ℝ) - L / 3) / (L / 3)) / (p1 : ℝ)) +
            ((36 * c + 6) / L ^ 2) * ∑ p1 ∈ P1, (1 : ℝ) / (p1 : ℝ) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p1 _ => by ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hsumP1 (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hstep2 hHpos.le
    linarith
  have hNsum : (∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, N p1 p2) ≤
      (9 * K * (x : ℝ) / L ^ 2) * S0 ^ 2 := by
    have hS0 : 0 ≤ S0 := by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      dsimp only [S0]; positivity
    calc (∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, N p1 p2)
        ≤ ∑ p1 ∈ P1, ∑ p2 ∈ P2 p1,
            (9 * K * (x : ℝ) / L ^ 2) * ((1 / (p1 : ℝ)) * (1 / (p2 : ℝ))) :=
          Finset.sum_le_sum fun p1 hp1 => Finset.sum_le_sum fun p2 hp2 => hNpt p1 hp1 p2 hp2
      _ = (9 * K * (x : ℝ) / L ^ 2) *
            ∑ p1 ∈ P1, (1 / (p1 : ℝ)) * ∑ p2 ∈ P2 p1, (1 / (p2 : ℝ)) := by
          simp only [Finset.mul_sum, mul_assoc]
      _ ≤ (9 * K * (x : ℝ) / L ^ 2) * ∑ p1 ∈ P1, (1 / (p1 : ℝ)) * S0 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum fun p1 hp1 =>
            mul_le_mul_of_nonneg_left (hsumP2 p1 hp1) (by positivity)
      _ = (9 * K * (x : ℝ) / L ^ 2) * ((∑ p1 ∈ P1, (1 / (p1 : ℝ))) * S0) := by
          rw [← Finset.sum_mul]
      _ ≤ (9 * K * (x : ℝ) / L ^ 2) * (S0 * S0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsumP1 hS0) (by positivity)
      _ = (9 * K * (x : ℝ) / L ^ 2) * S0 ^ 2 := by ring
  have hNsumH : (9 * K * (x : ℝ) / L ^ 2) * S0 ^ 2 ≤
      52 * 9 * K * S0 ^ 2 * winH X / L ^ 2 := by
    have hxH : (x : ℝ) ≤ 52 * winH X := by linarith
    calc (9 * K * (x : ℝ) / L ^ 2) * S0 ^ 2
        ≤ (9 * K * (52 * winH X) / L ^ 2) * S0 ^ 2 := by gcongr
      _ = 52 * 9 * K * S0 ^ 2 * winH X / L ^ 2 := by ring
  have htot : ((winTripleRaw X).card : ℝ) ≤
      Taske724d7d203de1af512de02c5_C * winH X / L + E * winH X / L ^ 2 := by
    have hsum_pt : (∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, ((N3 p1 p2).card : ℝ)) ≤
        (∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, M p1 p2) + (∑ p1 ∈ P1, ∑ p2 ∈ P2 p1, N p1 p2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p1 hp1 => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p2 hp2 => hpoint p1 hp1 p2 hp2
    have houter' : (∑ p1 ∈ P1, (1 / (L - Real.log (p1 : ℝ))) *
          Real.log ((L - Real.log (p1 : ℝ) - L / 3) / (L / 3)) / (p1 : ℝ)) ≤
        Taske724d7d203de1af512de02c5_C / L + (54 * c + 10) / L ^ 2 := houter
    have houterH := mul_le_mul_of_nonneg_left houter' hHpos.le
    have hEeq : winH X * (Taske724d7d203de1af512de02c5_C / L + (54 * c + 10) / L ^ 2) +
        winH X * ((36 * c + 6) / L ^ 2) * S0 + 52 * 9 * K * S0 ^ 2 * winH X / L ^ 2 =
        Taske724d7d203de1af512de02c5_C * winH X / L + E * winH X / L ^ 2 := by
      dsimp only [E]; ring
    linarith [hcount, hsum_pt, hM2, hNsum, hNsumH, houterH, hEeq]
  have hEL : E / L ≤ (Taske724d7d203de1af512de02c5_slack / 3) * Taske724d7d203de1af512de02c5_C := by
    have h1 : 3 * E ≤ L * (Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_C) :=
      (div_le_iff₀ (mul_pos hslack hCpos)).mp hEx
    rw [div_le_iff₀ hLpos]
    linarith
  have hEL' : E * winH X / L ^ 2 ≤
      (Taske724d7d203de1af512de02c5_slack / 3) * Taske724d7d203de1af512de02c5_C * winH X / L := by
    calc E * winH X / L ^ 2 = (E / L) * (winH X / L) := by ring
      _ ≤ ((Taske724d7d203de1af512de02c5_slack / 3) * Taske724d7d203de1af512de02c5_C) * (winH X / L) :=
          mul_le_mul_of_nonneg_right hEL (by positivity)
      _ = _ := by ring
  linarith [show (1 + Taske724d7d203de1af512de02c5_slack / 3) * Taske724d7d203de1af512de02c5_C *
      winH X / L = Taske724d7d203de1af512de02c5_C * winH X / L +
      (Taske724d7d203de1af512de02c5_slack / 3) * Taske724d7d203de1af512de02c5_C * winH X / L by ring]

/-! ### Section 5a: Short-window Chen weight sum -/

theorem win_weight_sum :
    ∀ᶠ X : ℕ in atTop,
      ((winGood X).card : ℝ) ≥ ((winRough X).card : ℝ) -
        (1 / 2) * (∑ p ∈ (Finset.Icc (winZ X) (winRoot X)).filter Nat.Prime,
          ((winShifted X p).card : ℝ)) -
        (1 / 2) * ((winTriple X).card : ℝ) - 2 * (winU X : ℝ) ^ (7 / 8 : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop (256 : ℕ)] with X hX
  let x := winU X
  have hx : 256 ≤ x := le_trans hX (winU_ge X (by omega))
  have hxR : (256 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  have hr8 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : (2 : ℝ) = (256 : ℝ) ^ (1 / 8 : ℝ) := by
      have h2 : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
      rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by norm_num) hxR (by norm_num)
  have hzle : (x : ℝ) ^ (1 / 8 : ℝ) ≤ ((winZ X : ℕ) : ℝ) := Nat.le_ceil _
  have hz2 : 2 ≤ winZ X := by exact_mod_cast (hr8.trans hzle)
  have hzhalf : (x : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ ((winZ X : ℕ) : ℝ) - 1 := by linarith
  have hErr : (x : ℝ) / (((winZ X : ℕ) : ℝ) - 1) ≤ 2 * (x : ℝ) ^ (7 / 8 : ℝ) := by
    have hstep : (x : ℝ) / (((winZ X : ℕ) : ℝ) - 1) ≤ (x : ℝ) / ((x : ℝ) ^ (1 / 8 : ℝ) / 2) :=
      div_le_div_of_nonneg_left hxpos.le (by positivity) hzhalf
    have hxpow : (x : ℝ) = (x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have heq : (x : ℝ) / ((x : ℝ) ^ (1 / 8 : ℝ) / 2) = 2 * (x : ℝ) ^ (7 / 8 : ℝ) := by
      rw [div_eq_iff (by positivity)]
      calc (x : ℝ) = (x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (7 / 8 : ℝ) := hxpow
        _ = 2 * (x : ℝ) ^ (7 / 8 : ℝ) * ((x : ℝ) ^ (1 / 8 : ℝ) / 2) := by ring
    exact hstep.trans_eq heq
  set P := (Finset.Icc (winZ X) (winRoot X)).filter Nat.Prime
  set Sq := (Finset.Icc 1 x).filter (fun n => ∃ p : ℕ, p.Prime ∧ winZ X ≤ p ∧ p ^ 2 ∣ n)
  have hsq_card : (Sq.card : ℝ) ≤ (x : ℝ) / (((winZ X : ℕ) : ℝ) - 1) := by
    calc (Sq.card : ℝ)
        ≤ ((∑ p ∈ (Finset.Icc (winZ X) x).filter Nat.Prime, x / p ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast Taske724d7d203de1af512de02c5_chen_weight_sum_aux_squareful x (winZ X)
      _ ≤ ∑ p ∈ (Finset.Icc (winZ X) x).filter Nat.Prime, (x : ℝ) / (p : ℝ) ^ 2 := by
          push_cast
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
          have hpos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
          have hle : x / p ^ 2 * p ^ 2 ≤ x := Nat.div_mul_le_self x (p ^ 2)
          have hcast : ((x / p ^ 2 : ℕ) : ℝ) * ((p : ℝ) ^ 2) ≤ (x : ℝ) := by exact_mod_cast hle
          exact (le_div_iff₀ hpos).mpr hcast
      _ ≤ ∑ n ∈ Finset.Icc (winZ X) x, (x : ℝ) / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (x : ℝ) * ∑ n ∈ Finset.Icc (winZ X) x, (1 : ℝ) / (n : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (x : ℝ) * (1 / (((winZ X : ℕ) : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left
            (Taske724d7d203de1af512de02c5_chen_weight_sum_aux_telescope (winZ X) x hz2) hxpos.le
      _ = (x : ℝ) / (((winZ X : ℕ) : ℝ) - 1) := by ring
  have hswap : (∑ p ∈ P, ((winShifted X p).card : ℝ)) =
      ∑ n ∈ winRough X, ((P.filter (fun p => p ∣ n)).card : ℝ) := by
    have h1 : ∀ p ∈ P, ((winShifted X p).card : ℝ) =
        ∑ n ∈ winRough X, if p ∣ n then (1 : ℝ) else 0 := by
      intro p _
      rw [winShifted, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have hG : ((winGood X).card : ℝ) =
      ∑ n ∈ winRough X, if n ∈ winGood X then (1 : ℝ) else 0 := by
    have hsub : winGood X ⊆ winRough X := Finset.filter_subset _ _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hT : ((winTriple X).card : ℝ) =
      ∑ n ∈ winRough X, if n ∈ winTriple X then (1 : ℝ) else 0 := by
    have hsub : winTriple X ⊆ winRough X := by
      intro n hn
      obtain ⟨hnRaw, hnp2⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnI, p1, p2, p3, hp1, hp2, hp3, hz1, hr1, hr2, h23, rfl⟩ :=
        Finset.mem_filter.mp hnRaw
      refine Finset.mem_filter.mpr ⟨hnI, hnp2, fun q hq => ?_⟩
      have hqP := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      rcases hqP.dvd_mul.mp hqd with h12 | h3
      · rcases hqP.dvd_mul.mp h12 with h1 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hqP hp1).mp h1; omega
        · have := (Nat.prime_dvd_prime_iff_eq hqP hp2).mp h2; omega
      · have := (Nat.prime_dvd_prime_iff_eq hqP hp3).mp h3; omega
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hSqSub : ((winRough X).filter (fun n => n ∈ Sq)).card ≤ Sq.card := by
    refine Finset.card_le_card fun n hn => (Finset.mem_filter.mp hn).2
  have hSqSum : (∑ n ∈ winRough X, if n ∈ Sq then (1 : ℝ) else 0) ≤ (Sq.card : ℝ) := by
    have h1 : (∑ n ∈ winRough X, if n ∈ Sq then (1 : ℝ) else 0) =
        (((winRough X).filter (fun n => n ∈ Sq)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
    rw [h1]
    exact_mod_cast hSqSub
  have hpt : ∀ n ∈ winRough X,
      (1 : ℝ) - (1 / 2) * ((P.filter (fun p => p ∣ n)).card : ℝ) -
        (1 / 2) * (if n ∈ winTriple X then (1 : ℝ) else 0) -
        (if n ∈ Sq then (1 : ℝ) else 0) ≤
      (if n ∈ winGood X then (1 : ℝ) else 0) := by
    intro n hn
    obtain ⟨hnI, hnp2, hrough⟩ := Finset.mem_filter.mp hn
    have hnlo := (Finset.mem_Ioc.mp hnI).1
    have hnhi := (Finset.mem_Ioc.mp hnI).2
    by_cases hsq : n ∈ Sq
    · have h1 : (0 : ℝ) ≤ (1 / 2) * ((P.filter (fun p => p ∣ n)).card : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ (1 / 2) * (if n ∈ winTriple X then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have h3 : (0 : ℝ) ≤ if n ∈ winGood X then (1 : ℝ) else 0 := by
        split_ifs <;> norm_num
      simp only [hsq, ↓reduceIte]
      linarith
    · simp only [hsq, ↓reduceIte]
      by_cases hgood : n ∈ winGood X
      · simp only [hgood, ↓reduceIte]
        have h1 : (0 : ℝ) ≤ (1 / 2) * ((P.filter (fun p => p ∣ n)).card : ℝ) := by positivity
        have h2 : (0 : ℝ) ≤ (1 / 2) * (if n ∈ winTriple X then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        linarith
      · simp only [hgood, ↓reduceIte]
        have hUdiv : x / 2 ≤ X := winU_div_two_le X (by omega)
        have hn_e724_rough : n ∈ Taske724d7d203de1af512de02c5_rough x := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hnhi⟩, hnp2, hrough⟩
        have hn_e724_not_good : n ∉ Taske724d7d203de1af512de02c5_good x := by
          intro hg
          apply hgood
          exact Finset.mem_filter.mpr ⟨hn, (Finset.mem_filter.mp hg).2⟩
        have hnsq : ¬ ∃ p, Nat.Prime p ∧ Taske724d7d203de1af512de02c5_z x ≤ p ∧ p ^ 2 ∣ n := by
          intro h
          apply hsq
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnhi⟩, h⟩
        have hptN := Taske724d7d203de1af512de02c5_chen_weight_sum_aux_pointwise x n
          (by omega) hn_e724_rough hn_e724_not_good hnsq
        have htri_iff : n ∈ Taske724d7d203de1af512de02c5_triple x ↔ n ∈ winTriple X := by
          simp only [Taske724d7d203de1af512de02c5_triple, Taske724d7d203de1af512de02c5_tripleRaw,
            winTriple, winTripleRaw, Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨_, hex⟩, hp2⟩; exact ⟨⟨⟨hnlo, hnhi⟩, hex⟩, hp2⟩
          · rintro ⟨⟨_, hex⟩, hp2⟩; exact ⟨⟨⟨by omega, hnhi⟩, hex⟩, hp2⟩
        have hptR : (2 : ℝ) ≤
            ((P.filter (fun p => p ∣ n)).card : ℝ) +
              (if n ∈ winTriple X then (1 : ℝ) else 0) := by
          by_cases htr : n ∈ winTriple X
          · have htr' : n ∈ Taske724d7d203de1af512de02c5_triple x := htri_iff.mpr htr
            simp only [htr', ↓reduceIte] at hptN
            simp only [htr, ↓reduceIte]
            exact_mod_cast hptN
          · have htr' : n ∉ Taske724d7d203de1af512de02c5_triple x := fun h => htr (htri_iff.mp h)
            simp only [htr', ↓reduceIte, add_zero] at hptN
            simp only [htr, ↓reduceIte, add_zero]
            exact_mod_cast hptN
        linarith
  have hsum_all := Finset.sum_le_sum hpt
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at hsum_all
  rw [← hG, ← hswap, ← hT] at hsum_all
  linarith [hSqSum, hsq_card, hErr]

/-! ### Section 2: Upper sieve bound `win_A2_upper` on `(X, winU X]` -/

section WinA2

open Taske724d7d203de1af512de02c5_chen_A2_upper_aux
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2PerP

noncomputable def winPerPSieve (X p y : ℕ) : BoundingSieve where
  support := (Finset.Ioc (X / p) (winU X / p)).filter (fun m => (p * m + 2).Prime)
  prodPrimes := a2OddProd y
  prodPrimes_squarefree := a2OddProd_squarefree y
  weights := fun m => Real.log ((p * m + 2 : ℕ) : ℝ)
  weights_nonneg := fun m => Real.log_natCast_nonneg _
  totalMass := (((winA1U X : ℕ) : ℝ) - ((winA1L X : ℕ) : ℝ)) / ((p : ℝ) - 1)
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime := by
    intro q hq _
    rw [progressionDensity_prime hq]
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
    exact div_pos one_pos (by linarith)
  nu_lt_one_of_prime := by
    intro q hq hdiv
    have hmem : q ∈ a2OddPrimes y := by
      rw [← a2OddProd_factors]
      exact Nat.mem_primeFactors.mpr ⟨hq, hdiv, (a2OddProd_squarefree y).ne_zero⟩
    have h3 : 3 ≤ q := (a2_mem_oddPrimes hmem).2.1
    rw [progressionDensity_prime hq]
    have h2 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h3
    exact (div_lt_one (by linarith)).mpr (by linarith)

lemma winPerP_multSum_eq {X p y d : ℕ} (hp : 2 ≤ p) (hd : d ∣ a2OddProd y) :
    (winPerPSieve X p y).multSum d =
      bvAPMass bvPrimeWeight (winA1L X) (winA1U X) (p * d) 2 := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (a2OddProd_pos y)
  have hsupp : (winPerPSieve X p y).multSum d =
      ∑ m ∈ ((Finset.Ioc (X / p) (winU X / p)).filter (fun m => (p * m + 2).Prime)).filter
        (fun m => d ∣ m), Real.log ((p * m + 2 : ℕ) : ℝ) := by
    change (∑ m ∈ (Finset.Ioc (X / p) (winU X / p)).filter (fun m => (p * m + 2).Prime),
      if d ∣ m then Real.log ((p * m + 2 : ℕ) : ℝ) else 0) = _
    rw [Finset.sum_filter, Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h1 : (p * m + 2).Prime <;> by_cases h2 : d ∣ m <;> simp [h1, h2]
  have himg : ((Finset.Ioc (X / p) (winU X / p)).filter (fun m => (p * m + 2).Prime)).filter
        (fun m => d ∣ m) =
      ((Finset.Ioc ((X / p) / d) ((winU X / p) / d)).filter
        (fun k => (p * (d * k) + 2).Prime)).image (fun k => d * k) := by
    ext m
    constructor
    · intro hm
      obtain ⟨hm1, hdiv⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm2, hpr⟩ := Finset.mem_filter.mp hm1
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm2
      have hk : (X / p) / d < m / d ∧ m / d ≤ (winU X / p) / d :=
        (mem_Ioc_div_iff hd0 (A := X / p) (B := winU X / p) (k := m / d)).mpr
          ⟨by rw [Nat.mul_div_cancel' hdiv]; exact h1,
           by rw [Nat.mul_div_cancel' hdiv]; exact h2⟩
      refine Finset.mem_image.mpr ⟨m / d, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hk, ?_⟩,
        Nat.mul_div_cancel' hdiv⟩
      rw [Nat.mul_div_cancel' hdiv]
      exact hpr
    · intro hm
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hk1, hpr⟩ := Finset.mem_filter.mp hk
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk1
      have hkk := (mem_Ioc_div_iff hd0 (A := X / p) (B := winU X / p) (k := k)).mp ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hkk.1, hkk.2⟩, hpr⟩,
        dvd_mul_right d k⟩
  rw [hsupp, himg, Finset.sum_image]
  · have hpt : (∑ k ∈ (Finset.Ioc ((X / p) / d) ((winU X / p) / d)).filter
        (fun k => (p * (d * k) + 2).Prime), Real.log ((p * (d * k) + 2 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Ioc ((X / p) / d) ((winU X / p) / d), bvPrimeWeight (p * (d * k) + 2) := by
      rw [Finset.sum_filter]; rfl
    refine hpt.trans ?_
    have himg2 : (Finset.Ioc (winA1L X) (winA1U X)).filter (fun n => n % (p * d) = 2 % (p * d)) =
        (Finset.Ioc ((X / p) / d) ((winU X / p) / d)).image (fun k => p * d * k + 2) := by
      ext n
      constructor
      · intro hn
        obtain ⟨hn1, hmod⟩ := Finset.mem_filter.mp hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn1
        have hn2 : 2 ≤ n := by unfold winA1L at h1; omega
        have hdvd : p * d ∣ n - 2 := (Nat.modEq_iff_dvd' hn2).mp hmod.symm
        have hpd2 : p * d * ((n - 2) / (p * d)) = n - 2 := Nat.mul_div_cancel' hdvd
        have hk1 : X / p < d * ((n - 2) / (p * d)) ∧ d * ((n - 2) / (p * d)) ≤ winU X / p := by
          refine (mem_Ioc_div_iff (by omega : 0 < p) (A := X) (B := winU X)
            (k := d * ((n - 2) / (p * d)))).mpr ⟨?_, ?_⟩
          · rw [← Nat.mul_assoc, hpd2]; unfold winA1L at h1; omega
          · rw [← Nat.mul_assoc, hpd2]; unfold winA1U at h2; omega
        have hk2 := (mem_Ioc_div_iff hd0 (A := X / p) (B := winU X / p)
          (k := (n - 2) / (p * d))).mpr hk1
        refine Finset.mem_image.mpr ⟨(n - 2) / (p * d), Finset.mem_Ioc.mpr hk2, ?_⟩
        rw [hpd2]; omega
      · intro hn
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
        have hk1 := (mem_Ioc_div_iff hd0 (A := X / p) (B := winU X / p) (k := k)).mp ⟨h1, h2⟩
        have hmul := (mem_Ioc_div_iff (by omega : 0 < p) (A := X) (B := winU X) (k := d * k)).mp
          ⟨hk1.1, hk1.2⟩
        have hmul' : X < p * d * k ∧ p * d * k ≤ winU X := by rw [Nat.mul_assoc]; exact hmul
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
        · unfold winA1L; omega
        · unfold winA1U; omega
        · rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    have hconv : (∑ k ∈ Finset.Ioc ((X / p) / d) ((winU X / p) / d),
        bvPrimeWeight (p * (d * k) + 2)) =
        ∑ k ∈ Finset.Ioc ((X / p) / d) ((winU X / p) / d), bvPrimeWeight (p * d * k + 2) := by
      refine Finset.sum_congr rfl fun k _ => by rw [Nat.mul_assoc]
    rw [hconv]
    unfold bvAPMass
    rw [himg2]
    symm
    apply Finset.sum_image
    intro a _ b _ h
    dsimp only at h
    exact Nat.mul_left_cancel (Nat.mul_pos (by omega) hd0) (by omega : p * d * a = p * d * b)
  · intro a _ b _ h
    dsimp only at h
    exact Nat.mul_left_cancel hd0 h

lemma winPerP_sifted_ge {X p y : ℕ} (hX : 4 ≤ X) (hpp : p.Prime)
    (hpz : winZ X ≤ p) (hy : y ≤ winZ X) :
    ((winShifted X p).card : ℝ) * Real.log (X : ℝ) ≤ (winPerPSieve X p y).siftedSum := by
  let S0 := (Finset.Ioc (X / p) (winU X / p)).filter
    (fun m => (p * m + 2).Prime ∧ ∀ q ∈ m.primeFactors, winZ X ≤ q)
  have hcard_eq : (winShifted X p).card = S0.card := by
    have himg : winShifted X p = S0.image (fun m => p * m) := by
      ext n
      constructor
      · intro hn
        obtain ⟨hnR, hpdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hnI, hnp2, hrough⟩ := Finset.mem_filter.mp hnR
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hnI
        have hmI : X / p < n / p ∧ n / p ≤ winU X / p :=
          (mem_Ioc_div_iff hpp.pos (A := X) (B := winU X) (k := n / p)).mpr
            ⟨by rw [Nat.mul_div_cancel' hpdvd]; exact h1,
             by rw [Nat.mul_div_cancel' hpdvd]; exact h2⟩
        refine Finset.mem_image.mpr ⟨n / p, Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr hmI, ?_, ?_⟩, Nat.mul_div_cancel' hpdvd⟩
        · rw [Nat.mul_div_cancel' hpdvd]; exact hnp2
        · intro q hq
          have hq' := Nat.mem_primeFactors.mp hq
          exact hrough q (Nat.mem_primeFactors.mpr ⟨hq'.1,
            dvd_trans hq'.2.1 (Nat.div_dvd_of_dvd hpdvd), by omega⟩)
      · intro hn
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hmI, hpm2, hmrough⟩ := Finset.mem_filter.mp hm
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hmI
        have hpm := (mem_Ioc_div_iff hpp.pos (A := X) (B := winU X) (k := m)).mp ⟨h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr hpm, hpm2, ?_⟩, dvd_mul_right p m⟩
        intro q hq
        have hq' := Nat.mem_primeFactors.mp hq
        rcases hq'.1.dvd_mul.mp hq'.2.1 with hqp | hqm
        · rw [(Nat.prime_dvd_prime_iff_eq hq'.1 hpp).mp hqp]; exact hpz
        · exact hmrough q (Nat.mem_primeFactors.mpr ⟨hq'.1, hqm, by
            intro hm0; rw [hm0, mul_zero] at hpm; omega⟩)
    rw [himg, Finset.card_image_of_injective _ (fun a b h => Nat.mul_left_cancel hpp.pos h)]
  have hsub : S0 ⊆ (winPerPSieve X p y).support.filter (fun m => Nat.Coprime (a2OddProd y) m) := by
    intro m hm
    obtain ⟨hmI, hpm2, hmrough⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmI, hpm2⟩, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let q := (Nat.gcd (a2OddProd y) m).minFac
    have hqP : q.Prime := Nat.minFac_prime hne
    have hqdP : q ∣ a2OddProd y := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hqdm : q ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hqlt : q < y := by
      have hmem : q ∈ a2OddPrimes y := by
        rw [← a2OddProd_factors]
        exact Nat.mem_primeFactors.mpr ⟨hqP, hqdP, (a2OddProd_squarefree y).ne_zero⟩
      exact (a2_mem_oddPrimes hmem).2.2
    have hm0 : m ≠ 0 := by
      have hpm := (mem_Ioc_div_iff hpp.pos (A := X) (B := winU X) (k := m)).mp
        (Finset.mem_Ioc.mp hmI)
      intro hm0; rw [hm0, mul_zero] at hpm; omega
    have hqz : winZ X ≤ q := hmrough q (Nat.mem_primeFactors.mpr ⟨hqP, hqdm, hm0⟩)
    omega
  rw [hcard_eq]
  change (S0.card : ℝ) * Real.log (X : ℝ) ≤
    ∑ m ∈ (winPerPSieve X p y).support,
      if Nat.Coprime (a2OddProd y) m then Real.log ((p * m + 2 : ℕ) : ℝ) else 0
  rw [← Finset.sum_filter]
  calc (S0.card : ℝ) * Real.log (X : ℝ)
      = ∑ _m ∈ S0, Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ S0, Real.log ((p * m + 2 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hpm := (mem_Ioc_div_iff hpp.pos (A := X) (B := winU X) (k := m)).mp
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1)
        exact Real.log_le_log (by exact_mod_cast (by omega : 0 < X))
          (by exact_mod_cast (by omega : X ≤ p * m + 2))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun m _ _ => Real.log_natCast_nonneg _)

lemma winPerP_rem_abs_le {X p y d : ℕ} (hX : 1 ≤ X) (hp : p.Prime) (hp2 : 2 < p)
    (hpy : y ≤ p) (hd : d ∣ a2OddProd y) :
    |(winPerPSieve X p y).rem d| ≤
      (endpointError (winA1U X : ℝ) (p * d) : ℝ) + (endpointError (winA1L X : ℝ) (p * d) : ℝ) +
        (Chebyshev.psi (winA1U X) - Chebyshev.theta (winA1U X)) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (a2OddProd_pos y)
  have hpd0 : 0 < p * d := Nat.mul_pos hp.pos hd0
  have hcop : Nat.Coprime p d := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdiv
    have hmem : p ∈ a2OddPrimes y := by
      rw [← a2OddProd_factors]
      exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hdiv hd, (a2OddProd_squarefree y).ne_zero⟩
    have := (a2_mem_oddPrimes hmem).2.2
    omega
  have hphi : ((p * d).totient : ℝ) = ((p : ℝ) - 1) * (d.totient : ℝ) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le]
    push_cast; ring
  have hphid : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hnu : (winPerPSieve X p y).nu d * (winPerPSieve X p y).totalMass =
      (((winA1U X : ℕ) : ℝ) - ((winA1L X : ℕ) : ℝ)) / ((p * d).totient : ℝ) := by
    change ((d.totient : ℝ))⁻¹ * ((((winA1U X : ℕ) : ℝ) - ((winA1L X : ℕ) : ℝ)) / ((p : ℝ) - 1)) = _
    rw [hphi]; field_simp
  have hrem : (winPerPSieve X p y).rem d =
      bvAPMass bvPrimeWeight (winA1L X) (winA1U X) (p * d) 2 -
        (((winA1U X : ℕ) : ℝ) - ((winA1L X : ℕ) : ℝ)) / ((p * d).totient : ℝ) := by
    rw [BoundingSieve.rem, hnu, winPerP_multSum_eq hp.two_le hd]
  have h2p : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have h2cop : Nat.Coprime 2 (p * d) := h2p.mul_right ((a2OddProd_coprime_two y).coprime_dvd_right hd)
  have h2mod : Nat.Coprime (2 % (p * d)) (p * d) :=
    (ZMod.coprime_mod_iff_coprime 2 (p * d)).mpr h2cop
  have hM : ((winA1U X : ℕ) : ℝ) / (p * d).totient - ((winA1L X : ℕ) : ℝ) / (p * d).totient =
      (((winA1U X : ℕ) : ℝ) - ((winA1L X : ℕ) : ℝ)) / (p * d).totient := by ring
  have hEu := endpointClassError_le (winA1U X) (Nat.mod_lt 2 hpd0) h2mod
  have hEl := endpointClassError_le (winA1L X) (Nat.mod_lt 2 hpd0) h2mod
  have hlu : winA1L X ≤ winA1U X := by
    unfold winA1L winA1U; have := winU_ge X hX; omega
  have h := bvAPMass_prime_error_from_prefix hlu le_rfl (p * d) 2 (fun y => (y : ℝ) / (p * d).totient)
  rw [hrem, ← hM]
  exact h.trans (add_le_add (add_le_add hEu hEl) le_rfl)

lemma winPerP_upper {K : ℝ} (hK : 2 ≤ K)
    (hlocal : ∀ X p y : ℕ, HasDimensionOneLocalProductBound (winPerPSieve X p y) K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ X p D : ℕ, ∀ s : ℝ, D₀ ≤ D → 2 ≤ D → 4 ≤ X → p.Prime → 2 < p → winZ X ≤ p →
      3 / 2 ≤ s → s ≤ 3 →
      let y := ⌈(D : ℝ) ^ (1 / s)⌉₊
      2 ≤ y → y ≤ winZ X →
      ((winShifted X p).card : ℝ) * Real.log (X : ℝ) ≤
        (2 * Real.exp Real.eulerMascheroniConstant / s + ε) * Taske724d7d203de1af512de02c5_V y *
            (winH X / ((p : ℝ) - 1)) +
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ a2OddProd y),
            ((endpointError (winA1U X : ℝ) (p * d) : ℝ) + (endpointError (winA1L X : ℝ) (p * d) : ℝ) +
              (Chebyshev.psi (winA1U X) - Chebyshev.theta (winA1U X))) := by
  obtain ⟨D₀, hgen⟩ := A2Upper.upper_general hK hε
  refine ⟨max D₀ 2, ?_⟩
  intro X p D s hD hD2 hX hpp hp2 hpz hs1 hs2 y hy2 hyz
  have hcut : ∀ q ∈ (a2OddProd y).primeFactors, q < y := by
    intro q hq; rw [a2OddProd_factors] at hq; exact (a2_mem_oddPrimes hq).2.2
  have hmain : (winPerPSieve X p y).mainSum (upperRosserWeight (a2OddProd y) D) ≤
      (2 * Real.exp Real.eulerMascheroniConstant / s + ε) *
        suzukiVProduct (winPerPSieve X p y) (y : ℝ) :=
    hgen D (le_trans (le_max_left _ _) hD) (winPerPSieve X p y) (hlocal X p y) s hs1 hs2 hy2 hcut
  have hyD : y ≤ D := by
    have h1 : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ D))
        ((div_le_one (by linarith)).mpr (by linarith))
    rw [Real.rpow_one] at h1
    exact Nat.ceil_le.mpr h1
  have hcert : IsUpperRosserCertificate (a2OddProd y) D :=
    upperRosserWeight_certificate (a2OddProd_squarefree y) (a2OddProd_squarefree y).ne_zero
      (by omega) (fun q hq => by have := hcut q hq; omega)
  have hsift := siftedSum_le_mainSum_add_upperErrSum_upperRosser (S := winPerPSieve X p y) D hcert
  have herr : upperErrSum (winPerPSieve X p y) D (upperRosserWeight (a2OddProd y) D) ≤
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ a2OddProd y),
        ((endpointError (winA1U X : ℝ) (p * d) : ℝ) + (endpointError (winA1L X : ℝ) (p * d) : ℝ) +
          (Chebyshev.psi (winA1U X) - Chebyshev.theta (winA1U X))) := by
    unfold upperErrSum
    calc _ ≤ ∑ d ∈ (a2OddProd y).divisors with d < D, |(winPerPSieve X p y).rem d| :=
          Finset.sum_le_sum fun d _ => mul_le_of_le_one_left (abs_nonneg _)
            (abs_upperRosserWeight_le_one _ _ _)
      _ ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ a2OddProd y), |(winPerPSieve X p y).rem d| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro d hd
            obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
            have hdv := Nat.mem_divisors.mp hd1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
              ⟨Nat.pos_of_dvd_of_pos hdv.1 (a2OddProd_pos y), Nat.le_of_lt hd2⟩, hdv.1⟩
          · intro d _ _; exact abs_nonneg _
      _ ≤ _ := Finset.sum_le_sum fun d hd =>
          winPerP_rem_abs_le (by omega) hpp hp2 (le_trans hyz hpz) (Finset.mem_filter.mp hd).2
  have htm : (winPerPSieve X p y).totalMass = winH X / ((p : ℝ) - 1) := by
    change (((winU X + 2 : ℕ) : ℝ) - ((X + 2 : ℕ) : ℝ)) / ((p : ℝ) - 1) =
      (((winU X : ℕ) : ℝ) - (X : ℝ)) / ((p : ℝ) - 1)
    push_cast; ring
  have hmass : 0 ≤ (winPerPSieve X p y).totalMass := by
    rw [htm]
    have hpm : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      linarith
    exact div_nonneg (winH_nonneg X (by omega)) hpm.le
  have hVeq : suzukiVProduct (winPerPSieve X p y) (y : ℝ) = Taske724d7d203de1af512de02c5_V y :=
    perP_suzukiVProduct (x := winU X) (p := p) (y := y)
  rw [hVeq] at hmain
  have hcard := winPerP_sifted_ge hX hpp hpz hyz
  calc ((winShifted X p).card : ℝ) * Real.log (X : ℝ)
      ≤ (winPerPSieve X p y).siftedSum := hcard
    _ ≤ (winPerPSieve X p y).totalMass *
          (winPerPSieve X p y).mainSum (upperRosserWeight (a2OddProd y) D) +
        upperErrSum (winPerPSieve X p y) D (upperRosserWeight (a2OddProd y) D) := hsift
    _ ≤ (winPerPSieve X p y).totalMass *
          ((2 * Real.exp Real.eulerMascheroniConstant / s + ε) * Taske724d7d203de1af512de02c5_V y) + _ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hmain hmass) herr
    _ = (2 * Real.exp Real.eulerMascheroniConstant / s + ε) * Taske724d7d203de1af512de02c5_V y *
          (winH X / ((p : ℝ) - 1)) + _ := by rw [htm]; ring

private noncomputable def wA2Dp (X p : ℕ) : ℕ :=
  ⌊(((winZ X : ℕ) : ℝ) ^ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0) / (p : ℝ)⌋₊

private noncomputable def wA2sp (X p : ℕ) : ℝ :=
  Real.log (wA2Dp X p : ℝ) / Real.log (winZ X : ℝ)

private noncomputable def wA2tp (X p : ℕ) : ℝ :=
  Real.log (p : ℝ) / Real.log (winZ X : ℝ)

private noncomputable def wA2yp (X p : ℕ) : ℕ :=
  if 3 / 2 ≤ wA2sp X p then winZ X else ⌈((wA2Dp X p : ℕ) : ℝ) ^ (2 / 3 : ℝ)⌉₊

private noncomputable def wA2P (X : ℕ) : Finset ℕ := (Finset.Icc (winZ X) (winRoot X)).filter Nat.Prime

private noncomputable def wA2G (X p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (wA2Dp X p)).filter (fun d => d ∣ a2OddProd (wA2yp X p))

private noncomputable def wA2E (X p : ℕ) : ℝ :=
  ∑ d ∈ wA2G X p,
    ((endpointError (winA1U X : ℝ) (p * d) : ℝ) + (endpointError (winA1L X : ℝ) (p * d) : ℝ) +
      (Chebyshev.psi (winA1U X) - Chebyshev.theta (winA1U X)))

private lemma wA2_exp_gamma_ge : (3 : ℝ) / 2 ≤ Real.exp Real.eulerMascheroniConstant := by
  have h0 : (1 : ℝ) / 2 ≤ Real.eulerMascheroniConstant :=
    le_of_lt Real.one_half_lt_eulerMascheroniConstant
  have h1 := Real.add_one_le_exp Real.eulerMascheroniConstant
  linarith

set_option maxHeartbeats 1600000 in
lemma winA2_perP_bound {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ wA2P X,
      ((winShifted X p).card : ℝ) * Real.log (X : ℝ) ≤
        (1 + η) * (2 * Real.exp Real.eulerMascheroniConstant /
            (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) *
          Taske724d7d203de1af512de02c5_V (winZ X) * (winH X / ((p : ℝ) - 1)) + wA2E X p := by
  obtain ⟨K, hK, hloc⟩ := A2Glue.perP_local
  obtain ⟨D₀, hupp⟩ := winPerP_upper hK (fun X p y => hloc (winU X) p y) (η / 8) (by positivity)
  obtain ⟨κ, hκ, hVcut⟩ := A2C.V_cutoff_two_sided
  obtain ⟨D0, hD0⟩ := hVcut (η / 32) (by positivity)
  have hlog : ∀ᶠ X : ℕ in atTop, 48 * Real.log 2 / η ≤ Real.log (winU X : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_winU)).eventually_ge_atTop _
  have hdp_ev : ∀ᶠ X : ℕ in atTop, ∀ p ∈ wA2P X, max (max (D₀ : ℝ) D0) 2 ≤ (wA2Dp X p : ℝ) := by
    have hpow : ∀ᶠ X : ℕ in atTop,
        max (max (D₀ : ℝ) D0) 2 + 1 ≤ (winU X : ℝ) ^ (1 / 10 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
        (tendsto_natCast_atTop_atTop.comp tendsto_winU)).eventually_ge_atTop _
    filter_upwards [hpow, eventually_ge_atTop 1000] with X hpow hX1000 p hp
    let U := winU X
    have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by have := winU_ge X (by omega); omega : 0 < U)
    have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by have := winU_ge X (by omega); omega : 1 ≤ U)
    have hpr : p ≤ winRoot X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    have hp_le : (p : ℝ) ≤ (U : ℝ) ^ (1 / 3 : ℝ) :=
      le_trans (Nat.cast_le.mpr hpr) (Nat.floor_le (by positivity))
    have hz_ge : (U : ℝ) ^ (1 / 8 : ℝ) ≤ (winZ X : ℝ) := Nat.le_ceil _
    have hs0 := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_eq
    have hZs : (U : ℝ) ^ (499 / 1000 : ℝ) ≤
        (winZ X : ℝ) ^ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 := by
      have h1 := Real.rpow_le_rpow (by positivity) hz_ge
        (by show (0 : ℝ) ≤ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0; rw [hs0]; norm_num)
      rw [← Real.rpow_mul hUpos.le, hs0, show (1 / 8 : ℝ) * (499 / 125) = 499 / 1000 by norm_num] at h1
      rw [hs0]; exact h1
    have hdiv : (U : ℝ) ^ (1 / 10 : ℝ) ≤
        (winZ X : ℝ) ^ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 / (p : ℝ) := by
      have hsub : (U : ℝ) ^ (499 / 1000 : ℝ) / (U : ℝ) ^ (1 / 3 : ℝ) =
          (U : ℝ) ^ (499 / 1000 - 1 / 3 : ℝ) := (Real.rpow_sub hUpos _ _).symm
      have hexp : (U : ℝ) ^ (1 / 10 : ℝ) ≤ (U : ℝ) ^ (499 / 1000 - 1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
      calc (U : ℝ) ^ (1 / 10 : ℝ)
          ≤ (U : ℝ) ^ (499 / 1000 : ℝ) / (U : ℝ) ^ (1 / 3 : ℝ) := hsub ▸ hexp
        _ ≤ (U : ℝ) ^ (499 / 1000 : ℝ) / (p : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hp_pos hp_le
        _ ≤ _ := div_le_div_of_nonneg_right hZs hp_pos.le
    have hfl : (winZ X : ℝ) ^ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 / (p : ℝ) - 1 <
        (wA2Dp X p : ℝ) := by
      unfold wA2Dp
      linarith [Nat.lt_floor_add_one
        ((winZ X : ℝ) ^ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 / (p : ℝ))]
    linarith
  filter_upwards [hlog, hdp_ev, eventually_ge_atTop 1000] with X hlog hdp hX1000 p hp
  let U := winU X
  have hU1000 : 1000 ≤ U := le_trans hX1000 (winU_ge X (by omega))
  obtain ⟨hp1, hpp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hzp, hpr⟩ := Finset.mem_Icc.mp hp1
  have hz3 : 3 ≤ winZ X := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds hU1000).1
  have hdpR : max (max (D₀ : ℝ) D0) 2 ≤ (wA2Dp X p : ℝ) := hdp p hp
  have hD2r : (2 : ℝ) ≤ (wA2Dp X p : ℝ) := le_trans (le_max_right _ _) hdpR
  have hDpos : 0 < wA2Dp X p := by exact_mod_cast (by linarith : (0 : ℝ) < (wA2Dp X p : ℝ))
  have hD2 : 2 ≤ wA2Dp X p := by exact_mod_cast hD2r
  have hD0' : D₀ ≤ wA2Dp X p := by
    exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hdpR)
  have hD0r : D0 ≤ (wA2Dp X p : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hdpR
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hlogU : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
  have hzpos : (0 : ℝ) < (winZ X : ℝ) := by exact_mod_cast (by omega : 0 < winZ X)
  have hlogz : 0 < Real.log (winZ X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < winZ X))
  have hlogz8 : Real.log (U : ℝ) / 8 ≤ Real.log (winZ X : ℝ) := by
    have h1 : Real.log ((U : ℝ) ^ (1 / 8 : ℝ)) ≤ Real.log (winZ X : ℝ) :=
      Real.log_le_log (Real.rpow_pos_of_pos hUpos _) (Nat.le_ceil _)
    rw [Real.log_rpow hUpos] at h1; linarith
  have hlogp_hi : Real.log (p : ℝ) ≤ Real.log (U : ℝ) / 3 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
    have h1 : (p : ℝ) ≤ (U : ℝ) ^ (1 / 3 : ℝ) :=
      le_trans (Nat.cast_le.mpr hpr) (Nat.floor_le (by positivity))
    have h2 := Real.log_le_log hp_pos h1
    rw [Real.log_rpow hUpos] at h2; linarith
  have ht1 : 1 ≤ wA2tp X p := by
    unfold wA2tp
    rw [one_le_div hlogz]
    exact Real.log_le_log hzpos (by exact_mod_cast hzp)
  have ht2 : wA2tp X p ≤ 8 / 3 := by
    unfold wA2tp
    rw [div_le_iff₀ hlogz]
    linarith
  have hs0_eq := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_eq
  have hs0t : (497 : ℝ) / 375 ≤
      Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p := by rw [hs0_eq]; linarith
  have hs0tpos : 0 < Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hDp_le : (wA2Dp X p : ℝ) ≤
      (winZ X : ℝ) ^ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 / (p : ℝ) :=
    Nat.floor_le (by positivity)
  have hDp_ge : (winZ X : ℝ) ^ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 / (p : ℝ) / 2 ≤
      (wA2Dp X p : ℝ) := by
    have hlt := Nat.lt_floor_add_one
      ((winZ X : ℝ) ^ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 / (p : ℝ))
    change _ < (wA2Dp X p : ℝ) + 1 at hlt
    linarith
  have hlogD : 0 < Real.log (wA2Dp X p : ℝ) := Real.log_pos (by linarith)
  have hsp_up : wA2sp X p ≤ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p := by
    unfold wA2sp wA2tp
    have h1 := Real.log_le_log (by exact_mod_cast hDpos) hDp_le
    rw [Real.log_div (Real.rpow_pos_of_pos hzpos _).ne' hp_pos.ne', Real.log_rpow hzpos] at h1
    rw [div_le_iff₀ hlogz, sub_mul, div_mul_cancel₀ _ hlogz.ne']
    linarith
  have hsp_low : Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p -
      Real.log 2 / Real.log (winZ X : ℝ) ≤ wA2sp X p := by
    unfold wA2sp wA2tp
    have h1 := Real.log_le_log (by positivity) hDp_ge
    rw [Real.log_div (by positivity) two_ne_zero,
      Real.log_div (Real.rpow_pos_of_pos hzpos _).ne' hp_pos.ne', Real.log_rpow hzpos] at h1
    rw [le_div_iff₀ hlogz, sub_mul, sub_mul, div_mul_cancel₀ _ hlogz.ne', div_mul_cancel₀ _ hlogz.ne']
    linarith
  have hlog2z : Real.log 2 / Real.log (winZ X : ℝ) ≤ η / 6 := by
    rw [div_le_iff₀ hlogz]
    change 48 * Real.log 2 / η ≤ Real.log (U : ℝ) at hlog
    have h48 : (48 * Real.log 2 / η) / 8 = 6 * Real.log 2 / η := by ring
    have h1 : 6 * Real.log 2 / η ≤ Real.log (winZ X : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ η / 6)
    have h3 : (η / 6) * (6 * Real.log 2 / η) = Real.log 2 := by field_simp [hη.ne']
    linarith
  have hsp_ge : (1 - η / 2) *
      (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p) ≤ wA2sp X p := by
    nlinarith [hsp_low, hlog2z, hs0t]
  have hsp_pos : 0 < wA2sp X p := by nlinarith [hsp_ge, hs0tpos, hη1]
  have hsp_le3 : wA2sp X p ≤ 3 := by rw [hs0_eq] at hsp_up; linarith
  have hinv : 1 / wA2sp X p ≤
      (1 + η) / (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p) := by
    rw [div_le_div_iff₀ hsp_pos hs0tpos]
    have hkey : 1 ≤ (1 + η) * (1 - η / 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hkey hs0tpos.le,
      mul_le_mul_of_nonneg_left hsp_ge (by linarith : (0 : ℝ) ≤ 1 + η)]
  have hceil : ⌈((wA2Dp X p : ℕ) : ℝ) ^ (1 / wA2sp X p)⌉₊ = winZ X := by
    have hDpos' : (0 : ℝ) < (wA2Dp X p : ℝ) := by exact_mod_cast hDpos
    have hpow_eq : ((wA2Dp X p : ℕ) : ℝ) ^ (1 / wA2sp X p) = (winZ X : ℝ) := by
      rw [← Real.exp_log (Real.rpow_pos_of_pos hDpos' _), Real.log_rpow hDpos']
      have harg : (1 / wA2sp X p) * Real.log (wA2Dp X p : ℝ) = Real.log (winZ X : ℝ) := by
        unfold wA2sp; field_simp [hlogD.ne', hlogz.ne']
      rw [harg, Real.exp_log hzpos]
    rw [hpow_eq, Nat.ceil_natCast]
  have hmass_nn : 0 ≤ winH X / ((p : ℝ) - 1) := by
    have hpm : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
      linarith
    exact div_nonneg (winH_nonneg X (by omega)) hpm.le
  by_cases hs : 3 / 2 ≤ wA2sp X p
  · have hmain := hupp X p (wA2Dp X p) (wA2sp X p) hD0' hD2 (by omega) hpp (by omega) hzp
      hs hsp_le3 (by rw [hceil]; omega) (by rw [hceil])
    rw [hceil] at hmain
    have hcoeff : 2 * Real.exp Real.eulerMascheroniConstant / wA2sp X p + η / 8 ≤
        (1 + η) * (2 * Real.exp Real.eulerMascheroniConstant /
          (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) := by
      have hexp := wA2_exp_gamma_ge
      have h1 : 2 * Real.exp Real.eulerMascheroniConstant / wA2sp X p ≤
          (1 + η / 2) * (2 * Real.exp Real.eulerMascheroniConstant /
            (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) := by
        have hstep : 1 / wA2sp X p ≤ (1 + η / 2) /
            (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p) := by
          rw [div_le_div_iff₀ hsp_pos hs0tpos]
          have hA : (1 - η / 4) *
              (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p) ≤ wA2sp X p := by
            nlinarith [hsp_low, hlog2z, hs0t]
          have hB : 1 ≤ (1 + η / 2) * (1 - η / 4) := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hB hs0tpos.le,
            mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 1 + η / 2)]
        have := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 * Real.exp Real.eulerMascheroniConstant)
        linarith [show 2 * Real.exp Real.eulerMascheroniConstant * (1 / wA2sp X p) =
          2 * Real.exp Real.eulerMascheroniConstant / wA2sp X p by ring,
          show 2 * Real.exp Real.eulerMascheroniConstant * ((1 + η / 2) /
            (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) =
            (1 + η / 2) * (2 * Real.exp Real.eulerMascheroniConstant /
              (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) by ring]
      have h2 : η / 8 ≤ (η / 2) * (2 * Real.exp Real.eulerMascheroniConstant /
          (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) := by
        have hden : Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p ≤ 3 := by
          rw [hs0_eq]; linarith
        have hq : 1 ≤ 2 * Real.exp Real.eulerMascheroniConstant /
            (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p) := by
          rw [one_le_div hs0tpos]; linarith
        nlinarith
      linarith
    have hE : (∑ d ∈ (Finset.Icc 1 (wA2Dp X p)).filter (fun d => d ∣ a2OddProd (winZ X)),
        ((endpointError (winA1U X : ℝ) (p * d) : ℝ) + (endpointError (winA1L X : ℝ) (p * d) : ℝ) +
          (Chebyshev.psi (winA1U X) - Chebyshev.theta (winA1U X)))) = wA2E X p := by
      unfold wA2E wA2G; simp only [wA2yp, if_pos hs]
    rw [hE] at hmain
    have hVnn : 0 ≤ Taske724d7d203de1af512de02c5_V (winZ X) :=
      (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_pos hz3).le
    calc ((winShifted X p).card : ℝ) * Real.log (X : ℝ)
        ≤ _ := hmain
      _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hVnn) hmass_nn) le_rfl
  · push_neg at hs
    have hy_le_z : ⌈((wA2Dp X p : ℕ) : ℝ) ^ (2 / 3 : ℝ)⌉₊ ≤ winZ X := by
      rw [← hceil]
      refine Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (wA2Dp X p : ℝ)) ?_)
      rw [div_le_div_iff₀ (by norm_num) hsp_pos]; linarith
    have hy2 : 2 ≤ ⌈((wA2Dp X p : ℕ) : ℝ) ^ (2 / 3 : ℝ)⌉₊ := by
      have h1 : (1 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
      have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (wA2Dp X p : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hD2r (by norm_num)
      have h3 : (1 : ℝ) < (⌈(wA2Dp X p : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℝ) :=
        lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (Nat.le_ceil _)
      have h4 : 1 < ⌈(wA2Dp X p : ℝ) ^ (2 / 3 : ℝ)⌉₊ := by exact_mod_cast h3
      omega
    have hmain := hupp X p (wA2Dp X p) (3 / 2) hD0' hD2 (by omega) hpp (by omega) hzp
      le_rfl (by norm_num) (by simpa [one_div] using hy2) (by simpa [one_div] using hy_le_z)
    have hinv32 : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
    rw [hinv32] at hmain
    have hVhi := (hD0 (wA2Dp X p : ℝ) hD0r (3 / 2) (by norm_num) (by norm_num)).2
    have hVlo := (hD0 (wA2Dp X p : ℝ) hD0r (wA2sp X p)
      (by nlinarith [hsp_ge, hs0t, hη1]) (by linarith)).1
    rw [hinv32] at hVhi
    rw [hceil] at hVlo
    have hprod_le : (2 * Real.exp Real.eulerMascheroniConstant / (3 / 2 : ℝ) + η / 8) *
          Taske724d7d203de1af512de02c5_V ⌈((wA2Dp X p : ℕ) : ℝ) ^ (2 / 3 : ℝ)⌉₊ ≤
        (1 + η) * (2 * Real.exp Real.eulerMascheroniConstant /
            (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) *
          Taske724d7d203de1af512de02c5_V (winZ X) := by
      have hexp := wA2_exp_gamma_ge
      have h1 : (2 * Real.exp Real.eulerMascheroniConstant / (3 / 2 : ℝ) + η / 8) *
            Taske724d7d203de1af512de02c5_V ⌈((wA2Dp X p : ℕ) : ℝ) ^ (2 / 3 : ℝ)⌉₊ ≤
          (2 * Real.exp Real.eulerMascheroniConstant / (3 / 2 : ℝ) + η / 8) *
            ((1 + η / 32) * κ * (3 / 2) / Real.log (wA2Dp X p : ℝ)) :=
        mul_le_mul_of_nonneg_left hVhi (by positivity)
      have h2 : (1 + η) * (1 - η / 2) * (1 - η / 32) * 2 * Real.exp Real.eulerMascheroniConstant *
            κ / Real.log (wA2Dp X p : ℝ) ≤
          (1 + η) * (2 * Real.exp Real.eulerMascheroniConstant /
              (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) *
            Taske724d7d203de1af512de02c5_V (winZ X) := by
        have hq1 : (1 - η / 2) * (2 * Real.exp Real.eulerMascheroniConstant) ≤
            wA2sp X p * (2 * Real.exp Real.eulerMascheroniConstant /
              (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) := by
          have h := mul_le_mul_of_nonneg_right hsp_ge
            (div_nonneg (by positivity : 0 ≤ 2 * Real.exp Real.eulerMascheroniConstant) hs0tpos.le)
          have hl : (1 - η / 2) * (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p) *
              (2 * Real.exp Real.eulerMascheroniConstant /
                (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) =
              (1 - η / 2) * (2 * Real.exp Real.eulerMascheroniConstant) := by
            field_simp [hs0tpos.ne']
          linarith
        have hq2 := mul_le_mul_of_nonneg_right hq1
          (mul_nonneg (by linarith : 0 ≤ 1 - η / 32) (div_nonneg hκ.le hlogD.le))
        have hq3 : (1 + η) * (wA2sp X p * (2 * Real.exp Real.eulerMascheroniConstant /
              (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) *
              ((1 - η / 32) * (κ / Real.log (wA2Dp X p : ℝ)))) ≤
            (1 + η) * (2 * Real.exp Real.eulerMascheroniConstant /
              (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) *
            Taske724d7d203de1af512de02c5_V (winZ X) := by
          have heq : (1 + η) * (wA2sp X p * (2 * Real.exp Real.eulerMascheroniConstant /
              (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) *
              ((1 - η / 32) * (κ / Real.log (wA2Dp X p : ℝ)))) =
              (1 + η) * (2 * Real.exp Real.eulerMascheroniConstant /
                (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) *
              ((1 - η / 32) * κ * wA2sp X p / Real.log (wA2Dp X p : ℝ)) := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left hVlo (by positivity)
        have hq4 := mul_le_mul_of_nonneg_left hq2 (by linarith : 0 ≤ 1 + η)
        linarith [show (1 + η) * ((1 - η / 2) * (2 * Real.exp Real.eulerMascheroniConstant) *
            ((1 - η / 32) * (κ / Real.log (wA2Dp X p : ℝ)))) =
            (1 + η) * (1 - η / 2) * (1 - η / 32) * 2 * Real.exp Real.eulerMascheroniConstant *
              κ / Real.log (wA2Dp X p : ℝ) by ring]
      have hcore : ((4 / 3) * Real.exp Real.eulerMascheroniConstant + η / 8) * (3 / 2) *
          (1 + η / 32) ≤
          (1 + η) * (1 - η / 2) * (1 - η / 32) * 2 * Real.exp Real.eulerMascheroniConstant := by
        have hE1 : ((4 / 3) * Real.exp Real.eulerMascheroniConstant + η / 8) * (3 / 2) =
            2 * Real.exp Real.eulerMascheroniConstant + 3 * η / 16 := by ring
        have hE2 : 3 * η / 16 ≤ Real.exp Real.eulerMascheroniConstant * η / 8 := by nlinarith
        have hE3 : 2 * Real.exp Real.eulerMascheroniConstant + 3 * η / 16 ≤
            2 * Real.exp Real.eulerMascheroniConstant * (1 + η / 16) := by nlinarith
        have hE4 : (1 + η / 16) * (1 + η / 32) ≤ 1 + η / 8 := by nlinarith
        have hE5 : 1 + η / 4 ≤ (1 + η) * (1 - η / 2) := by nlinarith
        have hE6 : 1 + η / 8 ≤ (1 + η / 4) * (1 - η / 32) := by nlinarith
        have hE7 : (1 + η / 4) * (1 - η / 32) ≤ (1 + η) * (1 - η / 2) * (1 - η / 32) :=
          mul_le_mul_of_nonneg_right hE5 (by linarith)
        calc ((4 / 3) * Real.exp Real.eulerMascheroniConstant + η / 8) * (3 / 2) * (1 + η / 32)
            = (2 * Real.exp Real.eulerMascheroniConstant + 3 * η / 16) * (1 + η / 32) := by rw [hE1]
          _ ≤ 2 * Real.exp Real.eulerMascheroniConstant * (1 + η / 16) * (1 + η / 32) :=
              mul_le_mul_of_nonneg_right hE3 (by linarith)
          _ = 2 * Real.exp Real.eulerMascheroniConstant * ((1 + η / 16) * (1 + η / 32)) := by ring
          _ ≤ 2 * Real.exp Real.eulerMascheroniConstant * (1 + η / 8) :=
              mul_le_mul_of_nonneg_left hE4 (by positivity)
          _ ≤ 2 * Real.exp Real.eulerMascheroniConstant * ((1 + η) * (1 - η / 2) * (1 - η / 32)) :=
              mul_le_mul_of_nonneg_left (le_trans hE6 hE7) (by positivity)
          _ = _ := by ring
      have hnum := mul_le_mul_of_nonneg_right hcore (div_nonneg hκ.le hlogD.le)
      linarith [show (2 * Real.exp Real.eulerMascheroniConstant / (3 / 2 : ℝ) + η / 8) *
          ((1 + η / 32) * κ * (3 / 2) / Real.log (wA2Dp X p : ℝ)) =
          ((4 / 3) * Real.exp Real.eulerMascheroniConstant + η / 8) * (3 / 2) *
            (1 + η / 32) * (κ / Real.log (wA2Dp X p : ℝ)) by ring,
        show (1 + η) * (1 - η / 2) * (1 - η / 32) * 2 * Real.exp Real.eulerMascheroniConstant *
          (κ / Real.log (wA2Dp X p : ℝ)) =
          (1 + η) * (1 - η / 2) * (1 - η / 32) * 2 * Real.exp Real.eulerMascheroniConstant *
            κ / Real.log (wA2Dp X p : ℝ) by ring]
    have hE : (∑ d ∈ (Finset.Icc 1 (wA2Dp X p)).filter
        (fun d => d ∣ a2OddProd ⌈((wA2Dp X p : ℕ) : ℝ) ^ (2 / 3 : ℝ)⌉₊),
        ((endpointError (winA1U X : ℝ) (p * d) : ℝ) + (endpointError (winA1L X : ℝ) (p * d) : ℝ) +
          (Chebyshev.psi (winA1U X) - Chebyshev.theta (winA1U X)))) = wA2E X p := by
      unfold wA2E wA2G; simp only [wA2yp, if_neg (not_le.mpr hs)]
    rw [hE] at hmain
    exact hmain.trans (add_le_add (mul_le_mul_of_nonneg_right hprod_le hmass_nn) le_rfl)

set_option maxHeartbeats 1600000 in
lemma winA2_error_sum : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    (∑ p ∈ wA2P X, wA2E X p) ≤ C * (winU X : ℝ) * (Real.log (winU X : ℝ)) ^ (-(4 : ℝ)) := by
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf (999 / 2000) 4 (by norm_num) (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hBV
  have hpp := tendsto_winU.eventually (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_pp_cost 4 (by norm_num))
  obtain ⟨cM, hcM, hMert⟩ := Taske724d7d203de1af512de02c5_chen_triple_size_aux_mertens
  have hlog : ∀ᶠ X : ℕ in atTop,
      max (2000 * (6 * Real.log 2)) (2 * cM / Real.log 2 * 24 + 24) ≤ Real.log (winU X : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_winU)).eventually_ge_atTop _
  refine ⟨2 * (32 * M + 6), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * ⌈T⌉₊ + 1000), hpp, hlog,
    tendsto_winU.eventually Taske724d7d203de1af512de02c5_chen_triple_size_aux_facts]
    with X hXT hpp hlog hfacts
  let U := winU X
  have hXU : X ≤ U := winU_ge X (by omega)
  have hU1000 : 1000 ≤ U := by omega
  have hU2 : 2 ≤ U := by omega
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hU1R : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : 1 ≤ U)
  have hlogU : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
  have hz3 : 3 ≤ winZ X := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds hU1000).1
  let Z := (winZ X : ℝ)
  let Zs := Z ^ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0
  let l := winA1L X
  let u := winA1U X
  have hZpos : 0 < Z := by dsimp [Z]; exact_mod_cast (by omega : 0 < winZ X)
  have hZspos : 0 < Zs := Real.rpow_pos_of_pos hZpos _
  have h2le : (2 : ℝ) ≤ Zs := by
    have h1 : (2 : ℝ) ≤ Z := by dsimp [Z]; exact_mod_cast (by omega : 2 ≤ winZ X)
    have h0 : (2 : ℝ) ≤ (2 : ℝ) ^ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by show (1 : ℝ) ≤ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0
            rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_eq]; norm_num)
      rwa [Real.rpow_one] at this
    exact h0.trans (Real.rpow_le_rpow (by norm_num) h1
      (by show (0 : ℝ) ≤ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0
          rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_eq]; norm_num))
  have hlogZ : Real.log Z ≤ Real.log (U : ℝ) / 8 + Real.log 2 := by
    have h1 : Z ≤ 2 * (U : ℝ) ^ (1 / 8 : ℝ) := by
      have h2 : Z < (U : ℝ) ^ (1 / 8 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3 : (1 : ℝ) ≤ (U : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hU1R (by norm_num)
      linarith
    have h4 := Real.log_le_log hZpos h1
    rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hUR _).ne', Real.log_rpow hUR] at h4
    linarith
  have hlpos : (0 : ℝ) < (l : ℝ) := by dsimp [l, winA1L]; positivity
  have hlogl : Real.log (U : ℝ) - Real.log 2 ≤ Real.log (l : ℝ) := by
    have h1 : (U : ℝ) / 2 ≤ (l : ℝ) := by
      dsimp [l, winA1L]; push_cast; linarith [win_half_U_le_X X (by omega)]
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_div hUR.ne' two_ne_zero] at h2
  have hZs_le : 2 * Zs ≤ (l : ℝ) ^ (999 / 2000 : ℝ) := by
    rw [← Real.log_le_log_iff (mul_pos two_pos hZspos) (Real.rpow_pos_of_pos hlpos _),
      Real.log_mul two_ne_zero hZspos.ne', Real.log_rpow hZpos, Real.log_rpow hlpos]
    have hs0e := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_eq
    have hlog6 : 2000 * (6 * Real.log 2) ≤ Real.log (U : ℝ) := le_trans (le_max_left _ _) hlog
    rw [hs0e] at *
    have hA : (499 / 125 : ℝ) * Real.log Z ≤ (499 / 125 : ℝ) * (Real.log (U : ℝ) / 8 + Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogZ (by norm_num)
    have hB : (999 / 2000 : ℝ) * (Real.log (U : ℝ) - Real.log 2) ≤ (999 / 2000 : ℝ) * Real.log (l : ℝ) :=
      mul_le_mul_of_nonneg_left hlogl (by norm_num)
    linarith
  have hrec : (∑ p ∈ wA2P X, (1 : ℝ) / (p : ℝ)) ≤ 3 := by
    obtain ⟨_, hL100, hroot4, hz4, hrootle, _, _, hzlog, hzr⟩ := hfacts
    change (4 : ℝ) ≤ (winRoot X : ℝ) at hroot4
    change (4 : ℝ) ≤ (winZ X : ℝ) - 1 at hz4
    change (winRoot X : ℝ) ≤ (U : ℝ) ^ (1 / 3 : ℝ) at hrootle
    change (1 / 9 : ℝ) * Real.log (U : ℝ) ≤ Real.log ((winZ X : ℝ) - 1) at hzlog
    change winZ X ≤ winRoot X at hzr
    change 100 ≤ Real.log (U : ℝ) at hL100
    have h1 : wA2P X = (Finset.Ioc (winZ X - 1) (winRoot X)).filter Nat.Prime := by
      ext p; simp only [wA2P, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h2, h3⟩, hp⟩; exact ⟨⟨by omega, h3⟩, hp⟩
      · rintro ⟨⟨h2, h3⟩, hp⟩; exact ⟨⟨by omega, h3⟩, hp⟩
    rw [h1]
    have hza : ((winZ X - 1 : ℕ) : ℝ) = (winZ X : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ winZ X), Nat.cast_one]
    have hlogb : Real.log ((winRoot X : ℕ) : ℝ) ≤ Real.log (U : ℝ) / 3 := by
      have h2 := Real.log_le_log (by linarith [hroot4]) hrootle
      rw [Real.log_rpow hUR] at h2; linarith
    have hlogU_big : 2 * cM / Real.log 2 * 24 + 24 ≤ Real.log (U : ℝ) := le_trans (le_max_right _ _) hlog
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hroot2 : 2 ≤ winRoot X := by exact_mod_cast (by linarith [hroot4] : (2 : ℝ) ≤ (winRoot X : ℝ))
    have hz1_2 : 2 ≤ winZ X - 1 := by
      exact_mod_cast (by rw [hza]; linarith [hz4] : (2 : ℝ) ≤ ((winZ X - 1 : ℕ) : ℝ))
    have hM1 := (abs_le.mp (hMert (winRoot X) hroot2)).2
    have hM2 := (abs_le.mp (hMert (winZ X - 1) hz1_2)).1
    have hdiff_sum :
        (∑ p ∈ (Finset.Ioc (winZ X - 1) (winRoot X)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum (winRoot X) -
        GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum (winZ X - 1) := by
      unfold GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum
      have hsub : GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo (winZ X - 1) ⊆
          GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo (winRoot X) := by
        intro q hq
        rw [GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo] at hq ⊢
        exact ⟨hq.1, by omega⟩
      have hsdiff :
          GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo (winRoot X) \
          GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.primesUpTo (winZ X - 1) =
          (Finset.Ioc (winZ X - 1) (winRoot X)).filter Nat.Prime := by
        ext q
        simp only [Finset.mem_sdiff,
          GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo,
          Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hp, h1⟩, h2⟩; exact ⟨⟨by by_contra h; exact h2 ⟨hp, by omega⟩, h1⟩, hp⟩
        · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨hp, h2⟩, fun h => by omega⟩
      rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
    rw [hdiff_sum]
    have hlogz_lo : Real.log (U : ℝ) / 16 ≤ Real.log ((winZ X - 1 : ℕ) : ℝ) := by
      rw [hza]; linarith [hzlog, hL100]
    have hlogz_pos : 0 < Real.log ((winZ X - 1 : ℕ) : ℝ) := by linarith
    have hlogr_pos : 0 < Real.log ((winRoot X : ℕ) : ℝ) :=
      Real.log_pos (by linarith [hroot4])
    have hlogr_le : Real.log ((winRoot X : ℕ) : ℝ) ≤ 6 * Real.log ((winZ X - 1 : ℕ) : ℝ) := by linarith
    have hll : Real.log (Real.log ((winRoot X : ℕ) : ℝ)) -
        Real.log (Real.log ((winZ X - 1 : ℕ) : ℝ)) ≤ Real.log 6 := by
      rw [← Real.log_div hlogr_pos.ne' hlogz_pos.ne']
      exact Real.log_le_log (div_pos hlogr_pos hlogz_pos) ((div_le_iff₀ hlogz_pos).mpr hlogr_le)
    have hlog6 : Real.log 6 ≤ 2 := by
      have h1 : (6 : ℝ) ≤ Real.exp 2 := by
        have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h4 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        nlinarith
      have h2 := Real.log_le_log (by norm_num) h1
      rwa [Real.log_exp] at h2
    have hc1 : cM / Real.log ((winRoot X : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogr_pos]
      have hzr' : Real.log ((winZ X - 1 : ℕ) : ℝ) ≤ Real.log ((winRoot X : ℕ) : ℝ) :=
        Real.log_le_log (by rw [hza]; linarith [hz4]) (by exact_mod_cast (by omega : winZ X - 1 ≤ winRoot X))
      have hterm2 : 2 * cM ≤ Real.log ((winZ X - 1 : ℕ) : ℝ) := by
        have h3 : 2 * cM ≤ 2 * cM / Real.log 2 := (le_div_iff₀ hlog2).mpr
          (by nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
        linarith
      linarith
    have hc2 : cM / Real.log ((winZ X - 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hlogz_pos]
      have h3 : 2 * cM ≤ 2 * cM / Real.log 2 := (le_div_iff₀ hlog2).mpr
        (by nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
      linarith
    linarith
  have hmod : ∀ p ∈ wA2P X, ∀ d ∈ wA2G X p, p * d ≤ ⌊(l : ℝ) ^ (999 / 2000 : ℝ)⌋₊ := by
    intro p hp d hd
    have hpP := Finset.mem_filter.mp hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.2.pos
    have hdI := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    have h2 : (wA2Dp X p : ℝ) ≤ Zs / (p : ℝ) := Nat.floor_le (by positivity)
    have h3 : (d : ℝ) ≤ Zs / (p : ℝ) := le_trans (Nat.cast_le.mpr hdI) h2
    have h4 : ((p * d : ℕ) : ℝ) ≤ Zs := by
      push_cast; exact (mul_le_mul_of_nonneg_left h3 hp0.le).trans_eq (mul_div_cancel₀ Zs hp0.ne')
    exact Nat.le_floor (by linarith)
  have hE : (∑ p ∈ wA2P X, wA2E X p) =
      (∑ p ∈ wA2P X, ∑ d ∈ wA2G X p, ((endpointError (winA1U X : ℝ) (p * d) : ℝ) +
        (endpointError (winA1L X : ℝ) (p * d) : ℝ))) +
      (Chebyshev.psi (winA1U X) - Chebyshev.theta (winA1U X)) *
        (∑ p ∈ wA2P X, ((wA2G X p).card : ℝ)) := by
    unfold wA2E
    have h1 : ∀ p ∈ wA2P X, (∑ d ∈ wA2G X p,
        ((endpointError (winA1U X : ℝ) (p * d) : ℝ) + (endpointError (winA1L X : ℝ) (p * d) : ℝ) +
          (Chebyshev.psi (winA1U X) - Chebyshev.theta (winA1U X)))) =
        (∑ d ∈ wA2G X p, ((endpointError (winA1U X : ℝ) (p * d) : ℝ) +
          (endpointError (winA1L X : ℝ) (p * d) : ℝ))) +
        (Chebyshev.psi (winA1U X) - Chebyshev.theta (winA1U X)) * ((wA2G X p).card : ℝ) := by
      intro p _; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcard : (∑ p ∈ wA2P X, ((wA2G X p).card : ℝ)) ≤ 3 * Zs := by
    have h1 : ∀ p ∈ wA2P X, ((wA2G X p).card : ℝ) ≤ Zs / (p : ℝ) := by
      intro p hp
      have hc' : (wA2G X p).card ≤ wA2Dp X p := by
        unfold wA2G
        exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by rw [Nat.card_Icc]; omega)
      exact le_trans (Nat.cast_le.mpr hc') (Nat.floor_le (by positivity))
    calc _ ≤ ∑ p ∈ wA2P X, Zs / (p : ℝ) := Finset.sum_le_sum h1
      _ = Zs * (∑ p ∈ wA2P X, (1 : ℝ) / (p : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Zs * 3 := mul_le_mul_of_nonneg_left hrec hZspos.le
      _ = 3 * Zs := by ring
  have hB : (Chebyshev.psi (winA1U X) - Chebyshev.theta (winA1U X)) *
      (∑ p ∈ wA2P X, ((wA2G X p).card : ℝ)) ≤
      6 * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-(4 : ℝ)) := by
    have hpos : 0 ≤ Chebyshev.psi (winA1U X) - Chebyshev.theta (winA1U X) :=
      sub_nonneg.mpr (Chebyshev.theta_le_psi _)
    have hfloor : Zs ≤ 2 * ((⌊Zs⌋₊ : ℕ) : ℝ) := by
      have h2 : Zs < ((⌊Zs⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one Zs
      linarith
    have hDle : ((⌊Zs⌋₊ : ℕ) : ℝ) ≤ ((U + 2 : ℕ) : ℝ) ^ (999 / 2000 : ℝ) := by
      have h1 : ((⌊Zs⌋₊ : ℕ) : ℝ) ≤ Zs := Nat.floor_le hZspos.le
      have h3 : (l : ℝ) ≤ ((U + 2 : ℕ) : ℝ) := by dsimp [l, winA1L]; exact_mod_cast (by omega : X + 2 ≤ U + 2)
      have h4 := Real.rpow_le_rpow hlpos.le h3 (by norm_num : (0 : ℝ) ≤ 999 / 2000)
      linarith
    have hcost := hpp ⌊Zs⌋₊ hDle
    calc _ ≤ (Chebyshev.psi (winA1U X) - Chebyshev.theta (winA1U X)) * (3 * Zs) :=
          mul_le_mul_of_nonneg_left hcard hpos
      _ ≤ (Chebyshev.psi (winA1U X) - Chebyshev.theta (winA1U X)) * (6 * ((⌊Zs⌋₊ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos
      _ = 6 * (((⌊Zs⌋₊ : ℕ) : ℝ) * (Chebyshev.psi ((U + 2 : ℕ) : ℝ) - Chebyshev.theta ((U + 2 : ℕ) : ℝ))) := by
          dsimp [winA1U]; ring
      _ ≤ 6 * ((1 : ℝ) * ((U + 2 : ℕ) : ℝ) / (Real.log ((U + 2 : ℕ) : ℝ)) ^ (4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hcost (by norm_num)
      _ = 6 * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-(4 : ℝ)) := by
          rw [Real.rpow_neg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U + 2)))]; ring
  have hmul_inj : ∀ p ∈ wA2P X, ∀ p' ∈ wA2P X, p ≠ p' →
      ∀ d ∈ wA2G X p, ∀ d' ∈ wA2G X p', p * d ≠ p' * d' := by
    intro p hp p' hp' hne d hd d' hd' heq
    have hpp := (Finset.mem_filter.mp hp).2
    have hpp' := (Finset.mem_filter.mp hp').2
    have hzp := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hzp' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp').1).1
    have hd_dvd : p ∣ p' * d' := ⟨d, heq.symm⟩
    rcases hpp.dvd_mul.mp hd_dvd with hpp_dvd | hpd'
    · exact hne ((Nat.prime_dvd_prime_iff_eq hpp hpp').mp hpp_dvd)
    · have hd'_dvdP : d' ∣ a2OddProd (wA2yp X p') := (Finset.mem_filter.mp hd').2
      have hp_mem : p ∈ a2OddPrimes (wA2yp X p') := by
        rw [← a2OddProd_factors]
        exact Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hpd' hd'_dvdP, (a2OddProd_squarefree _).ne_zero⟩
      have hplt : p < wA2yp X p' := (a2_mem_oddPrimes hp_mem).2.2
      have hy_le : wA2yp X p' ≤ winZ X := by
        unfold wA2yp
        split_ifs with hs
        · exact le_rfl
        · push_neg at hs
          have hDp_le : (wA2Dp X p' : ℝ) ≤
              (winZ X : ℝ) ^ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 / (p' : ℝ) :=
            Nat.floor_le (by positivity)
          by_cases hD0 : wA2Dp X p' = 0
          · simp [hD0]
          · have hDpos : (0 : ℝ) < (wA2Dp X p' : ℝ) := by exact_mod_cast (by omega : 0 < wA2Dp X p')
            have hlogz : 0 < Real.log (winZ X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < winZ X))
            have hlogD_le : Real.log (wA2Dp X p' : ℝ) ≤ (3 / 2 : ℝ) * Real.log (winZ X : ℝ) := by
              unfold wA2sp at hs; exact ((div_lt_iff₀ hlogz).mp hs).le
            have hpow : ((wA2Dp X p' : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ (winZ X : ℝ) := by
              rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hDpos _) hZpos, Real.log_rpow hDpos]
              linarith
            exact Nat.ceil_le.mpr hpow
      omega
  have hA : (∑ p ∈ wA2P X, ∑ d ∈ wA2G X p, ((endpointError (winA1U X : ℝ) (p * d) : ℝ) +
      (endpointError (winA1L X : ℝ) (p * d) : ℝ))) ≤
      32 * M * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-(4 : ℝ)) := by
    let S : ℕ → Finset ℕ := fun p => (wA2G X p).image (fun d => p * d)
    have hdisj : Set.PairwiseDisjoint (↑(wA2P X)) S := by
      intro p hp p' hp' hne
      refine Finset.disjoint_left.mpr fun q hq hq' => ?_
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨d', hd', heq⟩ := Finset.mem_image.mp hq'
      exact hmul_inj p hp p' hp' hne d hd d' hd' heq.symm
    have hsum : (∑ p ∈ wA2P X, ∑ d ∈ wA2G X p,
        ((endpointError (winA1U X : ℝ) (p * d) : ℝ) + (endpointError (winA1L X : ℝ) (p * d) : ℝ))) =
        ∑ q ∈ (wA2P X).biUnion S, ((endpointError (winA1U X : ℝ) q : ℝ) +
          (endpointError (winA1L X : ℝ) q : ℝ)) := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp [S]
      rw [Finset.sum_image]
      intro d _ d' _ h
      exact Nat.mul_left_cancel (Finset.mem_filter.mp hp).2.pos h
    have hsub : (wA2P X).biUnion S ⊆ Finset.Icc 1 ⌊(l : ℝ) ^ (999 / 2000 : ℝ)⌋₊ := by
      intro q hq
      obtain ⟨p, hp, hq'⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq'
      have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.pos
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      exact Finset.mem_Icc.mpr ⟨Nat.mul_le_mul hp1 hd1, hmod p hp d hd⟩
    have hTu : T ≤ ((winA1U X : ℕ) : ℝ) := by
      have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
      have h2 : (⌈T⌉₊ : ℝ) ≤ ((U + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈T⌉₊ ≤ U + 2)
      dsimp [winA1U]; linarith
    have hTl : T ≤ ((winA1L X : ℕ) : ℝ) := by
      have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
      have h2 : (⌈T⌉₊ : ℝ) ≤ ((X + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈T⌉₊ ≤ X + 2)
      dsimp [winA1L]; linarith
    have hul : (l : ℝ) ≤ ((winA1U X : ℕ) : ℝ) := by
      dsimp [l, winA1L, winA1U]; exact_mod_cast (by omega : X + 2 ≤ U + 2)
    have hluσ : ⌊(l : ℝ) ^ (999 / 2000 : ℝ)⌋₊ ≤ ⌊((winA1U X : ℕ) : ℝ) ^ (999 / 2000 : ℝ)⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow hlpos.le hul (by norm_num))
    have hU2X : U ≤ 2 * X := winU_le_two_mul X (by omega)
    have hlogcmp : (Real.log ((winA1L X : ℕ) : ℝ)) ^ (-(4 : ℝ)) ≤
        16 * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-(4 : ℝ)) := by
      have h := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_log_compare
        (N := U + 2) (y := winA1L X) (by dsimp [winA1L]; omega) (by dsimp [winA1L]; omega)
        (by omega : 1 < U + 2) 4 (by norm_num)
      rwa [show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num] at h
    have hBVl := hT ((winA1L X : ℕ) : ℝ) hTl
    have hBVu := hT ((winA1U X : ℕ) : ℝ) hTu
    calc _ = ∑ q ∈ (wA2P X).biUnion S, ((endpointError (winA1U X : ℝ) q : ℝ) +
          (endpointError (winA1L X : ℝ) q : ℝ)) := hsum
      _ ≤ ∑ q ∈ Finset.Icc 1 ⌊(l : ℝ) ^ (999 / 2000 : ℝ)⌋₊,
          ((endpointError (winA1U X : ℝ) q : ℝ) + (endpointError (winA1L X : ℝ) q : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun q _ _ => add_nonneg (endpointError _ _).coe_nonneg (endpointError _ _).coe_nonneg)
      _ = (∑ q ∈ Finset.Icc 1 ⌊(l : ℝ) ^ (999 / 2000 : ℝ)⌋₊, (endpointError (winA1U X : ℝ) q : ℝ)) +
          (∑ q ∈ Finset.Icc 1 ⌊(l : ℝ) ^ (999 / 2000 : ℝ)⌋₊, (endpointError (winA1L X : ℝ) q : ℝ)) :=
          Finset.sum_add_distrib
      _ ≤ (∑ q ∈ Finset.Icc 1 ⌊((winA1U X : ℕ) : ℝ) ^ (999 / 2000 : ℝ)⌋₊,
            (endpointError (winA1U X : ℝ) q : ℝ)) +
          (∑ q ∈ Finset.Icc 1 ⌊(l : ℝ) ^ (999 / 2000 : ℝ)⌋₊, (endpointError (winA1L X : ℝ) q : ℝ)) := by
          exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hluσ)
            (fun q _ _ => (endpointError _ _).coe_nonneg)) le_rfl
      _ ≤ M * ((winA1U X : ℕ) : ℝ) * (Real.log ((winA1U X : ℕ) : ℝ)) ^ (-(4 : ℝ)) +
          M * ((winA1L X : ℕ) : ℝ) * (Real.log ((winA1L X : ℕ) : ℝ)) ^ (-(4 : ℝ)) := by
          exact add_le_add hBVu hBVl
      _ ≤ 32 * M * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-(4 : ℝ)) := by
          have h2 : M * ((winA1L X : ℕ) : ℝ) * (Real.log ((winA1L X : ℕ) : ℝ)) ^ (-(4 : ℝ)) ≤
              16 * M * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-(4 : ℝ)) := by
            have hluR : ((winA1L X : ℕ) : ℝ) ≤ ((U + 2 : ℕ) : ℝ) := by
              dsimp [winA1L]; exact_mod_cast (by omega : X + 2 ≤ U + 2)
            calc M * ((winA1L X : ℕ) : ℝ) * (Real.log ((winA1L X : ℕ) : ℝ)) ^ (-(4 : ℝ))
                ≤ M * ((U + 2 : ℕ) : ℝ) * (Real.log ((winA1L X : ℕ) : ℝ)) ^ (-(4 : ℝ)) := by
                  gcongr
              _ ≤ M * ((U + 2 : ℕ) : ℝ) * (16 * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-(4 : ℝ))) := by
                  gcongr
              _ = 16 * M * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-(4 : ℝ)) := by ring
          have hpos' : 0 ≤ M * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-(4 : ℝ)) := by
            positivity
          dsimp [winA1U] at *
          linarith
  have hfinal : (∑ p ∈ wA2P X, wA2E X p) ≤
      (32 * M + 6) * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-(4 : ℝ)) := by
    rw [hE]; linarith [hA, hB]
  have hN2 : ((U + 2 : ℕ) : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast (by omega : U + 2 ≤ 2 * U)
  have hlogN : Real.log (U : ℝ) ≤ Real.log ((U + 2 : ℕ) : ℝ) :=
    Real.log_le_log hUR (by exact_mod_cast (by omega : U ≤ U + 2))
  have hpow : (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-(4 : ℝ)) ≤ (Real.log (U : ℝ)) ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U + 2))),
      Real.rpow_neg hlogU.le, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogU (4 : ℝ))
      (Real.rpow_le_rpow hlogU.le hlogN (by norm_num))
  calc _ ≤ (32 * M + 6) * ((U + 2 : ℕ) : ℝ) * (Real.log ((U + 2 : ℕ) : ℝ)) ^ (-(4 : ℝ)) := hfinal
    _ ≤ (32 * M + 6) * (2 * (U : ℝ)) * (Real.log (U : ℝ)) ^ (-(4 : ℝ)) := by gcongr
    _ = 2 * (32 * M + 6) * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(4 : ℝ)) := by ring

set_option maxHeartbeats 1600000 in
lemma winA2_tp_sum (η : ℝ) (hη : 0 < η) : ∀ᶠ X : ℕ in atTop,
    (∑ p ∈ wA2P X, (1 : ℝ) / (((p : ℝ) - 1) *
      (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p))) ≤
      (1 + η) * Taske724d7d203de1af512de02c5_a2 / (2 * Real.exp Real.eulerMascheroniConstant) := by
  let ε : ℝ := min (η / 10) (1 / 100)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε ≤ 1 / 100 := min_le_right _ _
  have hεη : ε ≤ η / 10 := min_le_left _ _
  have ha2b := tendsto_winU.eventually (A2B.a2b ε hε)
  have hlogD := tendsto_winU.eventually A2B.log_D_pos
  have hlogDr := tendsto_winU.eventually A2B.log_D_sub_root_pos
  have hlog_big : ∀ᶠ X : ℕ in atTop, 40 * Real.log 2 / ε ≤ Real.log (winU X : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_winU)).eventually_ge_atTop _
  filter_upwards [ha2b, hlogD, hlogDr, hlog_big, eventually_ge_atTop 1000]
    with X ha2b hlogD hlogDr hlog_big hX1000
  let U := winU X
  have hU1000 : 1000 ≤ U := le_trans hX1000 (winU_ge X (by omega))
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : 1 ≤ U)
  have hlogU : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
  have hz3 : 3 ≤ winZ X := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds hU1000).1
  have hzpos : (0 : ℝ) < (winZ X : ℝ) := by exact_mod_cast (by omega : 0 < winZ X)
  have hlogz : 0 < Real.log (winZ X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < winZ X))
  let D : ℝ := (winZ X : ℝ) ^ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0
  have hs0e := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0_eq
  have hD_lo : (U : ℝ) ^ (9 / 20 : ℝ) ≤ D := by
    have h1 : (U : ℝ) ^ (1 / 8 : ℝ) ≤ (winZ X : ℝ) := Nat.le_ceil _
    have h2 := Real.rpow_le_rpow (by positivity) h1
      (by show (0 : ℝ) ≤ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0; rw [hs0e]; norm_num)
    rw [← Real.rpow_mul hUpos.le, hs0e, show (1 / 8 : ℝ) * (499 / 125) = 499 / 1000 by norm_num] at h2
    exact (Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num : (9 / 20 : ℝ) ≤ 499 / 1000)).trans
      (by dsimp [D]; rw [hs0e]; exact h2)
  have hD_hi : D ≤ (U : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (winZ X : ℝ) ≤ 2 * (U : ℝ) ^ (1 / 8 : ℝ) := by
      have h2 : (winZ X : ℝ) < (U : ℝ) ^ (1 / 8 : ℝ) + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg hUpos.le (1 / 8 : ℝ))
      have h3 : (1 : ℝ) ≤ (U : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hU1 (by norm_num)
      linarith
    have hDpos : 0 < D := Real.rpow_pos_of_pos hzpos _
    rw [← Real.log_le_log_iff hDpos (Real.rpow_pos_of_pos hUpos _),
      Real.log_rpow hzpos, Real.log_rpow hUpos]
    have h2 := Real.log_le_log hzpos h1
    rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hUpos _).ne', Real.log_rpow hUpos] at h2
    have hlog2_sm : 4000 * Real.log 2 ≤ Real.log (U : ℝ) := by
      have : (4000 : ℝ) * Real.log 2 ≤ 40 * Real.log 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      linarith
    rw [hs0e]; linarith
  have hlogD_eq : Real.log D = Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 * Real.log (winZ X : ℝ) :=
    Real.log_rpow hzpos _
  have hsum_eq : (∑ p ∈ wA2P X, (1 : ℝ) / (((p : ℝ) - 1) *
      (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p))) =
      Real.log (winZ X : ℝ) *
        (∑ p ∈ (Finset.Icc (A2B.z U) (A2B.root U)).filter Nat.Prime,
          (1 : ℝ) / (((p : ℝ) - 1) * Real.log (D / (p : ℝ)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    have hDpos : 0 < D := Real.rpow_pos_of_pos hzpos _
    have hlogDp : Real.log (D / (p : ℝ)) =
        Real.log (winZ X : ℝ) * (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p) := by
      rw [Real.log_div hDpos.ne' hp_pos.ne', hlogD_eq]
      unfold wA2tp; field_simp [hlogz.ne']
    rw [hlogDp]
    field_simp [hlogz.ne']
  rw [hsum_eq]
  have hb := ha2b D hD_lo hD_hi
  have hlogDpos : 0 < Real.log D := hlogD D hD_lo hD_hi
  have hlogDrpos : 0 < Real.log D - Real.log (A2B.root U : ℝ) := hlogDr D hD_lo hD_hi
  have hlogz_eq : A2B.z U = winZ X := rfl
  have hroot_eq : A2B.root U = winRoot X := rfl
  have hlogz_bounds : Real.log (U : ℝ) / 8 ≤ Real.log (winZ X : ℝ) ∧
      Real.log (winZ X : ℝ) ≤ (1 + ε / 5) * (Real.log (U : ℝ) / 8) := by
    constructor
    · have h1 : Real.log ((U : ℝ) ^ (1 / 8 : ℝ)) ≤ Real.log (winZ X : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hUpos _) (Nat.le_ceil ((U : ℝ) ^ (1 / 8 : ℝ)))
      rw [Real.log_rpow hUpos] at h1; linarith
    · have h1 : (winZ X : ℝ) ≤ 2 * (U : ℝ) ^ (1 / 8 : ℝ) := by
        have h2 : (winZ X : ℝ) < (U : ℝ) ^ (1 / 8 : ℝ) + 1 :=
          Nat.ceil_lt_add_one (Real.rpow_nonneg hUpos.le (1 / 8 : ℝ))
        have h3 : (1 : ℝ) ≤ (U : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hU1 (by norm_num)
        linarith
      have h2 := Real.log_le_log hzpos h1
      rw [Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hUpos _).ne', Real.log_rpow hUpos] at h2
      have h3 : Real.log 2 ≤ (ε / 5) * (Real.log (U : ℝ) / 8) := by
        have := (div_le_iff₀ hε).mp hlog_big; linarith
      linarith
  have hlogr_bounds : (1 - ε / 5) * (Real.log (U : ℝ) / 3) ≤ Real.log (winRoot X : ℝ) ∧
      Real.log (winRoot X : ℝ) ≤ Real.log (U : ℝ) / 3 := by
    have hr_pos : (0 : ℝ) < (winRoot X : ℝ) := by
      have h1 : (10 : ℝ) ≤ (U : ℝ) ^ (1 / 3 : ℝ) := by
        have h1000 : (1000 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU1000
        have h2 := Real.rpow_le_rpow (by norm_num) h1000 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        have h3 : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
          rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
        linarith
      have h2 : (U : ℝ) ^ (1 / 3 : ℝ) - 1 < (winRoot X : ℝ) := by
        unfold winRoot Taske724d7d203de1af512de02c5_root
        linarith [Nat.lt_floor_add_one ((U : ℝ) ^ (1 / 3 : ℝ))]
      linarith
    constructor
    · have h1 : (U : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (winRoot X : ℝ) := by
        have h10 : (10 : ℝ) ≤ (U : ℝ) ^ (1 / 3 : ℝ) := by
          have h1000 : (1000 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU1000
          have h2 := Real.rpow_le_rpow (by norm_num) h1000 (by norm_num : (0 : ℝ) ≤ 1 / 3)
          have h3 : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
            rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
          linarith
        have h2 : (U : ℝ) ^ (1 / 3 : ℝ) - 1 < (winRoot X : ℝ) := by
          unfold winRoot Taske724d7d203de1af512de02c5_root
          linarith [Nat.lt_floor_add_one ((U : ℝ) ^ (1 / 3 : ℝ))]
        linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div (Real.rpow_pos_of_pos hUpos _).ne' two_ne_zero, Real.log_rpow hUpos] at h2
      have h3 : Real.log 2 ≤ (ε / 5) * (Real.log (U : ℝ) / 3) := by
        have := (div_le_iff₀ hε).mp hlog_big; linarith
      linarith
    · have h1 := Real.log_le_log hr_pos (Nat.floor_le (by positivity : (0 : ℝ) ≤ (U : ℝ) ^ (1 / 3 : ℝ)))
      rw [Real.log_rpow hUpos] at h1; linarith
  have hfac_eq : Real.log (winZ X : ℝ) * ((1 + ε) * (1 / Real.log D)) =
      (1 + ε) / Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 := by
    rw [hlogD_eq]; field_simp [hlogz.ne', show Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 ≠ 0 by
      rw [hs0e]; norm_num]
  set Q := Real.log (A2B.root U : ℝ) * (Real.log D - Real.log (A2B.z U : ℝ)) /
    (Real.log (A2B.z U : ℝ) * (Real.log D - Real.log (A2B.root U : ℝ)))
  set Q0 := (8 / 3 : ℝ) * (3 - 8 * Taske724d7d203de1af512de02c5_slack) /
    (4 / 3 - 8 * Taske724d7d203de1af512de02c5_slack)
  have hQ0_gt : (1 : ℝ) < Q0 := by dsimp [Q0]; unfold Taske724d7d203de1af512de02c5_slack; norm_num
  have hlogQ0_pos : 0 < Real.log Q0 := Real.log_pos hQ0_gt
  have hQ_le : Q ≤ (1 + ε) * Q0 := by
    dsimp [Q, Q0]
    rw [hlogz_eq, hroot_eq, hlogD_eq]
    have hnum_le : Real.log (winRoot X : ℝ) *
        (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 * Real.log (winZ X : ℝ) - Real.log (winZ X : ℝ)) ≤
        (Real.log (U : ℝ) / 3) * ((499 / 125 - 1) * ((1 + ε / 5) * (Real.log (U : ℝ) / 8))) := by
      have h1 : Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 * Real.log (winZ X : ℝ) -
          Real.log (winZ X : ℝ) = (499 / 125 - 1) * Real.log (winZ X : ℝ) := by rw [hs0e]; ring
      rw [h1]
      have hr0 : 0 ≤ Real.log (winRoot X : ℝ) := by nlinarith [hlogr_bounds.1, hε1, hlogU]
      exact mul_le_mul hlogr_bounds.2
        (mul_le_mul_of_nonneg_left hlogz_bounds.2 (by norm_num))
        (by positivity) (by positivity)
    have hden_ge : (Real.log (U : ℝ) / 8) *
        ((499 / 125) * (Real.log (U : ℝ) / 8) - Real.log (U : ℝ) / 3) ≤
        Real.log (winZ X : ℝ) *
        (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 * Real.log (winZ X : ℝ) - Real.log (winRoot X : ℝ)) := by
      have h1 : (499 / 125 : ℝ) * (Real.log (U : ℝ) / 8) - Real.log (U : ℝ) / 3 ≤
          Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 * Real.log (winZ X : ℝ) - Real.log (winRoot X : ℝ) := by
        rw [hs0e]; linarith [hlogz_bounds.1, hlogr_bounds.2]
      exact mul_le_mul hlogz_bounds.1 h1 (by nlinarith) hlogz.le
    have hden_pos : 0 < (Real.log (U : ℝ) / 8) *
        ((499 / 125 : ℝ) * (Real.log (U : ℝ) / 8) - Real.log (U : ℝ) / 3) := by
      have : (0 : ℝ) < (499 / 125 : ℝ) * (Real.log (U : ℝ) / 8) - Real.log (U : ℝ) / 3 := by linarith
      positivity
    calc _ ≤ ((Real.log (U : ℝ) / 3) * ((499 / 125 - 1) * ((1 + ε / 5) * (Real.log (U : ℝ) / 8)))) /
            ((Real.log (U : ℝ) / 8) * ((499 / 125) * (Real.log (U : ℝ) / 8) - Real.log (U : ℝ) / 3)) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      _ = (1 + ε / 5) * ((8 / 3 : ℝ) * (3 - 8 * Taske724d7d203de1af512de02c5_slack) /
            (4 / 3 - 8 * Taske724d7d203de1af512de02c5_slack)) := by
          unfold Taske724d7d203de1af512de02c5_slack; field_simp [hlogU.ne']; ring
      _ ≤ (1 + ε) * ((8 / 3 : ℝ) * (3 - 8 * Taske724d7d203de1af512de02c5_slack) /
            (4 / 3 - 8 * Taske724d7d203de1af512de02c5_slack)) := by
          gcongr; linarith
  have hQ_pos : 0 < Q := by
    dsimp [Q]; rw [hlogz_eq, hroot_eq]
    have hrpos : 0 < Real.log (winRoot X : ℝ) := by nlinarith [hlogr_bounds.1, hε1, hlogU]
    have hDz : 0 < Real.log D - Real.log (winZ X : ℝ) := by rw [hlogD_eq, hs0e]; linarith
    exact div_pos (mul_pos hrpos hDz) (mul_pos hlogz hlogDrpos)
  have hlogQ_le : Real.log Q ≤ (1 + 2 * ε) * Real.log Q0 := by
    have h1 := Real.log_le_log hQ_pos hQ_le
    rw [Real.log_mul (by linarith) (by linarith)] at h1
    have hlog1e : Real.log (1 + ε) ≤ ε := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
    have hlogQ0_ge : (1 : ℝ) / 2 ≤ Real.log Q0 := by
      have hQ0_ge2 : (2 : ℝ) ≤ Q0 := by dsimp [Q0]; unfold Taske724d7d203de1af512de02c5_slack; norm_num
      have h1 := Real.log_le_log (by norm_num) hQ0_ge2
      linarith [Real.log_two_gt_d9]
    nlinarith
  have ha2_eq : Taske724d7d203de1af512de02c5_a2 / (2 * Real.exp Real.eulerMascheroniConstant) =
      Real.log Q0 / Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 := by
    unfold Taske724d7d203de1af512de02c5_a2 Taske724d7d203de1af512de02c5_slack
    dsimp [Q0]; rw [hs0e]; unfold Taske724d7d203de1af512de02c5_slack
    field_simp [Real.exp_ne_zero _]; ring
  rw [mul_div_assoc, ha2_eq]
  have hprod : (1 + ε) * (1 + 2 * ε) ≤ 1 + η := by nlinarith
  calc Real.log (winZ X : ℝ) * (∑ p ∈ (Finset.Icc (A2B.z U) (A2B.root U)).filter Nat.Prime,
          (1 : ℝ) / (((p : ℝ) - 1) * Real.log (D / (p : ℝ))))
      ≤ Real.log (winZ X : ℝ) * ((1 + ε) * (1 / Real.log D) * Real.log Q) :=
        mul_le_mul_of_nonneg_left hb hlogz.le
    _ = ((1 + ε) / Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0) * Real.log Q := by
        rw [← mul_assoc, hfac_eq]
    _ ≤ ((1 + ε) / Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0) * ((1 + 2 * ε) * Real.log Q0) :=
        mul_le_mul_of_nonneg_left hlogQ_le (by rw [hs0e]; positivity)
    _ = ((1 + ε) * (1 + 2 * ε)) * (Real.log Q0 / Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0) := by
        ring
    _ ≤ (1 + η) * (Real.log Q0 / Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0) :=
        mul_le_mul_of_nonneg_right hprod (by rw [hs0e]; positivity)

set_option maxHeartbeats 1600000 in
theorem win_A2_upper :
    ∀ᶠ X : ℕ in atTop,
      (∑ p ∈ (Finset.Icc (winZ X) (winRoot X)).filter Nat.Prime, ((winShifted X p).card : ℝ)) ≤
        (1 + Taske724d7d203de1af512de02c5_slack) * Taske724d7d203de1af512de02c5_a2 *
          winH X * Taske724d7d203de1af512de02c5_V (winZ X) / Real.log (winU X : ℝ) := by
  let η : ℝ := Taske724d7d203de1af512de02c5_slack / 10
  have hη : 0 < η := by dsimp [η]; unfold Taske724d7d203de1af512de02c5_slack; norm_num
  have hη1 : η ≤ 1 / 2 := by dsimp [η]; unfold Taske724d7d203de1af512de02c5_slack; norm_num
  obtain ⟨C, hC, herr⟩ := winA2_error_sum
  obtain ⟨cV, hcV, hVlow⟩ := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_lower
  have hper := winA2_perP_bound hη hη1
  have htp := winA2_tp_sum η hη
  have ha2 : 0 < Taske724d7d203de1af512de02c5_a2 := by
    unfold Taske724d7d203de1af512de02c5_a2
    have h1 : (1 : ℝ) < (8 / 3) * (3 - 8 * Taske724d7d203de1af512de02c5_slack) /
        (4 / 3 - 8 * Taske724d7d203de1af512de02c5_slack) := by
      unfold Taske724d7d203de1af512de02c5_slack; norm_num
    have h2 : 0 < 4 - 8 * Taske724d7d203de1af512de02c5_slack := by
      unfold Taske724d7d203de1af512de02c5_slack; norm_num
    have h3 := Real.log_pos h1
    positivity
  have hlog1 : ∀ᶠ X : ℕ in atTop, Real.log 2 / η ≤ Real.log (winU X : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_winU)).eventually_ge_atTop _
  have hlog2 : ∀ᶠ X : ℕ in atTop,
      52 * C / (η * Taske724d7d203de1af512de02c5_a2 * cV) + 1 ≤ Real.log (winU X : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_winU)).eventually_ge_atTop _
  filter_upwards [hper, htp, herr, hlog1, hlog2, eventually_ge_atTop 3000]
    with X hper htp herr hlog1 hlog2 hX3000
  let U := winU X
  have hXU : X ≤ U := winU_ge X (by omega)
  have hU1000 : 1000 ≤ U := by omega
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hlogU : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
  have hlog1le : 1 ≤ Real.log (U : ℝ) := by
    have hq : 0 ≤ 52 * C / (η * Taske724d7d203de1af512de02c5_a2 * cV) := by positivity
    linarith
  have hz3 : 3 ≤ winZ X := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_z_bounds hU1000).1
  have hVpos : 0 < Taske724d7d203de1af512de02c5_V (winZ X) :=
    Taske724d7d203de1af512de02c5_chen_A1_lower_aux_V_pos hz3
  have hV : cV / Real.log (U : ℝ) ≤ Taske724d7d203de1af512de02c5_V (winZ X) := by
    have h1 := hVlow (winZ X) hz3
    have h2 : Real.log ((winZ X : ℕ) : ℝ) ≤ Real.log (U : ℝ) := by
      refine Real.log_le_log (by positivity) ?_
      have h5 : winZ X ≤ U := by
        unfold winZ Taske724d7d203de1af512de02c5_z
        refine Nat.ceil_le.mpr ?_
        have hU1 : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr (by omega)
        calc (U : ℝ) ^ (1 / 8 : ℝ) ≤ (U : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
          _ = (U : ℝ) := Real.rpow_one _
      exact Nat.cast_le.mpr h5
    have hlogz : 0 < Real.log ((winZ X : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < winZ X))
    exact (div_le_div_of_nonneg_left hcV.le hlogz h2).trans h1
  have hHnn : 0 ≤ winH X := winH_nonneg X (by omega)
  have hHU : (U : ℝ) / 52 ≤ winH X := winH_ge_U_div_52 X hX3000
  have hsum1 : (∑ p ∈ wA2P X, ((winShifted X p).card : ℝ)) * Real.log (X : ℝ) ≤
      ∑ p ∈ wA2P X, ((1 + η) * (2 * Real.exp Real.eulerMascheroniConstant /
          (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) *
        Taske724d7d203de1af512de02c5_V (winZ X) * (winH X / ((p : ℝ) - 1)) + wA2E X p) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun p hp => hper p hp
  have hfac : (∑ p ∈ wA2P X, (1 + η) * (2 * Real.exp Real.eulerMascheroniConstant /
        (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) *
      Taske724d7d203de1af512de02c5_V (winZ X) * (winH X / ((p : ℝ) - 1))) =
      ((1 + η) * (2 * Real.exp Real.eulerMascheroniConstant) *
        Taske724d7d203de1af512de02c5_V (winZ X) * winH X) *
        (∑ p ∈ wA2P X, (1 : ℝ) / (((p : ℝ) - 1) *
          (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hsum2 : (∑ p ∈ wA2P X, ((winShifted X p).card : ℝ)) * Real.log (X : ℝ) ≤
      (1 + η) ^ 2 * Taske724d7d203de1af512de02c5_a2 *
        Taske724d7d203de1af512de02c5_V (winZ X) * winH X +
      C * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(4 : ℝ)) := by
    calc _ ≤ _ := hsum1
      _ = (∑ p ∈ wA2P X, (1 + η) * (2 * Real.exp Real.eulerMascheroniConstant /
            (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p)) *
          Taske724d7d203de1af512de02c5_V (winZ X) * (winH X / ((p : ℝ) - 1))) +
          ∑ p ∈ wA2P X, wA2E X p := Finset.sum_add_distrib
      _ = ((1 + η) * (2 * Real.exp Real.eulerMascheroniConstant) *
            Taske724d7d203de1af512de02c5_V (winZ X) * winH X) *
            (∑ p ∈ wA2P X, (1 : ℝ) / (((p : ℝ) - 1) *
              (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_s0 - wA2tp X p))) +
          ∑ p ∈ wA2P X, wA2E X p := by rw [hfac]
      _ ≤ ((1 + η) * (2 * Real.exp Real.eulerMascheroniConstant) *
            Taske724d7d203de1af512de02c5_V (winZ X) * winH X) *
            ((1 + η) * Taske724d7d203de1af512de02c5_a2 / (2 * Real.exp Real.eulerMascheroniConstant)) +
          C * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(4 : ℝ)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left htp (by positivity)) herr
      _ = _ := by field_simp [Real.exp_ne_zero _]
  have hlogX_ge : (1 - η) * Real.log (U : ℝ) ≤ Real.log (X : ℝ) := by
    have h1 := Real.log_le_log (by positivity) (win_half_U_le_X X (by omega))
    rw [Real.log_div hUR.ne' two_ne_zero] at h1
    have h4 : Real.log 2 ≤ η * Real.log (U : ℝ) := by
      have := (div_le_iff₀ hη).mp hlog1; linarith
    linarith
  have hErr : C * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(4 : ℝ)) ≤
      η * Taske724d7d203de1af512de02c5_a2 * Taske724d7d203de1af512de02c5_V (winZ X) * winH X := by
    have hsmall : (Real.log (U : ℝ)) ^ (-(3 : ℝ)) ≤
        η * Taske724d7d203de1af512de02c5_a2 * cV / (52 * C) := by
      have h1 : 52 * C / (η * Taske724d7d203de1af512de02c5_a2 * cV) ≤ Real.log (U : ℝ) := by linarith
      have h2 : Real.log (U : ℝ) ≤ (Real.log (U : ℝ)) ^ (3 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hlog1le (by norm_num : (1 : ℝ) ≤ 3)
        rwa [Real.rpow_one] at this
      have h3 : 52 * C ≤ η * Taske724d7d203de1af512de02c5_a2 * cV * (Real.log (U : ℝ)) ^ (3 : ℝ) := by
        have h4 := mul_le_mul_of_nonneg_left (h1.trans h2)
          (by positivity : 0 ≤ η * Taske724d7d203de1af512de02c5_a2 * cV)
        have h5 : 52 * C / (η * Taske724d7d203de1af512de02c5_a2 * cV) *
            (η * Taske724d7d203de1af512de02c5_a2 * cV) = 52 * C := by
          field_simp [hcV.ne', hη.ne', ha2.ne']
        linarith [h5 ▸ h4]
      rw [Real.rpow_neg hlogU.le, inv_eq_one_div, div_le_iff₀ (by positivity)]
      rw [show η * Taske724d7d203de1af512de02c5_a2 * cV / (52 * C) * (Real.log (U : ℝ)) ^ (3 : ℝ) =
        (η * Taske724d7d203de1af512de02c5_a2 * cV * (Real.log (U : ℝ)) ^ (3 : ℝ)) / (52 * C) by ring,
        le_div_iff₀ (by positivity : 0 < 52 * C)]
      linarith
    have hneg : (Real.log (U : ℝ)) ^ (-(4 : ℝ)) =
        (Real.log (U : ℝ)) ^ (-(3 : ℝ)) * (Real.log (U : ℝ)) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hlogU]; norm_num
    calc C * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(4 : ℝ))
        = (U : ℝ) * (C * (Real.log (U : ℝ)) ^ (-(3 : ℝ)) * (Real.log (U : ℝ)) ^ (-(1 : ℝ))) := by
          rw [hneg]; ring
      _ ≤ (U : ℝ) * ((η * Taske724d7d203de1af512de02c5_a2 * cV / 52) * (Real.log (U : ℝ)) ^ (-(1 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hUR.le
          have h1 : C * (Real.log (U : ℝ)) ^ (-(3 : ℝ)) ≤
              η * Taske724d7d203de1af512de02c5_a2 * cV / 52 := by
            have := mul_le_mul_of_nonneg_left hsmall hC.le
            have h2 : C * (η * Taske724d7d203de1af512de02c5_a2 * cV / (52 * C)) =
                η * Taske724d7d203de1af512de02c5_a2 * cV / 52 := by field_simp [hC.ne']
            linarith
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (η * Taske724d7d203de1af512de02c5_a2) * (cV / Real.log (U : ℝ)) * ((U : ℝ) / 52) := by
          rw [Real.rpow_neg_one]; field_simp [hlogU.ne']
      _ ≤ (η * Taske724d7d203de1af512de02c5_a2) * Taske724d7d203de1af512de02c5_V (winZ X) * winH X := by
          gcongr
      _ = η * Taske724d7d203de1af512de02c5_a2 * Taske724d7d203de1af512de02c5_V (winZ X) * winH X := by ring
  have hconst : (1 + η) ^ 2 + η ≤ (1 + Taske724d7d203de1af512de02c5_slack) * (1 - η) := by
    dsimp [η]; unfold Taske724d7d203de1af512de02c5_slack; norm_num
  have h1η : 0 < 1 - η := by linarith
  have hpos_sum : 0 ≤ ∑ p ∈ wA2P X, ((winShifted X p).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hmain : (∑ p ∈ wA2P X, ((winShifted X p).card : ℝ)) * (1 - η) * Real.log (U : ℝ) ≤
      ((1 + η) ^ 2 + η) * Taske724d7d203de1af512de02c5_a2 *
        Taske724d7d203de1af512de02c5_V (winZ X) * winH X := by
    calc _ = (∑ p ∈ wA2P X, ((winShifted X p).card : ℝ)) * ((1 - η) * Real.log (U : ℝ)) := by ring
      _ ≤ (∑ p ∈ wA2P X, ((winShifted X p).card : ℝ)) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_left hlogX_ge hpos_sum
      _ ≤ _ := by linarith [hsum2, hErr]
  change (∑ p ∈ wA2P X, ((winShifted X p).card : ℝ)) ≤ _
  rw [le_div_iff₀ hlogU]
  have hA := mul_le_mul_of_nonneg_right hconst
    (by positivity : 0 ≤ Taske724d7d203de1af512de02c5_a2 * Taske724d7d203de1af512de02c5_V (winZ X) * winH X)
  have hB : (∑ p ∈ wA2P X, ((winShifted X p).card : ℝ)) * Real.log (U : ℝ) * (1 - η) ≤
      (1 + Taske724d7d203de1af512de02c5_slack) * Taske724d7d203de1af512de02c5_a2 *
        winH X * Taske724d7d203de1af512de02c5_V (winZ X) * (1 - η) := by
    linarith [hmain, hA]
  exact le_of_mul_le_mul_right hB h1η

end WinA2

/-! ### Section 4: Short-window Chen triple switching `win_triple_bound` -/

section WinTSw

open Taske724d7d203de1af512de02c5_chen_triple_switch_aux
open MathlibNt.SieveTheory.LinearSieve

private noncomputable def winSwAlpha (X j m : ℕ) : ℝ :=
  if (∃ p2 p3 : ℕ, p2.Prime ∧ p3.Prime ∧ winRoot X < p2 ∧ p2 ≤ p3 ∧ m = p2 * p3) ∧
      (X : ℝ) / (TSw_L (winU X) j : ℝ) < (m : ℝ) ∧
      (m : ℝ) ≤ (winU X : ℝ) / (TSw_U (winU X) j : ℝ)
  then 1 else 0

private lemma winSwAlpha_zero_or_one (X j m : ℕ) :
    winSwAlpha X j m = 0 ∨ winSwAlpha X j m = 1 := by
  unfold winSwAlpha; split_ifs <;> simp

private lemma winSwAlpha_nonneg (X j m : ℕ) : 0 ≤ winSwAlpha X j m := by
  rcases winSwAlpha_zero_or_one X j m with h | h <;> rw [h] <;> norm_num

private lemma winSwAlpha_le_one (X j m : ℕ) : winSwAlpha X j m ≤ 1 := by
  rcases winSwAlpha_zero_or_one X j m with h | h <;> rw [h] <;> norm_num

private lemma winSwAlpha_eq_one_iff (X j m : ℕ) :
    winSwAlpha X j m = 1 ↔
      (∃ p2 p3 : ℕ, p2.Prime ∧ p3.Prime ∧ winRoot X < p2 ∧ p2 ≤ p3 ∧ m = p2 * p3) ∧
        (X : ℝ) / (TSw_L (winU X) j : ℝ) < (m : ℝ) ∧
        (m : ℝ) ≤ (winU X : ℝ) / (TSw_U (winU X) j : ℝ) := by
  unfold winSwAlpha
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h0 => by norm_num at h0, fun h' => absurd h' h⟩

private lemma winSwAlpha_imp_TSw {X j m : ℕ} (hX : 100 ≤ X) (h : winSwAlpha X j m = 1) :
    TSw_alpha (winU X) j m = 1 := by
  obtain ⟨hex, hlo, hhi⟩ := (winSwAlpha_eq_one_iff X j m).mp h
  refine (TSw_alpha_eq_one_iff (winU X) j m).mpr ⟨hex, ?_, hhi⟩
  have hhalf : (winU X : ℝ) / 2 ≤ (X : ℝ) := win_half_U_le_X X (by omega)
  have hdiv : (winU X : ℝ) / (2 * (TSw_L (winU X) j : ℝ)) ≤ (X : ℝ) / (TSw_L (winU X) j : ℝ) := by
    rw [div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hhalf (Nat.cast_nonneg _)
  linarith

private noncomputable def winSwSeq (X j n : ℕ) : ℝ :=
  Taske724d7d203de1af512de02c5_convSeq (winSwAlpha X j) (TSw_beta (winU X) j)
    (TSw_M (winU X) j) (TSw_U (winU X) j) n

private lemma winSwSeq_nonneg (X j n : ℕ) : 0 ≤ winSwSeq X j n := by
  unfold winSwSeq Taske724d7d203de1af512de02c5_convSeq
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs
  · exact mul_nonneg (winSwAlpha_nonneg _ _ _) (TSw_beta_nonneg _ _ _)
  · norm_num

private noncomputable def winSwPairs (X j : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (TSw_M (winU X) j) ×ˢ Finset.Icc 1 (TSw_U (winU X) j)).filter
    (fun mk => winSwAlpha X j mk.1 = 1 ∧ TSw_beta (winU X) j mk.2 = 1)

private lemma winSwPairs_subset {X j : ℕ} (hX : 100 ≤ X) :
    winSwPairs X j ⊆ TSw_pairs (winU X) j := by
  intro p hp
  have h' := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨h'.1, winSwAlpha_imp_TSw hX h'.2.1, h'.2.2⟩

private lemma winSwPairs_mem {X j m k : ℕ} (h : (m, k) ∈ winSwPairs X j) :
    m ∈ Finset.Icc 1 (TSw_M (winU X) j) ∧ k ∈ Finset.Icc 1 (TSw_U (winU X) j) ∧
      winSwAlpha X j m = 1 ∧ TSw_beta (winU X) j k = 1 := by
  have h' := Finset.mem_filter.mp h
  have hp := Finset.mem_product.mp h'.1
  exact ⟨hp.1, hp.2, h'.2.1, h'.2.2⟩

private lemma winSwSeq_pos_iff {X j n : ℕ} (h : 0 < winSwSeq X j n) :
    ∃ m k : ℕ, m ∈ Finset.Icc 1 (TSw_M (winU X) j) ∧ k ∈ Finset.Icc 1 (TSw_U (winU X) j) ∧
      m * k = n ∧ winSwAlpha X j m = 1 ∧ TSw_beta (winU X) j k = 1 := by
  unfold winSwSeq Taske724d7d203de1af512de02c5_convSeq at h
  have hnn : ∀ m ∈ Finset.Icc 1 (TSw_M (winU X) j),
      0 ≤ ∑ k ∈ Finset.Icc 1 (TSw_U (winU X) j),
        if m * k = n then winSwAlpha X j m * TSw_beta (winU X) j k else 0 := fun m _ =>
    Finset.sum_nonneg fun k _ => by
      split_ifs
      · exact mul_nonneg (winSwAlpha_nonneg _ _ _) (TSw_beta_nonneg _ _ _)
      · norm_num
  obtain ⟨m, hm, h2⟩ := (Finset.sum_pos_iff_of_nonneg hnn).mp h
  have hnn2 : ∀ k ∈ Finset.Icc 1 (TSw_U (winU X) j),
      0 ≤ (if m * k = n then winSwAlpha X j m * TSw_beta (winU X) j k else 0) := fun k _ => by
    split_ifs
    · exact mul_nonneg (winSwAlpha_nonneg _ _ _) (TSw_beta_nonneg _ _ _)
    · norm_num
  obtain ⟨k, hk, h3⟩ := (Finset.sum_pos_iff_of_nonneg hnn2).mp h2
  split_ifs at h3 with hmk
  · refine ⟨m, k, hm, hk, hmk, ?_, ?_⟩
    · rcases winSwAlpha_zero_or_one X j m with ha | ha
      · rw [ha, zero_mul] at h3; exact absurd h3 (lt_irrefl _)
      · exact ha
    · rcases TSw_beta_zero_or_one (winU X) j k with hb | hb
      · rw [hb, mul_zero] at h3; exact absurd h3 (lt_irrefl _)
      · exact hb
  · exact absurd h3 (lt_irrefl _)

private lemma winSwPairs_eq_sum (X j : ℕ) :
    ((winSwPairs X j).card : ℝ) =
      ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j), winSwSeq X j n := by
  have hsplit : ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j), winSwSeq X j n =
      ∑ p ∈ (Finset.Icc 1 (TSw_M (winU X) j) ×ˢ Finset.Icc 1 (TSw_U (winU X) j)),
        winSwAlpha X j p.1 * TSw_beta (winU X) j p.2 := by
    calc ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j), winSwSeq X j n
        = ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
            ∑ p ∈ (Finset.Icc 1 (TSw_M (winU X) j) ×ˢ Finset.Icc 1 (TSw_U (winU X) j)),
              if p.1 * p.2 = n then winSwAlpha X j p.1 * TSw_beta (winU X) j p.2 else 0 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          unfold winSwSeq Taske724d7d203de1af512de02c5_convSeq
          rw [Finset.sum_product]
      _ = ∑ p ∈ (Finset.Icc 1 (TSw_M (winU X) j) ×ˢ Finset.Icc 1 (TSw_U (winU X) j)),
            ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
              if p.1 * p.2 = n then winSwAlpha X j p.1 * TSw_beta (winU X) j p.2 else 0 :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hm := (Finset.mem_product.mp hp).1
          have hk := (Finset.mem_product.mp hp).2
          have hmem : p.1 * p.2 ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j) :=
            Finset.mem_Icc.mpr ⟨Nat.mul_le_mul (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hk).1,
              Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hk).2⟩
          rw [Finset.sum_eq_single (p.1 * p.2)]
          · simp
          · intro n _ hn; simp [Ne.symm hn]
          · intro h; exact absurd hmem h
  rw [hsplit]
  unfold winSwPairs
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases winSwAlpha_zero_or_one X j p.1 with h1 | h1 <;>
    rcases TSw_beta_zero_or_one (winU X) j p.2 with h2 | h2 <;> simp [h1, h2]

private lemma winSwPairs_prime_eq_sum (X j : ℕ) :
    (((winSwPairs X j).filter (fun p => (p.1 * p.2 + 2).Prime)).card : ℝ) =
      ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
        winSwSeq X j n * (if (n + 2).Prime then 1 else 0) := by
  have hsplit : ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
        winSwSeq X j n * (if (n + 2).Prime then 1 else 0) =
      ∑ p ∈ (Finset.Icc 1 (TSw_M (winU X) j) ×ˢ Finset.Icc 1 (TSw_U (winU X) j)),
        winSwAlpha X j p.1 * TSw_beta (winU X) j p.2 *
          (if (p.1 * p.2 + 2).Prime then (1 : ℝ) else 0) := by
    calc ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
          winSwSeq X j n * (if (n + 2).Prime then 1 else 0)
        = ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
            ∑ p ∈ (Finset.Icc 1 (TSw_M (winU X) j) ×ˢ Finset.Icc 1 (TSw_U (winU X) j)),
              (if p.1 * p.2 = n then winSwAlpha X j p.1 * TSw_beta (winU X) j p.2 else 0) *
                (if (n + 2).Prime then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          unfold winSwSeq Taske724d7d203de1af512de02c5_convSeq
          rw [← Finset.sum_mul, Finset.sum_product, Finset.sum_mul]
      _ = ∑ p ∈ (Finset.Icc 1 (TSw_M (winU X) j) ×ˢ Finset.Icc 1 (TSw_U (winU X) j)),
            ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
              (if p.1 * p.2 = n then winSwAlpha X j p.1 * TSw_beta (winU X) j p.2 else 0) *
                (if (n + 2).Prime then (1 : ℝ) else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hm := (Finset.mem_product.mp hp).1
          have hk := (Finset.mem_product.mp hp).2
          have hmem : p.1 * p.2 ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j) :=
            Finset.mem_Icc.mpr ⟨Nat.mul_le_mul (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hk).1,
              Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hk).2⟩
          rw [Finset.sum_eq_single (p.1 * p.2)]
          · simp
          · intro n _ hn; simp [Ne.symm hn]
          · intro h; exact absurd hmem h
  rw [hsplit]
  unfold winSwPairs
  rw [Finset.card_filter, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases winSwAlpha_zero_or_one X j p.1 with h1 | h1 <;>
    rcases TSw_beta_zero_or_one (winU X) j p.2 with h2 | h2 <;>
    by_cases h3 : (p.1 * p.2 + 2).Prime <;> simp [h1, h2, h3]

private noncomputable def winSwSieve (X j : ℕ) : BoundingSieve where
  support := (Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j)).image (fun n => n + 2)
  prodPrimes := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winW X)
  prodPrimes_squarefree := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_squarefree _
  weights := fun m => winSwSeq X j (m - 2)
  weights_nonneg := fun m => winSwSeq_nonneg X j (m - 2)
  totalMass := ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j), winSwSeq X j n
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime := (TSw_sieve (winU X) j).nu_pos_of_prime
  nu_lt_one_of_prime := (TSw_sieve (winU X) j).nu_lt_one_of_prime

private lemma winSwPair_prod_mem {X j m k : ℕ} (hX : 100 ≤ X) (h : (m, k) ∈ winSwPairs X j) :
    k * m ∈ winTripleRaw X := by
  obtain ⟨hm, hk, hα, hβ⟩ := winSwPairs_mem h
  obtain ⟨⟨p2, p3, hp2, hp3, hroot, hle, hmeq⟩, hlo, hhi⟩ := (winSwAlpha_eq_one_iff X j m).mp hα
  obtain ⟨hL, hU, hkP⟩ := TSw_beta_spec hβ
  have hU1 : 1 ≤ TSw_U (winU X) j := le_trans (by have := hkP.two_le; omega) hU
  have hUpos : (0 : ℝ) < (TSw_U (winU X) j : ℝ) := by exact_mod_cast hU1
  have hz1 : 1 ≤ winZ X := by
    have hUge : 100 ≤ winU X := le_trans hX (winU_ge X (by omega))
    have h1 : (1 : ℝ) ≤ (winU X : ℝ) ^ (1 / 8 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ winU X)) (by norm_num)
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hk1 : 1 ≤ TSw_L (winU X) j := le_trans hz1 (TSw_L_ge (x := winU X) (j := j))
  have hLpos : (0 : ℝ) < (TSw_L (winU X) j : ℝ) := by exact_mod_cast hk1
  have hlo' : (X : ℝ) < ((k * m : ℕ) : ℝ) := by
    have hkL : (TSw_L (winU X) j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hL
    have hstep : (X : ℝ) / (TSw_L (winU X) j : ℝ) * (TSw_L (winU X) j : ℝ) < (m : ℝ) * (k : ℝ) :=
      mul_lt_mul hlo hkL hLpos (by positivity)
    rw [div_mul_cancel₀ _ hLpos.ne'] at hstep
    have hkm : (m : ℝ) * (k : ℝ) = ((k * m : ℕ) : ℝ) := by push_cast; ring
    linarith
  have hhi' : ((k * m : ℕ) : ℝ) ≤ (winU X : ℝ) := by
    have hkU : (k : ℝ) ≤ (TSw_U (winU X) j : ℝ) := by exact_mod_cast hU
    have hstep : (m : ℝ) * (k : ℝ) ≤ (winU X : ℝ) / (TSw_U (winU X) j : ℝ) * (TSw_U (winU X) j : ℝ) :=
      mul_le_mul hhi hkU (by positivity) (by positivity)
    rw [div_mul_cancel₀ _ hUpos.ne'] at hstep
    have hkm : (m : ℝ) * (k : ℝ) = ((k * m : ℕ) : ℝ) := by push_cast; ring
    linarith
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩,
    k, p2, p3, hkP, hp2, hp3, le_trans (TSw_L_ge (x := winU X) (j := j)) hL,
    le_trans hU (TSw_U_le_root (winU X) j), hroot, hle, by rw [hmeq]; ring⟩

private lemma winSw_count_lower {X : ℕ} (hX : 100 ≤ X)
    (h1δ : 1 < 1 + TSw_delta (winU X)) (hzpos : 0 < (winZ X : ℝ)) :
    (∑ j ∈ Finset.range (TSw_J (winU X)),
        ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j), winSwSeq X j n) ≤
      ((winTripleRaw X).card : ℝ) := by
  have hdisj : (↑(Finset.range (TSw_J (winU X))) : Set ℕ).PairwiseDisjoint (winSwPairs X) :=
    fun j _ j' _ hne =>
      ((TSw_pairs_disjoint (winU X) h1δ hzpos hne).mono_left (winSwPairs_subset hX)).mono_right
        (winSwPairs_subset hX)
  have hB : ((Finset.range (TSw_J (winU X))).biUnion (winSwPairs X)).card =
      ∑ j ∈ Finset.range (TSw_J (winU X)), (winSwPairs X j).card := Finset.card_biUnion hdisj
  have hinjB : Set.InjOn (fun p : ℕ × ℕ => p.2 * p.1)
      (↑((Finset.range (TSw_J (winU X))).biUnion (winSwPairs X))) := by
    intro p hp q hq heq
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j', _, hqj⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨_, _, _, hβ⟩ := winSwPairs_mem hpj
    obtain ⟨_, _, _, hβ'⟩ := winSwPairs_mem hqj
    obtain ⟨_, _, hkP⟩ := TSw_beta_spec hβ
    obtain ⟨_, hU', hkP'⟩ := TSw_beta_spec hβ'
    dsimp only at heq
    have hdiv : q.2 ∣ p.2 * p.1 := ⟨q.1, heq⟩
    rcases TSw_pair_prime_factor (winSwPairs_subset hX hpj) hkP' hdiv with h | h
    · have hmq : p.1 = q.1 := mul_left_cancel₀ hkP.ne_zero (by rw [heq, h])
      exact Prod.ext hmq h.symm
    · exact absurd h (by have := le_trans hU' (TSw_U_le_root (winU X) j'); omega)
  have hsubB : Set.MapsTo (fun p : ℕ × ℕ => p.2 * p.1)
      (↑((Finset.range (TSw_J (winU X))).biUnion (winSwPairs X))) (↑(winTripleRaw X)) := by
    intro p hp
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    exact winSwPair_prod_mem hX hpj
  calc (∑ j ∈ Finset.range (TSw_J (winU X)),
        ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j), winSwSeq X j n)
      = ∑ j ∈ Finset.range (TSw_J (winU X)), ((winSwPairs X j).card : ℝ) :=
        Finset.sum_congr rfl fun j _ => (winSwPairs_eq_sum X j).symm
    _ = (((Finset.range (TSw_J (winU X))).biUnion (winSwPairs X)).card : ℝ) := by
        rw [hB, Nat.cast_sum]
    _ ≤ ((winTripleRaw X).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card_of_injOn _ hsubB hinjB)

private noncomputable def winSwTri (X : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc (winZ X) (winRoot X)).filter Nat.Prime ×ˢ
    ((Finset.Ioc (winRoot X) (winU X)).filter Nat.Prime ×ˢ
      (Finset.Icc 1 (winU X)).filter Nat.Prime)).filter
    (fun t => t.2.1 ≤ t.2.2 ∧ X < t.1 * t.2.1 * t.2.2 ∧ t.1 * t.2.1 * t.2.2 ≤ winU X)

private lemma winSwTri_subset {X : ℕ} (hX : 100 ≤ X) :
    winSwTri X ⊆ TSw_Tri (winU X) := by
  intro t ht
  have h' := Finset.mem_filter.mp ht
  have hUdiv : winU X / 2 ≤ X := winU_div_two_le X (by omega)
  exact Finset.mem_filter.mpr ⟨h'.1, h'.2.1, by omega, h'.2.2.2⟩

private lemma winSw_triRaw_eq_image (X : ℕ) :
    winTripleRaw X = (winSwTri X).image TSw_mult := by
  ext n
  simp only [Finset.mem_image, winTripleRaw, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, p1, p2, p3, hp1, hp2, hp3, hz, hr1, hr2, hle, rfl⟩
    refine ⟨(p1, p2, p3), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩,
      hle, hlo, hhi⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hz, hr1⟩, hp1⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hr2, ?_⟩, hp2⟩
      exact le_trans (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos)
        ⟨p1 * p3, by ring⟩) hhi
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3.pos, ?_⟩, hp3⟩
      exact le_trans (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos)
        ⟨p1 * p2, by ring⟩) hhi
  · rintro ⟨t, ht, rfl⟩
    have h' := Finset.mem_filter.mp ht
    have hp := Finset.mem_product.mp h'.1
    have hp1 := Finset.mem_filter.mp hp.1
    have hp23 := Finset.mem_product.mp hp.2
    have hp2 := Finset.mem_filter.mp hp23.1
    have hp3 := Finset.mem_filter.mp hp23.2
    exact ⟨⟨h'.2.2.1, h'.2.2.2⟩, t.1, t.2.1, t.2.2, hp1.2, hp2.2, hp3.2,
      (Finset.mem_Icc.mp hp1.1).1, (Finset.mem_Icc.mp hp1.1).2,
      (Finset.mem_Ioc.mp hp2.1).1, h'.2.1, rfl⟩

private noncomputable def winSwCore (X n : ℕ) : Prop :=
  (X : ℝ) * (1 + TSw_delta (winU X)) < (n : ℝ) ∧
    (n : ℝ) ≤ (winU X : ℝ) / (1 + TSw_delta (winU X))

private lemma winSw_shell_card {X : ℕ} (hX : 100 ≤ X) (hδ : 0 ≤ TSw_delta (winU X)) :
    (((Finset.Ioc X (winU X)).filter (fun n => ¬ winSwCore X n)).card : ℝ) ≤
      2 * (winU X : ℝ) * TSw_delta (winU X) + 3 := by
  let U := winU X
  have hXU : (X : ℝ) ≤ (U : ℝ) := Nat.cast_le.mpr (winU_ge X (by omega))
  have h1δ : (0 : ℝ) < 1 + TSw_delta U := by linarith
  have hsub : (Finset.Ioc X U).filter (fun n => ¬ winSwCore X n) ⊆
      (Finset.filter (fun n : ℕ => (n : ℝ) ≤ (X : ℝ) * (1 + TSw_delta U)) (Finset.Ioc X U)) ∪
      (Finset.filter (fun n : ℕ => (U : ℝ) / (1 + TSw_delta U) < (n : ℝ)) (Finset.Ioc X U)) := by
    intro n hn
    have h1 := Finset.mem_filter.mp hn
    by_cases hle : (n : ℝ) ≤ (X : ℝ) * (1 + TSw_delta U)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1.1, hle⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1.1, ?_⟩)
      by_contra h3
      exact h1.2 ⟨lt_of_not_ge hle, le_of_not_gt h3⟩
  have hcard : (((Finset.Ioc X U).filter (fun n => ¬ winSwCore X n)).card : ℝ) ≤
      ((Finset.filter (fun n : ℕ => (n : ℝ) ≤ (X : ℝ) * (1 + TSw_delta U)) (Finset.Ioc X U)).card : ℝ) +
      ((Finset.filter (fun n : ℕ => (U : ℝ) / (1 + TSw_delta U) < (n : ℝ)) (Finset.Ioc X U)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hS1 := TSw_card_le_of_le X U ((X : ℝ) * (1 + TSw_delta U)) (by positivity)
    (by nlinarith [Nat.cast_nonneg (α := ℝ) X])
  have hS2 := TSw_card_le_of_gt X U ((U : ℝ) / (1 + TSw_delta U))
    (div_le_self (by positivity) (by linarith))
  have hUδ : (U : ℝ) - (U : ℝ) / (1 + TSw_delta U) ≤ (U : ℝ) * TSw_delta U := by
    have h1 : (U : ℝ) / (1 + TSw_delta U) = (U : ℝ) - (U : ℝ) * TSw_delta U / (1 + TSw_delta U) := by
      field_simp [h1δ.ne']; ring
    rw [h1]
    have h2 : (U : ℝ) * TSw_delta U / (1 + TSw_delta U) ≤ (U : ℝ) * TSw_delta U :=
      div_le_self (mul_nonneg (Nat.cast_nonneg _) hδ) (by linarith)
    linarith
  have hXδ : (X : ℝ) * (1 + TSw_delta U) - (X : ℝ) ≤ (U : ℝ) * TSw_delta U := by
    nlinarith [hXU, hδ]
  linarith

private lemma winSw_count {X : ℕ} (hX : 100 ≤ X)
    (h1δ : 1 < 1 + TSw_delta (winU X)) (hzpos : 0 < (winZ X : ℝ)) :
    ((winTriple X).card : ℝ) ≤
      (∑ j ∈ Finset.range (TSw_J (winU X)),
        ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
          winSwSeq X j n * (if (n + 2).Prime then 1 else 0)) +
        2 * (winU X : ℝ) * TSw_delta (winU X) + 3 := by
  let U := winU X
  have hδ : 0 ≤ TSw_delta U := by unfold TSw_delta; positivity
  have htri : winTriple X = ((winSwTri X).filter (fun t => (TSw_mult t + 2).Prime)).image TSw_mult := by
    rw [winTriple, winSw_triRaw_eq_image, Finset.filter_image]
  have hinjT : Set.InjOn TSw_mult (↑((winSwTri X).filter (fun t => (TSw_mult t + 2).Prime))) :=
    (TSw_mult_injOn U).mono (Finset.coe_subset.mpr ((Finset.filter_subset _ _).trans (winSwTri_subset hX)))
  have hcardT : ((winTriple X).card : ℝ) =
      (((winSwTri X).filter (fun t => (TSw_mult t + 2).Prime)).card : ℝ) := by
    rw [htri, Finset.card_image_of_injOn hinjT]
  set Cc := (winSwTri X).filter (fun t => winSwCore X (TSw_mult t) ∧ (TSw_mult t + 2).Prime)
  set Cs := (winSwTri X).filter (fun t => ¬ winSwCore X (TSw_mult t) ∧ (TSw_mult t + 2).Prime)
  have hsubCS : (winSwTri X).filter (fun t => (TSw_mult t + 2).Prime) ⊆ Cc ∪ Cs := by
    intro t ht
    have h := Finset.mem_filter.mp ht
    by_cases hc : winSwCore X (TSw_mult t)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h.1, hc, h.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h.1, hc, h.2⟩)
  have hdisj' : (↑(Finset.range (TSw_J U)) : Set ℕ).PairwiseDisjoint
      (fun j => (winSwPairs X j).filter (fun p => (p.1 * p.2 + 2).Prime)) := fun j _ j' _ hne =>
    (((TSw_pairs_disjoint U h1δ hzpos hne).mono_left (winSwPairs_subset hX)).mono_right
      (winSwPairs_subset hX)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hG : ((Finset.range (TSw_J U)).biUnion
        (fun j => (winSwPairs X j).filter (fun p => (p.1 * p.2 + 2).Prime))).card =
      ∑ j ∈ Finset.range (TSw_J U), ((winSwPairs X j).filter (fun p => (p.1 * p.2 + 2).Prime)).card :=
    Finset.card_biUnion hdisj'
  have hinjC : Set.InjOn (fun t : ℕ × ℕ × ℕ => (t.2.1 * t.2.2, t.1)) (↑Cc) := by
    intro t ht s hs heq
    obtain ⟨_, ht2, ht3, _, _, _, htle, _, _⟩ := TSw_mem_Tri (winSwTri_subset hX (Finset.mem_filter.mp ht).1)
    obtain ⟨_, hs2, hs3, _, _, _, hsle, _, _⟩ := TSw_mem_Tri (winSwTri_subset hX (Finset.mem_filter.mp hs).1)
    obtain ⟨ha, hb⟩ := TSw_pair23_inj ht2 ht3 hs2 hs3 htle hsle (congrArg Prod.fst heq)
    exact Prod.ext (congrArg Prod.snd heq) (Prod.ext ha hb)
  have hsubC : Set.MapsTo (fun t : ℕ × ℕ × ℕ => (t.2.1 * t.2.2, t.1)) (↑Cc)
      (↑((Finset.range (TSw_J U)).biUnion
        (fun j => (winSwPairs X j).filter (fun p => (p.1 * p.2 + 2).Prime)))) := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨ht1, ht2, ht3, htz, htr, htro, htle, _, _⟩ := TSw_mem_Tri (winSwTri_subset hX ht'.1)
    have hz : (winZ X : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast htz
    have hr : (t.1 : ℝ) ≤ (winRoot X : ℝ) := by exact_mod_cast htr
    have hz1 : 1 ≤ winZ X := by exact_mod_cast hzpos
    set j := TSw_idx U t.1
    have hjJ : j < TSw_J U := TSw_idx_lt_J h1δ hzpos hz hr
    have hbox : TSw_L U j ≤ t.1 ∧ t.1 ≤ TSw_U U j := (TSw_mem_box_iff h1δ hzpos hz hr).mpr rfl
    have hβ : TSw_beta U j t.1 = 1 := (TSw_beta_eq_one_iff U j t.1).mpr ⟨hbox.1, hbox.2, ht1⟩
    have hUδ : (TSw_U U j : ℝ) ≤ (TSw_L U j : ℝ) * (1 + TSw_delta U) := TSw_U_le_L_mul hδ hz1
    have hLpos : (0 : ℝ) < (TSw_L U j : ℝ) := by exact_mod_cast le_trans hz1 (TSw_L_ge (x := U) (j := j))
    have hUpos : (0 : ℝ) < (TSw_U U j : ℝ) := by exact_mod_cast le_trans ht1.pos hbox.2
    have h1δpos : (0 : ℝ) < 1 + TSw_delta U := by linarith
    have hLt : (TSw_L U j : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast hbox.1
    have hUt : (t.1 : ℝ) ≤ (TSw_U U j : ℝ) := by exact_mod_cast hbox.2
    have hn : ((TSw_mult t : ℕ) : ℝ) = (t.1 : ℝ) * ((t.2.1 * t.2.2 : ℕ) : ℝ) := by
      unfold TSw_mult; push_cast; ring
    have hmp : (0 : ℝ) ≤ ((t.2.1 * t.2.2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlo_m : (X : ℝ) / (TSw_L U j : ℝ) < ((t.2.1 * t.2.2 : ℕ) : ℝ) := by
      have h1 : (X : ℝ) * (1 + TSw_delta U) <
          ((TSw_L U j : ℝ) * ((t.2.1 * t.2.2 : ℕ) : ℝ)) * (1 + TSw_delta U) := by
        have ha : (t.1 : ℝ) * ((t.2.1 * t.2.2 : ℕ) : ℝ) ≤ (TSw_U U j : ℝ) * ((t.2.1 * t.2.2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hUt hmp
        have hb : (TSw_U U j : ℝ) * ((t.2.1 * t.2.2 : ℕ) : ℝ) ≤
            (TSw_L U j : ℝ) * (1 + TSw_delta U) * ((t.2.1 * t.2.2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hUδ hmp
        linarith [ht'.2.1.1]
      have h2 := lt_of_mul_lt_mul_right h1 h1δpos.le
      rwa [div_lt_iff₀ hLpos, mul_comm]
    have hhi_m : ((t.2.1 * t.2.2 : ℕ) : ℝ) ≤ (U : ℝ) / (TSw_U U j : ℝ) := by
      have h1 : (TSw_U U j : ℝ) ≤ (t.1 : ℝ) * (1 + TSw_delta U) := by
        linarith [mul_le_mul_of_nonneg_right hLt h1δpos.le]
      have h2 : (TSw_U U j : ℝ) * ((t.2.1 * t.2.2 : ℕ) : ℝ) ≤ (1 + TSw_delta U) * ((TSw_mult t : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right h1 hmp
        linarith [show (t.1 : ℝ) * (1 + TSw_delta U) * ((t.2.1 * t.2.2 : ℕ) : ℝ) =
          (1 + TSw_delta U) * ((TSw_mult t : ℕ) : ℝ) by rw [hn]; ring]
      have h3 : (1 + TSw_delta U) * ((TSw_mult t : ℕ) : ℝ) ≤ (U : ℝ) := by
        have := (le_div_iff₀ h1δpos).mp ht'.2.1.2; linarith
      rw [le_div_iff₀ hUpos, mul_comm]; linarith
    have hα : winSwAlpha X j (t.2.1 * t.2.2) = 1 :=
      (winSwAlpha_eq_one_iff X j (t.2.1 * t.2.2)).mpr
        ⟨⟨t.2.1, t.2.2, ht2, ht3, htro, htle, rfl⟩, hlo_m, hhi_m⟩
    have hpairs : (t.2.1 * t.2.2, t.1) ∈ winSwPairs X j :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.mul_pos ht2.pos ht3.pos), Nat.le_floor hhi_m⟩,
          Finset.mem_Icc.mpr ⟨ht1.pos, hbox.2⟩⟩, hα, hβ⟩
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, Finset.mem_filter.mpr ⟨hpairs, ?_⟩⟩
    have hmul : t.2.1 * t.2.2 * t.1 + 2 = TSw_mult t + 2 := by unfold TSw_mult; ring
    rw [hmul]; exact ht'.2.2
  have hCc := Finset.card_le_card_of_injOn _ hsubC hinjC
  have hsubS : Set.MapsTo TSw_mult (↑Cs) (↑((Finset.Ioc X U).filter (fun n => ¬ winSwCore X n))) := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    have htr := Finset.mem_filter.mp ht'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨htr.2.2.1, htr.2.2.2⟩, ht'.2.1⟩
  have hinjS : Set.InjOn TSw_mult (↑Cs) :=
    (TSw_mult_injOn U).mono (Finset.coe_subset.mpr ((Finset.filter_subset _ _).trans (winSwTri_subset hX)))
  have hCs := Finset.card_le_card_of_injOn _ hsubS hinjS
  have hsum : (∑ j ∈ Finset.range (TSw_J U),
        ((winSwPairs X j).filter (fun p => (p.1 * p.2 + 2).Prime)).card : ℝ) =
      ∑ j ∈ Finset.range (TSw_J U),
        ∑ n ∈ Finset.Icc 1 (TSw_M U j * TSw_U U j),
          winSwSeq X j n * (if (n + 2).Prime then 1 else 0) :=
    Finset.sum_congr rfl fun j _ => winSwPairs_prime_eq_sum X j
  have hcard1 : ((winTriple X).card : ℝ) ≤ (Cc.card : ℝ) + (Cs.card : ℝ) := by
    rw [hcardT]; exact_mod_cast (Finset.card_le_card hsubCS).trans (Finset.card_union_le Cc Cs)
  have hcard2 : (Cc.card : ℝ) ≤ ∑ j ∈ Finset.range (TSw_J U),
      ∑ n ∈ Finset.Icc 1 (TSw_M U j * TSw_U U j),
        winSwSeq X j n * (if (n + 2).Prime then 1 else 0) := by
    rw [← hsum]
    have h1 : (Cc.card : ℝ) ≤ (((Finset.range (TSw_J U)).biUnion
        (fun j => (winSwPairs X j).filter (fun p => (p.1 * p.2 + 2).Prime))).card : ℝ) :=
      Nat.cast_le.mpr hCc
    rwa [hG, Nat.cast_sum] at h1
  have hcard3 : (Cs.card : ℝ) ≤ 2 * (U : ℝ) * TSw_delta U + 3 :=
    (Nat.cast_le.mpr hCs).trans (winSw_shell_card hX hδ)
  linarith

private lemma winSw_box_sift {X j : ℕ} (hX : 100 ≤ X) (hw : winW X ≤ winU X / 2) :
    (∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
        winSwSeq X j n * (if (n + 2).Prime then 1 else 0)) ≤
      (winSwSieve X j).siftedSum := by
  let U := winU X
  have hsift : (winSwSieve X j).siftedSum =
      ∑ n ∈ Finset.Icc 1 (TSw_M U j * TSw_U U j),
        if Nat.Coprime (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winW X)) (n + 2)
        then winSwSeq X j n else 0 := by
    unfold BoundingSieve.siftedSum
    simp only [winSwSieve]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun n _ => ?_
      have hsub : n + 2 - 2 = n := by omega
      rw [hsub]; rfl
    · intro a _ b _ hab; dsimp only at hab; omega
  rw [hsift]
  refine Finset.sum_le_sum fun n _ => ?_
  by_cases h0 : winSwSeq X j n = 0
  · simp [h0]
  have hpos : 0 < winSwSeq X j n := lt_of_le_of_ne (winSwSeq_nonneg X j n) (Ne.symm h0)
  obtain ⟨m, k, hm, hk, hmk, hα, hβ⟩ := winSwSeq_pos_iff hpos
  have hpair : (m, k) ∈ winSwPairs X j :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hk⟩, hα, hβ⟩
  have hlo : (U : ℝ) / 2 < (n : ℝ) := by
    have h1 := TSw_pair_prod_gt_half (winSwPairs_subset hX hpair)
    have h2 : k * m = n := by rw [mul_comm, hmk]
    rwa [h2] at h1
  by_cases hp : (n + 2).Prime
  · simp only [hp, ↓reduceIte, mul_one]
    have hcop : Nat.Coprime (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winW X)) (n + 2) := by
      by_contra hnc
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hnc
      have hqP := Nat.dvd_trans hqd (Nat.gcd_dvd_left _ _)
      have hqeq : q = n + 2 := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_trans hqd (Nat.gcd_dvd_right _ _))
      have hmem : q ∈ (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winW X)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, hqP,
          (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_squarefree _).ne_zero⟩
      rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_factors] at hmem
      have hlt : q < winW X := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_mem_oddPrimes hmem).2.2
      have hwR : (winW X : ℝ) ≤ (U : ℝ) / 2 :=
        le_trans (by exact_mod_cast hw : (winW X : ℝ) ≤ ((U / 2 : ℕ) : ℝ))
          (by exact_mod_cast Nat.cast_div_le)
      have hqlt : (q : ℝ) < (winW X : ℝ) := by exact_mod_cast hlt
      rw [hqeq] at hqlt; push_cast at hqlt; linarith only [hlo, hwR, hqlt]
    split_ifs
    exact le_rfl
  · simp only [hp, ↓reduceIte, mul_zero]
    split_ifs <;> [exact winSwSeq_nonneg X j n; exact le_rfl]

private noncomputable def winSwConvD (X j d : ℕ) : ℝ :=
  Taske724d7d203de1af512de02c5_convDelta (winSwAlpha X j) (TSw_beta (winU X) j)
    (TSw_M (winU X) j) (TSw_U (winU X) j) d (d - 2)

private noncomputable def winSwDefect (X j d : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
    (if ¬ Nat.Coprime n d then winSwSeq X j n else 0)

private lemma winSwDefect_nonneg (X j d : ℕ) : 0 ≤ winSwDefect X j d :=
  Finset.sum_nonneg fun n _ => by split_ifs <;> [exact le_rfl; exact winSwSeq_nonneg X j n]

private lemma winSw_multSum (X j d : ℕ) :
    (winSwSieve X j).multSum d =
      ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
        (if d ∣ n + 2 then winSwSeq X j n else 0) := by
  unfold BoundingSieve.multSum; simp only [winSwSieve]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun n _ => ?_
    have hsub : n + 2 - 2 = n := by omega
    rw [hsub]
  · intro a _ b _ hab; dsimp only at hab; omega

private lemma winSw_rem_one (X j : ℕ) : (winSwSieve X j).rem 1 = 0 := by
  unfold BoundingSieve.rem; rw [winSw_multSum]
  have hnu : (winSwSieve X j).nu 1 = 1 := progressionDensity_mult.map_one
  have htot : (winSwSieve X j).totalMass =
      ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j), winSwSeq X j n := rfl
  rw [hnu, htot]; simp

private lemma winSw_rem_bound (X j d : ℕ)
    (hdP : d ∣ Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winW X)) (hd1 : 1 < d) :
    |(winSwSieve X j).rem d| ≤ |winSwConvD X j d| + (1 / (d.totient : ℝ)) * winSwDefect X j d := by
  have hd3 : 3 ≤ d := TSw_d_ge_three (winU X) d hdP hd1
  have hrem_eq : (winSwSieve X j).rem d =
      winSwConvD X j d - (1 / (d.totient : ℝ)) * winSwDefect X j d := by
    unfold BoundingSieve.rem
    have hnu : (winSwSieve X j).nu d = 1 / (d.totient : ℝ) := by
      change ((d.totient : ℝ))⁻¹ = _; rw [one_div]
    have htot : (winSwSieve X j).totalMass =
        ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j), winSwSeq X j n := rfl
    have hcd : winSwConvD X j d =
        (∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
          if n % d = (d - 2) % d then winSwSeq X j n else 0) -
        (1 / (d.totient : ℝ)) *
          (∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
            if Nat.Coprime n d then winSwSeq X j n else 0) := by
      unfold winSwConvD Taske724d7d203de1af512de02c5_convDelta winSwSeq
      rw [Finset.sum_filter, Finset.sum_filter]
    have hsplit : ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j), winSwSeq X j n =
        (∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
          if Nat.Coprime n d then winSwSeq X j n else 0) + winSwDefect X j d := by
      unfold winSwDefect; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => by by_cases h : Nat.Coprime n d <;> simp [h]
    have hshift : (∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
          if d ∣ n + 2 then winSwSeq X j n else 0) =
        ∑ n ∈ Finset.Icc 1 (TSw_M (winU X) j * TSw_U (winU X) j),
          if n % d = (d - 2) % d then winSwSeq X j n else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : d ∣ n + 2
      · simp only [h, (TSw_shift_mod hd3).mp h, ↓reduceIte]
      · have h' : n % d ≠ (d - 2) % d := fun h' => h ((TSw_shift_mod hd3).mpr h')
        simp only [h, h', ↓reduceIte]
    rw [winSw_multSum, hnu, htot, hcd, hshift, hsplit]; ring
  rw [hrem_eq]
  have hnn : 0 ≤ (1 / (d.totient : ℝ)) * winSwDefect X j d :=
    mul_nonneg (by positivity) (winSwDefect_nonneg X j d)
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hnn])

private lemma winSw_defect_sum_le {X j D : ℕ} (hX : 100 ≤ X)
    (hwroot : winW X ≤ winRoot X) (hz2 : 2 ≤ winZ X) :
    ∑ d ∈ (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winW X)).divisors,
      (if d < D then (1 / (d.totient : ℝ)) * winSwDefect X j d else 0) ≤
      ((winSwPairs X j).card : ℝ) * (((TSw_L (winU X) j : ℝ) - 1)⁻¹ *
        (Taske724d7d203de1af512de02c5_V (winW X))⁻¹) := by
  let U := winU X
  let P := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winW X)
  have h1 : ∑ d ∈ P.divisors, (if d < D then (1 / (d.totient : ℝ)) * winSwDefect X j d else 0) ≤
      ∑ d ∈ P.divisors, (1 / (d.totient : ℝ)) * winSwDefect X j d :=
    Finset.sum_le_sum fun d _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (winSwDefect_nonneg X j d)
  have hdef_eq : ∀ d : ℕ, winSwDefect X j d =
      ∑ p ∈ (Finset.Icc 1 (TSw_M U j) ×ˢ Finset.Icc 1 (TSw_U U j)),
        winSwAlpha X j p.1 * TSw_beta U j p.2 * (if ¬ Nat.Coprime (p.1 * p.2) d then 1 else 0) := by
    intro d
    unfold winSwDefect
    calc ∑ n ∈ Finset.Icc 1 (TSw_M U j * TSw_U U j), (if ¬ Nat.Coprime n d then winSwSeq X j n else 0)
        = ∑ n ∈ Finset.Icc 1 (TSw_M U j * TSw_U U j),
            ∑ p ∈ (Finset.Icc 1 (TSw_M U j) ×ˢ Finset.Icc 1 (TSw_U U j)),
              (if p.1 * p.2 = n then winSwAlpha X j p.1 * TSw_beta U j p.2 else 0) *
                (if ¬ Nat.Coprime n d then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          unfold winSwSeq Taske724d7d203de1af512de02c5_convSeq
          rw [Finset.sum_product]
          by_cases h : Nat.Coprime n d
          · have h' : ¬ ¬ Nat.Coprime n d := not_not.mpr h
            simp only [ite_eq_right (fun hn => absurd h hn), mul_zero, Finset.sum_const_zero]
          · simp only [ite_eq_left (fun hn => absurd hn h), mul_one]; rfl
      _ = ∑ p ∈ (Finset.Icc 1 (TSw_M U j) ×ˢ Finset.Icc 1 (TSw_U U j)),
            ∑ n ∈ Finset.Icc 1 (TSw_M U j * TSw_U U j),
              (if p.1 * p.2 = n then winSwAlpha X j p.1 * TSw_beta U j p.2 else 0) *
                (if ¬ Nat.Coprime n d then (1 : ℝ) else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hm := (Finset.mem_product.mp hp).1
          have hk := (Finset.mem_product.mp hp).2
          have hmem : p.1 * p.2 ∈ Finset.Icc 1 (TSw_M U j * TSw_U U j) :=
            Finset.mem_Icc.mpr ⟨Nat.mul_le_mul (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hk).1,
              Nat.mul_le_mul (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hk).2⟩
          rw [Finset.sum_eq_single (p.1 * p.2)]
          · simp
          · intro n _ hn; simp [Ne.symm hn]
          · intro h; exact absurd hmem h
  have hswap : ∑ d ∈ P.divisors, (1 / (d.totient : ℝ)) * winSwDefect X j d =
      ∑ p ∈ (Finset.Icc 1 (TSw_M U j) ×ˢ Finset.Icc 1 (TSw_U U j)),
        winSwAlpha X j p.1 * TSw_beta U j p.2 *
          (∑ d ∈ P.divisors, (1 / (d.totient : ℝ)) * (if ¬ Nat.Coprime (p.1 * p.2) d then 1 else 0)) := by
    simp_rw [hdef_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => by ring
  have hterm : ∀ p ∈ (Finset.Icc 1 (TSw_M U j) ×ˢ Finset.Icc 1 (TSw_U U j)),
      winSwAlpha X j p.1 * TSw_beta U j p.2 *
        (∑ d ∈ P.divisors, (1 / (d.totient : ℝ)) * (if ¬ Nat.Coprime (p.1 * p.2) d then 1 else 0)) ≤
      winSwAlpha X j p.1 * TSw_beta U j p.2 *
        (((TSw_L U j : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (winW X))⁻¹) := by
    intro p hp
    rcases winSwAlpha_zero_or_one X j p.1 with ha | ha <;>
      rcases TSw_beta_zero_or_one U j p.2 with hb | hb
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · have hpair : (p.1, p.2) ∈ winSwPairs X j := Finset.mem_filter.mpr ⟨hp, ha, hb⟩
      have hbound := TSw_inner_le (winSwPairs_subset hX hpair) hwroot hz2
      simp only [ha, hb, one_mul]; exact hbound
  have hsum_pairs : ∑ p ∈ (Finset.Icc 1 (TSw_M U j) ×ˢ Finset.Icc 1 (TSw_U U j)),
        winSwAlpha X j p.1 * TSw_beta U j p.2 = ((winSwPairs X j).card : ℝ) := by
    dsimp only [U]
    unfold winSwPairs
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases winSwAlpha_zero_or_one X j p.1 with h1 | h1 <;>
      rcases TSw_beta_zero_or_one (winU X) j p.2 with h2 | h2 <;> simp [h1, h2]
  calc _ ≤ ∑ d ∈ P.divisors, (1 / (d.totient : ℝ)) * winSwDefect X j d := h1
    _ = _ := hswap
    _ ≤ ∑ p ∈ (Finset.Icc 1 (TSw_M U j) ×ˢ Finset.Icc 1 (TSw_U U j)),
          winSwAlpha X j p.1 * TSw_beta U j p.2 *
            (((TSw_L U j : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (winW X))⁻¹) :=
        Finset.sum_le_sum hterm
    _ = ((winSwPairs X j).card : ℝ) *
          (((TSw_L U j : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (winW X))⁻¹) := by
        rw [← Finset.sum_mul, hsum_pairs]

set_option maxHeartbeats 1600000 in
private lemma winSw_box_error :
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ X : ℕ in atTop, ∀ j : ℕ,
      upperErrSum (winSwSieve X j) (winLevel X)
        (upperRosserWeight (winSwSieve X j).prodPrimes (winLevel X)) ≤
        C' * (winU X : ℝ) * (Real.log (winU X : ℝ)) ^ (-(40 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbv⟩ := Taske724d7d203de1af512de02c5_conv_bv 40 (by norm_num) (by norm_num)
  obtain ⟨c, hc, hVl⟩ := TSw_V_lower
  have hxp2 : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) :=
    tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))) 2
  have hlog40 : ∀ᶠ x : ℕ in atTop, (Real.log (x : ℝ)) ^ (40 : ℕ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) / 2 := by
    have h1 := Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1 / 9) 40 (by norm_num)
    have h2 : ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (1 / 9 : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) / 2 := by
      have h3 : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ (x : ℝ) ^ (1 / 8 - 1 / 9 : ℝ) :=
        tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))) 2
      filter_upwards [h3, eventually_ge_atTop 1] with x hx hx1
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hmul : (x : ℝ) ^ (1 / 9 : ℝ) * (x : ℝ) ^ (1 / 8 - 1 / 9 : ℝ) = (x : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hxpos]; ring_nf
      have := mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hxpos.le (1 / 9 : ℝ))
      linarith
    filter_upwards [h1, h2] with x h1 h2
    rw [← Real.rpow_natCast]
    exact h1.trans h2
  have hwroot : ∀ᶠ x : ℕ in atTop,
      Taske724d7d203de1af512de02c5_w x ≤ Taske724d7d203de1af512de02c5_root x := by
    have hlev : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ Real.log (x : ℝ) :=
      tendsto_atTop.mp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))) 2
    have hroot : ∀ᶠ x : ℕ in atTop, (16 : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) :=
      tendsto_atTop.mp ((tendsto_rpow_atTop (by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))) 16
    filter_upwards [hlev, hroot, eventually_ge_atTop 100] with x hlog hroot hx100
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hlev_le : (Taske724d7d203de1af512de02c5_level x : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) / 16 := by
      have h1 : (Taske724d7d203de1af512de02c5_level x : ℝ) ≤
          (x : ℝ) ^ (1 / 2 : ℝ) / (Real.log (x : ℝ)) ^ (100 : ℕ) := Nat.floor_le (by positivity)
      have h2 : (16 : ℝ) ≤ (Real.log (x : ℝ)) ^ (100 : ℕ) := by
        have h3 : (2 : ℝ) ^ (100 : ℕ) ≤ (Real.log (x : ℝ)) ^ (100 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hlog 100
        have h4 : (16 : ℝ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
        linarith
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) h2)
    have hw_le : (Taske724d7d203de1af512de02c5_w x : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) / 2 + 1 := by
      have h1 : (Taske724d7d203de1af512de02c5_w x : ℝ) <
          ((Taske724d7d203de1af512de02c5_level x : ℝ)) ^ (2 / 3 : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : ((Taske724d7d203de1af512de02c5_level x : ℝ)) ^ (2 / 3 : ℝ) ≤
          ((x : ℝ) ^ (1 / 2 : ℝ) / 16) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hlev_le (by norm_num)
      have h3 : ((x : ℝ) ^ (1 / 2 : ℝ) / 16) ^ (2 / 3 : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) / 2 := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hxpos.le,
          show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num]
        have h16 : (2 : ℝ) ≤ (16 : ℝ) ^ (2 / 3 : ℝ) := by
          have h1 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
          rw [h1, ← Real.rpow_mul (by norm_num)]
          have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 : ℝ) ≤ 4 * (2 / 3 : ℝ))
          rwa [Real.rpow_one] at h2
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h16
      linarith
    have hrt_ge : (x : ℝ) ^ (1 / 3 : ℝ) - 1 < (Taske724d7d203de1af512de02c5_root x : ℝ) := by
      unfold Taske724d7d203de1af512de02c5_root
      linarith [Nat.lt_floor_add_one ((x : ℝ) ^ (1 / 3 : ℝ))]
    exact_mod_cast (by linarith : (Taske724d7d203de1af512de02c5_w x : ℝ) ≤
      (Taske724d7d203de1af512de02c5_root x : ℝ))
  have hsmall : ∀ᶠ x : ℕ in atTop, (2 / c) * (x : ℝ) ^ (7 / 8 : ℝ) * Real.log (x : ℝ) ≤
      (x : ℝ) * (Real.log (x : ℝ)) ^ (-(40 : ℝ)) := by
    have h1b := Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1 / 8) 42 (by norm_num)
    have hfac : ∀ᶠ x : ℕ in atTop, max 2 (2 / c) ≤ Real.log (x : ℝ) :=
      tendsto_atTop.mp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))) _
    filter_upwards [h1b, hfac, eventually_ge_atTop 1] with x h1b hfac hx1
    have hlogpos : 0 < Real.log (x : ℝ) := by linarith [le_max_left (2 : ℝ) (2 / c)]
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hlog42 : Real.log (x : ℝ) * (Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (40 : ℝ)) =
        (Real.log (x : ℝ)) ^ (42 : ℝ) := by
      calc _ = (Real.log (x : ℝ)) ^ (1 : ℝ) * ((Real.log (x : ℝ)) ^ (1 : ℝ) *
            (Real.log (x : ℝ)) ^ (40 : ℝ)) := by rw [Real.rpow_one]
        _ = (Real.log (x : ℝ)) ^ (1 + (1 + 40 : ℝ)) := by
            rw [← Real.rpow_add hlogpos, ← Real.rpow_add hlogpos]
        _ = _ := by norm_num
    have hstep : (2 / c) * (Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (40 : ℝ)) ≤ (x : ℝ) ^ (1 / 8 : ℝ) := by
      calc _ ≤ Real.log (x : ℝ) * (Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (40 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) hfac) (by positivity)
        _ = (Real.log (x : ℝ)) ^ (42 : ℝ) := hlog42
        _ ≤ (x : ℝ) ^ (1 / 8 : ℝ) := h1b
    have hmul : (2 / c) * (x : ℝ) ^ (7 / 8 : ℝ) * Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (40 : ℝ) ≤
        (x : ℝ) := by
      calc _ = (x : ℝ) ^ (7 / 8 : ℝ) * ((2 / c) * (Real.log (x : ℝ) * (Real.log (x : ℝ)) ^ (40 : ℝ))) := by ring
        _ ≤ (x : ℝ) ^ (7 / 8 : ℝ) * (x : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (x : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    have hpow40 : 0 < (Real.log (x : ℝ)) ^ (40 : ℝ) := Real.rpow_pos_of_pos hlogpos _
    have hinv : (x : ℝ) * (Real.log (x : ℝ)) ^ (-(40 : ℝ)) * (Real.log (x : ℝ)) ^ (40 : ℝ) = (x : ℝ) := by
      rw [Real.rpow_neg hlogpos.le, mul_assoc, inv_mul_cancel₀ hpow40.ne', mul_one]
    exact le_of_mul_le_mul_right (hmul.trans_eq hinv.symm) hpow40
  refine ⟨C₀ + 1, by linarith, ?_⟩
  filter_upwards [tendsto_winU.eventually hbv, tendsto_winU.eventually hVl,
    tendsto_winU.eventually hxp2, tendsto_winU.eventually hlog40,
    tendsto_winU.eventually hwroot, tendsto_winU.eventually hsmall,
    eventually_ge_atTop 100] with X hbv hVl hxp2 hlog40 hwroot hsmall hX100
  intro j
  let U := winU X
  have hU100 : 100 ≤ U := le_trans hX100 (winU_ge X (by omega))
  have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : 1 ≤ U)
  have hUpos : (0 : ℝ) < (U : ℝ) := by linarith
  have hzreal : (U : ℝ) ^ (1 / 8 : ℝ) ≤ (winZ X : ℝ) := Nat.le_ceil _
  have hz2 : 2 ≤ winZ X := by exact_mod_cast (hxp2.trans hzreal)
  have hz1 : 1 ≤ winZ X := by omega
  have hzhalf : (U : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (winZ X : ℝ) - 1 := by linarith
  have hδ : 0 ≤ TSw_delta U := by unfold TSw_delta; exact Real.rpow_nonneg (Real.log_nonneg hU1) _
  have hLreal : (winZ X : ℝ) ≤ (TSw_L U j : ℝ) := by exact_mod_cast TSw_L_ge (x := U) (j := j)
  have hUge : (U : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (TSw_U U j : ℝ) := by
    have hcast : (TSw_U U j : ℝ) = min ((TSw_L U (j + 1) - 1 : ℕ) : ℝ) ((winRoot X : ℕ) : ℝ) := by
      unfold TSw_U; rw [Nat.cast_min]; rfl
    rw [hcast]; apply le_min
    · have h3 : ((TSw_L U (j + 1) - 1 : ℕ) : ℝ) = (TSw_L U (j + 1) : ℝ) - 1 := by
        rw [Nat.cast_sub (le_trans hz1 (TSw_L_ge (x := U) (j := j + 1))), Nat.cast_one]
      have hzL : (winZ X : ℝ) ≤ (TSw_L U (j + 1) : ℝ) := by
        exact_mod_cast TSw_L_ge (x := U) (j := j + 1)
      linarith
    · have hrt : (U : ℝ) ^ (1 / 3 : ℝ) - 1 < (winRoot X : ℝ) := by
        unfold winRoot Taske724d7d203de1af512de02c5_root
        linarith [Nat.lt_floor_add_one ((U : ℝ) ^ (1 / 3 : ℝ))]
      have h13 : (U : ℝ) ^ (1 / 8 : ℝ) ≤ (U : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
      linarith
  have hUpos' : 0 < (TSw_U U j : ℝ) := lt_of_lt_of_le (by positivity) hUge
  have hUroot : (TSw_U U j : ℝ) ≤ (winRoot X : ℝ) := by exact_mod_cast TSw_U_le_root U j
  have hrootle : (winRoot X : ℝ) ≤ (U : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hMU : (TSw_M U j : ℝ) * (TSw_U U j : ℝ) ≤ (U : ℝ) := by
    have hMle : (TSw_M U j : ℝ) ≤ (U : ℝ) / (TSw_U U j : ℝ) := Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_right hMle hUpos'.le).trans_eq (div_mul_cancel₀ _ hUpos'.ne')
  have hMge : (U : ℝ) ^ (2 / 3 : ℝ) / 2 ≤ (TSw_M U j : ℝ) := by
    have h1 : (U : ℝ) / (TSw_U U j : ℝ) - 1 < (TSw_M U j : ℝ) := by
      unfold TSw_M; linarith [Nat.lt_floor_add_one ((U : ℝ) / (TSw_U U j : ℝ))]
    have h2 : (U : ℝ) ^ (2 / 3 : ℝ) ≤ (U : ℝ) / (TSw_U U j : ℝ) := by
      have h4 : (U : ℝ) / (U : ℝ) ^ (1 / 3 : ℝ) = (U : ℝ) ^ (2 / 3 : ℝ) := by
        rw [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, Real.rpow_sub hUpos, Real.rpow_one]
      rw [← h4]
      exact div_le_div_of_nonneg_left hUpos.le hUpos' (hUroot.trans hrootle)
    have h23 : (U : ℝ) ^ (1 / 8 : ℝ) ≤ (U : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)
    linarith
  have hα0 : ∀ m, TSw_M U j < m → winSwAlpha X j m = 0 := by
    intro m hm
    rcases winSwAlpha_zero_or_one X j m with h | h
    · exact h
    · exfalso
      have hhi := ((winSwAlpha_eq_one_iff X j m).mp h).2.2
      have : m ≤ TSw_M U j := Nat.le_floor hhi
      omega
  have hα1 : ∀ m, |winSwAlpha X j m| ≤ 1 := fun m =>
    abs_le.mpr ⟨by linarith [winSwAlpha_nonneg X j m], winSwAlpha_le_one X j m⟩
  have hconv := hbv (TSw_M U j) (TSw_L U j) (TSw_U U j) (winSwAlpha X j)
    hα0 hα1 hMU
    (hlog40.trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hU1 (by norm_num)) (by norm_num)) |>.trans hMge)
    (hlog40.trans hUge)
    (by linarith only [hzhalf, hLreal, hxp2])
    (TSw_U_le_L_mul hδ hz1)
    ((hUroot.trans hrootle).trans (by
      change (U : ℝ) ^ (1 / 3 : ℝ) ≤ (U : ℝ) ^ (1 / 3 : ℝ) * (1 + TSw_delta U)
      have h0 : 0 ≤ (U : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hUpos.le (1 / 3 : ℝ)
      have h1 := mul_le_mul_of_nonneg_left (by linarith only [hδ] : (1 : ℝ) ≤ 1 + TSw_delta U) h0
      linarith only [h1]))
  let P := Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winW X)
  have hconvpart : ∑ d ∈ P.divisors,
      (if d < winLevel X then (if 1 < d then |winSwConvD X j d| else 0) else 0) ≤
      C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(40 : ℝ)) := by
    let cs := fun q : ℕ => (1 / (q.totient : ℝ)) *
      ∑ χ ∈ Taske724d7d203de1af512de02c5_nonprincipal q,
        ‖∑ n ∈ Finset.Icc 1 (TSw_M U j * TSw_U U j), (winSwSeq X j n : ℂ) * χ (n : ZMod q)‖
    have h1 : ∑ d ∈ P.divisors,
        (if d < winLevel X then (if 1 < d then |winSwConvD X j d| else 0) else 0) =
        ∑ d ∈ P.divisors.filter (fun d => 1 < d ∧ d < winLevel X), |winSwConvD X j d| := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => by by_cases hA : 1 < d <;> by_cases hB : d < winLevel X <;> simp [hA, hB]
    rw [h1]
    calc _ ≤ ∑ d ∈ P.divisors.filter (fun d => 1 < d ∧ d < winLevel X), cs d := by
          refine Finset.sum_le_sum fun d hd => ?_
          have h := Finset.mem_filter.mp hd
          have hdP : d ∣ P := (Nat.mem_divisors.mp h.1).1
          have hd2 : ¬ (2 ∣ d) := fun h2 =>
            (Nat.not_even_iff_odd.mpr (TSw_oddProd_odd (winW X)))
              (Nat.even_iff.mpr (Nat.dvd_iff_mod_eq_zero.mp (dvd_trans h2 hdP)))
          exact Taske724d7d203de1af512de02c5_conv_class_le (winSwAlpha X j) (TSw_beta U j)
            (TSw_M U j) (TSw_U U j) d (d - 2) (by omega) (by omega)
            (TSw_coprime_sub_two (by omega) hd2)
      _ ≤ ∑ q ∈ Finset.Icc 1 (winLevel X), cs q :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun d hd => by have h := Finset.mem_filter.mp hd; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (fun q _ _ => by dsimp [cs]; positivity)
      _ ≤ C₀ * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(40 : ℝ)) := hconv
  have hdefpart : ∑ d ∈ P.divisors,
      (if d < winLevel X then (1 / (d.totient : ℝ)) * winSwDefect X j d else 0) ≤
      (2 / c) * (U : ℝ) ^ (7 / 8 : ℝ) * Real.log (U : ℝ) := by
    have hcard : ((winSwPairs X j).card : ℝ) ≤ (U : ℝ) := by
      have h2 : (winSwPairs X j).card ≤ (Finset.Icc 1 (TSw_M U j) ×ˢ Finset.Icc 1 (TSw_U U j)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h3 : ((Finset.Icc 1 (TSw_M U j) ×ˢ Finset.Icc 1 (TSw_U U j)).card : ℝ) =
          (TSw_M U j : ℝ) * (TSw_U U j : ℝ) := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]; push_cast; ring
      exact (Nat.cast_le.mpr h2).trans (h3 ▸ hMU)
    have hLinv : ((TSw_L U j : ℝ) - 1)⁻¹ ≤ 2 / (U : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 : (U : ℝ) ^ (1 / 8 : ℝ) / 2 ≤ (TSw_L U j : ℝ) - 1 := by linarith only [hzhalf, hLreal]
      rw [← one_div]
      exact (one_div_le_one_div_of_le (by positivity) h1).trans_eq (by field_simp)
    have hlogpos : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
    have hVpos : 0 < Taske724d7d203de1af512de02c5_V (winW X) :=
      Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _
    have hVinv : (Taske724d7d203de1af512de02c5_V (winW X))⁻¹ ≤ Real.log (U : ℝ) / c := by
      rw [← one_div]
      exact (one_div_le_one_div_of_le (div_pos hc hlogpos) hVl).trans_eq (by field_simp)
    have hL1nn : 0 ≤ (TSw_L U j : ℝ) - 1 := by linarith only [hzhalf, hLreal, hxp2]
    calc _ ≤ ((winSwPairs X j).card : ℝ) *
            (((TSw_L U j : ℝ) - 1)⁻¹ * (Taske724d7d203de1af512de02c5_V (winW X))⁻¹) :=
          winSw_defect_sum_le hX100 hwroot hz2
      _ ≤ (U : ℝ) * ((2 / (U : ℝ) ^ (1 / 8 : ℝ)) * (Real.log (U : ℝ) / c)) :=
          mul_le_mul hcard (mul_le_mul hLinv hVinv (inv_nonneg.mpr hVpos.le) (by positivity))
            (mul_nonneg (inv_nonneg.mpr hL1nn) (inv_nonneg.mpr hVpos.le)) (Nat.cast_nonneg _)
      _ = (2 / c) * (U : ℝ) ^ (7 / 8 : ℝ) * Real.log (U : ℝ) := by
          have hxp : (U : ℝ) / (U : ℝ) ^ (1 / 8 : ℝ) = (U : ℝ) ^ (7 / 8 : ℝ) := by
            rw [show (7 / 8 : ℝ) = 1 - 1 / 8 by norm_num, Real.rpow_sub hUpos, Real.rpow_one]
          rw [← hxp]; field_simp [(Real.rpow_pos_of_pos hUpos (1 / 8 : ℝ)).ne']
  have herr_le : upperErrSum (winSwSieve X j) (winLevel X)
      (upperRosserWeight (winSwSieve X j).prodPrimes (winLevel X)) ≤
      ∑ d ∈ P.divisors, (if d < winLevel X then |(winSwSieve X j).rem d| else 0) := by
    unfold upperErrSum; rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun d _ => ?_
    split_ifs
    · exact mul_le_of_le_one_left (abs_nonneg _) (abs_upperRosserWeight_le_one _ _ _)
    · exact le_rfl
  have hsum_split : ∑ d ∈ P.divisors, (if d < winLevel X then |(winSwSieve X j).rem d| else 0) ≤
      (∑ d ∈ P.divisors, (if d < winLevel X then (if 1 < d then |winSwConvD X j d| else 0) else 0)) +
      (∑ d ∈ P.divisors, (if d < winLevel X then (1 / (d.totient : ℝ)) * winSwDefect X j d else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    by_cases hD : d < winLevel X
    · simp only [hD, ↓reduceIte]
      by_cases h1 : 1 < d
      · simp only [h1, ↓reduceIte]
        exact winSw_rem_bound X j d (Nat.mem_divisors.mp hd).1 h1
      · simp only [h1, ↓reduceIte, zero_add]
        have hd1 : d = 1 := by have := Nat.pos_of_mem_divisors hd; omega
        subst hd1; rw [winSw_rem_one, abs_zero]
        exact mul_nonneg (by positivity) (winSwDefect_nonneg X j 1)
    · simp [hD]
  have htot := herr_le.trans (hsum_split.trans (add_le_add hconvpart hdefpart))
  exact htot.trans ((add_le_add le_rfl hsmall).trans_eq (by ring))

set_option maxHeartbeats 1600000 in
theorem win_triple_bound :
    ∀ᶠ X : ℕ in atTop,
      ((winTriple X).card : ℝ) ≤
        (1 + Taske724d7d203de1af512de02c5_slack) ^ 2 *
          Taske724d7d203de1af512de02c5_b3 * Taske724d7d203de1af512de02c5_C *
          Taske724d7d203de1af512de02c5_V (winW X) * winH X / Real.log (winU X : ℝ) := by
  have hslack : 0 < Taske724d7d203de1af512de02c5_slack := by
    unfold Taske724d7d203de1af512de02c5_slack; norm_num
  have hb3 : 0 < Taske724d7d203de1af512de02c5_b3 := by
    unfold Taske724d7d203de1af512de02c5_b3; positivity
  have hCpos : 0 < Taske724d7d203de1af512de02c5_C :=
    Taske724d7d203de1af512de02c5_chen_triple_size_aux_C_pos
  have hε : 0 < Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 / 4 := by positivity
  obtain ⟨D₀, hmain⟩ := TSw_mainTerm hε
  obtain ⟨C', hC', herr⟩ := winSw_box_error
  obtain ⟨c, hc, hVl⟩ := TSw_V_lower
  have hgeom := tendsto_winU.eventually TSw_geometry
  have hlog2 : ∀ᶠ X : ℕ in atTop, 2 ≤ Real.log (winU X : ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_winU)).eventually_ge_atTop 2
  have hD₀ : ∀ᶠ X : ℕ in atTop, D₀ ≤ winLevel X :=
    tendsto_winU.eventually (tendsto_atTop.mp Taske724d7d203de1af512de02c5_chen_V_bounds_aux_level_atTop D₀)
  have hlev8 : ∀ᶠ X : ℕ in atTop, 8 ≤ winLevel X :=
    tendsto_winU.eventually (tendsto_atTop.mp Taske724d7d203de1af512de02c5_chen_V_bounds_aux_level_atTop 8)
  have h3ev : ∀ᶠ X : ℕ in atTop, (3 : ℝ) ≤ (winU X : ℝ) * (Real.log (winU X : ℝ)) ^ (-(19 : ℝ)) := by
    have h1 := tendsto_winU.eventually (Taske724d7d203de1af512de02c5_conv_bv_aux_logpow (1 / 2) 19 (by norm_num))
    have h2 : ∀ᶠ X : ℕ in atTop, (3 : ℝ) ≤ (winU X : ℝ) ^ (1 / 2 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp tendsto_winU)).eventually_ge_atTop 3
    filter_upwards [h1, h2, hlog2, eventually_ge_atTop 10] with X h1 h2 hlog2 hX10
    have hUpos : (0 : ℝ) < (winU X : ℝ) := by exact_mod_cast (by have := winU_ge X (by omega); omega : 0 < winU X)
    have hLpos : 0 < Real.log (winU X : ℝ) := by linarith
    have hL19 : 0 < (Real.log (winU X : ℝ)) ^ (19 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hsq : (winU X : ℝ) ^ (1 / 2 : ℝ) * (winU X : ℝ) ^ (1 / 2 : ℝ) = (winU X : ℝ) := by
      rw [← Real.rpow_add hUpos]; norm_num
    have h3U : 3 * (Real.log (winU X : ℝ)) ^ (19 : ℝ) ≤ (winU X : ℝ) := by
      calc 3 * (Real.log (winU X : ℝ)) ^ (19 : ℝ)
          ≤ 3 * (winU X : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ (winU X : ℝ) ^ (1 / 2 : ℝ) * (winU X : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (winU X : ℝ) := hsq
    rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, le_div_iff₀ hL19]; exact h3U
  have hbigL : ∀ᶠ X : ℕ in atTop,
      52 * (4 * C' + 5) / (Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 *
        Taske724d7d203de1af512de02c5_C * c) ≤ (Real.log (winU X : ℝ)) ^ (17 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 17)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_winU))).eventually_ge_atTop _
  filter_upwards [herr, tendsto_winU.eventually hVl, hgeom, hlog2, hD₀, hlev8, h3ev, hbigL,
    win_triple_size, eventually_ge_atTop 3000]
    with X herr hVl hgeom hlog2 hD₀ hlev8 h3ev hbigL htsize hX3000
  let U := winU X
  have hU100 : 100 ≤ U := le_trans (by omega) (winU_ge X (by omega))
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
  have hLpos : 0 < Real.log (U : ℝ) := by linarith
  have hδpos : 0 < TSw_delta U := by unfold TSw_delta; positivity
  have h1δ : 1 < 1 + TSw_delta U := by linarith
  have hzpos : 0 < (winZ X : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hUpos _) (Nat.le_ceil _)
  have hw2 : 2 ≤ winW X := by
    have h8r : (8 : ℝ) ≤ (winLevel X : ℝ) := by exact_mod_cast hlev8
    have h8 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have h1 : (4 : ℝ) ≤ (winLevel X : ℝ) ^ (2 / 3 : ℝ) := by
      have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 8) h8r (by norm_num : (0 : ℝ) ≤ 2 / 3)
      linarith
    have hceil : (winLevel X : ℝ) ^ (2 / 3 : ℝ) ≤ (winW X : ℝ) := Nat.le_ceil _
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (winW X : ℝ))
  have hwlev : winW X ≤ winLevel X := by
    have h8r : (8 : ℝ) ≤ (winLevel X : ℝ) := by exact_mod_cast hlev8
    have hpos : (0 : ℝ) < (winLevel X : ℝ) := by linarith
    have h13 : (2 : ℝ) ≤ (winLevel X : ℝ) ^ (1 / 3 : ℝ) := by
      have h8' : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      have := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 8) h8r (by norm_num : (0 : ℝ) ≤ 1 / 3)
      linarith
    have h23 : (winLevel X : ℝ) ^ (2 / 3 : ℝ) = (winLevel X : ℝ) / (winLevel X : ℝ) ^ (1 / 3 : ℝ) := by
      rw [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, Real.rpow_sub hpos, Real.rpow_one]
    have hdiv : (winLevel X : ℝ) / (winLevel X : ℝ) ^ (1 / 3 : ℝ) ≤ (winLevel X : ℝ) / 2 :=
      div_le_div_of_nonneg_left hpos.le (by norm_num) h13
    have hceil : (winW X : ℝ) < (winLevel X : ℝ) ^ (2 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    exact_mod_cast (by linarith : (winW X : ℝ) ≤ (winLevel X : ℝ))
  have hwhalf : winW X ≤ U / 2 := by
    have hlev : (winLevel X : ℝ) ≤ (U : ℝ) ^ (1 / 2 : ℝ) / (Real.log (U : ℝ)) ^ (100 : ℕ) :=
      Nat.floor_le (by positivity)
    have hL100 : (1 : ℝ) ≤ (Real.log (U : ℝ)) ^ (100 : ℕ) := by
      simpa using pow_le_pow_left₀ zero_le_one (by linarith : (1 : ℝ) ≤ Real.log (U : ℝ)) 100
    have hw : (winW X : ℝ) ≤ (U : ℝ) ^ (1 / 2 : ℝ) := by
      calc (winW X : ℝ) ≤ (winLevel X : ℝ) := by exact_mod_cast hwlev
        _ ≤ (U : ℝ) ^ (1 / 2 : ℝ) / (Real.log (U : ℝ)) ^ (100 : ℕ) := hlev
        _ ≤ (U : ℝ) ^ (1 / 2 : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hL100
        _ = (U : ℝ) ^ (1 / 2 : ℝ) := div_one _
    have ht : (4 : ℝ) ≤ (U : ℝ) ^ (1 / 2 : ℝ) := by
      have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
        rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      have h16U : (16 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : 16 ≤ U)
      have := Real.rpow_le_rpow (by norm_num) h16U (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    have ht2 : (U : ℝ) ^ (1 / 2 : ℝ) * (U : ℝ) ^ (1 / 2 : ℝ) = (U : ℝ) := by
      rw [← Real.rpow_add hUpos]; norm_num
    have hsq4 : 4 * (U : ℝ) ^ (1 / 2 : ℝ) ≤ (U : ℝ) := by
      have := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hUpos.le (1 / 2 : ℝ))
      linarith
    have hnat : 2 * (winW X + 1) ≤ U := by
      exact_mod_cast (by linarith : (2 : ℝ) * ((winW X : ℝ) + 1) ≤ (U : ℝ))
    omega
  have hcount := winSw_count (by omega : 100 ≤ X) h1δ hzpos
  have hsift : (∑ j ∈ Finset.range (TSw_J U),
        ∑ n ∈ Finset.Icc 1 (TSw_M U j * TSw_U U j),
          winSwSeq X j n * (if (n + 2).Prime then 1 else 0)) ≤
      ∑ j ∈ Finset.range (TSw_J U), (winSwSieve X j).siftedSum :=
    Finset.sum_le_sum fun j _ => winSw_box_sift (by omega) hwhalf
  have hcert : ∀ j : ℕ, IsUpperRosserCertificate (winSwSieve X j).prodPrimes (winLevel X) := fun j =>
    upperRosserWeight_certificate (winSwSieve X j).prodPrimes_squarefree
      (winSwSieve X j).prodPrimes_ne_zero (by omega : 1 < winLevel X)
      (fun p hp => by
        change p ∈ (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd (winW X)).primeFactors at hp
        rw [Taske724d7d203de1af512de02c5_chen_A1_lower_aux_oddProd_factors] at hp
        have := (Taske724d7d203de1af512de02c5_chen_A1_lower_aux_mem_oddPrimes hp).2.2; omega)
  have hsieve : ∑ j ∈ Finset.range (TSw_J U), (winSwSieve X j).siftedSum ≤
      (∑ j ∈ Finset.range (TSw_J U), (winSwSieve X j).totalMass *
        (winSwSieve X j).mainSum (upperRosserWeight (winSwSieve X j).prodPrimes (winLevel X))) +
      (∑ j ∈ Finset.range (TSw_J U), upperErrSum (winSwSieve X j) (winLevel X)
        (upperRosserWeight (winSwSieve X j).prodPrimes (winLevel X))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ =>
      siftedSum_le_mainSum_add_upperErrSum_upperRosser (winLevel X) (hcert j)
  have hmainpart : (∑ j ∈ Finset.range (TSw_J U), (winSwSieve X j).totalMass *
      (winSwSieve X j).mainSum (upperRosserWeight (winSwSieve X j).prodPrimes (winLevel X))) ≤
      (Taske724d7d203de1af512de02c5_b3 +
        Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 / 4) *
        Taske724d7d203de1af512de02c5_V (winW X) * ((winTripleRaw X).card : ℝ) := by
    have hVnn : 0 ≤ Taske724d7d203de1af512de02c5_V (winW X) :=
      (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le
    calc _ ≤ ∑ j ∈ Finset.range (TSw_J U), (winSwSieve X j).totalMass *
            ((Taske724d7d203de1af512de02c5_b3 +
              Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 / 4) *
              Taske724d7d203de1af512de02c5_V (winW X)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hms_eq : (winSwSieve X j).mainSum (upperRosserWeight (winSwSieve X j).prodPrimes (winLevel X)) =
              (TSw_sieve U j).mainSum (upperRosserWeight (TSw_sieve U j).prodPrimes
                (Taske724d7d203de1af512de02c5_level U)) := by
            unfold BoundingSieve.mainSum; rfl
          have hm : (winSwSieve X j).mainSum (upperRosserWeight (winSwSieve X j).prodPrimes (winLevel X)) ≤
              (Taske724d7d203de1af512de02c5_b3 +
                Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 / 4) *
                Taske724d7d203de1af512de02c5_V (winW X) := hms_eq.trans_le (hmain U hD₀ hw2 j)
          have htm_nn : 0 ≤ (winSwSieve X j).totalMass := by
            change 0 ≤ ∑ n ∈ Finset.Icc 1 (TSw_M U j * TSw_U U j), winSwSeq X j n
            exact Finset.sum_nonneg fun n _ => winSwSeq_nonneg X j n
          exact mul_le_mul_of_nonneg_left hm htm_nn
      _ = ((Taske724d7d203de1af512de02c5_b3 +
            Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 / 4) *
            Taske724d7d203de1af512de02c5_V (winW X)) *
          ∑ j ∈ Finset.range (TSw_J U), (winSwSieve X j).totalMass := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (winSw_count_lower (by omega) h1δ hzpos) (by positivity)
  have herrpart : (∑ j ∈ Finset.range (TSw_J U), upperErrSum (winSwSieve X j) (winLevel X)
      (upperRosserWeight (winSwSieve X j).prodPrimes (winLevel X))) ≤
      4 * C' * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(19 : ℝ)) := by
    calc _ ≤ ∑ _j ∈ Finset.range (TSw_J U), C' * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(40 : ℝ)) :=
          Finset.sum_le_sum fun j _ => herr j
      _ = (TSw_J U : ℝ) * (C' * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(40 : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (Real.log (U : ℝ)) ^ (21 : ℕ)) * (C' * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(40 : ℝ))) :=
          mul_le_mul_of_nonneg_right hgeom.1 (by positivity)
      _ = 4 * C' * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(19 : ℝ)) := by
          have h40 : (Real.log (U : ℝ)) ^ (21 : ℕ) * (Real.log (U : ℝ)) ^ (-(40 : ℝ)) =
              (Real.log (U : ℝ)) ^ (-(19 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]; norm_num
          calc _ = 4 * C' * (U : ℝ) * ((Real.log (U : ℝ)) ^ (21 : ℕ) * (Real.log (U : ℝ)) ^ (-(40 : ℝ))) := by ring
            _ = _ := by rw [h40]
  have hδ19 : 2 * (U : ℝ) * TSw_delta U ≤ 2 * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(19 : ℝ)) := by
    unfold TSw_delta
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
  have herr_absorb : (4 * C' + 5) * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(19 : ℝ)) ≤
      Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 *
        Taske724d7d203de1af512de02c5_C * Taske724d7d203de1af512de02c5_V (winW X) * winH X / Real.log (U : ℝ) := by
    have hHU : (U : ℝ) / 52 ≤ winH X := winH_ge_U_div_52 X hX3000
    have hden_pos : 0 < Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 *
        Taske724d7d203de1af512de02c5_C * c := by positivity
    have hK : 52 * (4 * C' + 5) ≤ Taske724d7d203de1af512de02c5_slack *
        Taske724d7d203de1af512de02c5_b3 * Taske724d7d203de1af512de02c5_C * c *
        (Real.log (U : ℝ)) ^ (17 : ℝ) := by
      have := (div_le_iff₀ hden_pos).mp hbigL; linarith
    have hL19 : (Real.log (U : ℝ)) ^ (17 : ℝ) * (Real.log (U : ℝ)) ^ (-(19 : ℝ)) =
        1 / (Real.log (U : ℝ)) ^ 2 := by
      rw [← Real.rpow_add hLpos, show (17 : ℝ) + -19 = -2 by norm_num, Real.rpow_neg hLpos.le,
        Real.rpow_two, one_div]
    have hstep : 52 * (4 * C' + 5) * (Real.log (U : ℝ)) ^ (-(19 : ℝ)) ≤
        Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 *
          Taske724d7d203de1af512de02c5_C * c / (Real.log (U : ℝ)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hLpos.le (-(19 : ℝ)))
      calc 52 * (4 * C' + 5) * (Real.log (U : ℝ)) ^ (-(19 : ℝ))
          ≤ _ := h1
        _ = Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 *
            Taske724d7d203de1af512de02c5_C * c * ((Real.log (U : ℝ)) ^ (17 : ℝ) *
            (Real.log (U : ℝ)) ^ (-(19 : ℝ))) := by ring
        _ = _ := by rw [hL19]; ring
    calc (4 * C' + 5) * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(19 : ℝ))
        = (52 * (4 * C' + 5) * (Real.log (U : ℝ)) ^ (-(19 : ℝ))) * ((U : ℝ) / 52) := by ring
      _ ≤ (Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 *
            Taske724d7d203de1af512de02c5_C * c / (Real.log (U : ℝ)) ^ 2) * winH X :=
          mul_le_mul hstep hHU (by positivity) (by positivity)
      _ = (Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 *
            Taske724d7d203de1af512de02c5_C) * (c / Real.log (U : ℝ)) * (winH X / Real.log (U : ℝ)) := by
          field_simp [hLpos.ne']
      _ ≤ (Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 *
            Taske724d7d203de1af512de02c5_C) * Taske724d7d203de1af512de02c5_V (winW X) *
            (winH X / Real.log (U : ℝ)) := by
          have hHnn : 0 ≤ winH X := winH_nonneg X (by omega)
          have hVl' : c / Real.log (U : ℝ) ≤ Taske724d7d203de1af512de02c5_V (winW X) := hVl
          gcongr
      _ = _ := by ring
  have hmain_comb : (Taske724d7d203de1af512de02c5_b3 +
        Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 / 4) *
        Taske724d7d203de1af512de02c5_V (winW X) * ((winTripleRaw X).card : ℝ) ≤
      (1 + Taske724d7d203de1af512de02c5_slack / 4) * (1 + Taske724d7d203de1af512de02c5_slack / 3) *
        Taske724d7d203de1af512de02c5_b3 * Taske724d7d203de1af512de02c5_C *
        Taske724d7d203de1af512de02c5_V (winW X) * winH X / Real.log (U : ℝ) := by
    have hVnn : 0 ≤ Taske724d7d203de1af512de02c5_V (winW X) :=
      (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le
    have h1 := mul_le_mul_of_nonneg_left htsize
      (by positivity : 0 ≤ (Taske724d7d203de1af512de02c5_b3 +
        Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 / 4) *
        Taske724d7d203de1af512de02c5_V (winW X))
    exact h1.trans_eq (by ring)
  have hnum : (1 + Taske724d7d203de1af512de02c5_slack / 4) *
      (1 + Taske724d7d203de1af512de02c5_slack / 3) + Taske724d7d203de1af512de02c5_slack ≤
      (1 + Taske724d7d203de1af512de02c5_slack) ^ 2 := by
    unfold Taske724d7d203de1af512de02c5_slack; norm_num
  have hQnn : 0 ≤ Taske724d7d203de1af512de02c5_b3 * Taske724d7d203de1af512de02c5_C *
      Taske724d7d203de1af512de02c5_V (winW X) * winH X / Real.log (U : ℝ) := by
    have hVnn : 0 ≤ Taske724d7d203de1af512de02c5_V (winW X) :=
      (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le
    have hHnn : 0 ≤ winH X := winH_nonneg X (by omega)
    positivity
  have hnum' := mul_le_mul_of_nonneg_right hnum hQnn
  have hlin1 : 4 * C' * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(19 : ℝ)) + 2 * (U : ℝ) * TSw_delta U + 3 ≤
      (4 * C' + 5) * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(19 : ℝ)) := by
    have h3' : (3 : ℝ) ≤ (U : ℝ) * (Real.log (U : ℝ)) ^ (-(19 : ℝ)) := h3ev
    linarith only [hδ19, h3']
  have hstep_all : ((winTriple X).card : ℝ) ≤
      (Taske724d7d203de1af512de02c5_b3 +
        Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 / 4) *
        Taske724d7d203de1af512de02c5_V (winW X) * ((winTripleRaw X).card : ℝ) +
      (4 * C' * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(19 : ℝ)) + 2 * (U : ℝ) * TSw_delta U + 3) := by
    have hs1 := hsift.trans (hsieve.trans (add_le_add hmainpart herrpart))
    have hc1 : ((winTriple X).card : ℝ) ≤
        ((Taske724d7d203de1af512de02c5_b3 +
          Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 / 4) *
          Taske724d7d203de1af512de02c5_V (winW X) * ((winTripleRaw X).card : ℝ) +
          4 * C' * (U : ℝ) * (Real.log (U : ℝ)) ^ (-(19 : ℝ))) +
        2 * (U : ℝ) * TSw_delta U + 3 :=
      hcount.trans (add_le_add (add_le_add hs1 le_rfl) le_rfl)
    exact hc1.trans_eq (by ring)
  calc ((winTriple X).card : ℝ)
      ≤ _ := hstep_all
    _ ≤ (1 + Taske724d7d203de1af512de02c5_slack / 4) * (1 + Taske724d7d203de1af512de02c5_slack / 3) *
          Taske724d7d203de1af512de02c5_b3 * Taske724d7d203de1af512de02c5_C *
          Taske724d7d203de1af512de02c5_V (winW X) * winH X / Real.log (U : ℝ) +
        Taske724d7d203de1af512de02c5_slack * Taske724d7d203de1af512de02c5_b3 *
          Taske724d7d203de1af512de02c5_C * Taske724d7d203de1af512de02c5_V (winW X) * winH X /
          Real.log (U : ℝ) := by
        exact add_le_add hmain_comb (hlin1.trans herr_absorb)
    _ = ((1 + Taske724d7d203de1af512de02c5_slack / 4) *
          (1 + Taske724d7d203de1af512de02c5_slack / 3) + Taske724d7d203de1af512de02c5_slack) *
          (Taske724d7d203de1af512de02c5_b3 * Taske724d7d203de1af512de02c5_C *
            Taske724d7d203de1af512de02c5_V (winW X) * winH X / Real.log (U : ℝ)) := by ring
    _ ≤ (1 + Taske724d7d203de1af512de02c5_slack) ^ 2 *
          (Taske724d7d203de1af512de02c5_b3 * Taske724d7d203de1af512de02c5_C *
            Taske724d7d203de1af512de02c5_V (winW X) * winH X / Real.log (U : ℝ)) := hnum'
    _ = _ := by ring

end WinTSw

/-! ### Section 5b: Final Assembly -/

private theorem win_triple_algebra
    (s cB3 cC κ L X2 Vz Vw T3 : ℝ)
    (hs1 : 0 < 1 - s) (hs2 : 0 < 1 - 2 * s) (hs3 : 0 ≤ 1 + s) (hb3 : 0 ≤ cB3)
    (hC0 : 0 ≤ cC) (hL : 0 < L) (hX2 : 0 ≤ X2)
    (hT3 : T3 ≤ (1 + s) ^ 2 * cB3 * cC * Vw * X2 / L)
    (hVx1 : (1 - s) * 8 * κ / L ≤ Vz) (hVx2 : Vw ≤ (1 + s) * κ * 3 / ((1 - 2 * s) * L)) :
    T3 ≤ (1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s)) * (X2 * Vz / L) := by
  have hVz' : 8 * (1 - s) * κ * X2 ≤ X2 * Vz * L := by
    have h := mul_le_mul_of_nonneg_left hVx1 (mul_nonneg hX2 hL.le)
    calc 8 * (1 - s) * κ * X2 = X2 * L * ((1 - s) * 8 * κ / L) := by field_simp
      _ ≤ X2 * L * Vz := h
      _ = X2 * Vz * L := by ring
  have hkey : κ * X2 / L ^ 2 ≤ X2 * Vz / (8 * (1 - s) * L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hVz' hL.le]
  calc T3 ≤ (1 + s) ^ 2 * cB3 * cC * Vw * X2 / L := hT3
    _ ≤ (1 + s) ^ 2 * cB3 * cC * ((1 + s) * κ * 3 / ((1 - 2 * s) * L)) * X2 / L := by
        have h1 := mul_le_mul_of_nonneg_left hVx2 (by positivity : 0 ≤ (1 + s) ^ 2 * cB3 * cC)
        have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hX2) hL.le
        exact h2
    _ = ((1 + s) ^ 3 * cB3 * cC * 3 / (1 - 2 * s)) * (κ * X2 / L ^ 2) := by field_simp
    _ ≤ ((1 + s) ^ 3 * cB3 * cC * 3 / (1 - 2 * s)) * (X2 * Vz / (8 * (1 - s) * L)) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ = (1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s)) * (X2 * Vz / L) := by field_simp

private theorem win_bracket
    (s cA1 cA2 cB3 cC : ℝ)
    (hs0 : 0 ≤ s) (hs1 : 0 < 1 - s) (hs1le : 1 - s ≤ 1) (hs2 : 0 < 1 - 2 * s)
    (hs3 : 0 ≤ 1 + s) (ha2 : 0 ≤ cA2) (hb3 : 0 ≤ cB3) (hC0 : 0 ≤ cC) (hC1 : cC ≤ 3631 / 10000)
    (hNum : 8 * (1 - s) ^ 3 * cA1 - 4 * (1 + s) ^ 2 * cA2 -
      (3 / 2) * (1 + s) ^ 3 * cB3 * (3631 / 10000) / (1 - 2 * s) ≥ 1 / 100) :
    8 * (1 - s) ^ 2 * ((1 - s) * cA1 - (1 + s) * cA2 / 2 -
      ((1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s))) / 2) ≥ 1 / 100 := by
  set K3 := (1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s))
  have hK : 4 * (1 - s) ^ 2 * K3 =
      (3 / 2) * (1 - s) * (1 + s) ^ 3 * cB3 * cC / (1 - 2 * s) := by
    dsimp [K3]; field_simp; ring
  have hC' : (3 / 2) * (1 - s) * (1 + s) ^ 3 * cB3 * cC / (1 - 2 * s) ≤
      (3 / 2) * (1 + s) ^ 3 * cB3 * (3631 / 10000) / (1 - 2 * s) := by
    have h1 : (1 - s) * cC ≤ 3631 / 10000 :=
      (mul_le_mul_of_nonneg_right hs1le hC0).trans (by linarith)
    calc (3 / 2) * (1 - s) * (1 + s) ^ 3 * cB3 * cC / (1 - 2 * s)
        = ((1 - s) * cC) * ((3 / 2) * (1 + s) ^ 3 * cB3 / (1 - 2 * s)) := by ring
      _ ≤ (3631 / 10000) * ((3 / 2) * (1 + s) ^ 3 * cB3 / (1 - 2 * s)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have ha2' : 4 * (1 - s) ^ 2 * (1 + s) * cA2 ≤ 4 * (1 + s) ^ 2 * cA2 := by
    have hsq : (1 - s) ^ 2 ≤ 1 := by nlinarith
    have h1 : (1 - s) ^ 2 * (1 + s) ≤ (1 + s) ^ 2 := by nlinarith
    calc 4 * (1 - s) ^ 2 * (1 + s) * cA2 = 4 * ((1 - s) ^ 2 * (1 + s)) * cA2 := by ring
      _ ≤ 4 * (1 + s) ^ 2 * cA2 := by gcongr
  have hBr' : 8 * (1 - s) ^ 2 * ((1 - s) * cA1 - (1 + s) * cA2 / 2 - K3 / 2) =
      8 * (1 - s) ^ 3 * cA1 - 4 * (1 - s) ^ 2 * (1 + s) * cA2 - 4 * (1 - s) ^ 2 * K3 := by ring
  linarith [hNum, hBr', hK, hC', ha2']

private theorem win_combine
    (s cA1 cA2 cB3 cC κ L X2 Vz P S T3 G Err : ℝ)
    (hκ : 0 < κ) (hL : 0 < L) (hX2 : 0 ≤ X2) (hVz0 : 0 ≤ Vz)
    (hs1 : 0 < 1 - s) (hs1le : 1 - s ≤ 1)
    (hA1 : (1 - s) * cA1 * X2 * Vz / L ≤ P) (hA2 : S ≤ (1 + s) * cA2 * X2 * Vz / L)
    (hT3 : T3 ≤ (1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s)) * (X2 * Vz / L))
    (hW : G ≥ P - (1 / 2) * S - (1 / 2) * T3 - Err)
    (hBr : 8 * (1 - s) ^ 2 * ((1 - s) * cA1 - (1 + s) * cA2 / 2 -
      ((1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s))) / 2) ≥ 1 / 100)
    (hVx1 : (1 - s) * 8 * κ / L ≤ Vz)
    (hE : Err * L ^ 2 ≤ κ * (2 * X2) / 400) :
    κ / 400 * (2 * X2) ≤ G * L ^ 2 := by
  set M := X2 * Vz / L
  set K3 := (1 + s) ^ 3 * cB3 * cC * 3 / (8 * (1 - s) * (1 - 2 * s))
  set Br := (1 - s) * cA1 - (1 + s) * cA2 / 2 - K3 / 2
  have hM0 : 0 ≤ M := div_nonneg (mul_nonneg hX2 hVz0) hL.le
  have hBrM : M / (800 * (1 - s) ^ 2) ≤ Br * M := by
    have h := mul_le_mul_of_nonneg_right hBr hM0
    rw [div_le_iff₀ (by positivity : 0 < 800 * (1 - s) ^ 2)]; nlinarith
  have hMlow : M ≥ X2 * (8 * (1 - s) * κ) / L ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hVx1 (div_nonneg hX2 hL.le)
    calc M = X2 / L * Vz := by dsimp [M]; ring
      _ ≥ X2 / L * ((1 - s) * 8 * κ / L) := h
      _ = X2 * (8 * (1 - s) * κ) / L ^ 2 := by ring
  have hC2 : Br * M ≥ κ * (2 * X2) / (200 * L ^ 2) := by
    calc Br * M ≥ M / (800 * (1 - s) ^ 2) := hBrM
      _ ≥ X2 * (8 * (1 - s) * κ) / L ^ 2 / (800 * (1 - s) ^ 2) :=
          div_le_div_of_nonneg_right hMlow (by positivity)
      _ = κ * (2 * X2) / (200 * (1 - s) * L ^ 2) := by field_simp; ring
      _ ≥ κ * (2 * X2) / (200 * L ^ 2) := by
          rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith [mul_le_mul_of_nonneg_right hs1le (by positivity : 0 ≤ κ * (2 * X2) * (200 * L ^ 2))]
  have hG : G ≥ Br * M - Err := by
    have hM1 : (1 - s) * cA1 * X2 * Vz / L = (1 - s) * cA1 * M := by dsimp [M]; ring
    have hM2 : (1 + s) * cA2 * X2 * Vz / L = (1 + s) * cA2 * M := by dsimp [M]; ring
    have h4 : Br * M = (1 - s) * cA1 * M - (1 + s) * cA2 * M / 2 - K3 * M / 2 := by dsimp [Br]; ring
    linarith [hW, hA1, hA2, hT3, hM1, hM2, h4]
  have hGfinal : G ≥ κ * (2 * X2) / (200 * L ^ 2) - Err := by linarith [hG, hC2]
  calc κ / 400 * (2 * X2) = κ * (2 * X2) / 200 - κ * (2 * X2) / 400 := by ring
    _ ≤ κ * (2 * X2) / 200 - Err * L ^ 2 := by linarith [hE]
    _ = (κ * (2 * X2) / (200 * L ^ 2) - Err) * L ^ 2 := by field_simp
    _ ≤ G * L ^ 2 := mul_le_mul_of_nonneg_right hGfinal (by positivity)

private lemma winGood_mem_reverseRoughChenAt {X n : ℕ} (hX : 100 ≤ X) (hn : n ∈ winGood X) :
    Taske724d7d203de1af512de02c5_reverseRoughChenAt X n := by
  obtain ⟨hnR, hCases⟩ := Finset.mem_filter.mp hn
  obtain ⟨hnI, hShift, hRough⟩ := Finset.mem_filter.mp hnR
  have hXU : X ≤ winU X := winU_ge X (by omega)
  have hpow : ∀ p : ℕ, winZ X ≤ p → X ≤ p ^ 8 := by
    intro p hp
    have h1 : (X : ℝ) ^ (1 / 8 : ℝ) ≤ (winU X : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hXU) (by norm_num)
    have h2 : (winU X : ℝ) ^ (1 / 8 : ℝ) ≤ (winZ X : ℝ) := Nat.le_ceil _
    have h3 : (X : ℝ) ^ (1 / 8 : ℝ) ≤ (p : ℝ) := h1.trans (h2.trans (Nat.cast_le.mpr hp))
    have h4 : ((X : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) ≤ (p : ℝ) ^ (8 : ℕ) :=
      pow_le_pow_left₀ (by positivity) h3 8
    have h5 : ((X : ℝ) ^ (1 / 8 : ℝ)) ^ (8 : ℕ) = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show (1 / 8 : ℝ) * (8 : ℕ) = 1 by norm_num, Real.rpow_one]
    rw [h5] at h4
    exact_mod_cast h4
  refine ⟨hShift, ?_⟩
  rcases hCases with hnP | ⟨p, q, hp, hq, hpq, rfl⟩
  · refine Or.inl ⟨hnP, hpow n (hRough n (Nat.mem_primeFactors.mpr ⟨hnP, dvd_rfl, hnP.ne_zero⟩))⟩
  · refine Or.inr ⟨p, q, hp, hq, hpq, rfl, ?_, ?_⟩
    · exact hpow p (hRough p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p q, (mul_ne_zero hp.ne_zero hq.ne_zero)⟩))
    · exact hpow q (hRough q (Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q p, (mul_ne_zero hp.ne_zero hq.ne_zero)⟩))

end Conjectures.Cuts.Task4e595b01f8da47d089ce9482_aux

open Conjectures.Cuts.Task4e595b01f8da47d089ce9482_aux

theorem Conjectures.Cuts.Task4e595b01f8da47d089ce9482 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 →
      x1 * ↑x3 * Real.log ↑x3 ≤
        ∑ x5 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)) with x3 < x5 ∧ (50 : ℕ) * x5 < (51 : ℕ) * x3,
          ↑(ArithmeticFunction.moebius x5) ^ (2 : ℕ) *
            (ArithmeticFunction.vonMangoldt x5 * Real.log ↑x5 +
              ∑ x6 ∈ x5.divisors,
                ArithmeticFunction.vonMangoldt x6 * ArithmeticFunction.vonMangoldt (x5 / x6)) *
            if Nat.Prime (x5 + (2 : ℕ)) then Real.log (↑x5 + (2 : ℝ)) else (0 : ℝ) := by
  classical
  have hs0 : 0 ≤ Taske724d7d203de1af512de02c5_slack := by
    unfold Taske724d7d203de1af512de02c5_slack; norm_num
  have hs1 : 0 < 1 - Taske724d7d203de1af512de02c5_slack := by
    unfold Taske724d7d203de1af512de02c5_slack; norm_num
  have hs1le : 1 - Taske724d7d203de1af512de02c5_slack ≤ 1 := by
    unfold Taske724d7d203de1af512de02c5_slack; norm_num
  have hs2 : 0 < 1 - 2 * Taske724d7d203de1af512de02c5_slack := by
    unfold Taske724d7d203de1af512de02c5_slack; norm_num
  have hs3 : 0 ≤ 1 + Taske724d7d203de1af512de02c5_slack := by
    unfold Taske724d7d203de1af512de02c5_slack; norm_num
  have ha2 : 0 ≤ Taske724d7d203de1af512de02c5_a2 := by
    unfold Taske724d7d203de1af512de02c5_a2
    have h1 : 0 ≤ Real.log ((8 / 3) * (3 - 8 * Taske724d7d203de1af512de02c5_slack) /
        (4 / 3 - 8 * Taske724d7d203de1af512de02c5_slack)) :=
      Real.log_nonneg (by unfold Taske724d7d203de1af512de02c5_slack; norm_num)
    have h2 : 0 < 4 - 8 * Taske724d7d203de1af512de02c5_slack := by
      unfold Taske724d7d203de1af512de02c5_slack; norm_num
    positivity
  have hb3 : 0 ≤ Taske724d7d203de1af512de02c5_b3 := by
    unfold Taske724d7d203de1af512de02c5_b3; positivity
  obtain ⟨κ, hκ, hV⟩ := Taske724d7d203de1af512de02c5_chen_V_bounds
  have hC0 : 0 ≤ Taske724d7d203de1af512de02c5_C := Taske724d7d203de1af512de02c5_chen_numeric.1
  have hC1 : Taske724d7d203de1af512de02c5_C ≤ 3631 / 10000 := Taske724d7d203de1af512de02c5_chen_numeric.2.1
  have hNum := Taske724d7d203de1af512de02c5_chen_numeric.2.2
  have hErr : ∀ᶠ X : ℕ in Filter.atTop,
      2 * (winU X : ℝ) ^ (7 / 8 : ℝ) * (Real.log (winU X : ℝ)) ^ 2 ≤ κ * (2 * winH X) / 400 := by
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, (Real.log x) ^ (2 : ℝ) ≤ x ^ (1 / 16 : ℝ) :=
      OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 2 (by norm_num)
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, 20800 / κ ≤ x ^ (1 / 16 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually_ge_atTop (20800 / κ)
    have h3 : ∀ᶠ x : ℕ in Filter.atTop,
        2 * (x : ℝ) ^ (7 / 8 : ℝ) * (Real.log (x : ℝ)) ^ 2 ≤ κ * (x : ℝ) / 10400 := by
      have h4 : ∀ᶠ x : ℝ in Filter.atTop,
          2 * x ^ (7 / 8 : ℝ) * (Real.log x) ^ 2 ≤ κ * x / 10400 := by
        filter_upwards [h1, h2, Filter.eventually_ge_atTop (1 : ℝ)] with x hx1 hx2 hx0
        have h16 : 0 < x ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        have hx1' : (Real.log x) ^ 2 ≤ x ^ (1 / 16 : ℝ) := by rwa [Real.rpow_two] at hx1
        have h20 : 20800 ≤ κ * x ^ (1 / 16 : ℝ) := by
          have := (div_le_iff₀ hκ).mp hx2; linarith
        have hmul : 20800 * (Real.log x) ^ 2 ≤ κ * x ^ (1 / 8 : ℝ) := by
          calc 20800 * (Real.log x) ^ 2
              ≤ (κ * x ^ (1 / 16 : ℝ)) * x ^ (1 / 16 : ℝ) :=
                mul_le_mul h20 hx1' (by positivity) (by positivity)
            _ = κ * (x ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ)) := by ring
            _ = κ * x ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add (by linarith : (0 : ℝ) < x)]; norm_num
        have h8 : x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ) = x := by
          rw [← Real.rpow_add (by linarith : (0 : ℝ) < x)]; norm_num
        have htot : 20800 * x ^ (7 / 8 : ℝ) * (Real.log x) ^ 2 ≤ κ * x := by
          calc 20800 * x ^ (7 / 8 : ℝ) * (Real.log x) ^ 2
              = x ^ (7 / 8 : ℝ) * (20800 * (Real.log x) ^ 2) := by ring
            _ ≤ x ^ (7 / 8 : ℝ) * (κ * x ^ (1 / 8 : ℝ)) :=
                mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg (by linarith) _)
            _ = κ * (x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ)) := by ring
            _ = κ * x := by rw [h8]
        linarith
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h4
    filter_upwards [tendsto_winU.eventually h3, Filter.eventually_ge_atTop 3000] with X hX hX3000
    have hHU := winH_ge_U_div_52 X hX3000
    have hκH : κ * (winU X : ℝ) / 10400 ≤ κ * (2 * winH X) / 400 := by
      have h1 := mul_le_mul_of_nonneg_left hHU (by positivity : (0 : ℝ) ≤ κ / 200)
      linarith [show κ / 200 * ((winU X : ℝ) / 52) = κ * (winU X : ℝ) / 10400 by ring,
        show κ / 200 * winH X = κ * (2 * winH X) / 400 by ring]
    exact hX.trans hκH
  have hGood : ∀ᶠ X : ℕ in Filter.atTop,
      κ / 40800 * (X : ℝ) ≤ ((winGood X).card : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    filter_upwards [tendsto_winU.eventually hV, win_A1_lower, win_A2_upper, win_triple_bound,
      win_weight_sum, hErr, Filter.eventually_ge_atTop 3000]
      with X hVx hA1 hA2 hT3raw hW hE hX3000
    let U := winU X
    have hXU : X ≤ U := winU_ge X (by omega)
    have hL : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
    have hHnn : 0 ≤ winH X := winH_nonneg X (by omega)
    have hVz0 : 0 ≤ Taske724d7d203de1af512de02c5_V (winZ X) :=
      (Taske724d7d203de1af512de02c5_chen_V_bounds_aux_V_pos _).le
    have hT3 := win_triple_algebra
      Taske724d7d203de1af512de02c5_slack Taske724d7d203de1af512de02c5_b3
      Taske724d7d203de1af512de02c5_C κ (Real.log (U : ℝ)) (winH X)
      (Taske724d7d203de1af512de02c5_V (winZ X)) (Taske724d7d203de1af512de02c5_V (winW X))
      ((winTriple X).card : ℝ) hs1 hs2 hs3 hb3 hC0 hL hHnn hT3raw hVx.1 hVx.2
    have hBr := win_bracket
      Taske724d7d203de1af512de02c5_slack Taske724d7d203de1af512de02c5_a1
      Taske724d7d203de1af512de02c5_a2 Taske724d7d203de1af512de02c5_b3
      Taske724d7d203de1af512de02c5_C hs0 hs1 hs1le hs2 hs3 ha2 hb3 hC0 hC1 hNum
    have hfin := win_combine
      Taske724d7d203de1af512de02c5_slack Taske724d7d203de1af512de02c5_a1
      Taske724d7d203de1af512de02c5_a2 Taske724d7d203de1af512de02c5_b3
      Taske724d7d203de1af512de02c5_C κ (Real.log (U : ℝ)) (winH X)
      (Taske724d7d203de1af512de02c5_V (winZ X))
      ((winRough X).card : ℝ)
      (∑ p ∈ (Finset.Icc (winZ X) (winRoot X)).filter Nat.Prime, ((winShifted X p).card : ℝ))
      ((winTriple X).card : ℝ) ((winGood X).card : ℝ) (2 * (U : ℝ) ^ (7 / 8 : ℝ))
      hκ hL hHnn hVz0 hs1 hs1le hA1 hA2 hT3 hW hBr hVx.1 hE
    have hHX : (X : ℝ) / 51 ≤ winH X := winH_ge_X_div_51 X hX3000
    have hlogU_le : Real.log (U : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hU2X : (U : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast winU_le_two_mul X (by omega)
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < U)) hU2X
      rw [Real.log_mul two_ne_zero hXpos.ne'] at h1
      have h2 : Real.log 2 ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ X))
      linarith
    have hlog_sq : (Real.log (U : ℝ)) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      have h1 : (Real.log (U : ℝ)) ^ 2 ≤ (2 * Real.log (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hL.le hlogU_le 2
      linarith [show (2 * Real.log (X : ℝ)) ^ 2 = 4 * (Real.log (X : ℝ)) ^ 2 by ring]
    have hG4 : κ / 400 * (2 * winH X) ≤ ((winGood X).card : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) :=
      hfin.trans (mul_le_mul_of_nonneg_left hlog_sq (Nat.cast_nonneg _))
    have hκX : κ / 40800 * (X : ℝ) * 4 ≤ κ / 400 * (2 * winH X) := by
      have h1 := mul_le_mul_of_nonneg_left hHX (by positivity : (0 : ℝ) ≤ κ / 200)
      linarith [show κ / 200 * ((X : ℝ) / 51) = κ / 40800 * (X : ℝ) * 4 by ring,
        show κ / 200 * winH X = κ / 400 * (2 * winH X) by ring]
    linarith [hκX, hG4, show ((winGood X).card : ℝ) * (4 * (Real.log (X : ℝ)) ^ 2) =
      (((winGood X).card : ℝ) * (Real.log (X : ℝ)) ^ 2) * 4 by ring]
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hGood
  refine ⟨κ / 40800 / 512, by positivity, max X₀ 3000, fun X hX => ?_⟩
  have hGX := hX₀ X (le_trans (le_max_left _ _) hX)
  have hX3000 : 3000 ≤ X := le_trans (le_max_right _ _) hX
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hSubset : winGood X ⊆
      (Finset.range (2 * X + 1)).filter (fun n => X < n ∧ 50 * n < 51 * X) := by
    intro n hn
    exact mem_target_window_of_Ioc (by omega) (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
  have hPoint : ∀ n ∈ winGood X,
      (Real.log (X : ℝ) / 8) ^ 3 ≤ Taske724d7d203de1af512de02c5_unsignedShiftedSelberg n :=
    fun n hn => Taske724d7d203de1af512de02c5_unsigned_shifted_selberg_ge_rough_weight (by omega)
      (winGood_mem_reverseRoughChenAt (by omega) hn)
  calc (κ / 40800 / 512) * (X : ℝ) * Real.log (X : ℝ)
      = (κ / 40800 * (X : ℝ)) * (Real.log (X : ℝ) / 512) := by ring
    _ ≤ (((winGood X).card : ℝ) * (Real.log (X : ℝ)) ^ 2) * (Real.log (X : ℝ) / 512) :=
        mul_le_mul_of_nonneg_right hGX (by positivity)
    _ = ((winGood X).card : ℝ) * (Real.log (X : ℝ) / 8) ^ 3 := by ring
    _ = ∑ _ ∈ winGood X, (Real.log (X : ℝ) / 8) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ winGood X, Taske724d7d203de1af512de02c5_unsignedShiftedSelberg n :=
        Finset.sum_le_sum hPoint
    _ ≤ ∑ n ∈ (Finset.range (2 * X + 1)).filter (fun n => X < n ∧ 50 * n < 51 * X),
          Taske724d7d203de1af512de02c5_unsignedShiftedSelberg n :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubset
          (fun n _ _ => Taske724d7d203de1af512de02c5_unsigned_shifted_selberg_nonneg n)
    _ = _ := rfl
