import BuchstabSwitching.Sieve.SelbergDiagonalization
import BuchstabSwitching.Sieve.SelbergAsymptoticBridge
import BuchstabSwitching.Sieve.OddSquarefreeBounds
import BuchstabSwitchingK2.Sieve.SelbergL1Cancellation
import BuchstabSwitchingK2.External.KernelSieveAssemblyK2
import BuchstabSwitchingK2.External.SmoothedBilinearDispersion
import BuchstabSwitchingK2.External.SmoothExplicitFormula.BochnerKernel
import BuchstabSwitchingK2.External.SmoothExplicitFormula.MellinDirichletIdentity
import BuchstabSwitchingK2.External.SmoothExplicitFormula.CesaroExplicitFormula
import BuchstabSwitchingK2.TailPureGRH.MertensAndEulerFromCesaro
import Mathlib.Tactic

/-!
# Smoothed `B`-Set Selberg `Λ²` Upper Bound & Semiprime Bilinear Dispersion

Proves the complete pure-GRH upper bound on
`(∑ b ∈ sievedBSet N z y, External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N b) +`
`(∑ p ∈ smallPrimes N y, External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p)`
using:
1. Identical vanishing of `smallPrimes N y` when `y ≤ (1 / 50) * N`;
2. Selberg `Λ²` upper sieve on `P_N(y)` (`selberg_optimal_upper_bound`) and
   `VN_mul_JN_ge_Vfull_mul_Jfull` + `J_full_eq_J_odd_of_lt` + `J_odd_asymptotic_enclosure`;
3. `Re(s) = 0` Mellin separation of `log(N (1 - u)) * bochnerKernel (1 - u)` (zero Whitney tiling);
4. Primitive-conductor split at `R₀`:
   - low conductors `1 < r ≤ R₀` via `cesaroKernel_primitiveSmoothEF` + `abs_chebyshev_psi_sub_le_of_grh`;
   - high conductors `R₀ < r ≤ D_B` via `p₁ * (p₂ * p₃)` unique-factorization semiprime weights
     (`‖b_k‖ ≤ 1`) and `External.smoothedBilinearDispersion_band` across dyadic bands.
-/

namespace BuchstabSwitchingK2.TailPureGRH

open scoped BigOperators Topology
open Complex MeasureTheory Filter Set

noncomputable section

/-! ### Part 1: Small-Primes Vanishing & Semiprime Unique Factorization -/

/-- Shifted prime set `P_N(y) = {p < y : p.Prime ∧ ¬ p ∣ N}`. -/
def bSievePrimes (N y : ℕ) : Finset ℕ :=
  (Finset.range y).filter (fun p => p.Prime ∧ ¬ p ∣ N)

/-- Shifted-prime density `g(p) = 1 / (p - 1)`. -/
def bGTot (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

/-- Identical vanishing of the `smallPrimes N y` weight sum for `bochnerKernel` whenever
`(y : ℝ) ≤ (1 / 50) * N`. -/
theorem smallPrimes_bochner_sum_eq_zero {N y : ℕ} (hN : 0 < N)
    (hy : (y : ℝ) ≤ (1 / 50 : ℝ) * (N : ℝ)) :
    ∑ p ∈ BuchstabSwitchingK2.smallPrimes N y,
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p = 0 := by
  refine Finset.sum_eq_zero fun p hp => ?_
  have hpy : p < y := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  exact External.smoothed_weight_eq_zero_below_y
    SmoothExplicitFormula.bochnerKernel_admissible hN hy hpy

/-- Unique prime-pair factorization for ordered semiprimes `p₂ ≤ p₃`. -/
theorem ordered_semiprime_eq_of_mul_eq {p₂ p₃ q₂ q₃ : ℕ}
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hq₂ : q₂.Prime) (hq₃ : q₃.Prime)
    (hp23 : p₂ ≤ p₃) (hq23 : q₂ ≤ q₃) (heq : p₂ * p₃ = q₂ * q₃) :
    p₂ = q₂ ∧ p₃ = q₃ := by
  have hp_perm : List.Perm [p₂, p₃] (p₂ * p₃).primeFactorsList :=
    Nat.primeFactorsList_unique (by simp) (by simp [hp₂, hp₃])
  have hq_perm : List.Perm [q₂, q₃] (q₂ * q₃).primeFactorsList :=
    Nat.primeFactorsList_unique (by simp) (by simp [hq₂, hq₃])
  have hperm : List.Perm [p₂, p₃] [q₂, q₃] := by
    rw [heq] at hp_perm
    exact hp_perm.trans hq_perm.symm
  have hp₂_mem : p₂ ∈ [q₂, q₃] := hperm.mem_iff.mp (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₂_mem
  rcases hp₂_mem with h2 | h2
  · rw [h2] at hperm
    have hperm2 : List.Perm [p₃] [q₃] := hperm.cons_inv
    have hp₃_mem : p₃ ∈ [q₃] := hperm2.mem_iff.mp (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₃_mem
    exact ⟨h2, hp₃_mem⟩
  · rw [h2] at hperm
    have hperm2 : List.Perm [q₃, p₃] [q₃, q₂] := hperm.trans (List.Perm.swap q₃ q₂ [])
    have hperm3 : List.Perm [p₃] [q₂] := hperm2.cons_inv
    have hp₃_mem : p₃ ∈ [q₂] := hperm3.mem_iff.mp (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₃_mem
    exact ⟨by lia, by lia⟩

/-- Ordered semiprime pairs `(p₂, p₃)` with `y ≤ p₂ ≤ p₃`, `p₂ * p₃ < V`, coprime to `N`. -/
def orderedSemiprimePairs (N y V : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico y V).product (Finset.Ico y V)).filter
    fun ⟨p₂, p₃⟩ => p₂ ≤ p₃ ∧ p₂.Prime ∧ p₃.Prime ∧ ¬ p₂ ∣ N ∧ ¬ p₃ ∣ N ∧ p₂ * p₃ < V

/-- Product map `(p₂, p₃) ↦ p₂ * p₃` is injective on `orderedSemiprimePairs N y V`. -/
theorem orderedSemiprimePairs_mul_injOn (N y V : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (orderedSemiprimePairs N y V) := by
  rintro ⟨p₂, p₃⟩ hp ⟨q₂, q₃⟩ hq heq
  rw [Finset.mem_coe] at hp hq
  simp only [orderedSemiprimePairs, Finset.mem_filter] at hp hq
  dsimp only at heq
  rcases ordered_semiprime_eq_of_mul_eq hp.2.2.1 hp.2.2.2.1 hq.2.2.1 hq.2.2.2.1
      hp.2.1 hq.2.1 heq with ⟨rfl, rfl⟩
  rfl

/-- Semiprime indicator `b_k ∈ {0, 1}` supported on products of `orderedSemiprimePairs N y V`. -/
def semiprimeIndicator (N y V k : ℕ) : ℝ :=
  if k ∈ (orderedSemiprimePairs N y V).image (fun p => p.1 * p.2) then 1 else 0

lemma semiprimeIndicator_nonneg (N y V k : ℕ) : 0 ≤ semiprimeIndicator N y V k := by
  unfold semiprimeIndicator; split_ifs <;> norm_num

lemma semiprimeIndicator_le_one (N y V k : ℕ) : semiprimeIndicator N y V k ≤ 1 := by
  unfold semiprimeIndicator; split_ifs <;> norm_num

/-! ### Part 2: Selberg `Λ²` Upper Bound on `sievedBSet N z y` & Uniform `J_N` Lower Bound -/

lemma bSievePrimes_prime {N y : ℕ} : ∀ p ∈ bSievePrimes N y, p.Prime :=
  fun _ hp => (Finset.mem_filter.mp hp).2.1

lemma bSievePrimes_gt_two {N y : ℕ} (hEven : Even N) :
    ∀ p ∈ bSievePrimes N y, 2 < p := by
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
  have hp2 : p ≠ 2 := fun h => hp'.2 (h ▸ h2N)
  have hge2 : 2 ≤ p := hp'.1.two_le
  lia

lemma bGTot_bounds {N y : ℕ} (hEven : Even N) :
    ∀ p ∈ bSievePrimes N y, 0 < bGTot p ∧ bGTot p < 1 := by
  intro p hp
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast bSievePrimes_gt_two hEven p hp
  unfold bGTot
  refine ⟨one_div_pos.mpr (by linarith), ?_⟩
  rw [one_div_lt (by linarith) zero_lt_one]
  linarith

lemma bSievePrimes_eq_odd_filter {N y : ℕ} (hEven : Even N) :
    bSievePrimes N y = (Finset.range y).filter (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N) := by
  ext p
  simp only [bSievePrimes, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hpy, hp, hnd⟩
    refine ⟨hpy, hp, ?_, hnd⟩
    have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
    have hp2 : p ≠ 2 := fun h => hnd (h ▸ h2N)
    have hge2 : 2 ≤ p := hp.two_le
    lia
  · rintro ⟨hpy, hp, _, hnd⟩
    exact ⟨hpy, hp, hnd⟩

lemma gProd_bGTot_eq_inv_totient {L : ℕ} (hsq : Squarefree L) :
    BuchstabSwitching.gProd bGTot L = 1 / (Nat.totient L : ℝ) := by
  unfold BuchstabSwitching.gProd bGTot
  rw [BuchstabSwitching.totient_eq_prod_sub_one hsq, Nat.cast_prod, one_div,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).pos
  rw [Nat.cast_sub hp1, Nat.cast_one, one_div]

/-- Exact Selberg `Λ²` upper bound on `sievedBSet N z y` for any non-negative shift weight `W`
and level `1 ≤ xi`, connecting directly to `BuchstabSwitching.J_N N y (xi : ℝ)` and
`BuchstabSwitchingK2.weightedRemBSet W N z y L`. -/
theorem selberg_bSet_upper_bound {N z y xi : ℕ} (hEven : Even N) (hxi : 1 ≤ xi)
    (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n) :
    ∑ b ∈ BuchstabSwitchingK2.sievedBSet N z y, W b ≤
      (∑ t ∈ BuchstabSwitchingK2.bTriples N z y, W (N - t.1 * t.2.1 * t.2.2)) /
          BuchstabSwitching.J_N N y (xi : ℝ) +
        ∑ L ∈ BuchstabSwitching.D_xi (bSievePrimes N y) (xi ^ 2),
          (3 : ℝ) ^ L.primeFactors.card * |BuchstabSwitchingK2.weightedRemBSet W N z y L| := by
  have hopt := BuchstabSwitching.selberg_optimal_upper_bound
    (BuchstabSwitchingK2.bSet N z y) (bSievePrimes N y) W bGTot xi
    bSievePrimes_prime (bGTot_bounds hEven) (fun n _ => hW n) hxi
  have hcount : BuchstabSwitching.sieveCount (BuchstabSwitchingK2.bSet N z y) W (bSievePrimes N y) =
      ∑ b ∈ BuchstabSwitchingK2.sievedBSet N z y, W b := by
    unfold BuchstabSwitching.sieveCount BuchstabSwitchingK2.sievedBSet
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hb, hall⟩
      exact ⟨hb, fun r hr hpr hnd => hall r (Finset.mem_filter.mpr ⟨hr, hpr, hnd⟩)⟩
    · rintro ⟨hb, hall⟩
      refine ⟨hb, fun r hr => ?_⟩
      rcases Finset.mem_filter.mp hr with ⟨hry, hpr, hnd⟩
      exact hall r hry hpr hnd
  have hmass : BuchstabSwitching.sieveMass (BuchstabSwitchingK2.bSet N z y) W =
      ∑ t ∈ BuchstabSwitchingK2.bTriples N z y, W (N - t.1 * t.2.1 * t.2.2) := by
    unfold BuchstabSwitching.sieveMass
    exact BuchstabSwitchingK2.sum_bSet_eq_sum_bTriples W N z y
  have hJ : BuchstabSwitching.selbergJ bGTot (bSievePrimes N y) xi =
      BuchstabSwitching.J_N N y (xi : ℝ) := by
    unfold BuchstabSwitching.J_N
    rw [bSievePrimes_eq_odd_filter hEven, Nat.floor_natCast]
    rfl
  have hrem : ∀ L ∈ BuchstabSwitching.D_xi (bSievePrimes N y) (xi ^ 2),
      BuchstabSwitching.sieveRem (BuchstabSwitchingK2.bSet N z y) W
          (BuchstabSwitching.gProd bGTot) L =
        BuchstabSwitchingK2.weightedRemBSet W N z y L := by
    intro L hL
    have hsq := BuchstabSwitching.squarefree_of_mem_D_xi bSievePrimes_prime hL
    unfold BuchstabSwitching.sieveRem BuchstabSwitching.sieveDivMass
      BuchstabSwitching.sieveMass BuchstabSwitchingK2.weightedRemBSet
      BuchstabSwitchingK2.bSetDivisible
    rw [gProd_bGTot_eq_inv_totient hsq, mul_comm, mul_one_div]
  rw [hcount, hmass, hJ] at hopt
  calc ∑ b ∈ BuchstabSwitchingK2.sievedBSet N z y, W b
      ≤ (∑ t ∈ BuchstabSwitchingK2.bTriples N z y, W (N - t.1 * t.2.1 * t.2.2)) /
            BuchstabSwitching.J_N N y (xi : ℝ) +
          ∑ L ∈ BuchstabSwitching.D_xi (bSievePrimes N y) (xi ^ 2),
            (3 : ℝ) ^ L.primeFactors.card *
              |BuchstabSwitching.sieveRem (BuchstabSwitchingK2.bSet N z y) W
                (BuchstabSwitching.gProd bGTot) L| := hopt
    _ = (∑ t ∈ BuchstabSwitchingK2.bTriples N z y, W (N - t.1 * t.2.1 * t.2.2)) /
            BuchstabSwitching.J_N N y (xi : ℝ) +
          ∑ L ∈ BuchstabSwitching.D_xi (bSievePrimes N y) (xi ^ 2),
            (3 : ℝ) ^ L.primeFactors.card *
              |BuchstabSwitchingK2.weightedRemBSet W N z y L| := by
        congr 1
        refine Finset.sum_congr rfl fun L hL => ?_
        rw [hrem L hL]

/-- Uniform lower bound on `VN N y * J_N N y xi` for any even `N`, `1 ≤ xi < y`, and any
explicit lower bound `V_lb ≤ VN 2 y`, via `VN_mul_JN_ge_Vfull_mul_Jfull`,
`J_full_eq_J_odd_of_lt`, and `asym_le_J_odd`. -/
theorem VN_mul_JN_ge_of_VN_two_lb {N y xi : ℕ} (hEven : Even N)
    (hxi1 : 1 ≤ xi) (hxi_lt : xi < y) {V_lb : ℝ}
    (hV_nn : 0 ≤ V_lb) (hV_lb : V_lb ≤ BuchstabSwitching.External.VN 2 y) :
    V_lb * (BuchstabSwitching.H_0 * ((1 / 2 : ℝ) * Real.log (xi : ℝ) + BuchstabSwitching.alpha0) -
        BuchstabSwitching.C_J * (xi : ℝ) ^ (-(1 / 4 : ℝ))) ≤
      BuchstabSwitching.External.VN N y * BuchstabSwitching.J_N N y (xi : ℝ) := by
  have hxi_r : (1 : ℝ) ≤ (xi : ℝ) := by exact_mod_cast hxi1
  have hfl : Nat.floor (xi : ℝ) < y := by rwa [Nat.floor_natCast]
  have hJeq : BuchstabSwitching.J_full y (xi : ℝ) = BuchstabSwitching.J_odd (xi : ℝ) :=
    BuchstabSwitching.J_full_eq_J_odd_of_lt hfl
  have hJasym := BuchstabSwitching.asym_le_J_odd hxi_r
  have hJnn : 0 ≤ BuchstabSwitching.J_odd (xi : ℝ) := by
    rw [← hJeq]
    exact BuchstabSwitching.J_full_nonneg y (xi : ℝ)
  have hstep1 :
      V_lb * (BuchstabSwitching.H_0 * ((1 / 2 : ℝ) * Real.log (xi : ℝ) + BuchstabSwitching.alpha0) -
          BuchstabSwitching.C_J * (xi : ℝ) ^ (-(1 / 4 : ℝ))) ≤
        BuchstabSwitching.External.VN 2 y * BuchstabSwitching.J_full y (xi : ℝ) := by
    rw [hJeq]
    calc V_lb * (BuchstabSwitching.H_0 * ((1 / 2 : ℝ) * Real.log (xi : ℝ) + BuchstabSwitching.alpha0) -
            BuchstabSwitching.C_J * (xi : ℝ) ^ (-(1 / 4 : ℝ)))
        ≤ V_lb * BuchstabSwitching.J_odd (xi : ℝ) :=
          mul_le_mul_of_nonneg_left hJasym hV_nn
      _ ≤ BuchstabSwitching.External.VN 2 y * BuchstabSwitching.J_odd (xi : ℝ) :=
          mul_le_mul_of_nonneg_right hV_lb hJnn
  exact hstep1.trans (BuchstabSwitching.VN_mul_JN_ge_Vfull_mul_Jfull hEven y (xi : ℝ))

/-! ### Part 3: `Re(s) = 0` Mellin Separation of the Reflected Bochner Kernel -/

/-- Reflected Bochner kernel `u ↦ bochnerKernel (1 - u)`, supported on `[1/50, 49/50]`. -/
def bochnerReflected (u : ℝ) : ℝ :=
  SmoothExplicitFormula.bochnerKernel (1 - u)

/-- Log-weighted reflected Bochner kernel `u ↦ log(1 - u) * bochnerKernel (1 - u)` on `[1/50, 49/50]`. -/
def bochnerLogReflected (u : ℝ) : ℝ :=
  if u < 1 then Real.log (1 - u) * SmoothExplicitFormula.bochnerKernel (1 - u) else 0

lemma bochnerReflected_supp_lo {u : ℝ} (hu : u ≤ 1 / 50) : bochnerReflected u = 0 := by
  unfold bochnerReflected
  exact SmoothExplicitFormula.bochnerKernel_supp_hi (1 - u) (by linarith)

lemma bochnerReflected_supp_hi {u : ℝ} (hu : 49 / 50 ≤ u) : bochnerReflected u = 0 := by
  unfold bochnerReflected
  exact SmoothExplicitFormula.bochnerKernel_supp_lo (1 - u) (by linarith)

lemma bochnerReflected_contDiff_two : ContDiff ℝ 2 bochnerReflected :=
  SmoothExplicitFormula.bochnerKernel_contDiff_two.comp (contDiff_const.sub contDiff_id)

lemma integral_bochnerReflected : ∫ u in (0 : ℝ)..1, bochnerReflected u = 1 := by
  unfold bochnerReflected
  rw [intervalIntegral.integral_comp_sub_left SmoothExplicitFormula.bochnerKernel 1]
  simpa using SmoothExplicitFormula.integral_bochnerKernel

theorem bochnerReflected_admissible :
    External.SmoothedKernelAdmissible bochnerReflected (1 / 50) where
  delta_pos := by norm_num
  delta_lt_half := by norm_num
  nonneg := fun u => SmoothExplicitFormula.bochnerKernel_nonneg (1 - u)
  supp_lo := fun u hu => bochnerReflected_supp_lo hu.le
  supp_hi := fun u hu => bochnerReflected_supp_hi (by linarith)
  contDiff_two := bochnerReflected_contDiff_two
  l1_pos := by rw [integral_bochnerReflected]; norm_num

lemma bochnerLogReflected_supp_lo {u : ℝ} (hu : u ≤ 1 / 50) : bochnerLogReflected u = 0 := by
  unfold bochnerLogReflected
  split_ifs
  · rw [SmoothExplicitFormula.bochnerKernel_supp_hi (1 - u) (by linarith), mul_zero]
  · rfl

lemma bochnerLogReflected_supp_hi {u : ℝ} (hu : 49 / 50 ≤ u) : bochnerLogReflected u = 0 := by
  unfold bochnerLogReflected
  split_ifs
  · rw [SmoothExplicitFormula.bochnerKernel_supp_lo (1 - u) (by linarith), mul_zero]
  · rfl

lemma bochnerLogReflected_contDiff_two : ContDiff ℝ 2 bochnerLogReflected := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x (99 / 100 : ℝ) with hlt | hge
  · have hpos : 0 < 1 - x := by linarith
    have hev : bochnerLogReflected =ᶠ[𝓝 x]
        fun u => Real.log (1 - u) * SmoothExplicitFormula.bochnerKernel (1 - u) := by
      filter_upwards [Iio_mem_nhds (lt_trans hlt (by norm_num : (99 / 100 : ℝ) < 1))] with u hu
      unfold bochnerLogReflected
      exact ite_eq_left hu
    have hlog : ContDiffAt ℝ 2 (fun u : ℝ => Real.log (1 - u)) x :=
      ((Real.contDiffAt_log.mpr hpos.ne').of_le le_top).comp x
        (contDiffAt_const.sub contDiffAt_id)
    have hkern : ContDiffAt ℝ 2 (fun u : ℝ => SmoothExplicitFormula.bochnerKernel (1 - u)) x :=
      bochnerReflected_contDiff_two.contDiffAt
    exact (hlog.mul hkern).congr_of_eventuallyEq hev
  · have hev : bochnerLogReflected =ᶠ[𝓝 x] 0 := by
      filter_upwards [Ioi_mem_nhds (lt_of_lt_of_le (by norm_num : (49 / 50 : ℝ) < 99 / 100) hge)]
        with u hu
      exact bochnerLogReflected_supp_hi hu.le
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Any continuous function vanishing outside `(1/50, 49/50)` has `MellinConvergent` at every `s : ℂ`. -/
lemma mellinConvergent_of_supp {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf_lo : ∀ u, u ≤ 1 / 50 → f u = 0) (hf_hi : ∀ u, 49 / 50 ≤ u → f u = 0) (s : ℂ) :
    MellinConvergent (fun t : ℝ => (f t : ℂ)) s := by
  refine mellinConvergent_of_isBigO_rpow
    ((Complex.continuous_ofReal.comp hf_cont).locallyIntegrable.locallyIntegrableOn _)
    (a := s.re + 1) ?_ (by linarith) (b := s.re - 1) ?_ (by linarith)
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Filter.eventually_ge_atTop (49 / 50 : ℝ)] with t ht
    rw [hf_hi t ht, Complex.ofReal_zero, norm_zero, zero_mul]
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 50)] with t ht
    rw [hf_lo t ht.2.le, Complex.ofReal_zero, norm_zero, zero_mul]

/-- For any continuous function `f : ℝ → ℝ` vanishing outside `(1/50, 49/50)`, its Mellin transform
equals the compact interval integral over `[1/50, 49/50]`. -/
lemma mellin_eq_intervalIntegral_of_supp {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf_lo : ∀ u, u ≤ 1 / 50 → f u = 0) (hf_hi : ∀ u, 49 / 50 ≤ u → f u = 0) (s : ℂ) :
    mellin (fun t : ℝ => (f t : ℂ)) s =
      ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ), (t : ℂ) ^ (s - 1) * (f t : ℂ) := by
  have hconv : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (f t : ℂ)) (Ioi 0) :=
    mellinConvergent_of_supp hf_cont hf_lo hf_hi s
  have hunion : Ioi (0 : ℝ) = Ioc 0 (1 / 50) ∪ Ioc (1 / 50) (49 / 50) ∪ Ioi (49 / 50) := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x (1 / 50 : ℝ) with h1 | h1
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
      · rcases le_or_gt x (49 / 50 : ℝ) with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | hx) <;> linarith
  have hdisj1 : Disjoint (Ioc (0 : ℝ) (1 / 50)) (Ioc (1 / 50) (49 / 50)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge hx1.2 hx2.1
  have hdisj2 : Disjoint (Ioc (0 : ℝ) (1 / 50) ∪ Ioc (1 / 50) (49 / 50)) (Ioi (49 / 50)) := by
    refine Set.disjoint_left.mpr fun _ hx1 hx2 => ?_
    rcases hx1 with hx1 | hx1 <;> linarith [hx1.2, mem_Ioi.mp hx2]
  have hint_all : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (f t : ℂ))
      (Ioc 0 (1 / 50) ∪ Ioc (1 / 50) (49 / 50) ∪ Ioi (49 / 50)) := hunion ▸ hconv
  have hint12 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (f t : ℂ))
      (Ioc 0 (1 / 50) ∪ Ioc (1 / 50) (49 / 50)) := hint_all.mono_set Set.subset_union_left
  have hint3 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (f t : ℂ)) (Ioi (49 / 50)) :=
    hint_all.mono_set Set.subset_union_right
  have hint1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (f t : ℂ)) (Ioc 0 (1 / 50)) :=
    hint12.mono_set Set.subset_union_left
  have hint2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • (f t : ℂ)) (Ioc (1 / 50) (49 / 50)) :=
    hint12.mono_set Set.subset_union_right
  rw [mellin, hunion, setIntegral_union hdisj2 measurableSet_Ioi hint12 hint3,
    setIntegral_union hdisj1 measurableSet_Ioc hint1 hint2]
  have hz1 : ∫ t in Ioc (0 : ℝ) (1 / 50), (t : ℂ) ^ (s - 1) • (f t : ℂ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    rw [hf_lo t ht.2, Complex.ofReal_zero, smul_zero]
  have hz3 : ∫ t in Ioi (49 / 50 : ℝ), (t : ℂ) ^ (s - 1) • (f t : ℂ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    rw [hf_hi t (mem_Ioi.mp ht).le, Complex.ofReal_zero, smul_zero]
  rw [hz1, hz3, zero_add, add_zero,
    intervalIntegral.integral_of_le (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)]
  simp only [smul_eq_mul]

private lemma contDiff_one_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) f := hf
  exact (contDiff_succ_iff_deriv.mp h2).2.2

/-- Zero-line derivative vanishing at `1/50` and `49/50` for `C²` functions supported on `(1/50, 49/50)`. -/
lemma deriv_eq_zero_at_endpoints_of_supp {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hf_lo : ∀ u, u ≤ 1 / 50 → f u = 0) (hf_hi : ∀ u, 49 / 50 ≤ u → f u = 0) :
    deriv f (1 / 50 : ℝ) = 0 ∧ deriv f (49 / 50 : ℝ) = 0 := by
  have hc1 : Continuous (deriv f) := (contDiff_one_deriv_of_contDiff_two hf).continuous
  constructor
  · have hev : (0 : ℝ → ℝ) =ᶠ[𝓝[<] (1 / 50 : ℝ)] deriv f := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x < 1 / 50 := hx
      have heq : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [Iio_mem_nhds hx'] with y hy
        exact hf_lo y hy.le
      simpa using heq.deriv_eq.symm
    have ht1 : Tendsto (deriv f) (𝓝[<] (1 / 50 : ℝ)) (𝓝 (deriv f (1 / 50))) :=
      hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' hev)
  · have hev : (0 : ℝ → ℝ) =ᶠ[𝓝[>] (49 / 50 : ℝ)] deriv f := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : 49 / 50 < x := hx
      have heq : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [Ioi_mem_nhds hx'] with y hy
        exact hf_hi y hy.le
      simpa using heq.deriv_eq.symm
    have ht1 : Tendsto (deriv f) (𝓝[>] (49 / 50 : ℝ)) (𝓝 (deriv f (49 / 50))) :=
      hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' hev)

/-- Two-fold integration by parts on `Re(s) = 0` (`s = iτ`, `τ ≠ 0`) for any `C²` function
supported in `(1/50, 49/50)`. -/
lemma mellin_zero_line_ibp {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hf_lo : ∀ u, u ≤ 1 / 50 → f u = 0) (hf_hi : ∀ u, 49 / 50 ≤ u → f u = 0)
    {τ : ℝ} (hτ : τ ≠ 0) :
    ((τ : ℂ) * I) * (((τ : ℂ) * I) + 1) * mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I) =
      ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ),
        (t : ℂ) ^ (((τ : ℂ) * I) + 1) * Complex.ofReal (deriv (deriv f) t) := by
  set s : ℂ := (τ : ℂ) * I
  have hs0 : s ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ) Complex.I_ne_zero
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [s] at hre
  have hc1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hc2 : ContDiff ℝ 1 (deriv f) := contDiff_one_deriv_of_contDiff_two hf
  rcases deriv_eq_zero_at_endpoints_of_supp hf hf_lo hf_hi with ⟨hd_lo, hd_hi⟩
  rw [mellin_eq_intervalIntegral_of_supp hf.continuous hf_lo hf_hi s,
    SmoothExplicitFormula.ibp_real_weight_cpow (by norm_num : (0 : ℝ) < 1 / 50)
      (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50) hc1 (hf_lo _ le_rfl) (hf_hi _ le_rfl) hs0]
  have hstep2 := SmoothExplicitFormula.ibp_real_weight_cpow (by norm_num : (0 : ℝ) < 1 / 50)
    (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50) hc2 hd_lo hd_hi hs1
  have hexp : (s + 1) - 1 = s := by ring
  rw [hexp] at hstep2
  rw [hstep2]
  field_simp [hs0, hs1]

/-- Pointwise bound on `‖mellin f (iτ)‖` along `Re(s) = 0` from uniform `C⁰` and `C²` bounds
`M₀, M₂` on `[1/50, 49/50]`. -/
lemma norm_mellin_zero_line_le {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hf_lo : ∀ u, u ≤ 1 / 50 → f u = 0) (hf_hi : ∀ u, 49 / 50 ≤ u → f u = 0)
    {M₀ M₂ : ℝ} (hM₀_nn : 0 ≤ M₀) (hM₂_nn : 0 ≤ M₂)
    (hM₀ : ∀ t ∈ Icc (1 / 50 : ℝ) (49 / 50 : ℝ), |f t| ≤ M₀)
    (hM₂ : ∀ t ∈ Icc (1 / 50 : ℝ) (49 / 50 : ℝ), |deriv (deriv f) t| ≤ M₂)
    (τ : ℝ) :
    ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ ≤
      min (50 * M₀) (if τ = 0 then 50 * M₀ else M₂ / τ ^ 2) := by
  have hbd0 : ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ ≤ 50 * M₀ := by
    rw [mellin_eq_intervalIntegral_of_supp hf.continuous hf_lo hf_hi ((τ : ℂ) * I)]
    have hpt : ∀ t ∈ uIoc (1 / 50 : ℝ) (49 / 50 : ℝ),
        ‖(t : ℂ) ^ (((τ : ℂ) * I) - 1) * (f t : ℂ)‖ ≤ 50 * M₀ := by
      intro t ht
      rw [uIoc_of_le (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)] at ht
      have ht_pos : 0 < t := lt_trans (by norm_num) ht.1
      have hre : (((τ : ℂ) * I) - 1).re = -1 := by simp
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hre, Real.rpow_neg_one,
        Complex.norm_real, Real.norm_eq_abs]
      have hinv : t⁻¹ ≤ 50 := by
        rw [inv_le_comm₀ ht_pos (by norm_num)]
        linarith [ht.1]
      exact mul_le_mul hinv (hM₀ t ⟨ht.1.le, ht.2⟩) (abs_nonneg _) (by norm_num)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |(49 / 50 : ℝ) - 1 / 50| ≤ 1 := by norm_num
    calc ‖∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ), (t : ℂ) ^ (((τ : ℂ) * I) - 1) * (f t : ℂ)‖
        ≤ (50 * M₀) * |(49 / 50 : ℝ) - 1 / 50| := hint
      _ ≤ (50 * M₀) * 1 := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 50 * M₀ := mul_one _
  refine le_min hbd0 ?_
  split_ifs with hτ
  · exact hbd0
  · have hibp := mellin_zero_line_ibp hf hf_lo hf_hi hτ
    have hnorm_eq := congrArg norm hibp
    rw [norm_mul, norm_mul] at hnorm_eq
    have hint_le : ‖∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ),
        (t : ℂ) ^ (((τ : ℂ) * I) + 1) * Complex.ofReal (deriv (deriv f) t)‖ ≤ M₂ := by
      have hpt : ∀ t ∈ uIoc (1 / 50 : ℝ) (49 / 50 : ℝ),
          ‖(t : ℂ) ^ (((τ : ℂ) * I) + 1) * Complex.ofReal (deriv (deriv f) t)‖ ≤ M₂ := by
        intro t ht
        rw [uIoc_of_le (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)] at ht
        have ht_pos : 0 < t := lt_trans (by norm_num) ht.1
        have hre : (((τ : ℂ) * I) + 1).re = 1 := by simp
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hre, Real.rpow_one,
          Complex.norm_real, Real.norm_eq_abs]
        have ht1 : t ≤ 1 := by linarith [ht.2]
        calc t * |deriv (deriv f) t| ≤ 1 * M₂ :=
              mul_le_mul ht1 (hM₂ t ⟨ht.1.le, ht.2⟩) (abs_nonneg _) zero_le_one
          _ = M₂ := one_mul _
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have hlen : |(49 / 50 : ℝ) - 1 / 50| ≤ 1 := by norm_num
      calc ‖∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ),
            (t : ℂ) ^ (((τ : ℂ) * I) + 1) * Complex.ofReal (deriv (deriv f) t)‖
          ≤ M₂ * |(49 / 50 : ℝ) - 1 / 50| := hint
        _ ≤ M₂ * 1 := mul_le_mul_of_nonneg_left hlen hM₂_nn
        _ = M₂ := mul_one _
    have hs_norm : ‖(τ : ℂ) * I‖ = |τ| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hs1_ge : |τ| ≤ ‖(τ : ℂ) * I + 1‖ := by
      have him : ((τ : ℂ) * I + 1).im = τ := by simp
      calc |τ| = |((τ : ℂ) * I + 1).im| := by rw [him]
        _ ≤ ‖(τ : ℂ) * I + 1‖ := Complex.abs_im_le_norm _
    have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ
    have hprod_ge : τ ^ 2 ≤ ‖(τ : ℂ) * I‖ * ‖(τ : ℂ) * I + 1‖ := by
      rw [hs_norm, ← sq_abs τ, sq]
      exact mul_le_mul_of_nonneg_left hs1_ge (abs_nonneg τ)
    rw [le_div_iff₀ hτ2_pos]
    calc ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ * τ ^ 2
        ≤ ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ *
            (‖(τ : ℂ) * I‖ * ‖(τ : ℂ) * I + 1‖) :=
          mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg _)
      _ = ‖(τ : ℂ) * I‖ * ‖(τ : ℂ) * I + 1‖ *
            ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ := by ring
      _ = ‖∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ),
            (t : ℂ) ^ (((τ : ℂ) * I) + 1) * Complex.ofReal (deriv (deriv f) t)‖ := hnorm_eq
      _ ≤ M₂ := hint_le

/-- `VerticalIntegrable` at `σ = 0` and explicit `L¹` integral bound `≤ (100 * M₀ + 2 * M₂) * π`
for any `C²` function supported in `(1/50, 49/50)`. -/
theorem verticalIntegrable_zero_line_and_l1_le {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hf_lo : ∀ u, u ≤ 1 / 50 → f u = 0) (hf_hi : ∀ u, 49 / 50 ≤ u → f u = 0)
    {M₀ M₂ : ℝ} (hM₀_nn : 0 ≤ M₀) (hM₂_nn : 0 ≤ M₂)
    (hM₀ : ∀ t ∈ Icc (1 / 50 : ℝ) (49 / 50 : ℝ), |f t| ≤ M₀)
    (hM₂ : ∀ t ∈ Icc (1 / 50 : ℝ) (49 / 50 : ℝ), |deriv (deriv f) t| ≤ M₂) :
    Complex.VerticalIntegrable (mellin (fun t : ℝ => (f t : ℂ))) 0 ∧
      ∫ τ : ℝ, ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ ≤
        (100 * M₀ + 2 * M₂) * Real.pi := by
  have hcont_mellin : Continuous (fun τ : ℝ => mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)) := by
    have heq : (fun τ : ℝ => mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)) =
        fun τ : ℝ => ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ),
          ((max t (1 / 50 : ℝ) : ℝ) : ℂ) ^ (((τ : ℂ) * I) - 1) * (f t : ℂ) := by
      ext τ
      rw [mellin_eq_intervalIntegral_of_supp hf.continuous hf_lo hf_hi]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)] at ht
      rw [max_eq_left ht.1]
    rw [heq]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    have hc_f : Continuous (fun p : ℝ × ℝ => (f p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp (hf.continuous.comp continuous_snd)
    have hc_pow : Continuous (fun p : ℝ × ℝ =>
        ((max p.2 (1 / 50 : ℝ) : ℝ) : ℂ) ^ (((p.1 : ℂ) * I) - 1)) := by
      refine Continuous.cpow
        (Complex.continuous_ofReal.comp (continuous_snd.max continuous_const))
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const |>.sub continuous_const)
        (fun p => Or.inl ?_)
      simp only [Complex.ofReal_re]
      exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 50) (le_max_right _ _)
    exact hc_pow.mul hc_f
  let C : ℝ := 100 * M₀ + 2 * M₂
  have hC_nn : 0 ≤ C := by positivity
  have hpt_maj : ∀ τ : ℝ, ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ ≤ C * (1 + τ ^ 2)⁻¹ := by
    intro τ
    have hbd := norm_mellin_zero_line_le hf hf_lo hf_hi hM₀_nn hM₂_nn hM₀ hM₂ τ
    by_cases h1 : |τ| ≤ 1
    · have hτ2 : τ ^ 2 ≤ 1 := by nlinarith [sq_abs τ, abs_nonneg τ]
      have hden : 1 + τ ^ 2 ≤ 2 := by linarith
      have hinv : (1 / 2 : ℝ) ≤ (1 + τ ^ 2)⁻¹ := by
        rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]
        exact hden
      have hle0 := le_trans hbd (min_le_left _ _)
      calc ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖
          ≤ 50 * M₀ := hle0
        _ ≤ C * (1 / 2 : ℝ) := by dsimp [C]; linarith
        _ ≤ C * (1 + τ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hC_nn
    · push Not at h1
      have hτ0 : τ ≠ 0 := fun h => by subst h; norm_num at h1
      have hτ2_ge1 : 1 ≤ τ ^ 2 := by
        have : 1 < |τ| * |τ| := by nlinarith
        rw [← sq, sq_abs] at this
        exact this.le
      have hden : 1 + τ ^ 2 ≤ 2 * τ ^ 2 := by linarith
      have hinv : (1 / (2 * τ ^ 2) : ℝ) ≤ (1 + τ ^ 2)⁻¹ := by
        rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
        exact hden
      have hle2 : ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ ≤ M₂ / τ ^ 2 := by
        have h := le_trans hbd (min_le_right _ _)
        simpa [hτ0] using h
      calc ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖
          ≤ M₂ / τ ^ 2 := hle2
        _ = (2 * M₂) * (1 / (2 * τ ^ 2)) := by ring
        _ ≤ C * (1 / (2 * τ ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp [C]; linarith
        _ ≤ C * (1 + τ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hC_nn
  have hmaj_int : Integrable (fun τ : ℝ => C * (1 + τ ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C
  have hint_zero : Integrable (fun τ : ℝ => mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)) :=
    hmaj_int.mono' hcont_mellin.aestronglyMeasurable (Eventually.of_forall hpt_maj)
  have hvi : Complex.VerticalIntegrable (mellin (fun t : ℝ => (f t : ℂ))) 0 := by
    unfold Complex.VerticalIntegrable
    simpa using hint_zero
  refine ⟨hvi, ?_⟩
  have hle_int := integral_mono hint_zero.norm hmaj_int hpt_maj
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hle_int
  exact hle_int

/-- Pointwise `Re(s) = 0` Mellin inversion for any `C²` function supported in `(1/50, 49/50)`. -/
theorem mellin_zero_line_inversion {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hf_lo : ∀ u, u ≤ 1 / 50 → f u = 0) (hf_hi : ∀ u, 49 / 50 ≤ u → f u = 0)
    {x : ℝ} (hx : 0 < x) :
    (f x : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ τ : ℝ, mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I) *
          (x : ℂ) ^ (-((τ : ℂ) * I)) := by
  have hc0 : Continuous f := hf.continuous
  have hc2 : Continuous (deriv (deriv f)) :=
    (contDiff_one_deriv_of_contDiff_two hf).continuous_deriv le_rfl
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc0.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2.continuousOn
  have hvi := (verticalIntegrable_zero_line_and_l1_le hf hf_lo hf_hi
    (le_max_right C₀ 0) (le_max_right C₂ 0)
    (fun t ht => le_trans (by simpa using hC₀ t ht) (le_max_left _ _))
    (fun t ht => le_trans (by simpa using hC₂ t ht) (le_max_left _ _))).1
  have hinv := mellinInv_mellin_eq (0 : ℝ) (fun t : ℝ => (f t : ℂ)) hx
    (mellinConvergent_of_supp hc0 hf_lo hf_hi 0) hvi
    (Complex.continuous_ofReal.comp hc0).continuousAt
  rw [← hinv]
  unfold mellinInv
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp [smul_eq_mul, mul_comm]

/-- Exact `Re(s) = 0` Mellin multiplicative separation of `smoothedPrimeWeight bochnerKernel N (N - m * k)`
for ALL `1 ≤ m`, `1 ≤ k`, `0 < N` — completely avoiding Whitney hyperbola tiling. -/
theorem smoothedPrimeWeight_bochner_mellin_sep {N m k : ℕ}
    (hN : 0 < N) (hm : 0 < m) (hk : 0 < k) :
    (if m * k < N then
        (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - m * k) : ℂ)
      else 0) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ τ : ℝ,
          (((Real.log (N : ℝ) : ℂ) *
              mellin (fun t : ℝ => (bochnerReflected t : ℂ)) ((τ : ℂ) * I) +
            mellin (fun t : ℝ => (bochnerLogReflected t : ℂ)) ((τ : ℂ) * I)) *
            (N : ℂ) ^ ((τ : ℂ) * I)) *
          ((m : ℂ) ^ (-((τ : ℂ) * I))) *
          ((k : ℂ) ^ (-((τ : ℂ) * I))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmk_pos : (0 : ℝ) < ((m * k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm hk)
  set x : ℝ := ((m * k : ℕ) : ℝ) / (N : ℝ)
  have hx_pos : 0 < x := div_pos hmk_pos hN_pos
  have hLHS :
      (if m * k < N then
          (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - m * k) : ℂ)
        else 0) =
        (Real.log (N : ℝ) : ℂ) * (bochnerReflected x : ℂ) + (bochnerLogReflected x : ℂ) := by
    by_cases hlt : m * k < N
    · rw [ite_eq_left hlt]
      have hx_lt1 : x < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hlt)
      have h1mx : 1 - x = ((N - m * k : ℕ) : ℝ) / (N : ℝ) := by
        dsimp [x]
        rw [Nat.cast_sub hlt.le, sub_div, div_self hN_pos.ne']
      have h1mx_pos : 0 < 1 - x := by linarith
      have hlog_eq : Real.log ((N - m * k : ℕ) : ℝ) = Real.log (N : ℝ) + Real.log (1 - x) := by
        have hmul : ((N - m * k : ℕ) : ℝ) = (N : ℝ) * (1 - x) := by
          rw [h1mx]; field_simp [hN_pos.ne']
        rw [hmul, Real.log_mul hN_pos.ne' h1mx_pos.ne']
      unfold External.smoothedPrimeWeight bochnerReflected bochnerLogReflected
      rw [ite_eq_left hx_lt1, hlog_eq, ← h1mx]
      push_cast
      ring
    · rw [ite_eq_right hlt]
      have hx_ge1 : (1 : ℝ) ≤ x := (one_le_div hN_pos).mpr (by exact_mod_cast (not_lt.mp hlt))
      rw [bochnerReflected_supp_hi (by linarith), bochnerLogReflected_supp_hi (by linarith)]
      simp
  rw [hLHS,
    mellin_zero_line_inversion bochnerReflected_contDiff_two
      (fun u hu => bochnerReflected_supp_lo hu) (fun u hu => bochnerReflected_supp_hi hu) hx_pos,
    mellin_zero_line_inversion bochnerLogReflected_contDiff_two
      (fun u hu => bochnerLogReflected_supp_lo hu) (fun u hu => bochnerLogReflected_supp_hi hu) hx_pos]
  have hvi_ref : Integrable (fun τ : ℝ =>
      mellin (fun t : ℝ => (bochnerReflected t : ℂ)) ((τ : ℂ) * I)) := by
    have hc0 := bochnerReflected_contDiff_two.continuous
    have hc2 : Continuous (deriv (deriv bochnerReflected)) :=
      (contDiff_one_deriv_of_contDiff_two bochnerReflected_contDiff_two).continuous_deriv le_rfl
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc0.continuousOn
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2.continuousOn
    simpa [Complex.VerticalIntegrable] using (verticalIntegrable_zero_line_and_l1_le
      bochnerReflected_contDiff_two
      (fun u hu => bochnerReflected_supp_lo hu) (fun u hu => bochnerReflected_supp_hi hu)
      (le_max_right C₀ 0) (le_max_right C₂ 0)
      (fun t ht => le_trans (by simpa using hC₀ t ht) (le_max_left _ _))
      (fun t ht => le_trans (by simpa using hC₂ t ht) (le_max_left _ _))).1
  have hvi_log : Integrable (fun τ : ℝ =>
      mellin (fun t : ℝ => (bochnerLogReflected t : ℂ)) ((τ : ℂ) * I)) := by
    have hc0 := bochnerLogReflected_contDiff_two.continuous
    have hc2 : Continuous (deriv (deriv bochnerLogReflected)) :=
      (contDiff_one_deriv_of_contDiff_two bochnerLogReflected_contDiff_two).continuous_deriv le_rfl
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc0.continuousOn
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2.continuousOn
    simpa [Complex.VerticalIntegrable] using (verticalIntegrable_zero_line_and_l1_le
      bochnerLogReflected_contDiff_two
      (fun u hu => bochnerLogReflected_supp_lo hu) (fun u hu => bochnerLogReflected_supp_hi hu)
      (le_max_right C₀ 0) (le_max_right C₂ 0)
      (fun t ht => le_trans (by simpa using hC₀ t ht) (le_max_left _ _))
      (fun t ht => le_trans (by simpa using hC₂ t ht) (le_max_left _ _))).1
  have hx_pow_cont : Continuous (fun τ : ℝ => (x : ℂ) ^ (-((τ : ℂ) * I))) := by
    refine Continuous.cpow continuous_const ?_ (fun _ => Or.inl (by simpa using hx_pos))
    exact (Complex.continuous_ofReal.mul continuous_const).neg
  have hx_pow_norm : ∀ τ : ℝ, ‖(x : ℂ) ^ (-((τ : ℂ) * I))‖ = 1 := by
    intro τ
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    simp
  have hint1 : Integrable (fun τ : ℝ =>
      (Real.log (N : ℝ) : ℂ) *
        (mellin (fun t : ℝ => (bochnerReflected t : ℂ)) ((τ : ℂ) * I) *
          (x : ℂ) ^ (-((τ : ℂ) * I)))) := by
    refine (hvi_ref.norm.const_mul ‖(Real.log (N : ℝ) : ℂ)‖).mono'
      (((hvi_ref.aestronglyMeasurable.mul hx_pow_cont.aestronglyMeasurable).const_mul _))
      (Eventually.of_forall fun τ => ?_)
    rw [norm_mul, norm_mul, hx_pow_norm, mul_one]
  have hint2 : Integrable (fun τ : ℝ =>
      mellin (fun t : ℝ => (bochnerLogReflected t : ℂ)) ((τ : ℂ) * I) *
        (x : ℂ) ^ (-((τ : ℂ) * I))) := by
    refine hvi_log.norm.mono'
      (hvi_log.aestronglyMeasurable.mul hx_pow_cont.aestronglyMeasurable)
      (Eventually.of_forall fun τ => ?_)
    rw [norm_mul, hx_pow_norm, mul_one]
  have hcpow_split : ∀ τ : ℝ,
      (x : ℂ) ^ (-((τ : ℂ) * I)) =
        (N : ℂ) ^ ((τ : ℂ) * I) * ((m : ℂ) ^ (-((τ : ℂ) * I))) * ((k : ℂ) ^ (-((τ : ℂ) * I))) := by
    intro τ
    set s : ℂ := (τ : ℂ) * I
    have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hdiv : (x : ℂ) ^ (-s) = ((m * k : ℕ) : ℂ) ^ (-s) * (N : ℂ) ^ s := by
      have hprod : ((x : ℝ) : ℂ) * ((N : ℝ) : ℂ) = ((m * k : ℕ) : ℂ) := by
        dsimp [x]
        rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
        exact div_mul_cancel₀ _ hN_neC
      have hmul := Complex.mul_cpow_ofReal_nonneg hx_pos.le hN_pos.le (-s)
      rw [hprod, Complex.ofReal_natCast] at hmul
      have hNs : (N : ℂ) ^ (-s) * (N : ℂ) ^ s = 1 := by
        rw [Complex.cpow_neg, inv_mul_cancel₀]
        rw [Ne, Complex.cpow_eq_zero_iff, not_and_or, Nat.cast_eq_zero]
        exact Or.inl hN.ne'
      calc (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s) * ((N : ℂ) ^ (-s) * (N : ℂ) ^ s) := by rw [hNs, mul_one]
        _ = ((x : ℂ) ^ (-s) * (N : ℂ) ^ (-s)) * (N : ℂ) ^ s := by ring
        _ = ((m * k : ℕ) : ℂ) ^ (-s) * (N : ℂ) ^ s := by rw [← hmul]
    have hmul_mk : ((m * k : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (k : ℂ) ^ (-s) := by
      have := Complex.mul_cpow_ofReal_nonneg hm_pos.le hk_pos.le (-s)
      simpa [Nat.cast_mul] using this
    rw [hdiv, hmul_mk]
    ring
  rw [← mul_assoc, mul_comm (Real.log (N : ℝ) : ℂ) (1 / (2 * (Real.pi : ℂ))), mul_assoc,
    ← mul_add, ← integral_const_mul, ← integral_add hint1 hint2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [hcpow_split τ]
  ring

/-! ### Part 3b: Explicit Numerical `L¹` Mellin Bounds on `Re(s) = 0` -/

private lemma abs_le_of_continuous_compl_three {g : ℝ → ℝ} (hg : Continuous g)
    {a b c M : ℝ} (h : ∀ w : ℝ, w ≠ a → w ≠ b → w ≠ c → |g w| ≤ M) (w : ℝ) :
    |g w| ≤ M := by
  have htend : Tendsto (fun n : ℕ => w + 1 / ((n : ℝ) + 1)) atTop (𝓝 w) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  have hne : ∀ y : ℝ, ∀ᶠ n : ℕ in atTop, w + 1 / ((n : ℝ) + 1) ≠ y := by
    intro y
    by_cases hwy : w = y
    · refine Eventually.of_forall fun n => ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · exact htend.eventually (isOpen_compl_singleton.mem_nhds hwy)
  have hev : ∀ᶠ n : ℕ in atTop, |g (w + 1 / ((n : ℝ) + 1))| ≤ M := by
    filter_upwards [hne a, hne b, hne c] with n ha hb hc
    exact h _ ha hb hc
  exact le_of_tendsto ((continuous_abs.comp hg).continuousAt.tendsto.comp htend) hev

private def bochnerAutoP1 (w : ℝ) : ℝ :=
  -(20703047843 / 5600000000 : ℝ) * w + (209062681 / 32000000 : ℝ) * w ^ 2 -
    (5398033 / 1000000 : ℝ) * w ^ 3 + (577093 / 320000 : ℝ) * w ^ 4 -
    (13 / 1000 : ℝ) * w ^ 6 - (1 / 70 : ℝ) * w ^ 8

private def bochnerAutoP2 (w : ℝ) : ℝ :=
  -(20703047843 / 5600000000 : ℝ) + (209062681 / 16000000 : ℝ) * w -
    (16194099 / 1000000 : ℝ) * w ^ 2 + (577093 / 80000 : ℝ) * w ^ 3 -
    (39 / 500 : ℝ) * w ^ 5 - (4 / 35 : ℝ) * w ^ 7

private lemma hasDerivAt_bochnerAutoPoly_P1 (w : ℝ) :
    HasDerivAt SmoothExplicitFormula.bochnerAutoPoly (bochnerAutoP1 w) w := by
  unfold SmoothExplicitFormula.bochnerAutoPoly bochnerAutoP1
  have h := ((((((hasDerivAt_const w (10787672511379 / 10080000000000 : ℝ)).fun_sub
    ((hasDerivAt_pow 2 w).const_mul (20703047843 / 11200000000 : ℝ))).fun_add
    ((hasDerivAt_pow 3 w).const_mul (209062681 / 96000000 : ℝ))).fun_sub
    ((hasDerivAt_pow 4 w).const_mul (5398033 / 4000000 : ℝ))).fun_add
    ((hasDerivAt_pow 5 w).const_mul (577093 / 1600000 : ℝ))).fun_sub
    ((hasDerivAt_pow 7 w).const_mul (13 / 7000 : ℝ))).fun_sub
    ((hasDerivAt_pow 9 w).const_mul (1 / 630 : ℝ))
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_bochnerAutoP1_P2 (w : ℝ) :
    HasDerivAt bochnerAutoP1 (bochnerAutoP2 w) w := by
  unfold bochnerAutoP1 bochnerAutoP2
  have h := ((((((hasDerivAt_id w).const_mul (-(20703047843 / 5600000000 : ℝ))).fun_add
    ((hasDerivAt_pow 2 w).const_mul (209062681 / 32000000 : ℝ))).fun_sub
    ((hasDerivAt_pow 3 w).const_mul (5398033 / 1000000 : ℝ))).fun_add
    ((hasDerivAt_pow 4 w).const_mul (577093 / 320000 : ℝ))).fun_sub
    ((hasDerivAt_pow 6 w).const_mul (13 / 1000 : ℝ))).fun_sub
    ((hasDerivAt_pow 8 w).const_mul (1 / 70 : ℝ))
  exact h.congr_deriv (by ring)

private lemma abs_bochnerAutoP1_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 19 / 10) :
    |bochnerAutoP1 w| ≤ 120 := by
  have hw2 : w ≤ 2 := by linarith
  have hp : ∀ k : ℕ, 0 ≤ w ^ k ∧ w ^ k ≤ (2 : ℝ) ^ k := fun k =>
    ⟨pow_nonneg hw0 k, pow_le_pow_left₀ hw0 hw2 k⟩
  unfold bochnerAutoP1
  have h1 := hp 1; have h2 := hp 2; have h3 := hp 3; have h4 := hp 4
  have h6 := hp 6; have h8 := hp 8
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h6.1, h6.2, h8.1, h8.2]

private lemma abs_bochnerAutoP2_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 19 / 10) :
    |bochnerAutoP2 w| ≤ 200 := by
  have hw2 : w ≤ 2 := by linarith
  have hp : ∀ k : ℕ, 0 ≤ w ^ k ∧ w ^ k ≤ (2 : ℝ) ^ k := fun k =>
    ⟨pow_nonneg hw0 k, pow_le_pow_left₀ hw0 hw2 k⟩
  unfold bochnerAutoP2
  have h1 := hp 1; have h2 := hp 2; have h3 := hp 3; have h5 := hp 5; have h7 := hp 7
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2]

private lemma abs_bochnerAuto_le (w : ℝ) : |SmoothExplicitFormula.bochnerAuto w| ≤ 2 := by
  rw [abs_of_nonneg (SmoothExplicitFormula.bochnerAuto_nonneg w),
    SmoothExplicitFormula.bochnerAuto_eq_ite]
  split_ifs with h
  · have hle := SmoothExplicitFormula.antitoneOn_bochnerAutoPoly
      (Set.left_mem_Icc.mpr (by norm_num)) ⟨abs_nonneg w, h⟩ (abs_nonneg w)
    have h0 : SmoothExplicitFormula.bochnerAutoPoly 0 ≤ 2 := by
      unfold SmoothExplicitFormula.bochnerAutoPoly; norm_num
    linarith
  · norm_num

private lemma deriv_bochnerAuto_bounds :
    (∀ w : ℝ, |deriv SmoothExplicitFormula.bochnerAuto w| ≤ 120) ∧
    (∀ w : ℝ, |deriv (deriv SmoothExplicitFormula.bochnerAuto) w| ≤ 200) := by
  have hc1 : ContDiff ℝ 1 (deriv SmoothExplicitFormula.bochnerAuto) :=
    contDiff_one_deriv_of_contDiff_two SmoothExplicitFormula.contDiff_two_bochnerAuto
  have hc1_cont : Continuous (deriv SmoothExplicitFormula.bochnerAuto) := hc1.continuous
  have hc2_cont : Continuous (deriv (deriv SmoothExplicitFormula.bochnerAuto)) :=
    hc1.continuous_deriv le_rfl
  have hpos_eq : ∀ w ∈ Ioo (0 : ℝ) (19 / 10),
      deriv SmoothExplicitFormula.bochnerAuto w = bochnerAutoP1 w ∧
      deriv (deriv SmoothExplicitFormula.bochnerAuto) w = bochnerAutoP2 w := by
    intro w hw
    have hev : SmoothExplicitFormula.bochnerAuto =ᶠ[𝓝 w] SmoothExplicitFormula.bochnerAutoPoly := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with u hu
      rw [SmoothExplicitFormula.bochnerAuto_eq_ite, abs_of_pos hu.1, ite_eq_left hu.2.le]
    have hd1_ev : deriv SmoothExplicitFormula.bochnerAuto =ᶠ[𝓝 w] bochnerAutoP1 := by
      filter_upwards [hev.eventuallyEq_nhds] with u hu
      rw [hu.deriv_eq, (hasDerivAt_bochnerAutoPoly_P1 u).deriv]
    exact ⟨hd1_ev.self_of_nhds, by rw [hd1_ev.deriv_eq, (hasDerivAt_bochnerAutoP1_P2 w).deriv]⟩
  have hneg_eq : ∀ w ∈ Ioo (-(19 / 10) : ℝ) 0,
      deriv SmoothExplicitFormula.bochnerAuto w = -bochnerAutoP1 (-w) ∧
      deriv (deriv SmoothExplicitFormula.bochnerAuto) w = bochnerAutoP2 (-w) := by
    intro w hw
    have hev : SmoothExplicitFormula.bochnerAuto =ᶠ[𝓝 w]
        (fun u => SmoothExplicitFormula.bochnerAutoPoly (-u)) := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with u hu
      rw [SmoothExplicitFormula.bochnerAuto_eq_ite, abs_of_neg hu.2, ite_eq_left (by linarith [hu.1])]
    have hd1_ev : deriv SmoothExplicitFormula.bochnerAuto =ᶠ[𝓝 w]
        (fun u => -bochnerAutoP1 (-u)) := by
      filter_upwards [hev.eventuallyEq_nhds] with u hu
      rw [hu.deriv_eq]
      have hcomp : HasDerivAt (fun x : ℝ => SmoothExplicitFormula.bochnerAutoPoly (-x))
          (bochnerAutoP1 (-u) * (-1)) u :=
        (hasDerivAt_bochnerAutoPoly_P1 (-u)).comp u (hasDerivAt_neg u)
      simpa using hcomp.deriv
    refine ⟨hd1_ev.self_of_nhds, ?_⟩
    rw [hd1_ev.deriv_eq]
    have hcomp : HasDerivAt (fun x : ℝ => -bochnerAutoP1 (-x))
        (-(bochnerAutoP2 (-w) * (-1))) w :=
      ((hasDerivAt_bochnerAutoP1_P2 (-w)).comp w (hasDerivAt_neg w)).neg
    simpa using hcomp.deriv
  have hout_eq : ∀ w : ℝ, (19 / 10 : ℝ) < |w| →
      deriv SmoothExplicitFormula.bochnerAuto w = 0 ∧
      deriv (deriv SmoothExplicitFormula.bochnerAuto) w = 0 := by
    intro w hw
    have hev : SmoothExplicitFormula.bochnerAuto =ᶠ[𝓝 w] 0 := by
      have hopen : IsOpen {u : ℝ | (19 / 10 : ℝ) < |u|} :=
        isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds hw] with u hu
      rw [SmoothExplicitFormula.bochnerAuto_eq_ite, ite_eq_right (not_le.mpr hu)]
      rfl
    have hd1_ev : deriv SmoothExplicitFormula.bochnerAuto =ᶠ[𝓝 w] 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with u hu
      simpa using hu.deriv_eq
    exact ⟨hd1_ev.self_of_nhds, by simpa using hd1_ev.deriv_eq⟩
  constructor
  · refine abs_le_of_continuous_compl_three hc1_cont (a := 0) (b := 19 / 10) (c := -(19 / 10)) ?_
    intro w h0 hp hm
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rcases lt_or_gt_of_ne hm with hlt | hgt
      · rw [(hout_eq w (by rw [abs_of_neg hneg]; linarith)).1, abs_zero]; norm_num
      · rw [(hneg_eq w ⟨hgt, hneg⟩).1, abs_neg]
        exact abs_bochnerAutoP1_le (by linarith) (by linarith)
    · rcases lt_or_gt_of_ne hp with hlt | hgt
      · rw [(hpos_eq w ⟨hpos, hlt⟩).1]
        exact abs_bochnerAutoP1_le hpos.le hlt.le
      · rw [(hout_eq w (by rw [abs_of_pos hpos]; linarith)).1, abs_zero]; norm_num
  · refine abs_le_of_continuous_compl_three hc2_cont (a := 0) (b := 19 / 10) (c := -(19 / 10)) ?_
    intro w h0 hp hm
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rcases lt_or_gt_of_ne hm with hlt | hgt
      · rw [(hout_eq w (by rw [abs_of_neg hneg]; linarith)).2, abs_zero]; norm_num
      · rw [(hneg_eq w ⟨hgt, hneg⟩).2]
        exact abs_bochnerAutoP2_le (by linarith) (by linarith)
    · rcases lt_or_gt_of_ne hp with hlt | hgt
      · rw [(hpos_eq w ⟨hpos, hlt⟩).2]
        exact abs_bochnerAutoP2_le hpos.le hlt.le
      · rw [(hout_eq w (by rw [abs_of_pos hpos]; linarith)).2, abs_zero]; norm_num

private lemma deriv_bochnerKernel_rpow_bounds {u : ℝ} (hu : u ∈ Icc (1 / 50 : ℝ) (49 / 50 : ℝ)) :
    |deriv SmoothExplicitFormula.bochnerKernel u| ≤ 250 * u ^ (-(3 / 2 : ℝ)) ∧
    |deriv (deriv SmoothExplicitFormula.bochnerKernel) u| ≤ 900 * u ^ (-(5 / 2 : ℝ)) := by
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  have hA_diff1 : Differentiable ℝ SmoothExplicitFormula.bochnerAuto :=
    SmoothExplicitFormula.contDiff_two_bochnerAuto.differentiable (by norm_num)
  have hA_diff2 : Differentiable ℝ (deriv SmoothExplicitFormula.bochnerAuto) :=
    (contDiff_one_deriv_of_contDiff_two SmoothExplicitFormula.contDiff_two_bochnerAuto).differentiable one_ne_zero
  let c : ℝ := 1 / SmoothExplicitFormula.bochnerNorm
  have hc_pos : 0 < c := div_pos zero_lt_one SmoothExplicitFormula.bochnerNorm_pos
  have hc_le : c ≤ 2 := by
    dsimp [c]
    rw [div_le_iff₀ SmoothExplicitFormula.bochnerNorm_pos]
    linarith [SmoothExplicitFormula.bochnerNorm_ge]
  have hd1_at : ∀ v : ℝ, 0 < v →
      deriv SmoothExplicitFormula.bochnerKernel v =
        c * v ^ (-(3 / 2 : ℝ)) *
          (-(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log v + 39 / 20) +
            deriv SmoothExplicitFormula.bochnerAuto (Real.log v + 39 / 20)) := by
    intro v hv
    have hev : SmoothExplicitFormula.bochnerKernel =ᶠ[𝓝 v]
        (fun x => c * (x ^ (-(1 / 2 : ℝ)) * SmoothExplicitFormula.bochnerAuto (Real.log x + 39 / 20))) := by
      filter_upwards [Ioi_mem_nhds hv] with x hx
      unfold SmoothExplicitFormula.bochnerKernel
      rw [ite_eq_left (mem_Ioi.mp hx)]
      dsimp [c]; ring
    rw [hev.deriv_eq]
    have hpow : HasDerivAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * v ^ (-(3 / 2 : ℝ))) v :=
      (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hv.ne')).congr_deriv (by norm_num)
    have hlog : HasDerivAt (fun x : ℝ => Real.log x + 39 / 20) v⁻¹ v := by
      simpa using (Real.hasDerivAt_log hv.ne').add_const (39 / 20 : ℝ)
    have hcomp : HasDerivAt (fun x : ℝ => SmoothExplicitFormula.bochnerAuto (Real.log x + 39 / 20))
        (deriv SmoothExplicitFormula.bochnerAuto (Real.log v + 39 / 20) * v⁻¹) v :=
      (hA_diff1.differentiableAt.hasDerivAt).comp v hlog
    have hmul : HasDerivAt
        (fun x : ℝ => c * (x ^ (-(1 / 2 : ℝ)) * SmoothExplicitFormula.bochnerAuto (Real.log x + 39 / 20)))
        (c * (-(1 / 2 : ℝ) * v ^ (-(3 / 2 : ℝ)) * SmoothExplicitFormula.bochnerAuto (Real.log v + 39 / 20) +
          v ^ (-(1 / 2 : ℝ)) * (deriv SmoothExplicitFormula.bochnerAuto (Real.log v + 39 / 20) * v⁻¹))) v :=
      (hpow.fun_mul hcomp).const_mul c
    rw [hmul.deriv]
    have hv_pow : v ^ (-(1 / 2 : ℝ)) * v⁻¹ = v ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one v, ← Real.rpow_add hv]; norm_num
    calc c * (-(1 / 2 : ℝ) * v ^ (-(3 / 2 : ℝ)) * SmoothExplicitFormula.bochnerAuto (Real.log v + 39 / 20) +
            v ^ (-(1 / 2 : ℝ)) * (deriv SmoothExplicitFormula.bochnerAuto (Real.log v + 39 / 20) * v⁻¹))
        = c * (-(1 / 2 : ℝ) * v ^ (-(3 / 2 : ℝ)) * SmoothExplicitFormula.bochnerAuto (Real.log v + 39 / 20) +
            (v ^ (-(1 / 2 : ℝ)) * v⁻¹) * deriv SmoothExplicitFormula.bochnerAuto (Real.log v + 39 / 20)) := by ring
      _ = c * v ^ (-(3 / 2 : ℝ)) *
            (-(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log v + 39 / 20) +
              deriv SmoothExplicitFormula.bochnerAuto (Real.log v + 39 / 20)) := by
          rw [hv_pow]; ring
  have hd2_at :
      deriv (deriv SmoothExplicitFormula.bochnerKernel) u =
        c * u ^ (-(5 / 2 : ℝ)) *
          ((3 / 4 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) -
            2 * deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
            deriv (deriv SmoothExplicitFormula.bochnerAuto) (Real.log u + 39 / 20)) := by
    have hev : deriv SmoothExplicitFormula.bochnerKernel =ᶠ[𝓝 u]
        (fun x => c * (x ^ (-(3 / 2 : ℝ)) *
          (-(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log x + 39 / 20) +
            deriv SmoothExplicitFormula.bochnerAuto (Real.log x + 39 / 20)))) := by
      filter_upwards [Ioi_mem_nhds hu_pos] with x hx
      rw [hd1_at x (mem_Ioi.mp hx)]; ring
    rw [hev.deriv_eq]
    have hpow : HasDerivAt (fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * u ^ (-(5 / 2 : ℝ))) u :=
      (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hu_pos.ne')).congr_deriv (by norm_num)
    have hlog : HasDerivAt (fun x : ℝ => Real.log x + 39 / 20) u⁻¹ u := by
      simpa using (Real.hasDerivAt_log hu_pos.ne').add_const (39 / 20 : ℝ)
    have hcomp1 : HasDerivAt
        (fun x : ℝ => -(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log x + 39 / 20))
        (-(1 / 2 : ℝ) * (deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) * u⁻¹)) u :=
      ((hA_diff1.differentiableAt.hasDerivAt).comp u hlog).const_mul (-(1 / 2 : ℝ))
    have hcomp2 : HasDerivAt
        (fun x : ℝ => deriv SmoothExplicitFormula.bochnerAuto (Real.log x + 39 / 20))
        (deriv (deriv SmoothExplicitFormula.bochnerAuto) (Real.log u + 39 / 20) * u⁻¹) u :=
      (hA_diff2.differentiableAt.hasDerivAt).comp u hlog
    have hmul : HasDerivAt
        (fun x : ℝ => c * (x ^ (-(3 / 2 : ℝ)) *
          (-(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log x + 39 / 20) +
            deriv SmoothExplicitFormula.bochnerAuto (Real.log x + 39 / 20))))
        (c * (-(3 / 2 : ℝ) * u ^ (-(5 / 2 : ℝ)) *
            (-(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
              deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20)) +
          u ^ (-(3 / 2 : ℝ)) *
            (-(1 / 2 : ℝ) * (deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) * u⁻¹) +
              deriv (deriv SmoothExplicitFormula.bochnerAuto) (Real.log u + 39 / 20) * u⁻¹))) u :=
      (hpow.fun_mul (hcomp1.fun_add hcomp2)).const_mul c
    rw [hmul.deriv]
    have hu_pow : u ^ (-(3 / 2 : ℝ)) * u⁻¹ = u ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu_pos]; norm_num
    calc c * (-(3 / 2 : ℝ) * u ^ (-(5 / 2 : ℝ)) *
            (-(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
              deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20)) +
            u ^ (-(3 / 2 : ℝ)) *
              (-(1 / 2 : ℝ) * (deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) * u⁻¹) +
                deriv (deriv SmoothExplicitFormula.bochnerAuto) (Real.log u + 39 / 20) * u⁻¹))
        = c * (-(3 / 2 : ℝ) * u ^ (-(5 / 2 : ℝ)) *
            (-(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
              deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20)) +
            (u ^ (-(3 / 2 : ℝ)) * u⁻¹) *
              (-(1 / 2 : ℝ) * deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
                deriv (deriv SmoothExplicitFormula.bochnerAuto) (Real.log u + 39 / 20))) := by ring
      _ = c * u ^ (-(5 / 2 : ℝ)) *
            ((3 / 4 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) -
              2 * deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
              deriv (deriv SmoothExplicitFormula.bochnerAuto) (Real.log u + 39 / 20)) := by
          rw [hu_pow]; ring
  have hA0 := abs_bochnerAuto_le (Real.log u + 39 / 20)
  have hA1 := deriv_bochnerAuto_bounds.1 (Real.log u + 39 / 20)
  have hA2 := deriv_bochnerAuto_bounds.2 (Real.log u + 39 / 20)
  constructor
  · rw [hd1_at u hu_pos, abs_mul, abs_mul, abs_of_pos hc_pos,
      abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    have hbr : |-(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
        deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20)| ≤ 121 := by
      have h1 := abs_add_le (-(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20))
        (deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20))
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      linarith
    have h1 : c * |-(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
        deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20)| ≤ 250 := by
      nlinarith [abs_nonneg (-(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
        deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20))]
    calc c * u ^ (-(3 / 2 : ℝ)) *
          |-(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
            deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20)|
        = (c * |-(1 / 2 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
            deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20)|) * u ^ (-(3 / 2 : ℝ)) := by ring
      _ ≤ 250 * u ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu_pos.le _)
  · rw [hd2_at, abs_mul, abs_mul, abs_of_pos hc_pos,
      abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    have hbr : |(3 / 4 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) -
        2 * deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
        deriv (deriv SmoothExplicitFormula.bochnerAuto) (Real.log u + 39 / 20)| ≤ 442 := by
      have h1 := abs_add_le ((3 / 4 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) -
        2 * deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20))
        (deriv (deriv SmoothExplicitFormula.bochnerAuto) (Real.log u + 39 / 20))
      have h2 := abs_sub_le ((3 / 4 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20))
        0 (2 * deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20))
      rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      linarith
    have h1 : c * |(3 / 4 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) -
        2 * deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
        deriv (deriv SmoothExplicitFormula.bochnerAuto) (Real.log u + 39 / 20)| ≤ 900 := by
      nlinarith [abs_nonneg ((3 / 4 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) -
        2 * deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
        deriv (deriv SmoothExplicitFormula.bochnerAuto) (Real.log u + 39 / 20))]
    calc c * u ^ (-(5 / 2 : ℝ)) *
          |(3 / 4 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) -
            2 * deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
            deriv (deriv SmoothExplicitFormula.bochnerAuto) (Real.log u + 39 / 20)|
        = (c * |(3 / 4 : ℝ) * SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) -
            2 * deriv SmoothExplicitFormula.bochnerAuto (Real.log u + 39 / 20) +
            deriv (deriv SmoothExplicitFormula.bochnerAuto) (Real.log u + 39 / 20)|) * u ^ (-(5 / 2 : ℝ)) := by ring
      _ ≤ 900 * u ^ (-(5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu_pos.le _)

private lemma rpow_le_of_pow_le_local {a b : ℝ} {n : ℕ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 0 < n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge h (pow_lt_pow_left₀ hlt hb hn.ne')

private lemma integral_rpow_neg_five_halves_le :
    ∫ u in (1 / 50 : ℝ)..(49 / 50 : ℝ), u ^ (-(5 / 2 : ℝ)) ≤ 236 := by
  have hd : ∀ u ∈ Set.uIcc (1 / 50 : ℝ) (49 / 50 : ℝ),
      HasDerivAt (fun x : ℝ => -(2 / 3 : ℝ) * x ^ (-(3 / 2 : ℝ))) (u ^ (-(5 / 2 : ℝ))) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    exact ((Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hu_pos.ne')).const_mul
      (-(2 / 3 : ℝ))).congr_deriv (by norm_num; ring)
  have hint : IntervalIntegrable (fun u : ℝ => u ^ (-(5 / 2 : ℝ))) volume (1 / 50) (49 / 50) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)]
    intro u hu
    exact (Real.continuousAt_rpow_const u _ (Or.inl (lt_of_lt_of_le (by norm_num) hu.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have h50 : (1 / 50 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 354 := by
    refine rpow_le_of_pow_le_local (n := 2) (by positivity) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 50)]
    norm_num
  have h49_nn : 0 ≤ (49 / 50 : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  linarith

private lemma integral_sub_rpow_neg_five_halves_le :
    ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ), (1 - t) ^ (-(5 / 2 : ℝ)) ≤ 236 := by
  have heq := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(5 / 2 : ℝ))) (1 : ℝ)
    (a := (1 / 50 : ℝ)) (b := (49 / 50 : ℝ))
  have ha : (1 : ℝ) - 49 / 50 = 1 / 50 := by norm_num
  have hb : (1 : ℝ) - 1 / 50 = 49 / 50 := by norm_num
  rw [ha, hb] at heq
  rw [heq]
  exact integral_rpow_neg_five_halves_le

private lemma abs_log_le_four_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (1 / 50 : ℝ) (49 / 50 : ℝ)) :
    |Real.log u| ≤ 4 := by
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
  have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le (by linarith [hu.2])
  have hexp4 : (50 : ℝ) ≤ Real.exp 4 := by
    have h1 : (2718281 / 1000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (50 : ℝ) ≤ (2718281 / 1000000 : ℝ) ^ (4 : ℕ) := by norm_num
    have h3 : (2718281 / 1000000 : ℝ) ^ (4 : ℕ) ≤ (Real.exp 1) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h1 4
    have h4 : (Real.exp 1) ^ (4 : ℕ) = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hge : Real.exp (-4 : ℝ) ≤ u := by
    rw [Real.exp_neg]
    have hinv : (Real.exp 4)⁻¹ ≤ (1 / 50 : ℝ) := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hexp4
    linarith [hu.1]
  have hlog_ge : -4 ≤ Real.log u := by
    rw [← Real.log_exp (-4 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hge
  rw [abs_of_nonpos hlog_nonpos]
  linarith

private lemma integral_inv_one_fiftieth_le :
    ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ), t⁻¹ ≤ 4 := by
  have hd : ∀ t ∈ Set.uIcc (1 / 50 : ℝ) (49 / 50 : ℝ), HasDerivAt Real.log t⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)] at ht
    exact Real.hasDerivAt_log (lt_of_lt_of_le (by norm_num) ht.1).ne'
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹) volume (1 / 50) (49 / 50) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)]
    intro t ht
    exact (continuousAt_inv₀ (lt_of_lt_of_le (by norm_num) ht.1).ne').continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have h1 : Real.log (49 / 50 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have h2 := abs_log_le_four_of_mem_Icc (u := 1 / 50) ⟨le_rfl, by norm_num⟩
  have h3 : -4 ≤ Real.log (1 / 50 : ℝ) := (abs_le.mp h2).1
  linarith

/-- Sharper `L¹` Mellin bound on `Re(s) = 0` from integral `L¹` bounds `I₀, I₂` and cutoff `T > 0`:
`(1 / (2π)) ∫ ‖mellin f (iτ)‖ dτ ≤ T * I₀ + I₂ / T`. -/
theorem mellin_zero_line_l1_le_of_integrals {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hf_lo : ∀ u, u ≤ 1 / 50 → f u = 0) (hf_hi : ∀ u, 49 / 50 ≤ u → f u = 0)
    {I₀ I₂ T : ℝ} (hI₀_nn : 0 ≤ I₀) (hI₂_nn : 0 ≤ I₂) (hT : 0 < T)
    (hI₀ : ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ), |f t| / t ≤ I₀)
    (hI₂ : ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ), |deriv (deriv f) t| ≤ I₂) :
    Integrable (fun τ : ℝ => mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)) ∧
      (1 / (2 * Real.pi)) *
        ∫ τ : ℝ, ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ ≤
          T * I₀ + I₂ / T := by
  have hc0 : Continuous f := hf.continuous
  have hc2 : Continuous (deriv (deriv f)) :=
    (contDiff_one_deriv_of_contDiff_two hf).continuous_deriv le_rfl
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc0.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2.continuousOn
  have hvi := (verticalIntegrable_zero_line_and_l1_le hf hf_lo hf_hi
    (le_max_right C₀ 0) (le_max_right C₂ 0)
    (fun t ht => le_trans (by simpa using hC₀ t ht) (le_max_left _ _))
    (fun t ht => le_trans (by simpa using hC₂ t ht) (le_max_left _ _))).1
  have hint : Integrable (fun τ : ℝ => mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)) := by
    simpa [Complex.VerticalIntegrable] using hvi
  refine ⟨hint, ?_⟩
  have hbd0 : ∀ τ : ℝ, ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ ≤ I₀ := by
    intro τ
    rw [mellin_eq_intervalIntegral_of_supp hc0 hf_lo hf_hi ((τ : ℂ) * I)]
    have hnorm_eq : ∀ t ∈ Icc (1 / 50 : ℝ) (49 / 50 : ℝ),
        ‖(t : ℂ) ^ (((τ : ℂ) * I) - 1) * (f t : ℂ)‖ = |f t| / t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
      have hre : (((τ : ℂ) * I) - 1).re = -1 := by simp
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hre, Real.rpow_neg_one,
        Complex.norm_real, Real.norm_eq_abs, inv_mul_eq_div]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)
      (f := fun t : ℝ => (t : ℂ) ^ (((τ : ℂ) * I) - 1) * (f t : ℂ))
    have hcongr : ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ),
          ‖(t : ℂ) ^ (((τ : ℂ) * I) - 1) * (f t : ℂ)‖ =
        ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ), |f t| / t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)] at ht
      exact hnorm_eq t ht
    linarith
  have hbd2 : ∀ τ : ℝ, τ ≠ 0 → ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ ≤ I₂ / τ ^ 2 := by
    intro τ hτ
    have hibp := mellin_zero_line_ibp hf hf_lo hf_hi hτ
    have hnorm_eq := congrArg norm hibp
    rw [norm_mul, norm_mul] at hnorm_eq
    have hint_le : ‖∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ),
        (t : ℂ) ^ (((τ : ℂ) * I) + 1) * Complex.ofReal (deriv (deriv f) t)‖ ≤ I₂ := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)
        (f := fun t : ℝ => (t : ℂ) ^ (((τ : ℂ) * I) + 1) * Complex.ofReal (deriv (deriv f) t))
      have hmono : ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ),
            ‖(t : ℂ) ^ (((τ : ℂ) * I) + 1) * Complex.ofReal (deriv (deriv f) t)‖ ≤
          ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ), |deriv (deriv f) t| := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ (hc2.abs.intervalIntegrable _ _) fun t ht => ?_
        · refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)]
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
          exact (((continuousAt_ofReal_cpow_const t _ (Or.inr ht_pos.ne')).mul
            (Complex.continuous_ofReal.comp hc2).continuousAt).norm).continuousWithinAt
        · have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
          have hre : (((τ : ℂ) * I) + 1).re = 1 := by simp
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hre, Real.rpow_one,
            Complex.norm_real, Real.norm_eq_abs]
          have ht1 : t ≤ 1 := by linarith [ht.2]
          nlinarith [abs_nonneg (deriv (deriv f) t)]
      exact (h1.trans hmono).trans hI₂
    have hs_norm : ‖(τ : ℂ) * I‖ = |τ| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have hs1_ge : |τ| ≤ ‖(τ : ℂ) * I + 1‖ := by
      have him : ((τ : ℂ) * I + 1).im = τ := by simp
      calc |τ| = |((τ : ℂ) * I + 1).im| := by rw [him]
        _ ≤ ‖(τ : ℂ) * I + 1‖ := Complex.abs_im_le_norm _
    have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_ne_zero hτ
    have hprod_ge : τ ^ 2 ≤ ‖(τ : ℂ) * I‖ * ‖(τ : ℂ) * I + 1‖ := by
      rw [hs_norm, ← sq_abs τ, sq]
      exact mul_le_mul_of_nonneg_left hs1_ge (abs_nonneg τ)
    rw [le_div_iff₀ hτ2_pos]
    calc ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ * τ ^ 2
        ≤ ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ *
            (‖(τ : ℂ) * I‖ * ‖(τ : ℂ) * I + 1‖) :=
          mul_le_mul_of_nonneg_left hprod_ge (norm_nonneg _)
      _ = ‖(τ : ℂ) * I‖ * ‖(τ : ℂ) * I + 1‖ *
            ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ := by ring
      _ = ‖∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ),
            (t : ℂ) ^ (((τ : ℂ) * I) + 1) * Complex.ofReal (deriv (deriv f) t)‖ := hnorm_eq
      _ ≤ I₂ := hint_le
  let C : ℝ := 2 * (I₀ + I₂ / T ^ 2)
  have hC_nn : 0 ≤ C := by positivity
  have hmaj : ∀ τ : ℝ, ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ ≤
      C * (1 + (τ / T) ^ 2)⁻¹ := by
    intro τ
    by_cases h1 : |τ| ≤ T
    · have hsq : (τ / T) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (sq_pos_of_pos hT), ← sq_abs τ]
        exact pow_le_pow_left₀ (abs_nonneg τ) h1 2
      have hinv : (1 / 2 : ℝ) ≤ (1 + (τ / T) ^ 2)⁻¹ := by
        rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]; linarith
      calc ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ ≤ I₀ := hbd0 τ
        _ ≤ C * (1 / 2 : ℝ) := by dsimp [C]; linarith [div_nonneg hI₂_nn (sq_nonneg T)]
        _ ≤ C * (1 + (τ / T) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hC_nn
    · push Not at h1
      have hτ0 : τ ≠ 0 := fun h => by subst h; rw [abs_zero] at h1; linarith
      have hsq : 1 ≤ (τ / T) ^ 2 := by
        rw [div_pow, one_le_div (sq_pos_of_pos hT), ← sq_abs τ]
        exact pow_le_pow_left₀ hT.le h1.le 2
      have hinv : 1 / (2 * (τ / T) ^ 2) ≤ (1 + (τ / T) ^ 2)⁻¹ := by
        rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]; linarith
      calc ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖ ≤ I₂ / τ ^ 2 := hbd2 τ hτ0
        _ = (2 * (I₂ / T ^ 2)) * (1 / (2 * (τ / T) ^ 2)) := by
            field_simp [hT.ne', hτ0]
        _ ≤ C * (1 / (2 * (τ / T) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp [C]; linarith
        _ ≤ C * (1 + (τ / T) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hC_nn
  have hint_maj : Integrable (fun τ : ℝ => C * (1 + (τ / T) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_div hT.ne').const_mul C
  have hle_int := integral_mono hint.norm hint_maj hmaj
  rw [integral_const_mul, Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) T,
    abs_of_pos hT, integral_univ_inv_one_add_sq] at hle_int
  have hpi : 0 < Real.pi := Real.pi_pos
  calc (1 / (2 * Real.pi)) *
        ∫ τ : ℝ, ‖mellin (fun t : ℝ => (f t : ℂ)) ((τ : ℂ) * I)‖
      ≤ (1 / (2 * Real.pi)) * (C * (T * Real.pi)) :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = T * I₀ + I₂ / T := by dsimp [C]; field_simp [hpi.ne', hT.ne']

/-- Sharp explicit `L¹` Mellin bound for `bochnerReflected` on `Re(s) = 0`:
`(1 / (2π)) ∫ ‖mellin bochnerReflected (iτ)‖ dτ ≤ 4200`. -/
theorem bochnerReflected_mellin_l1_le :
    Integrable (fun τ : ℝ => mellin (fun t : ℝ => (bochnerReflected t : ℂ)) ((τ : ℂ) * I)) ∧
      (1 / (2 * Real.pi)) *
        ∫ τ : ℝ, ‖mellin (fun t : ℝ => (bochnerReflected t : ℂ)) ((τ : ℂ) * I)‖ ≤
          4200 := by
  have hK_diff1 : Differentiable ℝ SmoothExplicitFormula.bochnerKernel :=
    SmoothExplicitFormula.bochnerKernel_admissible.contDiff_two.differentiable (by norm_num)
  have hK_diff2 : Differentiable ℝ (deriv SmoothExplicitFormula.bochnerKernel) :=
    (contDiff_one_deriv_of_contDiff_two
      SmoothExplicitFormula.bochnerKernel_admissible.contDiff_two).differentiable one_ne_zero
  have hd2_eq : ∀ t ∈ Icc (1 / 50 : ℝ) (49 / 50 : ℝ),
      |deriv (deriv bochnerReflected) t| ≤ 900 * (1 - t) ^ (-(5 / 2 : ℝ)) := by
    intro t ht
    have hd1 : deriv bochnerReflected = fun x => -deriv SmoothExplicitFormula.bochnerKernel (1 - x) := by
      ext x
      have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have h2 : HasDerivAt (fun y : ℝ => SmoothExplicitFormula.bochnerKernel (1 - y))
          (deriv SmoothExplicitFormula.bochnerKernel (1 - x) * (-1)) x :=
        (hK_diff1.differentiableAt.hasDerivAt).comp x h1
      change deriv (fun y : ℝ => SmoothExplicitFormula.bochnerKernel (1 - y)) x = _
      simpa using h2.deriv
    have hd2 : deriv (deriv bochnerReflected) t = deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - t) := by
      rw [hd1]
      have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun y : ℝ => -deriv SmoothExplicitFormula.bochnerKernel (1 - y))
          (-(deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - t) * (-1))) t :=
        ((hK_diff2.differentiableAt.hasDerivAt).comp t h1).fun_neg
      simpa using h2.deriv
    rw [hd2]
    exact (deriv_bochnerKernel_rpow_bounds ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
  have hI₀ : ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ), |bochnerReflected t| / t ≤ 19 := by
    have hc_f : ContinuousOn (fun t : ℝ => |bochnerReflected t| / t) (Icc (1 / 50) (49 / 50)) :=
      (bochnerReflected_contDiff_two.continuous.abs.continuousOn).div continuousOn_id
        fun t ht => (lt_of_lt_of_le (by norm_num) ht.1).ne'
    have hc_inv : ContinuousOn (fun t : ℝ => (47 / 10 : ℝ) * t⁻¹) (Icc (1 / 50) (49 / 50)) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => (lt_of_lt_of_le (by norm_num) ht.1).ne')
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)
      (hc_f.intervalIntegrable_of_Icc (μ := volume) (by norm_num))
      (hc_inv.intervalIntegrable_of_Icc (μ := volume) (by norm_num)) fun t ht => by
        have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr ht_pos.le)
        unfold bochnerReflected
        rw [abs_of_nonneg (SmoothExplicitFormula.bochnerKernel_nonneg _)]
        exact SmoothExplicitFormula.bochnerKernel_le _
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith [integral_inv_one_fiftieth_le]
  have hI₂ : ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ), |deriv (deriv bochnerReflected) t| ≤ 220000 := by
    have hc2 : Continuous (deriv (deriv bochnerReflected)) :=
      (contDiff_one_deriv_of_contDiff_two bochnerReflected_contDiff_two).continuous_deriv le_rfl
    have hc_rp : ContinuousOn (fun t : ℝ => 900 * (1 - t) ^ (-(5 / 2 : ℝ))) (Icc (1 / 50) (49 / 50)) := by
      refine continuousOn_const.mul fun t ht => ?_
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      exact ((Real.continuousAt_rpow_const (1 - t) _ (Or.inl h1mt.ne')).comp
        (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)
      (hc2.abs.intervalIntegrable _ _) (hc_rp.intervalIntegrable_of_Icc (μ := volume) (by norm_num)) hd2_eq
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith [integral_sub_rpow_neg_five_halves_le]
  have hres := mellin_zero_line_l1_le_of_integrals bochnerReflected_contDiff_two
    (fun u hu => bochnerReflected_supp_lo hu) (fun u hu => bochnerReflected_supp_hi hu)
    (by norm_num : (0 : ℝ) ≤ 19) (by norm_num : (0 : ℝ) ≤ 220000) (by norm_num : (0 : ℝ) < 100)
    hI₀ hI₂
  exact ⟨hres.1, hres.2.trans (by norm_num)⟩

/-- Sharp explicit `L¹` Mellin bound for `bochnerLogReflected` on `Re(s) = 0`:
`(1 / (2π)) ∫ ‖mellin bochnerLogReflected (iτ)‖ dτ ≤ 18000`. -/
theorem bochnerLogReflected_mellin_l1_le :
    Integrable (fun τ : ℝ => mellin (fun t : ℝ => (bochnerLogReflected t : ℂ)) ((τ : ℂ) * I)) ∧
      (1 / (2 * Real.pi)) *
        ∫ τ : ℝ, ‖mellin (fun t : ℝ => (bochnerLogReflected t : ℂ)) ((τ : ℂ) * I)‖ ≤
          18000 := by
  have hK_diff1 : Differentiable ℝ SmoothExplicitFormula.bochnerKernel :=
    SmoothExplicitFormula.bochnerKernel_admissible.contDiff_two.differentiable (by norm_num)
  have hK_diff2 : Differentiable ℝ (deriv SmoothExplicitFormula.bochnerKernel) :=
    (contDiff_one_deriv_of_contDiff_two
      SmoothExplicitFormula.bochnerKernel_admissible.contDiff_two).differentiable one_ne_zero
  have hd2_le : ∀ t ∈ Icc (1 / 50 : ℝ) (49 / 50 : ℝ),
      |deriv (deriv bochnerLogReflected) t| ≤ 4200 * (1 - t) ^ (-(5 / 2 : ℝ)) := by
    intro t ht
    have h1mt_Icc : 1 - t ∈ Icc (1 / 50 : ℝ) (49 / 50 : ℝ) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
    have hd1_on : ∀ x : ℝ, x < 1 →
        deriv bochnerLogReflected x =
          -((1 - x)⁻¹ * SmoothExplicitFormula.bochnerKernel (1 - x) +
            Real.log (1 - x) * deriv SmoothExplicitFormula.bochnerKernel (1 - x)) := by
      intro x hx
      have h1mx : 0 < 1 - x := by linarith
      have hev : bochnerLogReflected =ᶠ[𝓝 x]
          (fun y => Real.log (1 - y) * SmoothExplicitFormula.bochnerKernel (1 - y)) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        unfold bochnerLogReflected; rw [ite_eq_left (mem_Iio.mp hy)]
      rw [hev.deriv_eq]
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
        (Real.hasDerivAt_log h1mx.ne').comp x hsub
      have hK : HasDerivAt (fun y : ℝ => SmoothExplicitFormula.bochnerKernel (1 - y))
          (deriv SmoothExplicitFormula.bochnerKernel (1 - x) * (-1)) x :=
        (hK_diff1.differentiableAt.hasDerivAt).comp x hsub
      rw [(hlog.fun_mul hK).deriv]
      ring
    have hd2_at :
        deriv (deriv bochnerLogReflected) t =
          -(1 - t)⁻¹ ^ 2 * SmoothExplicitFormula.bochnerKernel (1 - t) +
            2 * (1 - t)⁻¹ * deriv SmoothExplicitFormula.bochnerKernel (1 - t) +
            Real.log (1 - t) * deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - t) := by
      have hev : deriv bochnerLogReflected =ᶠ[𝓝 t]
          (fun x => -((1 - x)⁻¹ * SmoothExplicitFormula.bochnerKernel (1 - x) +
            Real.log (1 - x) * deriv SmoothExplicitFormula.bochnerKernel (1 - x))) := by
        filter_upwards [Iio_mem_nhds (by linarith [ht.2] : t < 1)] with x hx
        exact hd1_on x (mem_Iio.mp hx)
      rw [hev.deriv_eq]
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hinv : HasDerivAt (fun y : ℝ => (1 - y)⁻¹) (-(1 - t)⁻¹ ^ 2 * (-1)) t :=
        ((hasDerivAt_inv h1mt_pos.ne').comp t hsub).congr_deriv (by rw [inv_pow])
      have hK : HasDerivAt (fun y : ℝ => SmoothExplicitFormula.bochnerKernel (1 - y))
          (deriv SmoothExplicitFormula.bochnerKernel (1 - t) * (-1)) t :=
        (hK_diff1.differentiableAt.hasDerivAt).comp t hsub
      have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log h1mt_pos.ne').comp t hsub
      have hK' : HasDerivAt (fun y : ℝ => deriv SmoothExplicitFormula.bochnerKernel (1 - y))
          (deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - t) * (-1)) t :=
        (hK_diff2.differentiableAt.hasDerivAt).comp t hsub
      rw [(((hinv.fun_mul hK).fun_add (hlog.fun_mul hK')).fun_neg).deriv]
      ring
    rw [hd2_at]
    have hK0 : SmoothExplicitFormula.bochnerKernel (1 - t) ≤ 47 / 10 :=
      SmoothExplicitFormula.bochnerKernel_le (1 - t)
    have hK0_nn : 0 ≤ SmoothExplicitFormula.bochnerKernel (1 - t) :=
      SmoothExplicitFormula.bochnerKernel_nonneg (1 - t)
    have hK1 := (deriv_bochnerKernel_rpow_bounds h1mt_Icc).1
    have hK2 := (deriv_bochnerKernel_rpow_bounds h1mt_Icc).2
    have hlog := abs_log_le_four_of_mem_Icc h1mt_Icc
    have hinv_rpow : (1 - t)⁻¹ ^ 2 ≤ (1 - t) ^ (-(5 / 2 : ℝ)) := by
      have hle1 : 1 - t ≤ 1 := by linarith [ht.1]
      have h1 : (1 - t)⁻¹ ^ 2 = (1 - t) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul h1mt_pos.le]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_ge h1mt_pos hle1 (by norm_num)
    have hinv_32 : (1 - t)⁻¹ * (1 - t) ^ (-(3 / 2 : ℝ)) = (1 - t) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h1mt_pos]; norm_num
    have ht1 : |-(1 - t)⁻¹ ^ 2 * SmoothExplicitFormula.bochnerKernel (1 - t)| ≤
        (47 / 10 : ℝ) * (1 - t) ^ (-(5 / 2 : ℝ)) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hK0_nn]
      nlinarith [sq_nonneg (1 - t)⁻¹]
    have ht2 : |2 * (1 - t)⁻¹ * deriv SmoothExplicitFormula.bochnerKernel (1 - t)| ≤
        500 * (1 - t) ^ (-(5 / 2 : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (inv_nonneg.mpr h1mt_pos.le)]
      calc 2 * (1 - t)⁻¹ * |deriv SmoothExplicitFormula.bochnerKernel (1 - t)|
          ≤ 2 * (1 - t)⁻¹ * (250 * (1 - t) ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hK1 (by positivity)
        _ = 500 * ((1 - t)⁻¹ * (1 - t) ^ (-(3 / 2 : ℝ))) := by ring
        _ = 500 * (1 - t) ^ (-(5 / 2 : ℝ)) := by rw [hinv_32]
    have ht3 : |Real.log (1 - t) * deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - t)| ≤
        3600 * (1 - t) ^ (-(5 / 2 : ℝ)) := by
      rw [abs_mul]
      calc |Real.log (1 - t)| * |deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - t)|
          ≤ 4 * (900 * (1 - t) ^ (-(5 / 2 : ℝ))) :=
            mul_le_mul hlog hK2 (abs_nonneg _) (by norm_num)
        _ = 3600 * (1 - t) ^ (-(5 / 2 : ℝ)) := by ring
    have htri := abs_add_le
      (-(1 - t)⁻¹ ^ 2 * SmoothExplicitFormula.bochnerKernel (1 - t) +
        2 * (1 - t)⁻¹ * deriv SmoothExplicitFormula.bochnerKernel (1 - t))
      (Real.log (1 - t) * deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - t))
    have htri2 := abs_add_le
      (-(1 - t)⁻¹ ^ 2 * SmoothExplicitFormula.bochnerKernel (1 - t))
      (2 * (1 - t)⁻¹ * deriv SmoothExplicitFormula.bochnerKernel (1 - t))
    linarith [Real.rpow_nonneg h1mt_pos.le (-(5 / 2 : ℝ))]
  have hI₀ : ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ), |bochnerLogReflected t| / t ≤ 76 := by
    have hc_f : ContinuousOn (fun t : ℝ => |bochnerLogReflected t| / t) (Icc (1 / 50) (49 / 50)) :=
      (bochnerLogReflected_contDiff_two.continuous.abs.continuousOn).div continuousOn_id
        fun t ht => (lt_of_lt_of_le (by norm_num) ht.1).ne'
    have hc_inv : ContinuousOn (fun t : ℝ => (94 / 5 : ℝ) * t⁻¹) (Icc (1 / 50) (49 / 50)) :=
      continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => (lt_of_lt_of_le (by norm_num) ht.1).ne')
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)
      (hc_f.intervalIntegrable_of_Icc (μ := volume) (by norm_num))
      (hc_inv.intervalIntegrable_of_Icc (μ := volume) (by norm_num)) fun t ht => by
        have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr ht_pos.le)
        unfold bochnerLogReflected
        rw [ite_eq_left (by linarith [ht.2]), abs_mul,
          abs_of_nonneg (SmoothExplicitFormula.bochnerKernel_nonneg _)]
        have hlog := abs_log_le_four_of_mem_Icc (u := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have hK := SmoothExplicitFormula.bochnerKernel_le (1 - t)
        nlinarith [SmoothExplicitFormula.bochnerKernel_nonneg (1 - t), abs_nonneg (Real.log (1 - t))]
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith [integral_inv_one_fiftieth_le]
  have hI₂ : ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ), |deriv (deriv bochnerLogReflected) t| ≤ 1000000 := by
    have hc2 : Continuous (deriv (deriv bochnerLogReflected)) :=
      (contDiff_one_deriv_of_contDiff_two bochnerLogReflected_contDiff_two).continuous_deriv le_rfl
    have hc_rp : ContinuousOn (fun t : ℝ => 4200 * (1 - t) ^ (-(5 / 2 : ℝ))) (Icc (1 / 50) (49 / 50)) := by
      refine continuousOn_const.mul fun t ht => ?_
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      exact ((Real.continuousAt_rpow_const (1 - t) _ (Or.inl h1mt.ne')).comp
        (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)
      (hc2.abs.intervalIntegrable _ _) (hc_rp.intervalIntegrable_of_Icc (μ := volume) (by norm_num)) hd2_le
    rw [intervalIntegral.integral_const_mul] at hmono
    linarith [integral_sub_rpow_neg_five_halves_le]
  have hres := mellin_zero_line_l1_le_of_integrals bochnerLogReflected_contDiff_two
    (fun u hu => bochnerLogReflected_supp_lo hu) (fun u hu => bochnerLogReflected_supp_hi hu)
    (by norm_num : (0 : ℝ) ≤ 76) (by norm_num : (0 : ℝ) ≤ 1000000) (by norm_num : (0 : ℝ) < 115)
    hI₀ hI₂
  exact ⟨hres.1, hres.2.trans (by norm_num)⟩

/-! ### Part 4: Exact Primitive-Conductor Expansion & Coprimality Defect -/

/-- Character-weighted `bTriples` sum `∑_{t ∈ bTriples} W(N - p₁p₂p₃) * ψ(p₁p₂p₃)`. -/
def bTripleCharSum (W : ℕ → ℝ) (N z y r : ℕ) (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
    (W (N - t.1 * t.2.1 * t.2.2) : ℂ) * ψ ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod r)

/-- Exact `p₁ ∣ d` coprimality defect on `bTriples N z y` for squarefree `d` coprime to `N`. -/
def bTripleCopDefect (W : ℕ → ℝ) (N z y d : ℕ) : ℝ :=
  ∑ t ∈ (BuchstabSwitchingK2.bTriples N z y).filter
      (fun t => t.1 ∣ d ∧ (d / t.1) ∣ N - t.1 * t.2.1 * t.2.2),
    W (N - t.1 * t.2.1 * t.2.2) / ((t.1 : ℝ) - 1)

private lemma changeLevel_inv_eq_of_coprime {r d N : ℕ} (hr : r ∣ d)
    (hCop : Nat.Coprime N d) (ψ : DirichletCharacter ℂ r) :
    DirichletCharacter.changeLevel hr ψ (N : ZMod d)⁻¹ = ψ (N : ZMod r)⁻¹ := by
  have hCopr : Nat.Coprime N r := hCop.coprime_dvd_right hr
  have hNd : (N : ZMod d) * (N : ZMod d)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit (N : ZMod d) ((ZMod.isUnit_iff_coprime N d).mpr hCop)
  have hNr : (N : ZMod r) * (N : ZMod r)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit (N : ZMod r) ((ZMod.isUnit_iff_coprime N r).mpr hCopr)
  have hχN : DirichletCharacter.changeLevel hr ψ (N : ZMod d) = ψ (N : ZMod r) := by
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hr (Nat.isCoprime_iff_coprime.mpr hCop)
  have h1 : ψ (N : ZMod r) * DirichletCharacter.changeLevel hr ψ (N : ZMod d)⁻¹ = 1 := by
    rw [← hχN, ← map_mul, hNd, map_one]
  have h2 : ψ (N : ZMod r) * ψ (N : ZMod r)⁻¹ = 1 := by
    rw [← map_mul, hNr, map_one]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h2) (h1.trans h2.symm)

open Classical in
/-- Bijection between all Dirichlet characters mod `d` and primitive characters of conductors `r ∣ d`
for coprime arguments `N, m`. -/
lemma sum_dirichlet_eq_sum_primitive_of_coprime {d N m : ℕ} (hd : 1 ≤ d)
    (hCopN : Nat.Coprime N d) (hCopm : Nat.Coprime m d) :
    ∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * χ (m : ZMod d) =
      ∑ r ∈ d.divisors,
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ψ (N : ZMod r)⁻¹ * ψ (m : ZMod r) := by
  have : NeZero d := ⟨by lia⟩
  set S : Finset (Σ r : ℕ, DirichletCharacter ℂ r) :=
    d.divisors.sigma fun r => (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)
  have hsig : ∑ r ∈ d.divisors,
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ψ (N : ZMod r)⁻¹ * ψ (m : ZMod r) =
      ∑ p ∈ S, p.2 (N : ZMod p.1)⁻¹ * p.2 (m : ZMod p.1) :=
    Finset.sum_sigma' _ _ _
  rw [hsig]
  symm
  refine Finset.sum_bij (s := S) (t := (Finset.univ : Finset (DirichletCharacter ℂ d)))
    (fun p hp => DirichletCharacter.changeLevel
      (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1) p.2)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨r₁, ψ₁⟩ hp₁ ⟨r₂, ψ₂⟩ hp₂ heq
    have hprim₁ : ψ₁.IsPrimitive := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
    have hprim₂ : ψ₂.IsPrimitive := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
    have hr₁ : r₁ ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp₁).1
    have hr₂ : r₂ ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp₂).1
    have hr_eq : r₁ = r₂ := by
      have hc := congrArg DirichletCharacter.conductor heq
      rw [DirichletCharacter.conductor_changeLevel ψ₁ hr₁,
        DirichletCharacter.conductor_changeLevel ψ₂ hr₂, hprim₁, hprim₂] at hc
      exact hc
    subst hr_eq
    have hψ_eq : ψ₁ = ψ₂ := DirichletCharacter.changeLevel_injective hr₁ heq
    subst hψ_eq
    rfl
  · intro χ _
    refine ⟨⟨χ.conductor, χ.primitiveCharacter⟩, ?_, χ.changeLevel_primitiveCharacter⟩
    rw [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter]
    exact ⟨⟨χ.conductor_dvd_level, NeZero.ne d⟩, Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩
  · rintro ⟨r, ψ⟩ hp
    have hr : r ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).1
    have hN' := changeLevel_inv_eq_of_coprime hr hCopN ψ
    have hm' : DirichletCharacter.changeLevel hr ψ (m : ZMod d) = ψ (m : ZMod r) := by
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hr (Nat.isCoprime_iff_coprime.mpr hCopm)
    rw [hN', hm']

open Classical in
/-- Primitive-character orthogonality mod `d` with the principal `r = 1` term removed. -/
lemma sum_primitive_gt_one_of_coprime {d N m : ℕ} (hd : 1 ≤ d)
    (hCopN : Nat.Coprime N d) (hCopm : Nat.Coprime m d) :
    ∑ r ∈ d.divisors.filter (1 < ·),
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ψ (N : ZMod r)⁻¹ * ψ (m : ZMod r) =
      (if (N : ZMod d) = (m : ZMod d) then (Nat.totient d : ℂ) else 0) - 1 := by
  have : NeZero d := ⟨by lia⟩
  have h1_mem : 1 ∈ d.divisors := Nat.mem_divisors.mpr ⟨one_dvd d, by lia⟩
  have hsplit : d.divisors = insert 1 (d.divisors.filter (1 < ·)) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · intro hr
      have hr0 : r ≠ 0 := ne_zero_of_dvd_ne_zero hr.2 hr.1
      rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hr0) with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨hr, hgt⟩
    · rintro (rfl | ⟨hr, _⟩)
      · exact ⟨one_dvd d, by lia⟩
      · exact hr
  have h1_not : 1 ∉ d.divisors.filter (1 < ·) := by simp
  have hall := sum_dirichlet_eq_sum_primitive_of_coprime hd hCopN hCopm
  rw [hsplit, Finset.sum_insert h1_not] at hall
  have hterm1 :
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive),
        ψ (N : ZMod 1)⁻¹ * ψ (m : ZMod 1) = 1 := by
    have hfilt : (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (·.IsPrimitive) = {1} := by
      ext ψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        exact Subsingleton.elim ψ 1
      · rintro rfl
        exact DirichletCharacter.isPrimitive_one_level_one
    rw [hfilt, Finset.sum_singleton]
    have hN1 : (N : ZMod 1)⁻¹ = 1 := Subsingleton.elim _ _
    have hm1 : (m : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hN1, hm1, map_one, mul_one]
  rw [hterm1] at hall
  have horth : ∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * χ (m : ZMod d) =
      if (N : ZMod d) = (m : ZMod d) then (Nat.totient d : ℂ) else 0 :=
    DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
      ((ZMod.isUnit_iff_coprime N d).mpr hCopN) (m : ZMod d)
  rw [horth] at hall
  exact eq_sub_of_add_eq' hall.symm

private lemma dvd_sub_iff_zmod_eq {d N m : ℕ} (hmN : m ≤ N) :
    d ∣ N - m ↔ (N : ZMod d) = (m : ZMod d) := by
  rw [eq_comm, ZMod.natCast_eq_natCast_iff]
  exact Nat.modEq_iff_dvd' hmN |>.symm

private lemma bTriple_coprime_p2_p3 {N z y d : ℕ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ BuchstabSwitchingK2.bTriples N z y) (hd0 : d ≠ 0)
    (hd_pr : ∀ q ∈ d.primeFactors, q < y) :
    Nat.Coprime t.2.1 d ∧ Nat.Coprime t.2.2 d := by
  have ht' := Finset.mem_filter.mp ht
  have hp2_ge : y ≤ t.2.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_product.mp ht'.1).2).1).1
  have hp2_pr : t.2.1.Prime := ht'.2.2.2.1
  have hp3_pr : t.2.2.Prime := ht'.2.2.2.2.1
  have hp23 : t.2.1 ≤ t.2.2 := ht'.2.1
  constructor
  · refine hp2_pr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have hmem : t.2.1 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp2_pr, hdvd, hd0⟩
    have hlt := hd_pr t.2.1 hmem
    lia
  · refine hp3_pr.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have hmem : t.2.2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp3_pr, hdvd, hd0⟩
    have hlt := hd_pr t.2.2 hmem
    lia

open Classical in
/-- Exact primitive-character + `p₁ ∣ d` defect identity for `weightedRemBSet W N z y d`
at every `d ∈ D_xi (bSievePrimes N y) D_B`. -/
theorem weightedRemBSet_eq_primitive_sub_defect {W : ℕ → ℝ} {N z y D_B d : ℕ}
    (hd : d ∈ BuchstabSwitching.D_xi (bSievePrimes N y) D_B) :
    (BuchstabSwitchingK2.weightedRemBSet W N z y d : ℂ) =
      (1 / (Nat.totient d : ℂ)) *
        ∑ r ∈ d.divisors.filter (1 < ·),
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ψ (N : ZMod r)⁻¹ * bTripleCharSum W N z y r ψ -
      (bTripleCopDefect W N z y d : ℂ) := by
  have hd_pos : 0 < d := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime hd
  have hd_ne0 : d ≠ 0 := hd_pos.ne'
  have hd1 : 1 ≤ d := hd_pos
  have hd_sqf : Squarefree d := BuchstabSwitching.squarefree_of_mem_D_xi bSievePrimes_prime hd
  have hd_sub : d.primeFactors ⊆ bSievePrimes N y :=
    BuchstabSwitching.primeFactors_subset_of_mem_D_xi bSievePrimes_prime hd
  have hd_lt : ∀ q ∈ d.primeFactors, q < y := fun q hq =>
    Finset.mem_range.mp (Finset.mem_filter.mp (hd_sub hq)).1
  have hCopN : Nat.Coprime N d := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne
    obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hqN : q ∣ N := hq_dvd.trans (Nat.gcd_dvd_left N d)
    have hqd : q ∣ d := hq_dvd.trans (Nat.gcd_dvd_right N d)
    have hmem : q ∈ bSievePrimes N y := hd_sub (Nat.mem_primeFactors.mpr ⟨hq_pr, hqd, hd_ne0⟩)
    exact (Finset.mem_filter.mp hmem).2.2 hqN
  have hphi_pos : (Nat.totient d : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
  have hLHS : (BuchstabSwitchingK2.weightedRemBSet W N z y d : ℂ) =
      ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
        (W (N - t.1 * t.2.1 * t.2.2) : ℂ) *
          ((if d ∣ N - t.1 * t.2.1 * t.2.2 then (1 : ℂ) else 0) - 1 / (Nat.totient d : ℂ)) := by
    unfold BuchstabSwitchingK2.weightedRemBSet
    rw [BuchstabSwitchingK2.sum_bSetDivisible_eq_sum_bTriples_dvd W N z y d,
      BuchstabSwitchingK2.sum_bSet_eq_sum_bTriples W N z y,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_filter, Finset.sum_div,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  have hRHS_prim :
      (1 / (Nat.totient d : ℂ)) *
        ∑ r ∈ d.divisors.filter (1 < ·),
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ψ (N : ZMod r)⁻¹ * bTripleCharSum W N z y r ψ =
      ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
        (W (N - t.1 * t.2.1 * t.2.2) : ℂ) *
          ((1 / (Nat.totient d : ℂ)) *
            ∑ r ∈ d.divisors.filter (1 < ·),
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                ψ (N : ZMod r)⁻¹ * ψ ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod r)) := by
    set S_prim : Finset (Σ r : ℕ, DirichletCharacter ℂ r) :=
      (d.divisors.filter (1 < ·)).sigma fun r =>
        (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)
    calc (1 / (Nat.totient d : ℂ)) *
            ∑ r ∈ d.divisors.filter (1 < ·),
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                ψ (N : ZMod r)⁻¹ * bTripleCharSum W N z y r ψ
        = (1 / (Nat.totient d : ℂ)) *
            ∑ p ∈ S_prim, p.2 (N : ZMod p.1)⁻¹ * bTripleCharSum W N z y p.1 p.2 := by
          rw [Finset.sum_sigma']
      _ = ∑ p ∈ S_prim, ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
            (1 / (Nat.totient d : ℂ)) * (p.2 (N : ZMod p.1)⁻¹ *
              ((W (N - t.1 * t.2.1 * t.2.2) : ℂ) * p.2 ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod p.1))) := by
          unfold bTripleCharSum
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ t ∈ BuchstabSwitchingK2.bTriples N z y, ∑ p ∈ S_prim,
            (W (N - t.1 * t.2.1 * t.2.2) : ℂ) *
              ((1 / (Nat.totient d : ℂ)) *
                (p.2 (N : ZMod p.1)⁻¹ * p.2 ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod p.1))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p _ => by ring
      _ = ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
            (W (N - t.1 * t.2.1 * t.2.2) : ℂ) *
              ((1 / (Nat.totient d : ℂ)) *
                ∑ r ∈ d.divisors.filter (1 < ·),
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                    ψ (N : ZMod r)⁻¹ * ψ ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod r)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sigma']
  have hDef_eq : (bTripleCopDefect W N z y d : ℂ) =
      ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
        (W (N - t.1 * t.2.1 * t.2.2) : ℂ) *
          (if t.1 ∣ d ∧ (d / t.1) ∣ N - t.1 * t.2.1 * t.2.2 then
              1 / ((t.1 : ℂ) - 1)
            else 0) := by
    unfold bTripleCopDefect
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp [div_eq_mul_inv]
  rw [hLHS, hRHS_prim, hDef_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← mul_sub]
  congr 1
  set m : ℕ := t.1 * t.2.1 * t.2.2
  have ht' := Finset.mem_filter.mp ht
  have hp1_pr : t.1.Prime := ht'.2.2.1
  have hmN : m < N := ht'.2.2.2.2.2.2.2.2
  have hcop23 := bTriple_coprime_p2_p3 ht hd_ne0 hd_lt
  by_cases hp1d : t.1 ∣ d
  · set d' : ℕ := d / t.1
    have hd_fac : t.1 * d' = d := Nat.mul_div_cancel' hp1d
    have hd'_dvd : d' ∣ d := Nat.div_dvd_of_dvd hp1d
    have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd_pos hp1d) hp1_pr.pos
    have hd'_ne0 : d' ≠ 0 := hd'_pos.ne'
    have hnot_p1_d' : ¬ t.1 ∣ d' := by
      intro hdvd
      have hsq_dvd : t.1 * t.1 ∣ d := by
        rcases hdvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        rw [← hd_fac, hk]; ring
      exact hp1_pr.ne_one (Nat.isUnit_iff.mp (hd_sqf t.1 hsq_dvd))
    have hcop_p1_d' : Nat.Coprime t.1 d' := hp1_pr.coprime_iff_not_dvd.mpr hnot_p1_d'
    have hCopN_d' : Nat.Coprime N d' := hCopN.coprime_dvd_right hd'_dvd
    have hCopm_d' : Nat.Coprime m d' :=
      (hcop_p1_d'.mul_left (hcop23.1.coprime_dvd_right hd'_dvd)).mul_left
        (hcop23.2.coprime_dvd_right hd'_dvd)
    have hnot_dvd : ¬ d ∣ N - m := by
      intro hdvd
      have hp1_sub : t.1 ∣ N - m := hp1d.trans hdvd
      have hp1_m : t.1 ∣ m := dvd_mul_of_dvd_left (dvd_mul_right t.1 t.2.1) t.2.2
      have hp1_N : t.1 ∣ N := by
        have hadd : N - m + m = N := Nat.sub_add_cancel hmN.le
        rw [← hadd]
        exact dvd_add hp1_sub hp1_m
      have hgcd : t.1 ∣ Nat.gcd N d := Nat.dvd_gcd hp1_N hp1d
      rw [hCopN.gcd_eq_one] at hgcd
      exact hp1_pr.ne_one (Nat.dvd_one.mp hgcd)
    have hprim_split :
        ∑ r ∈ d.divisors.filter (1 < ·),
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ψ (N : ZMod r)⁻¹ * ψ (m : ZMod r) =
          ∑ r ∈ d'.divisors.filter (1 < ·),
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ψ (N : ZMod r)⁻¹ * ψ (m : ZMod r) := by
      rw [← Finset.sum_filter_add_sum_filter_not (d.divisors.filter (1 < ·)) (fun r => t.1 ∣ r)]
      have hzero :
          ∑ r ∈ (d.divisors.filter (1 < ·)).filter (fun r => t.1 ∣ r),
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                ψ (N : ZMod r)⁻¹ * ψ (m : ZMod r) = 0 := by
        refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun ψ _ => ?_
        have hp1_r : t.1 ∣ r := (Finset.mem_filter.mp hr).2
        have hp1_m : t.1 ∣ m := dvd_mul_of_dvd_left (dvd_mul_right t.1 t.2.1) t.2.2
        have hncop : ¬ IsCoprime (m : ℤ) (r : ℤ) := by
          intro hcop
          have hnc : Nat.Coprime m r := Nat.isCoprime_iff_coprime.mp hcop
          have h1 : t.1 ∣ 1 := hnc.gcd_eq_one ▸ Nat.dvd_gcd hp1_m hp1_r
          exact hp1_pr.ne_one (Nat.dvd_one.mp h1)
        have hψ0 : ψ (m : ZMod r) = 0 := by
          have h' := (ψ.apply_eq_zero_iff (a := (m : ℤ))).mpr hncop
          simpa using h'
        rw [hψ0, mul_zero]
      have hset : (d.divisors.filter (1 < ·)).filter (fun r => ¬ t.1 ∣ r) =
          d'.divisors.filter (1 < ·) := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨⟨hrd, _⟩, hr1⟩, hnr⟩
          have hcop_r : Nat.Coprime r t.1 := (hp1_pr.coprime_iff_not_dvd.mpr hnr).symm
          rw [← hd_fac] at hrd
          exact ⟨⟨hcop_r.dvd_of_dvd_mul_left hrd, hd'_ne0⟩, hr1⟩
        · rintro ⟨⟨hrd', _⟩, hr1⟩
          refine ⟨⟨⟨hrd'.trans hd'_dvd, hd_ne0⟩, hr1⟩, fun hp1r => hnot_p1_d' (hp1r.trans hrd')⟩
      rw [hzero, zero_add, hset]
    rw [hprim_split, sum_primitive_gt_one_of_coprime hd'_pos hCopN_d' hCopm_d']
    simp only [← dvd_sub_iff_zmod_eq hmN.le]
    have hphi_fac : (Nat.totient d : ℂ) = ((t.1 : ℂ) - 1) * (Nat.totient d' : ℂ) := by
      have hnat : Nat.totient d = (t.1 - 1) * Nat.totient d' := by
        rw [← hd_fac, Nat.totient_mul hcop_p1_d', Nat.totient_prime hp1_pr]
      have hp1_1 : 1 ≤ t.1 := hp1_pr.pos
      rw [hnat, Nat.cast_mul, Nat.cast_sub hp1_1, Nat.cast_one]
    have hp1_sub_ne : ((t.1 : ℂ) - 1) ≠ 0 := by
      have hgt : 1 < t.1 := hp1_pr.one_lt
      intro h
      have h1 : (t.1 : ℂ) = 1 := sub_eq_zero.mp h
      have h2 : t.1 = 1 := by exact_mod_cast h1
      lia
    have hphi'_ne : (Nat.totient d' : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd'_pos).ne'
    simp only [hnot_dvd, ↓reduceIte, hp1d, true_and]
    split_ifs with hdvd'
    · rw [hphi_fac]; field_simp [hp1_sub_ne, hphi'_ne]; ring
    · ring
  · have hcop1 : Nat.Coprime t.1 d := hp1_pr.coprime_iff_not_dvd.mpr hp1d
    have hCopm : Nat.Coprime m d := (hcop1.mul_left hcop23.1).mul_left hcop23.2
    rw [sum_primitive_gt_one_of_coprime hd1 hCopN hCopm]
    simp only [← dvd_sub_iff_zmod_eq hmN.le, hp1d, false_and, ↓reduceIte, sub_zero]
    split_ifs with hdvd
    · field_simp [hphi_pos]
    · ring

private lemma card_bTriples_fixed_p1_dvd {N z y p₁ d' : ℕ}
    (hp₁ : p₁.Prime) (_hd' : 0 < d') (hcop : Nat.Coprime p₁ d') :
    ((BuchstabSwitchingK2.bTriples N z y).filter
        (fun t => t.1 = p₁ ∧ d' ∣ N - t.1 * t.2.1 * t.2.2)).card ≤
      N / (p₁ * d') + 1 := by
  let T := (BuchstabSwitchingK2.bTriples N z y).filter
    (fun t => t.1 = p₁ ∧ d' ∣ N - t.1 * t.2.1 * t.2.2)
  have hcard : T.card ≤ (Finset.range (N / (p₁ * d') + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun t : ℕ × ℕ × ℕ => (t.2.1 * t.2.2) / d') ?_ ?_
    · intro t ht
      rw [Finset.mem_coe] at ht ⊢
      have ht' := Finset.mem_filter.mp ht
      have hbt := Finset.mem_filter.mp ht'.1
      have hmul_lt : p₁ * (t.2.1 * t.2.2) < N := by
        have h := hbt.2.2.2.2.2.2.2.2
        rw [ht'.2.1] at h
        linarith [show p₁ * (t.2.1 * t.2.2) = p₁ * t.2.1 * t.2.2 by ring]
      have hk_le : t.2.1 * t.2.2 ≤ N / p₁ :=
        (Nat.le_div_iff_mul_le hp₁.pos).mpr (by rw [mul_comm]; exact hmul_lt.le)
      have hdiv_le : (t.2.1 * t.2.2) / d' ≤ N / (p₁ * d') := by
        rw [← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right hk_le
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv_le)
    · intro t₁ ht₁ t₂ ht₂ hdiv_eq
      dsimp only at hdiv_eq
      rw [Finset.mem_coe] at ht₁ ht₂
      have ht₁' := Finset.mem_filter.mp ht₁
      have ht₂' := Finset.mem_filter.mp ht₂
      have hbt₁ := Finset.mem_filter.mp ht₁'.1
      have hbt₂ := Finset.mem_filter.mp ht₂'.1
      set k₁ : ℕ := t₁.2.1 * t₁.2.2
      set k₂ : ℕ := t₂.2.1 * t₂.2.2
      have h1_lt : p₁ * k₁ ≤ N := by
        have h := hbt₁.2.2.2.2.2.2.2.2
        rw [ht₁'.2.1] at h
        linarith [show p₁ * k₁ = p₁ * t₁.2.1 * t₁.2.2 by dsimp [k₁]; ring]
      have h2_lt : p₁ * k₂ ≤ N := by
        have h := hbt₂.2.2.2.2.2.2.2.2
        rw [ht₂'.2.1] at h
        linarith [show p₁ * k₂ = p₁ * t₂.2.1 * t₂.2.2 by dsimp [k₂]; ring]
      have hdvd₁ : d' ∣ N - p₁ * k₁ := by
        have h := ht₁'.2.2; rw [ht₁'.2.1] at h
        simpa [k₁, mul_assoc] using h
      have hdvd₂ : d' ∣ N - p₁ * k₂ := by
        have h := ht₂'.2.2; rw [ht₂'.2.1] at h
        simpa [k₂, mul_assoc] using h
      have hz₁ : (N : ZMod d') = ((p₁ * k₁ : ℕ) : ZMod d') := (dvd_sub_iff_zmod_eq h1_lt).mp hdvd₁
      have hz₂ : (N : ZMod d') = ((p₁ * k₂ : ℕ) : ZMod d') := (dvd_sub_iff_zmod_eq h2_lt).mp hdvd₂
      have hp1_mul : (p₁ : ZMod d') * (k₁ : ZMod d') = (p₁ : ZMod d') * (k₂ : ZMod d') := by
        have h := hz₁.symm.trans hz₂
        simpa [Nat.cast_mul] using h
      have hu : IsUnit (p₁ : ZMod d') := (ZMod.isUnit_iff_coprime p₁ d').mpr hcop
      have hkz : (k₁ : ZMod d') = (k₂ : ZMod d') := hu.mul_left_cancel hp1_mul
      have hmod : k₁ % d' = k₂ % d' := (ZMod.natCast_eq_natCast_iff' k₁ k₂ d').mp hkz
      have hk_eq : k₁ = k₂ := by
        rw [← Nat.div_add_mod k₁ d', ← Nat.div_add_mod k₂ d', hdiv_eq, hmod]
      rcases ordered_semiprime_eq_of_mul_eq hbt₁.2.2.2.1 hbt₁.2.2.2.2.1
          hbt₂.2.2.2.1 hbt₂.2.2.2.2.1 hbt₁.2.1 hbt₂.2.1 hk_eq with ⟨h2, h3⟩
      exact Prod.ext (ht₁'.2.1.trans ht₂'.2.1.symm) (Prod.ext h2 h3)
  simpa using hcard

private lemma sum_inv_pred_mul_le {z M : ℕ} (hz : 2 ≤ z) :
    ∑ m ∈ Finset.Icc z M, (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ)) ≤ 1 / ((z : ℝ) - 1) := by
  by_cases hM : M < z
  · rw [Finset.Icc_eq_empty_of_lt hM, Finset.sum_empty]
    have hz1 : (1 : ℝ) < (z : ℝ) := by exact_mod_cast (by lia : 1 < z)
    positivity
  · push Not at hM
    set k : ℕ := M + 1 - z
    have hIcc : Finset.Icc z M = (Finset.range k).image (fun i => z + i) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨hzm, hmM⟩
        exact ⟨m - z, by lia, by lia⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨by lia, by lia⟩
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h => by lia)]
    have htele : ∀ i ∈ Finset.range k,
        (1 : ℝ) / ((((z + i : ℕ) : ℝ) - 1) * ((z + i : ℕ) : ℝ)) =
          (1 : ℝ) / (((z + i : ℕ) : ℝ) - 1) - (1 : ℝ) / ((z + i : ℕ) : ℝ) := by
      intro i _
      have h1 : (((z + i : ℕ) : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ ((z + i : ℕ) : ℝ) := by exact_mod_cast (by lia : 2 ≤ z + i)
        linarith
      have h2 : ((z + i : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    rw [Finset.sum_congr rfl htele]
    have hshift : ∑ i ∈ Finset.range k,
        ((1 : ℝ) / (((z + i : ℕ) : ℝ) - 1) - (1 : ℝ) / ((z + i : ℕ) : ℝ)) =
        (1 : ℝ) / ((z : ℝ) - 1) - (1 : ℝ) / (((z + k : ℕ) : ℝ) - 1) := by
      have hfun : ∀ i : ℕ,
          (1 : ℝ) / (((z + i : ℕ) : ℝ) - 1) - (1 : ℝ) / ((z + i : ℕ) : ℝ) =
            (1 : ℝ) / (((z + i : ℕ) : ℝ) - 1) - (1 : ℝ) / (((z + (i + 1) : ℕ) : ℝ) - 1) := by
        intro i
        congr 2
        push_cast; ring
      simp_rw [hfun]
      rw [Finset.sum_range_sub' (fun i => (1 : ℝ) / (((z + i : ℕ) : ℝ) - 1)) k]
      simp
    rw [hshift]
    have htail_nn : 0 ≤ (1 : ℝ) / (((z + k : ℕ) : ℝ) - 1) := by
      have hge2 : (2 : ℝ) ≤ ((z + k : ℕ) : ℝ) := by exact_mod_cast (by lia : 2 ≤ z + k)
      have hpos : (0 : ℝ) < ((z + k : ℕ) : ℝ) - 1 := by linarith
      positivity
    linarith

/-- Explicit upper bound on the summed `p₁ ∣ d` coprimality defect over any subset
`Dset ⊆ D_xi (bSievePrimes N y) D_B` with `|lam d| ≤ 1`:
`∑ d ∈ Dset, |lam d| * |bTripleCopDefect W N z y d| ≤ W_max * (N * ((1/2) log D_B + 1) + D_B) / (z - 1)`. -/
theorem sum_bTripleCopDefect_le {W : ℕ → ℝ} {W_max : ℝ} {N z y D_B : ℕ}
    (hEven : Even N) (hz : 2 ≤ z) (hDB : 1 ≤ D_B)
    (_hW_nn : ∀ n, 0 ≤ W n) (hW_ub : ∀ n, W n ≤ W_max) (hW_max_nn : 0 ≤ W_max)
    (Dset : Finset ℕ) (hDset : Dset ⊆ BuchstabSwitching.D_xi (bSievePrimes N y) D_B) :
    ∑ d ∈ Dset, bTripleCopDefect W N z y d ≤
      W_max * ((N : ℝ) * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) / ((z : ℝ) - 1) := by
  have hsingle : ∀ d ∈ Dset,
      bTripleCopDefect W N z y d ≤
        ∑ p₁ ∈ d.primeFactors.filter (z ≤ ·),
          (W_max / ((p₁ : ℝ) - 1)) * ((N : ℝ) / (d : ℝ) + 1) := by
    intro d hd
    have hd_mem := hDset hd
    have hd_pos : 0 < d := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime hd_mem
    have hd_sqf : Squarefree d := BuchstabSwitching.squarefree_of_mem_D_xi bSievePrimes_prime hd_mem
    unfold bTripleCopDefect
    let S := (BuchstabSwitchingK2.bTriples N z y).filter
      (fun t => t.1 ∣ d ∧ (d / t.1) ∣ N - t.1 * t.2.1 * t.2.2)
    have hfiber : ∑ t ∈ S, W (N - t.1 * t.2.1 * t.2.2) / ((t.1 : ℝ) - 1) =
        ∑ p₁ ∈ d.primeFactors.filter (z ≤ ·),
          ∑ t ∈ S.filter (fun t => t.1 = p₁), W (N - t.1 * t.2.1 * t.2.2) / ((t.1 : ℝ) - 1) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun t ht => ?_) _
      have ht' := Finset.mem_filter.mp ht
      have hbt := Finset.mem_filter.mp ht'.1
      have hp1_ge : z ≤ t.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hbt.1).1).1
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hbt.2.2.1, ht'.2.1, hd_pos.ne'⟩, hp1_ge⟩
    rw [hfiber]
    refine Finset.sum_le_sum fun p₁ hp₁ => ?_
    have hp₁' := Finset.mem_filter.mp hp₁
    have hp₁_pr : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁'.1
    have hp₁_dvd : p₁ ∣ d := Nat.dvd_of_mem_primeFactors hp₁'.1
    have hd'_pos : 0 < d / p₁ := Nat.div_pos (Nat.le_of_dvd hd_pos hp₁_dvd) hp₁_pr.pos
    have hcop : Nat.Coprime p₁ (d / p₁) := by
      refine hp₁_pr.coprime_iff_not_dvd.mpr fun h => ?_
      rcases h with ⟨k, hk⟩
      have hsq_dvd : p₁ * p₁ ∣ d := ⟨k, by rw [← Nat.mul_div_cancel' hp₁_dvd, hk]; ring⟩
      exact hp₁_pr.ne_one (Nat.isUnit_iff.mp (hd_sqf p₁ hsq_dvd))
    have hsub_fib : S.filter (fun t => t.1 = p₁) ⊆
        (BuchstabSwitchingK2.bTriples N z y).filter
          (fun t => t.1 = p₁ ∧ (d / p₁) ∣ N - t.1 * t.2.1 * t.2.2) := by
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      have htS := Finset.mem_filter.mp ht'.1
      exact Finset.mem_filter.mpr ⟨htS.1, ht'.2, ht'.2 ▸ htS.2.2⟩
    have hcard_le : (S.filter (fun t => t.1 = p₁)).card ≤ N / d + 1 := by
      have h1 := (Finset.card_le_card hsub_fib).trans
        (card_bTriples_fixed_p1_dvd (N := N) (z := z) (y := y) hp₁_pr hd'_pos hcop)
      rwa [Nat.mul_div_cancel' hp₁_dvd] at h1
    have hp1_sub_pos : (0 : ℝ) < (p₁ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁_pr.two_le
      linarith
    calc ∑ t ∈ S.filter (fun t => t.1 = p₁), W (N - t.1 * t.2.1 * t.2.2) / ((t.1 : ℝ) - 1)
        ≤ ∑ _t ∈ S.filter (fun t => t.1 = p₁), W_max / ((p₁ : ℝ) - 1) := by
          refine Finset.sum_le_sum fun t ht => ?_
          rw [(Finset.mem_filter.mp ht).2]
          exact div_le_div_of_nonneg_right (hW_ub _) hp1_sub_pos.le
      _ = (W_max / ((p₁ : ℝ) - 1)) * ((S.filter (fun t => t.1 = p₁)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ (W_max / ((p₁ : ℝ) - 1)) * ((N : ℝ) / (d : ℝ) + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hW_max_nn hp1_sub_pos.le)
          have h1 : ((S.filter (fun t => t.1 = p₁)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
            exact_mod_cast hcard_le
          have h2 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
          linarith
  have hswap :
      ∑ d ∈ Dset, ∑ p₁ ∈ d.primeFactors.filter (z ≤ ·),
          (W_max / ((p₁ : ℝ) - 1)) * ((N : ℝ) / (d : ℝ) + 1) ≤
        ∑ p₁ ∈ Finset.Icc z D_B,
          (W_max / ((p₁ : ℝ) - 1)) *
            ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter Odd,
              ((N : ℝ) / (((p₁ * d' : ℕ) : ℝ)) + 1) := by
    have hle_Icc : ∀ d ∈ Dset,
        ∑ p₁ ∈ d.primeFactors.filter (z ≤ ·), (W_max / ((p₁ : ℝ) - 1)) * ((N : ℝ) / (d : ℝ) + 1) =
        ∑ p₁ ∈ Finset.Icc z D_B,
          if p₁ ∈ d.primeFactors then (W_max / ((p₁ : ℝ) - 1)) * ((N : ℝ) / (d : ℝ) + 1) else 0 := by
      intro d hd
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p₁
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hp1, hzle⟩
        have hd_le : d ≤ D_B := (BuchstabSwitching.mem_D_xi_iff _ _ _).mp (hDset hd) |>.2
        have hd_pos : 0 < d := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime (hDset hd)
        exact ⟨⟨hzle, (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hp1)).trans hd_le⟩, hp1⟩
      · rintro ⟨⟨hzle, _⟩, hp1⟩
        exact ⟨hp1, hzle⟩
    rw [Finset.sum_congr rfl hle_Icc, Finset.sum_comm]
    refine Finset.sum_le_sum fun p₁ hp₁ => ?_
    rw [← Finset.sum_filter]
    have hp₁_pos : 0 < p₁ := by have := (Finset.mem_Icc.mp hp₁).1; lia
    have hp₁_sub_nn : 0 ≤ (p₁ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hp₁).1.trans' hz)
      linarith
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hW_max_nn hp₁_sub_nn)
    let Dp := Dset.filter (fun d => p₁ ∈ d.primeFactors)
    have himg_eq : ∑ d ∈ Dp, ((N : ℝ) / (d : ℝ) + 1) =
        ∑ d' ∈ Dp.image (fun d => d / p₁), ((N : ℝ) / (((p₁ * d' : ℕ) : ℝ)) + 1) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hp1_dvd : p₁ ∣ d := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hd).2
        rw [Nat.mul_div_cancel' hp1_dvd]
      · intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        have hp1_1 : p₁ ∣ d₁ := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hd₁).2
        have hp1_2 : p₁ ∣ d₂ := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hd₂).2
        rw [← Nat.mul_div_cancel' hp1_1, ← Nat.mul_div_cancel' hp1_2, heq]
    have himg_sub : Dp.image (fun d => d / p₁) ⊆ (Finset.Icc 1 (D_B / p₁)).filter Odd := by
      intro d' hd'
      rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
      have hd' := Finset.mem_filter.mp hd
      have hd_mem := hDset hd'.1
      have hd_le : d ≤ D_B := (BuchstabSwitching.mem_D_xi_iff _ _ _).mp hd_mem |>.2
      have hd_pos : 0 < d := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime hd_mem
      have hp1_dvd : p₁ ∣ d := Nat.dvd_of_mem_primeFactors hd'.2
      have hd_odd : Odd d := by
        refine Nat.odd_iff.mpr ?_
        by_contra hne
        have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by lia)
        have h2mem := BuchstabSwitching.primeFactors_subset_of_mem_D_xi bSievePrimes_prime hd_mem
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hd_pos.ne'⟩)
        have h2gt := bSievePrimes_gt_two hEven 2 h2mem
        lia
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hd_pos hp1_dvd) hp₁_pos, Nat.div_le_div_right hd_le⟩,
        hd_odd.of_dvd_nat (Nat.div_dvd_of_dvd hp1_dvd)⟩
    rw [himg_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
  have hinner : ∀ p₁ ∈ Finset.Icc z D_B,
      (W_max / ((p₁ : ℝ) - 1)) *
          ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter Odd,
            ((N : ℝ) / (((p₁ * d' : ℕ) : ℝ)) + 1) ≤
        W_max * ((N : ℝ) * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) *
          ((1 : ℝ) / (((p₁ : ℝ) - 1) * (p₁ : ℝ))) := by
    intro p₁ hp₁
    have hp₁_ge : 2 ≤ p₁ := hz.trans (Finset.mem_Icc.mp hp₁).1
    have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by lia : 0 < p₁)
    have hp₁_sub_pos : (0 : ℝ) < (p₁ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁_ge
      linarith
    have hsplit : ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter Odd,
          ((N : ℝ) / (((p₁ * d' : ℕ) : ℝ)) + 1) =
        ((N : ℝ) / (p₁ : ℝ)) * (∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter Odd, (1 : ℝ) / (d' : ℝ)) +
          (((Finset.Icc 1 (D_B / p₁)).filter Odd).card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [Nat.cast_mul]; ring
    have hharm : ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter Odd, (1 : ℝ) / (d' : ℝ) ≤
        (1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1 := by
      have hsub : (Finset.Icc 1 (D_B / p₁)).filter Odd ⊆ (Finset.Icc 1 D_B).filter Odd :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.div_le_self D_B p₁))
      have h1 : ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter Odd, (1 : ℝ) / (d' : ℝ) ≤
          BuchstabSwitching.oddHarmonicSum (D_B : ℝ) := by
        unfold BuchstabSwitching.oddHarmonicSum
        rw [Nat.floor_natCast]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      exact h1.trans (BuchstabSwitching.oddHarmonicSum_le_half_log_add_one (D_B : ℝ)
        (by exact_mod_cast hDB))
    have hcard : (((Finset.Icc 1 (D_B / p₁)).filter Odd).card : ℝ) ≤ (D_B : ℝ) / (p₁ : ℝ) := by
      have h1 : ((Finset.Icc 1 (D_B / p₁)).filter Odd).card ≤ D_B / p₁ := by
        calc ((Finset.Icc 1 (D_B / p₁)).filter Odd).card
            ≤ (Finset.Icc 1 (D_B / p₁)).card := Finset.card_filter_le _ _
          _ = D_B / p₁ := by simp
      exact (by exact_mod_cast h1 : _ ≤ ((D_B / p₁ : ℕ) : ℝ)).trans Nat.cast_div_le
    rw [hsplit]
    have hbr : ((N : ℝ) / (p₁ : ℝ)) *
          (∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter Odd, (1 : ℝ) / (d' : ℝ)) +
          (((Finset.Icc 1 (D_B / p₁)).filter Odd).card : ℝ) ≤
        ((N : ℝ) * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) / (p₁ : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hharm (div_nonneg (Nat.cast_nonneg N) hp₁_pos.le)
      linarith [show ((N : ℝ) / (p₁ : ℝ)) * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) +
          (D_B : ℝ) / (p₁ : ℝ) =
        ((N : ℝ) * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) / (p₁ : ℝ) by ring]
    calc (W_max / ((p₁ : ℝ) - 1)) *
            (((N : ℝ) / (p₁ : ℝ)) *
              (∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter Odd, (1 : ℝ) / (d' : ℝ)) +
              (((Finset.Icc 1 (D_B / p₁)).filter Odd).card : ℝ))
        ≤ (W_max / ((p₁ : ℝ) - 1)) *
            (((N : ℝ) * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) / (p₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hbr (div_nonneg hW_max_nn hp₁_sub_pos.le)
      _ = W_max * ((N : ℝ) * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) *
            ((1 : ℝ) / (((p₁ : ℝ) - 1) * (p₁ : ℝ))) := by
          field_simp [hp₁_pos.ne', hp₁_sub_pos.ne']
  have hcoef_nn : 0 ≤ W_max * ((N : ℝ) * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (D_B : ℝ) := Real.log_nonneg (by exact_mod_cast hDB)
    positivity
  calc ∑ d ∈ Dset, bTripleCopDefect W N z y d
      ≤ ∑ d ∈ Dset, ∑ p₁ ∈ d.primeFactors.filter (z ≤ ·),
          (W_max / ((p₁ : ℝ) - 1)) * ((N : ℝ) / (d : ℝ) + 1) :=
        Finset.sum_le_sum hsingle
    _ ≤ ∑ p₁ ∈ Finset.Icc z D_B,
          (W_max / ((p₁ : ℝ) - 1)) *
            ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter Odd,
              ((N : ℝ) / (((p₁ * d' : ℕ) : ℝ)) + 1) := hswap
    _ ≤ ∑ p₁ ∈ Finset.Icc z D_B,
          W_max * ((N : ℝ) * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) *
            ((1 : ℝ) / (((p₁ : ℝ) - 1) * (p₁ : ℝ))) := Finset.sum_le_sum hinner
    _ = W_max * ((N : ℝ) * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) *
          ∑ p₁ ∈ Finset.Icc z D_B, (1 : ℝ) / (((p₁ : ℝ) - 1) * (p₁ : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ W_max * ((N : ℝ) * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) *
          (1 / ((z : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (sum_inv_pred_mul_le hz) hcoef_nn
    _ = W_max * ((N : ℝ) * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) /
          ((z : ℝ) - 1) := by ring

/-! ### Part 5: Low-Conductor GRH Bound (`1 < r ≤ R₀`) via Cesàro Double-Integration & Symmetry -/

/-- Sharp prime character sum `ϑ(x, ψ) = ∑_{p ≤ x} (log p) * ψ(p)`. -/
def thetaCharSharp (x : ℝ) {r : ℕ} (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime,
    (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r)

/-- Cesàro-1 weighted prime character sum `T₁(x, ψ) = ∑_{p ≤ x} (log p) * ψ(p) * (x - p)`. -/
def cesaroTheta1Char (x : ℝ) {r : ℕ} (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime,
    (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((x - (p : ℝ) : ℝ) : ℂ)

lemma cesaroTheta1Char_eq_mul_smoothed {x : ℝ} (hx : 0 < x) {r : ℕ}
    (ψ : DirichletCharacter ℂ r) :
    cesaroTheta1Char x ψ =
      (x : ℂ) * CitedPremises.smoothedThetaChar SmoothExplicitFormula.cesaroKernel x ψ := by
  unfold cesaroTheta1Char CitedPremises.smoothedThetaChar
  rw [Finset.mul_sum]
  have hfilt : (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime =
      (Finset.range (Nat.floor x + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hle⟩, hpr⟩; exact ⟨Nat.lt_succ_of_le hle, hpr⟩
    · rintro ⟨hlt, hpr⟩; exact ⟨⟨hpr.pos, Nat.lt_succ_iff.mp hlt⟩, hpr⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_le : (p : ℝ) ≤ x :=
    (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1) :
      (p : ℝ) ≤ (Nat.floor x : ℝ)).trans (Nat.floor_le hx.le)
  have hces : SmoothExplicitFormula.cesaroKernel ((p : ℝ) / x) = 1 - (p : ℝ) / x := by
    unfold SmoothExplicitFormula.cesaroKernel
    have hle1 : (p : ℝ) / x ≤ 1 := (div_le_one hx).mpr hp_le
    exact ite_eq_left ⟨div_nonneg (Nat.cast_nonneg p) hx.le, hle1⟩
  rw [hces]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  push_cast
  field_simp [hxC]

/-- GRH bound on the Cesàro-1 prime character sum `T₁(x, ψ)` directly from
`cesaroKernel_primitiveSmoothEF`: `‖T₁(x, ψ)‖ ≤ (32 * log r + 323) * x^(3/2)`. -/
theorem norm_cesaroTheta1Char_le_of_grh (hGRH : CitedPremises.UpstreamGRHPremise)
    {x : ℝ} (hx : (10 : ℝ) ^ (20 : ℕ) ≤ x) {r : ℕ} [NeZero r]
    (ψ : DirichletCharacter ℂ r) (hprim : ψ.IsPrimitive) (hψ_ne1 : ψ ≠ 1)
    (hr_le : (r : ℝ) ≤ Real.sqrt x) :
    ‖cesaroTheta1Char x ψ‖ ≤ (32 * Real.log (r : ℝ) + 323) * x ^ (3 / 2 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  rw [cesaroTheta1Char_eq_mul_smoothed hx_pos ψ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hx_pos.le]
  have hprimLine : CitedPremises.PrimitiveDirichletLZerosOnLine :=
    CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine.mp hGRH
  have hbd := SmoothExplicitFormula.cesaroKernel_primitiveSmoothEF hprimLine x hx r ψ
    hprim hψ_ne1 hr_le
  have hx32 : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx_pos.le (by norm_num)]
    norm_num
  calc x * ‖CitedPremises.smoothedThetaChar SmoothExplicitFormula.cesaroKernel x ψ‖
      ≤ x * ((32 * Real.log (r : ℝ) + 323) * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hbd hx_pos.le
    _ = (32 * Real.log (r : ℝ) + 323) * (x * Real.sqrt x) := by ring
    _ = (32 * Real.log (r : ℝ) + 323) * x ^ (3 / 2 : ℝ) := by rw [hx32]

/-- Unsmoothed sharp prime character sum bound under GRH:
`‖∑_{p ≤ x} (log p) * ψ(p)‖ ≤ (96 * log r + 1060) * x^(3/4)` for `x ≥ 10^20`, `r ≤ √x`. -/
theorem norm_thetaCharSharp_le_of_grh (hGRH : CitedPremises.UpstreamGRHPremise)
    {x : ℝ} (hx : (10 : ℝ) ^ (20 : ℕ) ≤ x) {r : ℕ} [NeZero r]
    (ψ : DirichletCharacter ℂ r) (hprim : ψ.IsPrimitive) (hψ_ne1 : ψ ≠ 1)
    (hr_le : (r : ℝ) ≤ Real.sqrt x) :
    ‖thetaCharSharp x ψ‖ ≤ (96 * Real.log (r : ℝ) + 1060) * x ^ (3 / 4 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  set h : ℝ := x ^ (3 / 4 : ℝ)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos hx_pos _
  have hh_le : h ≤ (1 / 4 : ℝ) * x := by
    refine rpow_le_of_pow_le_local (n := 4) hh_pos.le (by positivity) (by norm_num) ?_
    have hl : h ^ (4 : ℕ) = x ^ (3 : ℕ) := by
      dsimp [h]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hl, mul_pow]
    have hx3 : 0 ≤ x ^ (3 : ℕ) := pow_nonneg hx_pos.le 3
    have h256 : (256 : ℝ) ≤ x := by linarith [show (256 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ) by norm_num]
    calc x ^ (3 : ℕ) = (1 / 4 : ℝ) ^ (4 : ℕ) * (256 * x ^ (3 : ℕ)) := by norm_num; ring
      _ ≤ (1 / 4 : ℝ) ^ (4 : ℕ) * (x * x ^ (3 : ℕ)) := by nlinarith
      _ = (1 / 4 : ℝ) ^ (4 : ℕ) * x ^ (4 : ℕ) := by ring
  have hxh_ge : (10 : ℝ) ^ (20 : ℕ) ≤ x + h := by linarith
  have hr_xh : (r : ℝ) ≤ Real.sqrt (x + h) := hr_le.trans (Real.sqrt_le_sqrt (by linarith))
  have hxh_le : x + h ≤ (5 / 4 : ℝ) * x := by linarith
  have hxh_32 : (x + h) ^ (3 / 2 : ℝ) ≤ 2 * x ^ (3 / 2 : ℝ) := by
    refine rpow_le_of_pow_le_local (n := 2) (Real.rpow_nonneg (by linarith) _) (by positivity)
      (by norm_num) ?_
    have hl : ((x + h) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (x + h) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hr2 : (2 * x ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = 4 * x ^ (3 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hl, hr2]
    have hpow : (x + h) ^ (3 : ℕ) ≤ ((5 / 4 : ℝ) * x) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by linarith) hxh_le 3
    have h54 : ((5 / 4 : ℝ) * x) ^ (3 : ℕ) ≤ 4 * x ^ (3 : ℕ) := by
      rw [mul_pow]; nlinarith [pow_nonneg hx_pos.le 3]
    linarith
  have hxh_34 : (x + h) ^ (3 / 4 : ℝ) ≤ (5 / 4 : ℝ) * h := by
    have hle1 : (x + h) ^ (3 / 4 : ℝ) ≤ ((5 / 4 : ℝ) * x) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hxh_le (by norm_num)
    rw [Real.mul_rpow (by norm_num) hx_pos.le] at hle1
    have h54 : (5 / 4 : ℝ) ^ (3 / 4 : ℝ) ≤ 5 / 4 := by
      calc (5 / 4 : ℝ) ^ (3 / 4 : ℝ) ≤ (5 / 4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 5 / 4 := Real.rpow_one _
    exact hle1.trans (mul_le_mul_of_nonneg_right h54 hh_pos.le)
  -- Exact identity: cesaroTheta1Char (x + h) ψ - cesaroTheta1Char x ψ = h * thetaCharSharp x ψ + tail
  let A := (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime
  let B := (Finset.Icc 1 (Nat.floor (x + h))).filter Nat.Prime
  have hAB : A ⊆ B := Finset.filter_subset_filter _
    (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
  have hdiff_id : cesaroTheta1Char (x + h) ψ - cesaroTheta1Char x ψ =
      (h : ℂ) * thetaCharSharp x ψ +
        ∑ p ∈ B \ A, (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((x + h - (p : ℝ) : ℝ) : ℂ) := by
    unfold cesaroTheta1Char thetaCharSharp
    change (∑ p ∈ B, (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((x + h - (p : ℝ) : ℝ) : ℂ)) -
        (∑ p ∈ A, (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((x - (p : ℝ) : ℝ) : ℂ)) = _
    rw [← Finset.sum_sdiff hAB]
    have hA_sub :
        (∑ p ∈ A, (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((x + h - (p : ℝ) : ℝ) : ℂ)) -
        (∑ p ∈ A, (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((x - (p : ℝ) : ℝ) : ℂ)) =
        (h : ℂ) * ∑ p ∈ A, (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring
    linear_combination hA_sub
  -- Bound the tail sum over B \ A using Chebyshev.theta
  have htail_le : ‖∑ p ∈ B \ A, (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) *
        ((x + h - (p : ℝ) : ℝ) : ℂ)‖ ≤ h * (Chebyshev.theta (x + h) - Chebyshev.theta x) := by
    have htheta_eq : ∀ y : ℝ, 0 ≤ y →
        Chebyshev.theta y = ∑ p ∈ (Finset.Icc 1 (Nat.floor y)).filter Nat.Prime, Real.log (p : ℝ) := by
      intro y _
      unfold Chebyshev.theta
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      exact ⟨fun ⟨⟨h0, hle⟩, hpr⟩ => ⟨⟨hpr.pos, hle⟩, hpr⟩,
        fun ⟨⟨_, hle⟩, hpr⟩ => ⟨⟨hpr.pos, hle⟩, hpr⟩⟩
    have htheta_diff : Chebyshev.theta (x + h) - Chebyshev.theta x =
        ∑ p ∈ B \ A, Real.log (p : ℝ) := by
      rw [htheta_eq (x + h) (by linarith), htheta_eq x hx_pos.le]
      change (∑ p ∈ B, Real.log (p : ℝ)) - ∑ p ∈ A, Real.log (p : ℝ) = _
      rw [← Finset.sum_sdiff hAB]; ring
    rw [htheta_diff, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rcases Finset.mem_sdiff.mp hp with ⟨hpB, hpA⟩
    have hp_pr : p.Prime := (Finset.mem_filter.mp hpB).2
    have hp_log_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    have hp_le : (p : ℝ) ≤ x + h :=
      (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpB).1).2 :
        (p : ℝ) ≤ (Nat.floor (x + h) : ℝ)).trans (Nat.floor_le (by linarith))
    have hp_gt : x < (p : ℝ) := by
      by_contra hle
      push Not at hle
      exact hpA (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.pos, Nat.le_floor hle⟩, hp_pr⟩)
    have hdiff_nn : 0 ≤ x + h - (p : ℝ) := by linarith
    have hdiff_le : x + h - (p : ℝ) ≤ h := by linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hp_log_nn, Real.norm_of_nonneg hdiff_nn]
    calc Real.log (p : ℝ) * ‖ψ (p : ZMod r)‖ * (x + h - (p : ℝ))
        ≤ Real.log (p : ℝ) * 1 * h := by
          have h1 : Real.log (p : ℝ) * ‖ψ (p : ZMod r)‖ ≤ Real.log (p : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (ψ.norm_le_one _) hp_log_nn
          exact mul_le_mul h1 hdiff_le hdiff_nn (by positivity)
      _ = h * Real.log (p : ℝ) := by ring
  have htheta_x := abs_le.mp (SmoothExplicitFormula.abs_chebyshev_theta_sub_le_of_grh hGRH hx)
  have htheta_xh := abs_le.mp (SmoothExplicitFormula.abs_chebyshev_theta_sub_le_of_grh hGRH hxh_ge)
  have htheta_sub_le : Chebyshev.theta (x + h) - Chebyshev.theta x ≤ 91 * h := by
    linarith [htheta_x.1, htheta_xh.2, hxh_34]
  have hT_x := norm_cesaroTheta1Char_le_of_grh hGRH hx ψ hprim hψ_ne1 hr_le
  have hT_xh := norm_cesaroTheta1Char_le_of_grh hGRH hxh_ge ψ hprim hψ_ne1 hr_xh
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ r))
  have hC_nn : 0 ≤ 32 * Real.log (r : ℝ) + 323 := by linarith
  have hmul_eq : (h : ℂ) * thetaCharSharp x ψ =
      cesaroTheta1Char (x + h) ψ - cesaroTheta1Char x ψ -
        ∑ p ∈ B \ A, (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((x + h - (p : ℝ) : ℝ) : ℂ) := by
    linear_combination -hdiff_id
  have hnorm_h : h * ‖thetaCharSharp x ψ‖ ≤
      3 * (32 * Real.log (r : ℝ) + 323) * x ^ (3 / 2 : ℝ) + 91 * h * h := by
    have h1 : h * ‖thetaCharSharp x ψ‖ = ‖(h : ℂ) * thetaCharSharp x ψ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
    rw [h1, hmul_eq]
    have htri1 := norm_sub_le (cesaroTheta1Char (x + h) ψ - cesaroTheta1Char x ψ)
      (∑ p ∈ B \ A, (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((x + h - (p : ℝ) : ℝ) : ℂ))
    have htri2 := norm_sub_le (cesaroTheta1Char (x + h) ψ) (cesaroTheta1Char x ψ)
    have hT_xh' : ‖cesaroTheta1Char (x + h) ψ‖ ≤
        2 * (32 * Real.log (r : ℝ) + 323) * x ^ (3 / 2 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hxh_32 hC_nn
      linarith
    have htail' : h * (Chebyshev.theta (x + h) - Chebyshev.theta x) ≤ 91 * h * h := by
      nlinarith
    linarith
  have hx32_eq : x ^ (3 / 2 : ℝ) = h * h := by
    dsimp [h]
    rw [← Real.rpow_add hx_pos]
    norm_num
  rw [hx32_eq] at hnorm_h
  have hfinal : h * ‖thetaCharSharp x ψ‖ ≤ h * ((96 * Real.log (r : ℝ) + 1060) * h) := by
    linarith
  exact le_of_mul_le_mul_left hfinal hh_pos

/-- Exact 8-line Taylor identity for `C²` functions vanishing on `[49/50, ∞)`:
`h(p / X) = ∫_p^X ((t - p) / X²) * h''(t / X) dt` for all `0 < p < X`. -/
lemma taylor_c2_eq_integral {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hh_hi : ∀ u, 49 / 50 ≤ u → h u = 0) {X p : ℝ} (hX : 0 < X) :
    h (p / X) = ∫ t in p..X, ((t - p) / X ^ 2) * deriv (deriv h) (t / X) := by
  have hh_diff1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hh_diff2 : Differentiable ℝ (deriv h) :=
    (contDiff_one_deriv_of_contDiff_two hh).differentiable one_ne_zero
  have hh2_cont : Continuous (deriv (deriv h)) :=
    (contDiff_one_deriv_of_contDiff_two hh).continuous_deriv le_rfl
  let F : ℝ → ℝ := fun t => ((t - p) / X) * deriv h (t / X) - h (t / X)
  have hd : ∀ t ∈ Set.uIcc p X,
      HasDerivAt F (((t - p) / X ^ 2) * deriv (deriv h) (t / X)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => (s - p) / X) (1 / X) t := by
      simpa using ((hasDerivAt_id t).sub_const p).div_const X
    have hdiv : HasDerivAt (fun s : ℝ => s / X) (1 / X) t := by
      simpa using (hasDerivAt_id t).div_const X
    have hdh : HasDerivAt (fun s : ℝ => deriv h (s / X)) (deriv (deriv h) (t / X) * (1 / X)) t :=
      (hh_diff2.differentiableAt.hasDerivAt).comp t hdiv
    have hh_c : HasDerivAt (fun s : ℝ => h (s / X)) (deriv h (t / X) * (1 / X)) t :=
      (hh_diff1.differentiableAt.hasDerivAt).comp t hdiv
    exact ((hlin.fun_mul hdh).fun_sub hh_c).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun t => ((t - p) / X ^ 2) * deriv (deriv h) (t / X)) volume p X := by
    have hc : Continuous (fun t : ℝ => ((t - p) / X ^ 2) * deriv (deriv h) (t / X)) :=
      ((continuous_id.sub continuous_const).div_const _).mul
        (hh2_cont.comp (continuous_id.div_const _))
    exact hc.intervalIntegrable p X
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have h1 : h 1 = 0 := hh_hi 1 (by norm_num)
  have hd1 : deriv h 1 = 0 := by
    have hev : h =ᶠ[𝓝 (1 : ℝ)] 0 := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (49 / 50 : ℝ) < 1)] with u hu
      exact hh_hi u (mem_Ioi.mp hu).le
    simpa using hev.deriv_eq
  dsimp only [F]
  rw [div_self hX.ne', h1, hd1]
  ring

private lemma continuous_finset_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun t => ∑ i ∈ s, f i t) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert has]
    exact h1.add h2

private lemma intervalIntegral_finset_sum_cont {ι : Type*} (s : Finset ι) (a b : ℝ)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    have hx : Continuous (f x) := hf x (Finset.mem_insert_self x s)
    have hs : Continuous (fun t => ∑ i ∈ s, f i t) :=
      continuous_finset_sum_local s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hxs]
    rw [intervalIntegral.integral_add (hx.intervalIntegrable a b) (hs.intervalIntegrable a b),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Smooth `C²` prime character sum bound on `(A, X]` via Cesàro-1 double integration (zero
unsmoothing loss on the interior term, sharp `L¹` second-derivative constant `I₂`, and only one
boundary evaluation at `A`). -/
theorem norm_smooth_prime_char_sum_Ioc_le
    {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (hh_hi : ∀ u, 49 / 50 ≤ u → h u = 0)
    {I₂ B_T : ℝ} (hBT_nn : 0 ≤ B_T)
    (hI₂ : ∫ u in (0 : ℝ)..1, |deriv (deriv h) u| ≤ I₂)
    {r A : ℕ} (ψ : DirichletCharacter ℂ r) {X : ℝ} (hA_pos : 1 ≤ A) (hAX : (A : ℝ) ≤ X)
    (hT : ∀ t ∈ Icc (A : ℝ) X, ‖cesaroTheta1Char t ψ‖ ≤ B_T) :
    ‖(∑ p ∈ (Finset.Ioc A (Nat.floor X)).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * (h ((p : ℝ) / X) : ℂ)) +
      (h ((A : ℝ) / X) : ℂ) * thetaCharSharp (A : ℝ) ψ‖ ≤
      2 * I₂ * B_T / X := by
  have hX_pos : 0 < X := lt_of_lt_of_le (by exact_mod_cast (by lia : 0 < A)) hAX
  have hh2_cont : Continuous (deriv (deriv h)) :=
    (contDiff_one_deriv_of_contDiff_two hh).continuous_deriv le_rfl
  set M : ℕ := Nat.floor X
  have hAM : A ≤ M := Nat.le_floor hAX
  let P_hi := (Finset.Ioc A M).filter Nat.Prime
  have hfloorA : Nat.floor (A : ℝ) = A := Nat.floor_natCast A
  have hcont_t : ∀ p : ℕ, Continuous (fun t : ℝ =>
      (((t - (p : ℝ)) / X ^ 2) * deriv (deriv h) (t / X) : ℝ)) := fun p =>
    ((continuous_id.sub continuous_const).div_const _).mul
      (hh2_cont.comp (continuous_id.div_const _))
  have hsplit_int : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (a : ℕ), a ≤ M → ∀ f : ℝ → E, Continuous f →
      ∫ t in (a : ℝ)..X, f t =
        (∑ k ∈ Finset.Ico a M, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t) +
          ∫ t in (M : ℝ)..X, f t := by
    intro E _ _ a ha f hf
    have hpart : ∀ n : ℕ, a ≤ n →
        ∫ t in (a : ℝ)..(n : ℝ), f t =
          ∑ k ∈ Finset.Ico a n, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t := by
      intro n
      induction n with
      | zero =>
        intro h0; have ha0 : a = 0 := by lia
        subst ha0; simp
      | succ n ih =>
        intro han
        rcases eq_or_lt_of_le han with rfl | hlt
        · simp
        · have han' : a ≤ n := Nat.lt_succ_iff.mp hlt
          rw [Finset.sum_Ico_succ_top han', ← ih han']
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
    rw [← hpart M ha]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  have hterm_eq : ∀ q : ℕ, A ≤ q → q ≤ M →
      (h ((q : ℝ) / X) : ℂ) =
        (∑ k ∈ Finset.Ico q M, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          ((((t - (q : ℝ)) / X ^ 2) * deriv (deriv h) (t / X) : ℝ) : ℂ)) +
        ∫ t in (M : ℝ)..X,
          ((((t - (q : ℝ)) / X ^ 2) * deriv (deriv h) (t / X) : ℝ) : ℂ) := by
    intro q _ hqM
    rw [taylor_c2_eq_integral hh hh_hi hX_pos, ← intervalIntegral.integral_ofReal]
    exact hsplit_int q hqM _ (Complex.continuous_ofReal.comp (hcont_t q))
  have hcell_val : ∀ k : ℕ, A ≤ k → k ≤ M → ∀ t : ℝ, (k : ℝ) ≤ t → t < ((k + 1 : ℕ) : ℝ) →
      (∑ p ∈ P_hi.filter (· ≤ k), (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((t - (p : ℝ) : ℝ) : ℂ)) +
        ((t - (A : ℝ) : ℝ) : ℂ) * thetaCharSharp (A : ℝ) ψ =
      cesaroTheta1Char t ψ - cesaroTheta1Char (A : ℝ) ψ := by
    intro k hAk _ t hkt htk1
    have hfl_t : Nat.floor t = k :=
      Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hkt) |>.mpr ⟨hkt, by exact_mod_cast htk1⟩
    unfold cesaroTheta1Char thetaCharSharp
    rw [hfl_t, hfloorA]
    have hsub_Ak : (Finset.Icc 1 A).filter Nat.Prime ⊆ (Finset.Icc 1 k).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hAk)
    have hsdiff_eq : ((Finset.Icc 1 k).filter Nat.Prime) \ ((Finset.Icc 1 A).filter Nat.Prime) =
        P_hi.filter (· ≤ k) := by
      ext p
      simp only [P_hi, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, hpk⟩, hpr⟩, hnot⟩
        have hAp : A < p := by
          by_contra hle; push Not at hle
          exact hnot ⟨⟨hpr.pos, hle⟩, hpr⟩
        exact ⟨⟨⟨hAp, hpk.trans (by lia : k ≤ M)⟩, hpr⟩, hpk⟩
      · rintro ⟨⟨⟨hAp, _⟩, hpr⟩, hpk⟩
        exact ⟨⟨⟨hpr.pos, hpk⟩, hpr⟩, fun ⟨⟨_, hpA⟩, _⟩ => by lia⟩
    rw [← Finset.sum_sdiff hsub_Ak, hsdiff_eq]
    have hlo :
        (∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((t - (p : ℝ) : ℝ) : ℂ)) -
        (∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * (((A : ℝ) - (p : ℝ) : ℝ) : ℂ)) =
        ((t - (A : ℝ) : ℝ) : ℂ) *
          ∑ p ∈ (Finset.Icc 1 A).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast; ring
    linear_combination -hlo
  let gCell : ℕ → ℝ → ℂ := fun k t =>
    ((∑ p ∈ P_hi.filter (· ≤ k), (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((t - (p : ℝ) : ℝ) : ℂ)) +
      ((t - (A : ℝ) : ℝ) : ℂ) * thetaCharSharp (A : ℝ) ψ) *
    ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ)
  have hsum_cells :
      (∑ p ∈ P_hi, (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * (h ((p : ℝ) / X) : ℂ)) +
        (h ((A : ℝ) / X) : ℂ) * thetaCharSharp (A : ℝ) ψ =
      (∑ k ∈ Finset.Ico A M, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), gCell k t) +
        ∫ t in (M : ℝ)..X, gCell M t := by
    have hhi_eq : ∑ p ∈ P_hi, (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * (h ((p : ℝ) / X) : ℂ) =
        (∑ k ∈ Finset.Ico A M, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          (∑ p ∈ P_hi.filter (· ≤ k), (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((t - (p : ℝ) : ℝ) : ℂ)) *
            ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ)) +
        ∫ t in (M : ℝ)..X,
          (∑ p ∈ P_hi.filter (· ≤ M), (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((t - (p : ℝ) : ℝ) : ℂ)) *
            ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ) := by
      have hexp : ∀ p ∈ P_hi,
          (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * (h ((p : ℝ) / X) : ℂ) =
          (∑ k ∈ Finset.Ico A M, if p ≤ k then
              ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
                (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((t - (p : ℝ) : ℝ) : ℂ) *
                  ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ) else 0) +
            ∫ t in (M : ℝ)..X,
              (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((t - (p : ℝ) : ℝ) : ℂ) *
                ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ) := by
        intro p hp
        have hp_Ioc := (Finset.mem_filter.mp hp).1
        have hpA : A ≤ p := (Finset.mem_Ioc.mp hp_Ioc).1.le
        have hpM : p ≤ M := (Finset.mem_Ioc.mp hp_Ioc).2
        rw [hterm_eq p hpA hpM, mul_add, Finset.mul_sum]
        congr 1
        · rw [← Finset.sum_filter]
          have hIco : (Finset.Ico A M).filter (p ≤ ·) = Finset.Ico p M := by
            ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; lia
          rw [hIco]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_
          push_cast; ring
        · rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => ?_
          push_cast; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, ← intervalIntegral_finset_sum_cont]
        · refine intervalIntegral.integral_congr fun t _ => by rw [Finset.sum_mul]
        · intro p _
          exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))).mul
            (Complex.continuous_ofReal.comp ((hh2_cont.comp (continuous_id.div_const _)).div_const _))
      · have hfiltM : P_hi.filter (· ≤ M) = P_hi :=
          Finset.filter_true_of_mem fun p hp => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
        rw [hfiltM, ← intervalIntegral_finset_sum_cont]
        · refine intervalIntegral.integral_congr fun t _ => by rw [Finset.sum_mul]
        · intro p _
          exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))).mul
            (Complex.continuous_ofReal.comp ((hh2_cont.comp (continuous_id.div_const _)).div_const _))
    have hA_eq : (h ((A : ℝ) / X) : ℂ) * thetaCharSharp (A : ℝ) ψ =
        (∑ k ∈ Finset.Ico A M, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          ((t - (A : ℝ) : ℝ) : ℂ) * thetaCharSharp (A : ℝ) ψ *
            ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ)) +
        ∫ t in (M : ℝ)..X,
          ((t - (A : ℝ) : ℝ) : ℂ) * thetaCharSharp (A : ℝ) ψ *
            ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ) := by
      rw [hterm_eq A le_rfl hAM, add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun t _ => ?_
        push_cast; ring
      · rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun t _ => ?_
        push_cast; ring
    rw [hhi_eq, hA_eq]
    have hmerge :
        (∑ k ∈ Finset.Ico A M, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          (∑ p ∈ P_hi.filter (· ≤ k), (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((t - (p : ℝ) : ℝ) : ℂ)) *
            ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ)) +
        (∑ k ∈ Finset.Ico A M, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          ((t - (A : ℝ) : ℝ) : ℂ) * thetaCharSharp (A : ℝ) ψ *
            ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ)) =
        ∑ k ∈ Finset.Ico A M, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), gCell k t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc1 : Continuous (fun t : ℝ =>
          (∑ p ∈ P_hi.filter (· ≤ k), (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((t - (p : ℝ) : ℝ) : ℂ)) *
            ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ)) :=
        (continuous_finset_sum_local _ _ fun p _ =>
          continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))).mul
          (Complex.continuous_ofReal.comp ((hh2_cont.comp (continuous_id.div_const _)).div_const _))
      have hc2 : Continuous (fun t : ℝ =>
          ((t - (A : ℝ) : ℝ) : ℂ) * thetaCharSharp (A : ℝ) ψ *
            ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ)) :=
        ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const).mul
          (Complex.continuous_ofReal.comp ((hh2_cont.comp (continuous_id.div_const _)).div_const _))
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun t _ => by dsimp only [gCell]; ring
    have hmergeM :
        (∫ t in (M : ℝ)..X,
          (∑ p ∈ P_hi.filter (· ≤ M), (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((t - (p : ℝ) : ℝ) : ℂ)) *
            ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ)) +
        (∫ t in (M : ℝ)..X,
          ((t - (A : ℝ) : ℝ) : ℂ) * thetaCharSharp (A : ℝ) ψ *
            ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ)) =
        ∫ t in (M : ℝ)..X, gCell M t := by
      have hc1 : Continuous (fun t : ℝ =>
          (∑ p ∈ P_hi.filter (· ≤ M), (Real.log (p : ℝ) : ℂ) * ψ (p : ZMod r) * ((t - (p : ℝ) : ℝ) : ℂ)) *
            ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ)) :=
        (continuous_finset_sum_local _ _ fun p _ =>
          continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))).mul
          (Complex.continuous_ofReal.comp ((hh2_cont.comp (continuous_id.div_const _)).div_const _))
      have hc2 : Continuous (fun t : ℝ =>
          ((t - (A : ℝ) : ℝ) : ℂ) * thetaCharSharp (A : ℝ) ψ *
            ((deriv (deriv h) (t / X) / X ^ 2 : ℝ) : ℂ)) :=
        ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const).mul
          (Complex.continuous_ofReal.comp ((hh2_cont.comp (continuous_id.div_const _)).div_const _))
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun t _ => by dsimp only [gCell]; ring
    linear_combination hmerge + hmergeM
  let maj : ℝ → ℝ := fun t => (2 * B_T / X ^ 2) * |deriv (deriv h) (t / X)|
  have hmaj_cont : Continuous maj :=
    continuous_const.mul (hh2_cont.abs.comp (continuous_id.div_const X))
  have hgCell_cont : ∀ k : ℕ, Continuous (gCell k) := fun k =>
    ((continuous_finset_sum_local _ _ fun p _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))).add
      ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp ((hh2_cont.comp (continuous_id.div_const _)).div_const _))
  have hcell_pt : ∀ k : ℕ, A ≤ k → k ≤ M → ∀ t : ℝ, (k : ℝ) ≤ t → t < ((k + 1 : ℕ) : ℝ) →
      t ≤ X → ‖gCell k t‖ ≤ maj t := by
    intro k hAk hkM t hkt htk1 htX
    dsimp only [gCell, maj]
    rw [hcell_val k hAk hkM t hkt htk1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos (sq_pos_of_pos hX_pos)]
    have ht_Icc : t ∈ Icc (A : ℝ) X := ⟨le_trans (by exact_mod_cast hAk) hkt, htX⟩
    have hA_Icc : (A : ℝ) ∈ Icc (A : ℝ) X := ⟨le_rfl, hAX⟩
    have hdiff_bd : ‖cesaroTheta1Char t ψ - cesaroTheta1Char (A : ℝ) ψ‖ ≤ 2 * B_T := by
      have h1 := norm_sub_le (cesaroTheta1Char t ψ) (cesaroTheta1Char (A : ℝ) ψ)
      linarith [hT t ht_Icc, hT (A : ℝ) hA_Icc]
    calc ‖cesaroTheta1Char t ψ - cesaroTheta1Char (A : ℝ) ψ‖ * (|deriv (deriv h) (t / X)| / X ^ 2)
        ≤ (2 * B_T) * (|deriv (deriv h) (t / X)| / X ^ 2) :=
          mul_le_mul_of_nonneg_right hdiff_bd (by positivity)
      _ = (2 * B_T / X ^ 2) * |deriv (deriv h) (t / X)| := by ring
  have hcell_int_le : ∀ k ∈ Finset.Ico A M,
      ‖∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), gCell k t‖ ≤
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), maj t := by
    intro k hk
    have hAk : A ≤ k := (Finset.mem_Ico.mp hk).1
    have hkM : k < M := (Finset.mem_Ico.mp hk).2
    have hle_X : ((k + 1 : ℕ) : ℝ) ≤ X :=
      (by exact_mod_cast hkM : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le hX_pos.le)
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    refine (intervalIntegral.norm_integral_le_integral_norm hk_le).trans ?_
    rw [intervalIntegral.integral_of_le hk_le, intervalIntegral.integral_of_le hk_le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on
      (((hgCell_cont k).norm).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hmaj_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun t ht => ?_
    exact hcell_pt k hAk hkM.le t ht.1.le ht.2 (ht.2.le.trans hle_X)
  have hM_int_le :
      ‖∫ t in (M : ℝ)..X, gCell M t‖ ≤ ∫ t in (M : ℝ)..X, maj t := by
    have hMX : (M : ℝ) ≤ X := Nat.floor_le hX_pos.le
    have hX_lt : X < ((M + 1 : ℕ) : ℝ) := by simpa using Nat.lt_floor_add_one X
    refine (intervalIntegral.norm_integral_le_integral_norm hMX).trans ?_
    refine intervalIntegral.integral_mono_on hMX
      ((hgCell_cont M).norm.intervalIntegrable _ _) (hmaj_cont.intervalIntegrable _ _) fun t ht => ?_
    exact hcell_pt M hAM le_rfl t ht.1 (lt_of_le_of_lt ht.2 hX_lt) ht.2
  have htotal_maj :
      (∑ k ∈ Finset.Ico A M, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), maj t) +
        ∫ t in (M : ℝ)..X, maj t ≤ 2 * I₂ * B_T / X := by
    rw [← hsplit_int A hAM maj hmaj_cont]
    dsimp only [maj]
    rw [intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_div (fun u : ℝ => |deriv (deriv h) u|) (c := X)
      (a := (A : ℝ)) (b := X)
    have hXX : X / X = 1 := div_self hX_pos.ne'
    rw [hXX] at hsub
    have hint_le : ∫ t in (A : ℝ)..X, |deriv (deriv h) (t / X)| ≤ X * I₂ := by
      have h1 : ∫ t in (A : ℝ)..X, |deriv (deriv h) (t / X)| =
          X * ∫ u in ((A : ℝ) / X)..1, |deriv (deriv h) u| := by
        rw [← smul_eq_mul, ← hsub hX_pos.ne']
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ hX_pos.le
      have h0_le : (0 : ℝ) ≤ (A : ℝ) / X := div_nonneg (Nat.cast_nonneg A) hX_pos.le
      have hle_1 : (A : ℝ) / X ≤ 1 := (div_le_one hX_pos).mpr hAX
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hh2_cont.abs.intervalIntegrable (0 : ℝ) ((A : ℝ) / X))
        (hh2_cont.abs.intervalIntegrable ((A : ℝ) / X) 1)
      have hnn0 : 0 ≤ ∫ u in (0 : ℝ)..((A : ℝ) / X), |deriv (deriv h) u| :=
        intervalIntegral.integral_nonneg h0_le fun u _ => abs_nonneg _
      linarith
    calc (2 * B_T / X ^ 2) * ∫ t in (A : ℝ)..X, |deriv (deriv h) (t / X)|
        ≤ (2 * B_T / X ^ 2) * (X * I₂) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 2 * I₂ * B_T / X := by field_simp [hX_pos.ne']
  rw [hsum_cells]
  calc ‖(∑ k ∈ Finset.Ico A M, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), gCell k t) +
          ∫ t in (M : ℝ)..X, gCell M t‖
      ≤ ‖∑ k ∈ Finset.Ico A M, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), gCell k t‖ +
          ‖∫ t in (M : ℝ)..X, gCell M t‖ := norm_add_le _ _
    _ ≤ (∑ k ∈ Finset.Ico A M, ‖∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), gCell k t‖) +
          ∫ t in (M : ℝ)..X, maj t := add_le_add (norm_sum_le _ _) hM_int_le
    _ ≤ (∑ k ∈ Finset.Ico A M, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), maj t) +
          ∫ t in (M : ℝ)..X, maj t := add_le_add (Finset.sum_le_sum hcell_int_le) le_rfl
    _ ≤ 2 * I₂ * B_T / X := htotal_maj

/-! ### Part 5b: Simplex `k^ω(m)/φ(m)` Bound & Complete Low-Conductor GRH Bound -/

private lemma pow_add_one_ge_linear (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * u ^ k ≤ (u + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 0 ≤ u ^ k := pow_nonneg hu k
    have hmul := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ u + 1)
    have hexp : (u + 1) * (u ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * u ^ k) =
        u ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * u ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * u ^ k := by
      push_cast; ring
    have hpow_succ : (u + 1) ^ (k + 2) = (u + 1) * (u + 1) ^ (k + 1) := by ring
    rw [hpow_succ]
    linarith [mul_nonneg (Nat.cast_nonneg (k + 1)) hpow]

private lemma sum_odd_inv_mul_half_log_pow_le (k : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    ∑ n ∈ (Finset.Icc 1 (Nat.floor X)).filter Odd,
        (1 / (n : ℝ)) * ((1 / 2 : ℝ) * Real.log (X / (n : ℝ)) + (k : ℝ)) ^ k ≤
      ((1 / 2 : ℝ) * Real.log X + ((k + 1 : ℕ) : ℝ)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let g : ℝ → ℝ := fun t => (1 / t) * ((1 / 2 : ℝ) * Real.log (X / t) + (k : ℝ)) ^ k
  have hg_nn : ∀ t ∈ Icc (1 : ℝ) X, 0 ≤ g t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hlog_nn : 0 ≤ Real.log (X / t) := Real.log_nonneg ((one_le_div ht_pos).mpr ht.2)
    dsimp only [g]
    positivity
  have hg_anti : AntitoneOn g (Icc (1 : ℝ) X) := by
    intro a ha b hb hab
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha.1
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb.1
    have hinv : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha_pos hab
    have hdiv : X / b ≤ X / a := div_le_div_of_nonneg_left hX_pos.le ha_pos hab
    have hlog : Real.log (X / b) ≤ Real.log (X / a) :=
      Real.log_le_log (div_pos hX_pos hb_pos) hdiv
    have hlb : 0 ≤ (1 / 2 : ℝ) * Real.log (X / b) + (k : ℝ) := by
      have := Real.log_nonneg ((one_le_div hb_pos).mpr hb.2)
      positivity
    have hpow : ((1 / 2 : ℝ) * Real.log (X / b) + (k : ℝ)) ^ k ≤
        ((1 / 2 : ℝ) * Real.log (X / a) + (k : ℝ)) ^ k :=
      pow_le_pow_left₀ hlb (by linarith) k
    exact mul_le_mul hinv hpow (pow_nonneg hlb k) (by positivity)
  have hg_cont : ContinuousOn g (Icc (1 : ℝ) X) := by
    refine (continuousOn_const.div continuousOn_id
      (fun t (ht : t ∈ Icc (1 : ℝ) X) => (lt_of_lt_of_le zero_lt_one ht.1).ne')).mul ?_
    refine ContinuousOn.pow ?_ k
    refine (continuousOn_const.mul ?_).add continuousOn_const
    refine (continuousOn_const.div continuousOn_id
      (fun t (ht : t ∈ Icc (1 : ℝ) X) => (lt_of_lt_of_le zero_lt_one ht.1).ne')).log ?_
    intro t ht
    exact (div_pos hX_pos (lt_of_lt_of_le zero_lt_one ht.1)).ne'
  set M : ℕ := Nat.floor X
  have hM1 : 1 ≤ M := Nat.le_floor hX
  have h1_mem : 1 ∈ (Finset.Icc 1 M).filter Odd :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩, odd_one⟩
  have hsplit : (Finset.Icc 1 M).filter Odd =
      insert 1 (((Finset.Icc 1 M).filter Odd).erase 1) := (Finset.insert_erase h1_mem).symm
  let J : Finset ℕ := Finset.Ico 1 ((M + 1) / 2)
  have herase_eq : ((Finset.Icc 1 M).filter Odd).erase 1 = J.image (fun j => 2 * j + 1) := by
    ext n
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, J,
      Finset.mem_Ico]
    constructor
    · rintro ⟨hne1, ⟨hn1, hnM⟩, ⟨j, rfl⟩⟩
      exact ⟨j, ⟨by lia, by lia⟩, rfl⟩
    · rintro ⟨j, ⟨hj1, hjM⟩, rfl⟩
      exact ⟨by lia, ⟨⟨by lia, by lia⟩, ⟨j, rfl⟩⟩⟩
  have htail_le : ∑ n ∈ ((Finset.Icc 1 M).filter Odd).erase 1, g (n : ℝ) ≤
      (1 / 2 : ℝ) * ∫ t in (1 : ℝ)..X, g t := by
    rw [herase_eq, Finset.sum_image (fun _ _ _ _ h => by lia)]
    have hcell : ∀ j ∈ J,
        g ((2 * j + 1 : ℕ) : ℝ) ≤
          (1 / 2 : ℝ) * ∫ t in ((2 * j - 1 : ℕ) : ℝ)..((2 * j + 1 : ℕ) : ℝ), g t := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjM : 2 * j + 1 ≤ M := by have := (Finset.mem_Ico.mp hj).2; lia
      have hlo_ge1 : (1 : ℝ) ≤ ((2 * j - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 1 ≤ 2 * j - 1)
      have hhi_leX : ((2 * j + 1 : ℕ) : ℝ) ≤ X :=
        (by exact_mod_cast hjM : ((2 * j + 1 : ℕ) : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le hX_pos.le)
      have hle_ab : ((2 * j - 1 : ℕ) : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by lia : 2 * j - 1 ≤ 2 * j + 1)
      have hsub : Icc ((2 * j - 1 : ℕ) : ℝ) ((2 * j + 1 : ℕ) : ℝ) ⊆ Icc (1 : ℝ) X :=
        Icc_subset_Icc hlo_ge1 hhi_leX
      have hmono := intervalIntegral.integral_mono_on hle_ab
        intervalIntegrable_const
        ((hg_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hle_ab)
        fun t ht => hg_anti (hsub ht) ⟨le_trans hlo_ge1 hle_ab, hhi_leX⟩ ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hdiff : ((2 * j + 1 : ℕ) : ℝ) - ((2 * j - 1 : ℕ) : ℝ) = 2 := by
        have hnat : 2 * j - 1 + 2 = 2 * j + 1 := by lia
        have hr : ((2 * j - 1 : ℕ) : ℝ) + 2 = ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      rw [hdiff] at hmono
      linarith
    have htele : ∀ m : ℕ, 1 ≤ m → 2 * m - 1 ≤ M →
        ∑ j ∈ Finset.Ico 1 m, ∫ t in ((2 * j - 1 : ℕ) : ℝ)..((2 * j + 1 : ℕ) : ℝ), g t =
          ∫ t in (1 : ℝ)..((2 * m - 1 : ℕ) : ℝ), g t := by
      intro m
      induction m with
      | zero => intro h; lia
      | succ m ih =>
        intro hm1 hmM
        rcases eq_or_lt_of_le hm1 with heq | hgt
        · have hm0 : m = 0 := by lia
          subst hm0; simp
        · have hm1' : 1 ≤ m := by lia
          have hmM' : 2 * m - 1 ≤ M := by lia
          rw [Finset.sum_Ico_succ_top hm1', ih hm1' hmM']
          have hsub1 : Icc (1 : ℝ) ((2 * m - 1 : ℕ) : ℝ) ⊆ Icc (1 : ℝ) X :=
            Icc_subset_Icc le_rfl ((by exact_mod_cast hmM' : _ ≤ (M : ℝ)).trans (Nat.floor_le hX_pos.le))
          have hsub2 : Icc ((2 * m - 1 : ℕ) : ℝ) ((2 * m + 1 : ℕ) : ℝ) ⊆ Icc (1 : ℝ) X :=
            Icc_subset_Icc (by exact_mod_cast (by lia : 1 ≤ 2 * m - 1))
              ((by exact_mod_cast (by lia : 2 * m + 1 ≤ M) : _ ≤ (M : ℝ)).trans (Nat.floor_le hX_pos.le))
          have hle1 : (1 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 1 ≤ 2 * m - 1)
          have hle2 : ((2 * m - 1 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by lia : 2 * m - 1 ≤ 2 * m + 1)
          have heq_top : 2 * (m + 1) - 1 = 2 * m + 1 := by lia
          rw [heq_top]
          exact intervalIntegral.integral_add_adjacent_intervals
            ((hg_cont.mono hsub1).intervalIntegrable_of_Icc (μ := volume) hle1)
            ((hg_cont.mono hsub2).intervalIntegrable_of_Icc (μ := volume) hle2)
    have hM2_ge1 : 1 ≤ (M + 1) / 2 := by lia
    have hM2_le : 2 * ((M + 1) / 2) - 1 ≤ M := by lia
    have htop_leX : ((2 * ((M + 1) / 2) - 1 : ℕ) : ℝ) ≤ X :=
      (by exact_mod_cast hM2_le : _ ≤ (M : ℝ)).trans (Nat.floor_le hX_pos.le)
    have htop_ge1 : (1 : ℝ) ≤ ((2 * ((M + 1) / 2) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by lia : 1 ≤ 2 * ((M + 1) / 2) - 1)
    have hint_le : ∫ t in (1 : ℝ)..((2 * ((M + 1) / 2) - 1 : ℕ) : ℝ), g t ≤
        ∫ t in (1 : ℝ)..X, g t := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.mono (Icc_subset_Icc le_rfl htop_leX)).intervalIntegrable_of_Icc (μ := volume) htop_ge1)
        ((hg_cont.mono (Icc_subset_Icc htop_ge1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) htop_leX)
      have hnn := intervalIntegral.integral_nonneg (μ := volume) htop_leX fun t ht =>
        hg_nn t ⟨le_trans htop_ge1 ht.1, ht.2⟩
      linarith
    calc ∑ j ∈ J, g ((2 * j + 1 : ℕ) : ℝ)
        ≤ ∑ j ∈ J, (1 / 2 : ℝ) * ∫ t in ((2 * j - 1 : ℕ) : ℝ)..((2 * j + 1 : ℕ) : ℝ), g t :=
          Finset.sum_le_sum hcell
      _ = (1 / 2 : ℝ) * ∑ j ∈ J, ∫ t in ((2 * j - 1 : ℕ) : ℝ)..((2 * j + 1 : ℕ) : ℝ), g t :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 / 2 : ℝ) * ∫ t in (1 : ℝ)..((2 * ((M + 1) / 2) - 1 : ℕ) : ℝ), g t := by
          rw [htele ((M + 1) / 2) hM2_ge1 hM2_le]
      _ ≤ (1 / 2 : ℝ) * ∫ t in (1 : ℝ)..X, g t := by linarith
  -- Evaluate ∫_1^X g t dt explicitly by FTC
  have hint_eval : (1 / 2 : ℝ) * ∫ t in (1 : ℝ)..X, g t ≤
      ((1 / 2 : ℝ) * Real.log X + (k : ℝ)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    let F : ℝ → ℝ := fun t =>
      -(2 / ((k + 1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) * Real.log (X / t) + (k : ℝ)) ^ (k + 1)
    have hd : ∀ t ∈ Set.uIcc (1 : ℝ) X, HasDerivAt F (g t) t := by
      intro t ht
      rw [Set.uIcc_of_le hX] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hdiv : HasDerivAt (fun s : ℝ => X / s) (-X / t ^ 2) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv ht_pos.ne').const_mul X
      have hlog : HasDerivAt (fun s : ℝ => Real.log (X / s)) (-(1 / t)) t := by
        have h := (Real.hasDerivAt_log (div_pos hX_pos ht_pos).ne').comp t hdiv
        refine h.congr_deriv ?_
        field_simp [hX_pos.ne', ht_pos.ne']
      have hlin : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * Real.log (X / s) + (k : ℝ))
          (-(1 / (2 * t))) t := by
        exact ((hlog.const_mul (1 / 2 : ℝ)).add_const (k : ℝ)).congr_deriv (by ring)
      have hpow := hlin.pow (k + 1)
      have hF := hpow.const_mul (-(2 / ((k + 1 : ℕ) : ℝ)))
      refine hF.congr_deriv ?_
      have hk1_ne : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      dsimp only [g]
      simp only [Nat.add_sub_cancel]
      field_simp [hk1_ne, ht_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hg_cont.intervalIntegrable_of_Icc (μ := volume) hX)]
    dsimp only [F]
    rw [div_self hX_pos.ne', div_one, Real.log_one]
    have hnn : 0 ≤ ((k : ℝ) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by positivity
    have hsimp : (1 / 2 : ℝ) * (-(2 / ((k + 1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) * 0 + (k : ℝ)) ^ (k + 1) -
        -(2 / ((k + 1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) * Real.log X + (k : ℝ)) ^ (k + 1)) =
      ((1 / 2 : ℝ) * Real.log X + (k : ℝ)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) -
        ((k : ℝ) ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) := by ring
    rw [hsimp]
    linarith
  have h1_val : g (1 : ℝ) = ((1 / 2 : ℝ) * Real.log X + (k : ℝ)) ^ k := by
    dsimp only [g]; rw [div_one, div_one, one_mul]
  have hu_nn : 0 ≤ (1 / 2 : ℝ) * Real.log X + (k : ℝ) := by
    have := Real.log_nonneg hX; positivity
  have hbinom := pow_add_one_ge_linear k hu_nn
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hstep :
      ((1 / 2 : ℝ) * Real.log X + (k : ℝ)) ^ k +
        ((1 / 2 : ℝ) * Real.log X + (k : ℝ)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤
      ((1 / 2 : ℝ) * Real.log X + ((k + 1 : ℕ) : ℝ)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hk1_pos]
    have hl : (((1 / 2 : ℝ) * Real.log X + (k : ℝ)) ^ k +
        ((1 / 2 : ℝ) * Real.log X + (k : ℝ)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) =
      ((1 / 2 : ℝ) * Real.log X + (k : ℝ)) ^ (k + 1) +
        ((k + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log X + (k : ℝ)) ^ k := by
      field_simp [hk1_pos.ne']; ring
    have hr : ((1 / 2 : ℝ) * Real.log X + ((k + 1 : ℕ) : ℝ)) =
        ((1 / 2 : ℝ) * Real.log X + (k : ℝ)) + 1 := by push_cast; ring
    rw [hl, hr]
    exact hbinom
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase 1 _)]
  change g (1 : ℝ) + ∑ n ∈ ((Finset.Icc 1 M).filter Odd).erase 1, g (n : ℝ) ≤ _
  rw [h1_val]
  linarith

private lemma H_tilde_le_two : BuchstabSwitching.H_tilde ≤ 2 := by
  have hts : BuchstabSwitching.H_tilde ≤ Real.exp (1 / 2 : ℝ) := by
    unfold BuchstabSwitching.H_tilde
    refine BuchstabSwitching.summable_kappa.tsum_le_of_sum_range_le fun M => ?_
    have hsub : (Finset.range M).filter (fun b => Odd b ∧ Squarefree b) ⊆
        ((Finset.range M).filter (fun p => p.Prime ∧ 2 < p)).powerset.image (fun T => ∏ p ∈ T, p) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_powerset] at hb ⊢
      rcases hb with ⟨hbM, hb_odd, hb_sqf⟩
      refine ⟨b.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hb_sqf⟩
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := fun h => by
        subst h; exact Nat.not_even_iff_odd.mpr hb_odd (even_iff_two_dvd.mpr hp_dvd)
      have hp_le := Nat.le_of_dvd hb_sqf.ne_zero.bot_lt hp_dvd
      have h2 := hp_pr.two_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by lia), hp_pr, by lia⟩
    have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p)
        (((Finset.range M).filter (fun p => p.Prime ∧ 2 < p)).powerset : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
      rw [← BuchstabSwitching.primeFactors_prod_of_prime
            (fun p hp => (Finset.mem_filter.mp (hT₁ hp)).2.1),
          ← BuchstabSwitching.primeFactors_prod_of_prime
            (fun p hp => (Finset.mem_filter.mp (hT₂ hp)).2.1), heq]
    have hsum_eq : ∑ b ∈ Finset.range M, BuchstabSwitching.kappa b =
        ∑ b ∈ (Finset.range M).filter (fun b => Odd b ∧ Squarefree b), BuchstabSwitching.kappa b := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold BuchstabSwitching.kappa
      split_ifs <;> rfl
    calc ∑ b ∈ Finset.range M, BuchstabSwitching.kappa b
        = ∑ b ∈ (Finset.range M).filter (fun b => Odd b ∧ Squarefree b), BuchstabSwitching.kappa b := hsum_eq
      _ ≤ ∑ b ∈ (((Finset.range M).filter (fun p => p.Prime ∧ 2 < p)).powerset.image
            (fun T => ∏ p ∈ T, p)), BuchstabSwitching.kappa b :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => BuchstabSwitching.kappa_nonneg _
      _ = ∑ T ∈ ((Finset.range M).filter (fun p => p.Prime ∧ 2 < p)).powerset,
            BuchstabSwitching.kappa (∏ p ∈ T, p) := Finset.sum_image hinj
      _ = ∑ T ∈ ((Finset.range M).filter (fun p => p.Prime ∧ 2 < p)).powerset,
            ∏ p ∈ T, (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.sum_congr rfl fun T hT => BuchstabSwitching.kappa_prod_of_primes fun p hp =>
            (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).2
      _ = BuchstabSwitching.H_tilde_partial M := (Finset.prod_one_add _).symm
      _ ≤ Real.exp (1 / 2 : ℝ) := BuchstabSwitching.H_tilde_partial_le_exp_half M
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    refine rpow_le_of_pow_le_local (n := 2) (Real.exp_pos _).le (by norm_num) (by norm_num) ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  exact hts.trans hexp_le

/-- Exact `k`-fold simplex bound on odd squarefree sums weighted by `k^ω(m) / φ(m)`:
`∑_{m ≤ X, Odd m, Sqf m} k^ω(m) / φ(m) ≤ H_tilde^k * ((1/2) log X + k)^k / k!`. -/
theorem sum_odd_sqf_pow_omega_div_totient_le (k : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    ∑ m ∈ (Finset.Icc 1 (Nat.floor X)).filter (fun m => Odd m ∧ Squarefree m),
        ((k : ℝ) ^ m.primeFactors.card) / (Nat.totient m : ℝ) ≤
      BuchstabSwitching.H_tilde ^ k * ((1 / 2 : ℝ) * Real.log X + (k : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
  induction k generalizing X with
  | zero =>
    have hM1 : 1 ≤ Nat.floor X := Nat.le_floor hX
    have h1_mem : 1 ∈ (Finset.Icc 1 (Nat.floor X)).filter (fun m => Odd m ∧ Squarefree m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩, odd_one, squarefree_one⟩
    have hsum1 :
        ∑ m ∈ (Finset.Icc 1 (Nat.floor X)).filter (fun m => Odd m ∧ Squarefree m),
          ((0 : ℝ) ^ m.primeFactors.card) / (Nat.totient m : ℝ) = 1 := by
      rw [← Finset.add_sum_erase _ _ h1_mem]
      have hrest :
          ∑ m ∈ ((Finset.Icc 1 (Nat.floor X)).filter (fun m => Odd m ∧ Squarefree m)).erase 1,
            ((0 : ℝ) ^ m.primeFactors.card) / (Nat.totient m : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hne1 : m ≠ 1 := (Finset.mem_erase.mp hm).1
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).1).1
        have hne0 : m ≠ 0 := by lia
        obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
        have hpos : 0 < m.primeFactors.card :=
          Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, hne0⟩⟩
        rw [zero_pow hpos.ne', zero_div]
      rw [hrest, add_zero]
      simp
    simp only [Nat.cast_zero, pow_zero, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    exact le_of_eq hsum1
  | succ k ih =>
    have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
    set M : ℕ := Nat.floor X
    let S_all := (Finset.Icc 1 M).filter (fun m => Odd m ∧ Squarefree m)
    -- Step 1: ((k+1)^ω(m)) / φ(m) = ∑_{d ∣ m} (k^ω(d) / φ(d)) * (1 / φ(m / d))
    have hterm_eq : ∀ m ∈ S_all,
        (((k + 1 : ℕ) : ℝ) ^ m.primeFactors.card) / (Nat.totient m : ℝ) =
          ∑ d ∈ m.divisors,
            (((k : ℝ) ^ d.primeFactors.card) / (Nat.totient d : ℝ)) *
              (1 / (Nat.totient (m / d) : ℝ)) := by
      intro m hm
      have hm_sqf : Squarefree m := (Finset.mem_filter.mp hm).2.2
      have hpow_sum : (((k + 1 : ℕ) : ℝ) ^ m.primeFactors.card) =
          ∑ d ∈ m.divisors, (k : ℝ) ^ d.primeFactors.card := by
        rw [BuchstabSwitching.divisors_eq_image_powerset hm_sqf,
          Finset.sum_image (BuchstabSwitching.prod_injOn_powerset_primeFactors m)]
        have hcard_eq : ∀ T ∈ m.primeFactors.powerset,
            (∏ p ∈ T, p).primeFactors.card = T.card := by
          intro T hT
          rw [BuchstabSwitching.primeFactors_prod_of_prime fun p hp =>
            Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)]
        rw [Finset.sum_congr rfl fun T hT => by rw [hcard_eq T hT]]
        have hbinom : ((k : ℝ) + 1) ^ m.primeFactors.card =
            ∑ T ∈ m.primeFactors.powerset, (k : ℝ) ^ T.card := by
          have h := Finset.prod_one_add (s := m.primeFactors) (f := fun _ => (k : ℝ))
          simpa [add_comm, Finset.prod_const] using h
        simpa [Nat.cast_add, Nat.cast_one] using hbinom
      rw [hpow_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hcop : Nat.Coprime d (m / d) := by
        refine Nat.coprime_iff_gcd_eq_one.mpr ?_
        by_contra hne
        obtain ⟨p, hp_pr, hp_g⟩ := Nat.exists_prime_and_dvd hne
        have hp_d : p ∣ d := hp_g.trans (Nat.gcd_dvd_left d (m / d))
        have hp_md : p ∣ m / d := hp_g.trans (Nat.gcd_dvd_right d (m / d))
        have hsq : p * p ∣ m := by
          rw [← Nat.mul_div_cancel' hd_dvd]
          exact mul_dvd_mul hp_d hp_md
        exact hp_pr.ne_one (Nat.isUnit_iff.mp (hm_sqf p hsq))
      have hphi : Nat.totient m = Nat.totient d * Nat.totient (m / d) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hd_dvd]
        exact Nat.totient_mul hcop
      rw [hphi, Nat.cast_mul]; ring
    -- Step 2: Reindex pairs (m, d) ↦ (b = m / d, d) with b ≤ M and d ≤ ⌊X / b⌋
    let P_src : Finset (Σ m : ℕ, ℕ) := S_all.sigma (fun m => m.divisors)
    let P_dst : Finset (Σ b : ℕ, ℕ) :=
      S_all.sigma (fun b => (Finset.Icc 1 (Nat.floor (X / (b : ℝ)))).filter (fun d => Odd d ∧ Squarefree d))
    have hstep2 :
        ∑ m ∈ S_all, (((k + 1 : ℕ) : ℝ) ^ m.primeFactors.card) / (Nat.totient m : ℝ) ≤
          ∑ b ∈ S_all, (1 / (Nat.totient b : ℝ)) *
            ∑ d ∈ (Finset.Icc 1 (Nat.floor (X / (b : ℝ)))).filter (fun d => Odd d ∧ Squarefree d),
              ((k : ℝ) ^ d.primeFactors.card) / (Nat.totient d : ℝ) := by
      rw [Finset.sum_congr rfl hterm_eq]
      have hsig_src : ∑ m ∈ S_all, ∑ d ∈ m.divisors,
          (((k : ℝ) ^ d.primeFactors.card) / (Nat.totient d : ℝ)) * (1 / (Nat.totient (m / d) : ℝ)) =
          ∑ x ∈ P_src, (((k : ℝ) ^ x.2.primeFactors.card) / (Nat.totient x.2 : ℝ)) *
            (1 / (Nat.totient (x.1 / x.2) : ℝ)) := Finset.sum_sigma' _ _ _
      rw [hsig_src]
      have himg_eq :
          ∑ x ∈ P_src, (((k : ℝ) ^ x.2.primeFactors.card) / (Nat.totient x.2 : ℝ)) *
              (1 / (Nat.totient (x.1 / x.2) : ℝ)) =
          ∑ y ∈ P_src.image (fun x : Σ m : ℕ, ℕ => (⟨x.1 / x.2, x.2⟩ : Σ b : ℕ, ℕ)),
              (1 / (Nat.totient y.1 : ℝ)) * (((k : ℝ) ^ y.2.primeFactors.card) / (Nat.totient y.2 : ℝ)) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun x _ => mul_comm _ _
        · rintro ⟨m₁, d₁⟩ hx₁ ⟨m₂, d₂⟩ hx₂ heq
          simp only [P_src, Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hx₁ hx₂
          have hd_eq : d₁ = d₂ := congrArg Sigma.snd heq
          have hb_eq : m₁ / d₁ = m₂ / d₂ := congrArg Sigma.fst heq
          subst hd_eq
          have hm_eq : m₁ = m₂ := by
            rw [← Nat.mul_div_cancel' hx₁.2.1, ← Nat.mul_div_cancel' hx₂.2.1, hb_eq]
          subst hm_eq; rfl
      have hsub : P_src.image (fun x : Σ m : ℕ, ℕ => (⟨x.1 / x.2, x.2⟩ : Σ b : ℕ, ℕ)) ⊆ P_dst := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨⟨m, d⟩, hx, rfl⟩
        simp only [P_src, P_dst, S_all, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
          Nat.mem_divisors] at hx ⊢
        rcases hx with ⟨⟨⟨hm1, hmM⟩, hm_odd, hm_sqf⟩, ⟨hdm, hm0⟩⟩
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm0 hdm)
        have hb_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd hm1 hdm) hd_pos
        have hb_dvd : m / d ∣ m := Nat.div_dvd_of_dvd hdm
        have hbd_leX : ((m / d : ℕ) : ℝ) * (d : ℝ) ≤ X := by
          have hmul : (m / d) * d = m := Nat.div_mul_cancel hdm
          rw [← Nat.cast_mul, hmul]
          exact (by exact_mod_cast hmM : (m : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le hX_pos.le)
        have hd_leXb : d ≤ Nat.floor (X / ((m / d : ℕ) : ℝ)) :=
          Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by linarith))
        exact ⟨⟨⟨hb_pos, (Nat.div_le_self m d).trans hmM⟩, hm_odd.of_dvd_nat hb_dvd,
            hm_sqf.squarefree_of_dvd hb_dvd⟩,
          ⟨⟨hd_pos, hd_leXb⟩, hm_odd.of_dvd_nat hdm, hm_sqf.squarefree_of_dvd hdm⟩⟩
      rw [himg_eq]
      have hle_dst := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun y : Σ _ : ℕ, ℕ => (1 / (Nat.totient y.1 : ℝ)) *
          (((k : ℝ) ^ y.2.primeFactors.card) / (Nat.totient y.2 : ℝ)))
        hsub fun _ _ _ => by positivity
      refine hle_dst.trans_eq ?_
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only; exact (Finset.mul_sum _ _ _).symm
    -- Step 3: Apply IH on inner sum and expand 1/φ(b) = ∑_{c ∣ b} κ(c) / (b / c)
    have hstep3 :
        ∑ b ∈ S_all, (1 / (Nat.totient b : ℝ)) *
            ∑ d ∈ (Finset.Icc 1 (Nat.floor (X / (b : ℝ)))).filter (fun d => Odd d ∧ Squarefree d),
              ((k : ℝ) ^ d.primeFactors.card) / (Nat.totient d : ℝ) ≤
          (BuchstabSwitching.H_tilde ^ k / (Nat.factorial k : ℝ)) *
            ∑ b ∈ S_all, (1 / (Nat.totient b : ℝ)) *
              ((1 / 2 : ℝ) * Real.log (X / (b : ℝ)) + (k : ℝ)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      have hbM : b ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      have hXb : 1 ≤ X / (b : ℝ) :=
        (one_le_div hb_pos).mpr ((by exact_mod_cast hbM : (b : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le hX_pos.le))
      have hih := ih hXb
      calc (1 / (Nat.totient b : ℝ)) *
              ∑ d ∈ (Finset.Icc 1 (Nat.floor (X / (b : ℝ)))).filter (fun d => Odd d ∧ Squarefree d),
                ((k : ℝ) ^ d.primeFactors.card) / (Nat.totient d : ℝ)
          ≤ (1 / (Nat.totient b : ℝ)) *
              (BuchstabSwitching.H_tilde ^ k * ((1 / 2 : ℝ) * Real.log (X / (b : ℝ)) + (k : ℝ)) ^ k /
                (Nat.factorial k : ℝ)) := mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (BuchstabSwitching.H_tilde ^ k / (Nat.factorial k : ℝ)) *
              ((1 / (Nat.totient b : ℝ)) * ((1 / 2 : ℝ) * Real.log (X / (b : ℝ)) + (k : ℝ)) ^ k) := by ring
    -- Step 4: Expand 1/φ(b) via inv_totient_eq_sum_kappa and use log(X / (c * n)) ≤ log(X / n)
    have hstep4 :
        ∑ b ∈ S_all, (1 / (Nat.totient b : ℝ)) *
            ((1 / 2 : ℝ) * Real.log (X / (b : ℝ)) + (k : ℝ)) ^ k ≤
          BuchstabSwitching.H_tilde *
            ∑ n ∈ (Finset.Icc 1 M).filter Odd,
              (1 / (n : ℝ)) * ((1 / 2 : ℝ) * Real.log (X / (n : ℝ)) + (k : ℝ)) ^ k := by
      let Q_src : Finset (Σ b : ℕ, ℕ) := S_all.sigma (fun b => b.divisors)
      let Q_dst : Finset (ℕ × ℕ) := (Finset.Icc 1 M) ×ˢ ((Finset.Icc 1 M).filter Odd)
      have hexp :
          ∑ b ∈ S_all, (1 / (Nat.totient b : ℝ)) *
              ((1 / 2 : ℝ) * Real.log (X / (b : ℝ)) + (k : ℝ)) ^ k ≤
          ∑ x ∈ Q_src, BuchstabSwitching.kappa x.2 *
              ((1 / ((x.1 / x.2 : ℕ) : ℝ)) *
                ((1 / 2 : ℝ) * Real.log (X / ((x.1 / x.2 : ℕ) : ℝ)) + (k : ℝ)) ^ k) := by
        have hsig_q :
            ∑ b ∈ S_all, ∑ c ∈ b.divisors, BuchstabSwitching.kappa c *
                ((1 / ((b / c : ℕ) : ℝ)) *
                  ((1 / 2 : ℝ) * Real.log (X / ((b / c : ℕ) : ℝ)) + (k : ℝ)) ^ k) =
            ∑ x ∈ Q_src, BuchstabSwitching.kappa x.2 *
                ((1 / ((x.1 / x.2 : ℕ) : ℝ)) *
                  ((1 / 2 : ℝ) * Real.log (X / ((x.1 / x.2 : ℕ) : ℝ)) + (k : ℝ)) ^ k) :=
          Finset.sum_sigma' _ _ _
        rw [← hsig_q]
        refine Finset.sum_le_sum fun b hb => ?_
        have hb' := Finset.mem_filter.mp hb
        have hbM : b ≤ M := (Finset.mem_Icc.mp hb'.1).2
        have hb_leX : (b : ℝ) ≤ X :=
          (by exact_mod_cast hbM : (b : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le hX_pos.le)
        rw [BuchstabSwitching.inv_totient_eq_sum_kappa b hb'.2.1 hb'.2.2, Finset.sum_mul]
        refine Finset.sum_le_sum fun c hc => ?_
        have hcb : c ∣ b := Nat.dvd_of_mem_divisors hc
        have hc_pos : (0 : ℝ) < (c : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hb'.2.2.ne_zero hcb)
        have hbc_pos : (0 : ℝ) < ((b / c : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_pos (Nat.le_of_dvd hb'.2.2.ne_zero.bot_lt hcb)
            (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hb'.2.2.ne_zero hcb))
        have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb'.1).1
        have hbc_le_b : ((b / c : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.div_le_self b c
        have hlog_le : Real.log (X / (b : ℝ)) ≤ Real.log (X / ((b / c : ℕ) : ℝ)) :=
          Real.log_le_log (div_pos hX_pos hb_pos)
            (div_le_div_of_nonneg_left hX_pos.le hbc_pos hbc_le_b)
        have hlb : 0 ≤ (1 / 2 : ℝ) * Real.log (X / (b : ℝ)) + (k : ℝ) := by
          have := Real.log_nonneg ((one_le_div hb_pos).mpr hb_leX); positivity
        have hpow_le := pow_le_pow_left₀ hlb
          (show (1 / 2 : ℝ) * Real.log (X / (b : ℝ)) + (k : ℝ) ≤
            (1 / 2 : ℝ) * Real.log (X / ((b / c : ℕ) : ℝ)) + (k : ℝ) by linarith) k
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (BuchstabSwitching.kappa_nonneg c)
      have himg_eq :
          ∑ x ∈ Q_src, BuchstabSwitching.kappa x.2 *
              ((1 / ((x.1 / x.2 : ℕ) : ℝ)) *
                ((1 / 2 : ℝ) * Real.log (X / ((x.1 / x.2 : ℕ) : ℝ)) + (k : ℝ)) ^ k) =
          ∑ y ∈ Q_src.image (fun x : Σ b : ℕ, ℕ => (x.2, x.1 / x.2)),
              BuchstabSwitching.kappa y.1 *
                ((1 / (y.2 : ℝ)) * ((1 / 2 : ℝ) * Real.log (X / (y.2 : ℝ)) + (k : ℝ)) ^ k) := by
        rw [Finset.sum_image]
        rintro ⟨b₁, c₁⟩ hx₁ ⟨b₂, c₂⟩ hx₂ heq
        simp only [Q_src, Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hx₁ hx₂
        have hc_eq : c₁ = c₂ := congrArg Prod.fst heq
        have hq_eq : b₁ / c₁ = b₂ / c₂ := congrArg Prod.snd heq
        subst hc_eq
        have hb_eq : b₁ = b₂ := by
          rw [← Nat.mul_div_cancel' hx₁.2.1, ← Nat.mul_div_cancel' hx₂.2.1, hq_eq]
        subst hb_eq; rfl
      have hsub_Q : Q_src.image (fun x : Σ b : ℕ, ℕ => (x.2, x.1 / x.2)) ⊆ Q_dst := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨⟨b, c⟩, hx, rfl⟩
        simp only [Q_src, Q_dst, S_all, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc,
          Nat.mem_divisors, Finset.mem_product] at hx ⊢
        rcases hx with ⟨⟨⟨hb1, hbM⟩, hb_odd, _⟩, ⟨hcb, hb0⟩⟩
        have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hb0 hcb)
        exact ⟨⟨hc1, (Nat.le_of_dvd hb1 hcb).trans hbM⟩,
          ⟨⟨Nat.div_pos (Nat.le_of_dvd hb1 hcb) hc1, (Nat.div_le_self b c).trans hbM⟩,
            hb_odd.of_dvd_nat (Nat.div_dvd_of_dvd hcb)⟩⟩
      have hle_Q := (hexp.trans_eq himg_eq).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_Q fun y hy _ => by
          have hy2 := Finset.mem_filter.mp (Finset.mem_product.mp hy).2
          have hnM : y.2 ≤ M := (Finset.mem_Icc.mp hy2.1).2
          have hn_pos : (0 : ℝ) < (y.2 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hy2.1).1
          have hlog_nn : 0 ≤ Real.log (X / (y.2 : ℝ)) := Real.log_nonneg ((one_le_div hn_pos).mpr
            ((by exact_mod_cast hnM : (y.2 : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le hX_pos.le)))
          exact mul_nonneg (BuchstabSwitching.kappa_nonneg y.1) (by positivity))
      have hprod_eq :
          ∑ y ∈ Q_dst, BuchstabSwitching.kappa y.1 *
              ((1 / (y.2 : ℝ)) * ((1 / 2 : ℝ) * Real.log (X / (y.2 : ℝ)) + (k : ℝ)) ^ k) =
          (∑ c ∈ Finset.Icc 1 M, BuchstabSwitching.kappa c) *
            ∑ n ∈ (Finset.Icc 1 M).filter Odd,
              (1 / (n : ℝ)) * ((1 / 2 : ℝ) * Real.log (X / (n : ℝ)) + (k : ℝ)) ^ k := by
        dsimp only [Q_dst]
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp only
        exact (Finset.mul_sum _ _ _).symm
      have hodd_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 M).filter Odd,
          (1 / (n : ℝ)) * ((1 / 2 : ℝ) * Real.log (X / (n : ℝ)) + (k : ℝ)) ^ k := by
        refine Finset.sum_nonneg fun n hn => ?_
        have hnM : n ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have hlog_nn : 0 ≤ Real.log (X / (n : ℝ)) := Real.log_nonneg ((one_le_div hn_pos).mpr
          ((by exact_mod_cast hnM : (n : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le hX_pos.le)))
        positivity
      rw [hprod_eq] at hle_Q
      exact hle_Q.trans (mul_le_mul_of_nonneg_right
        (BuchstabSwitching.sum_kappa_le_H_tilde (Finset.Icc 1 M)) hodd_nn)
    -- Step 5: Combine with sum_odd_inv_mul_half_log_pow_le
    have hstep5 := sum_odd_inv_mul_half_log_pow_le k hX
    have hcoeff_nn : 0 ≤ BuchstabSwitching.H_tilde ^ k / (Nat.factorial k : ℝ) :=
      div_nonneg (pow_nonneg BuchstabSwitching.H_tilde_nonneg k) (Nat.cast_nonneg _)
    calc ∑ m ∈ S_all, (((k + 1 : ℕ) : ℝ) ^ m.primeFactors.card) / (Nat.totient m : ℝ)
        ≤ (BuchstabSwitching.H_tilde ^ k / (Nat.factorial k : ℝ)) *
            (BuchstabSwitching.H_tilde *
              (((1 / 2 : ℝ) * Real.log X + ((k + 1 : ℕ) : ℝ)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))) :=
          hstep2.trans (hstep3.trans (mul_le_mul_of_nonneg_left
            (hstep4.trans (mul_le_mul_of_nonneg_left hstep5 BuchstabSwitching.H_tilde_nonneg))
            hcoeff_nn))
      _ = BuchstabSwitching.H_tilde ^ (k + 1) *
            ((1 / 2 : ℝ) * Real.log X + ((k + 1 : ℕ) : ℝ)) ^ (k + 1) /
              (Nat.factorial (k + 1) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
          ring

private lemma integral_sub_rpow_neg_three_halves_le :
    ∫ t in (1 / 50 : ℝ)..(49 / 50 : ℝ), (1 - t) ^ (-(3 / 2 : ℝ)) ≤ 15 := by
  have heq := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (1 : ℝ)
    (a := (1 / 50 : ℝ)) (b := (49 / 50 : ℝ))
  have ha : (1 : ℝ) - 49 / 50 = 1 / 50 := by norm_num
  have hb : (1 : ℝ) - 1 / 50 = 49 / 50 := by norm_num
  rw [ha, hb] at heq
  rw [heq]
  have hd : ∀ u ∈ Set.uIcc (1 / 50 : ℝ) (49 / 50 : ℝ),
      HasDerivAt (fun x : ℝ => -(2 : ℝ) * x ^ (-(1 / 2 : ℝ))) (u ^ (-(3 / 2 : ℝ))) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    exact ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hu_pos.ne')).const_mul
      (-(2 : ℝ))).congr_deriv (by norm_num; ring)
  have hint : IntervalIntegrable (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) volume (1 / 50) (49 / 50) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)]
    intro u hu
    exact (Real.continuousAt_rpow_const u _ (Or.inl (lt_of_lt_of_le (by norm_num) hu.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have h50 : (1 / 50 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 15 / 2 := by
    refine rpow_le_of_pow_le_local (n := 2) (by positivity) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 50)]
    norm_num
  have h49_nn : 0 ≤ (49 / 50 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  linarith

/-- Smooth weight `((log N) * bochnerReflected u + bochnerLogReflected u) / log(X * u)`
matching `smoothedPrimeWeight bochnerKernel N (N - m * p) / log p` at `u = p / X`. -/
def bochnerLogDivKernel (N : ℕ) (X u : ℝ) : ℝ :=
  if 1 / 100 < u then
    ((Real.log (N : ℝ)) * bochnerReflected u + bochnerLogReflected u) / Real.log (X * u)
  else 0

lemma bochnerLogDivKernel_supp_lo {N : ℕ} {X u : ℝ} (hu : u ≤ 1 / 50) :
    bochnerLogDivKernel N X u = 0 := by
  unfold bochnerLogDivKernel
  split_ifs with h
  · rw [bochnerReflected_supp_lo hu, bochnerLogReflected_supp_lo hu]; simp
  · rfl

lemma bochnerLogDivKernel_supp_hi {N : ℕ} {X u : ℝ} (hu : 49 / 50 ≤ u) :
    bochnerLogDivKernel N X u = 0 := by
  unfold bochnerLogDivKernel
  split_ifs with h
  · rw [bochnerReflected_supp_hi hu, bochnerLogReflected_supp_hi hu]; simp
  · rfl

lemma bochnerLogDivKernel_contDiff_two {N : ℕ} {X : ℝ} (hX : 1000 ≤ X) :
    ContDiff ℝ 2 (bochnerLogDivKernel N X) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hlt : x < 1 / 50
  · have hev : bochnerLogDivKernel N X =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      exact bochnerLogDivKernel_supp_lo (mem_Iio.mp hu).le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hlt
    have hx_gt : (1 / 100 : ℝ) < x := by linarith
    have hev : bochnerLogDivKernel N X =ᶠ[𝓝 x]
        (fun u => ((Real.log (N : ℝ)) * bochnerReflected u + bochnerLogReflected u) *
          (Real.log (X * u))⁻¹) := by
      filter_upwards [Ioi_mem_nhds hx_gt] with u hu
      unfold bochnerLogDivKernel
      rw [ite_eq_left (mem_Ioi.mp hu), div_eq_mul_inv]
    have hnum : ContDiffAt ℝ 2
        (fun u => (Real.log (N : ℝ)) * bochnerReflected u + bochnerLogReflected u) x :=
      (contDiffAt_const.mul bochnerReflected_contDiff_two.contDiffAt).add
        bochnerLogReflected_contDiff_two.contDiffAt
    have hXx_gt1 : 1 < X * x := by nlinarith
    have hlog_ne : Real.log (X * x) ≠ 0 := (Real.log_pos hXx_gt1).ne'
    have hden : ContDiffAt ℝ 2 (fun u => (Real.log (X * u))⁻¹) x := by
      have hlog : ContDiffAt ℝ 2 (fun u => Real.log (X * u)) x :=
        (Real.contDiffAt_log.mpr (by linarith : X * x ≠ 0)).comp x
          (contDiffAt_const.mul contDiffAt_id)
      exact hlog.inv hlog_ne
    exact (hnum.mul hden).congr_of_eventuallyEq hev

private lemma log_ten_pow_ten_ge_twenty : (20 : ℝ) ≤ Real.log ((10 : ℝ) ^ (10 : ℕ)) := by
  have h1 : Real.exp 20 ≤ (10 : ℝ) ^ (10 : ℕ) := by
    have he2 : Real.exp 2 ≤ 10 := by
      have h := Real.exp_one_lt_d9
      have hpos := (Real.exp_pos 1).le
      have hsq : (Real.exp 1) ^ (2 : ℕ) ≤ 10 := by nlinarith
      rw [← Real.exp_nat_mul] at hsq
      simpa using hsq
    have hpow := pow_le_pow_left₀ (Real.exp_pos 2).le he2 10
    rw [← Real.exp_nat_mul] at hpow
    have h20 : ((10 : ℕ) : ℝ) * 2 = 20 := by norm_num
    rw [h20] at hpow
    exact hpow
  rw [← Real.log_exp 20]
  exact Real.log_le_log (Real.exp_pos 20) h1

lemma abs_bochnerLogDivKernel_le {N : ℕ} {X : ℝ}
    (hN : 10 ^ 10 ≤ N) (hX : (10 : ℝ) ^ (20 : ℕ) ≤ X) (hNX : (N : ℝ) ≤ (X / 50) ^ 4) (u : ℝ) :
    |bochnerLogDivKernel N X u| ≤ 24 := by
  by_cases hlo : u ≤ 1 / 50
  · rw [bochnerLogDivKernel_supp_lo hlo, abs_zero]; norm_num
  · by_cases hhi : 49 / 50 ≤ u
    · rw [bochnerLogDivKernel_supp_hi hhi, abs_zero]; norm_num
    · push Not at hlo hhi
      have hlogN_ge20 : (20 : ℝ) ≤ Real.log (N : ℝ) :=
        log_ten_pow_ten_ge_twenty.trans (Real.log_le_log (by positivity) (by exact_mod_cast hN))
      have hXu_ge : X / 50 ≤ X * u := by nlinarith
      have hX50_pos : 0 < X / 50 := by linarith
      have hlogXu_ge : (1 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log (X * u) := by
        have h1 : Real.log (N : ℝ) ≤ 4 * Real.log (X / 50) := by
          have h := Real.log_le_log (by exact_mod_cast (by lia : 0 < N)) hNX
          rwa [Real.log_pow] at h
        have h2 : Real.log (X / 50) ≤ Real.log (X * u) := Real.log_le_log hX50_pos hXu_ge
        linarith
      have hlogXu_pos : 0 < Real.log (X * u) := by linarith
      unfold bochnerLogDivKernel
      rw [ite_eq_left (by linarith : (1 / 100 : ℝ) < u), abs_div, abs_of_pos hlogXu_pos]
      have hnum : |(Real.log (N : ℝ)) * bochnerReflected u + bochnerLogReflected u| ≤
          6 * Real.log (N : ℝ) := by
        have h1 : |bochnerReflected u| ≤ 47 / 10 := by
          unfold bochnerReflected
          rw [abs_of_nonneg (SmoothExplicitFormula.bochnerKernel_nonneg _)]
          exact SmoothExplicitFormula.bochnerKernel_le _
        have h2 : |bochnerLogReflected u| ≤ 94 / 5 := by
          unfold bochnerLogReflected
          rw [ite_eq_left (by linarith), abs_mul,
            abs_of_nonneg (SmoothExplicitFormula.bochnerKernel_nonneg _)]
          have hlog := abs_log_le_four_of_mem_Icc (u := 1 - u) ⟨by linarith, by linarith⟩
          have hK := SmoothExplicitFormula.bochnerKernel_le (1 - u)
          nlinarith [SmoothExplicitFormula.bochnerKernel_nonneg (1 - u), abs_nonneg (Real.log (1 - u))]
        have htri := abs_add_le ((Real.log (N : ℝ)) * bochnerReflected u) (bochnerLogReflected u)
        rw [abs_mul, abs_of_pos (by linarith : 0 < Real.log (N : ℝ))] at htri
        nlinarith
      rw [div_le_iff₀ hlogXu_pos]
      nlinarith

set_option maxHeartbeats 400000 in
lemma integral_abs_deriv2_bochnerLogDivKernel_le {N : ℕ} {X : ℝ}
    (hN : 10 ^ 10 ≤ N) (hX : (10 : ℝ) ^ (20 : ℕ) ≤ X) (hNX : (N : ℝ) ≤ (X / 50) ^ 4) :
    ∫ u in (0 : ℝ)..1, |deriv (deriv (bochnerLogDivKernel N X)) u| ≤ 1600000 := by
  have hX1000 : 1000 ≤ X := le_trans (by norm_num) hX
  have hcd := bochnerLogDivKernel_contDiff_two (N := N) hX1000
  have hc2 : Continuous (deriv (deriv (bochnerLogDivKernel N X))) :=
    (contDiff_one_deriv_of_contDiff_two hcd).continuous_deriv le_rfl
  have hlogN_ge20 : (20 : ℝ) ≤ Real.log (N : ℝ) :=
    log_ten_pow_ten_ge_twenty.trans (Real.log_le_log (by positivity) (by exact_mod_cast hN))
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  -- Vanishing outside [1/50, 49/50]
  have hzero_lo : ∫ u in (0 : ℝ)..(1 / 50 : ℝ), |deriv (deriv (bochnerLogDivKernel N X)) u| = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have hev : bochnerLogDivKernel N X =ᶠ[𝓝 u] 0 := by
      filter_upwards [Iio_mem_nhds hu.2] with v hv
      exact bochnerLogDivKernel_supp_lo (mem_Iio.mp hv).le
    have hd1 : deriv (bochnerLogDivKernel N X) =ᶠ[𝓝 u] 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with v hv; simpa using hv.deriv_eq
    simpa using hd1.deriv_eq
  have hzero_hi : ∫ u in (49 / 50 : ℝ)..1, |deriv (deriv (bochnerLogDivKernel N X)) u| = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    have hev : bochnerLogDivKernel N X =ᶠ[𝓝 u] 0 := by
      filter_upwards [Ioi_mem_nhds hu.1] with v hv
      exact bochnerLogDivKernel_supp_hi (mem_Ioi.mp hv).le
    have hd1 : deriv (bochnerLogDivKernel N X) =ᶠ[𝓝 u] 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with v hv; simpa using hv.deriv_eq
    simpa using hd1.deriv_eq
  have hsplit : ∫ u in (0 : ℝ)..1, |deriv (deriv (bochnerLogDivKernel N X)) u| =
      ∫ u in (1 / 50 : ℝ)..(49 / 50 : ℝ), |deriv (deriv (bochnerLogDivKernel N X)) u| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc2.abs.intervalIntegrable 0 (49 / 50)) (hc2.abs.intervalIntegrable (49 / 50) 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc2.abs.intervalIntegrable 0 (1 / 50)) (hc2.abs.intervalIntegrable (1 / 50) (49 / 50)),
      hzero_lo, hzero_hi, zero_add, add_zero]
  rw [hsplit]
  -- Pointwise bound on [1/50, 49/50]
  let F : ℝ → ℝ := fun u => (Real.log (N : ℝ)) * bochnerReflected u + bochnerLogReflected u
  let L : ℝ → ℝ := fun u => (Real.log (X * u))⁻¹
  have hF_c2 : ContDiff ℝ 2 F :=
    (contDiff_const.mul bochnerReflected_contDiff_two).add bochnerLogReflected_contDiff_two
  have hF_d1 : Differentiable ℝ F := hF_c2.differentiable (by norm_num)
  have hF_d2 : Differentiable ℝ (deriv F) :=
    (contDiff_one_deriv_of_contDiff_two hF_c2).differentiable one_ne_zero
  have hK_d1 : Differentiable ℝ SmoothExplicitFormula.bochnerKernel :=
    SmoothExplicitFormula.bochnerKernel_admissible.contDiff_two.differentiable (by norm_num)
  have hK_d2 : Differentiable ℝ (deriv SmoothExplicitFormula.bochnerKernel) :=
    (contDiff_one_deriv_of_contDiff_two
      SmoothExplicitFormula.bochnerKernel_admissible.contDiff_two).differentiable one_ne_zero
  have hpt : ∀ u ∈ Icc (1 / 50 : ℝ) (49 / 50 : ℝ),
      |deriv (deriv (bochnerLogDivKernel N X)) u| ≤
        4800 * (1 - u) ^ (-(5 / 2 : ℝ)) + 28000 * (1 - u) ^ (-(3 / 2 : ℝ)) + 16800 := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    have h1mu_pos : 0 < 1 - u := by linarith [hu.2]
    have h1mu_Icc : 1 - u ∈ Icc (1 / 50 : ℝ) (49 / 50 : ℝ) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hXu_ge : X / 50 ≤ X * u := by nlinarith [hu.1]
    have hlogXu_ge : (1 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log (X * u) := by
      have h1 : Real.log (N : ℝ) ≤ 4 * Real.log (X / 50) := by
        have h := Real.log_le_log (by exact_mod_cast (by lia : 0 < N)) hNX
        rwa [Real.log_pow] at h
      linarith [Real.log_le_log (by linarith : 0 < X / 50) hXu_ge]
    have hlogXu_ge5 : 5 ≤ Real.log (X * u) := by linarith
    have hlogXu_pos : 0 < Real.log (X * u) := by linarith
    -- Express deriv and deriv² of bochnerLogDivKernel = F * L near u
    have hL_d1 : ∀ v : ℝ, (1 / 100 : ℝ) < v →
        HasDerivAt L (-(Real.log (X * v))⁻¹ ^ 2 * v⁻¹) v := by
      intro v hv
      have hv_pos : 0 < v := by linarith
      have hXv : 1 < X * v := by nlinarith
      have hlog_v : HasDerivAt (fun s : ℝ => Real.log (X * s)) v⁻¹ v := by
        have h := (Real.hasDerivAt_log (by linarith : X * v ≠ 0)).comp v
          ((hasDerivAt_id v).const_mul X)
        refine h.congr_deriv ?_
        field_simp [show X ≠ 0 by linarith, hv_pos.ne']
      exact ((hasDerivAt_inv (Real.log_pos hXv).ne').comp v hlog_v).congr_deriv (by rw [inv_pow])
    have hL_d2 : HasDerivAt (fun v => -(Real.log (X * v))⁻¹ ^ 2 * v⁻¹)
        ((2 * (Real.log (X * u))⁻¹ ^ 3 + (Real.log (X * u))⁻¹ ^ 2) * u⁻¹ ^ 2) u := by
      have hlog_u : HasDerivAt (fun s : ℝ => Real.log (X * s)) u⁻¹ u := by
        have h := (Real.hasDerivAt_log (by nlinarith : X * u ≠ 0)).comp u
          ((hasDerivAt_id u).const_mul X)
        refine h.congr_deriv ?_
        field_simp [show X ≠ 0 by linarith, hu_pos.ne']
      have hinvL : HasDerivAt L (-(Real.log (X * u))⁻¹ ^ 2 * u⁻¹) u :=
        hL_d1 u (by linarith [hu.1])
      have hsq : HasDerivAt (fun v => -(L v) ^ 2)
          (-(2 * L u * (-(Real.log (X * u))⁻¹ ^ 2 * u⁻¹))) u := by
        simpa [pow_one] using (hinvL.pow 2).fun_neg
      have hinv_u : HasDerivAt (fun v : ℝ => v⁻¹) (-(u⁻¹ ^ 2)) u :=
        (hasDerivAt_inv hu_pos.ne').congr_deriv (by rw [inv_pow])
      exact (hsq.fun_mul hinv_u).congr_deriv (by dsimp only [L]; ring)
    have hprod_d1 : ∀ v : ℝ, (1 / 100 : ℝ) < v →
        deriv (bochnerLogDivKernel N X) v =
          deriv F v * L v + F v * (-(Real.log (X * v))⁻¹ ^ 2 * v⁻¹) := by
      intro v hv
      have hev : bochnerLogDivKernel N X =ᶠ[𝓝 v] fun s => F s * L s := by
        filter_upwards [Ioi_mem_nhds hv] with s hs
        unfold bochnerLogDivKernel
        rw [ite_eq_left (mem_Ioi.mp hs), div_eq_mul_inv]
      rw [hev.deriv_eq]
      exact ((hF_d1.differentiableAt.hasDerivAt).fun_mul (hL_d1 v hv)).deriv
    have hprod_d2 : deriv (deriv (bochnerLogDivKernel N X)) u =
        deriv (deriv F) u * L u + 2 * deriv F u * (-(Real.log (X * u))⁻¹ ^ 2 * u⁻¹) +
          F u * ((2 * (Real.log (X * u))⁻¹ ^ 3 + (Real.log (X * u))⁻¹ ^ 2) * u⁻¹ ^ 2) := by
      have hev : deriv (bochnerLogDivKernel N X) =ᶠ[𝓝 u]
          fun v => deriv F v * L v + F v * (-(Real.log (X * v))⁻¹ ^ 2 * v⁻¹) := by
        filter_upwards [Ioi_mem_nhds (by linarith [hu.1] : (1 / 100 : ℝ) < u)] with v hv
        exact hprod_d1 v (mem_Ioi.mp hv)
      rw [hev.deriv_eq]
      have h1 := (hF_d2.differentiableAt.hasDerivAt).fun_mul (hL_d1 u (by linarith [hu.1]))
      have h2 := (hF_d1.differentiableAt.hasDerivAt).fun_mul hL_d2
      rw [(h1.fun_add h2).deriv]
      ring
    -- Bounds on L, L', L''
    have hL0 : 0 ≤ L u ∧ L u ≤ 4 / Real.log (N : ℝ) := by
      dsimp only [L]
      refine ⟨inv_nonneg.mpr hlogXu_pos.le, ?_⟩
      rw [le_div_iff₀ hlogN_pos, inv_mul_eq_div, div_le_iff₀ hlogXu_pos]
      linarith
    have hinv_u_le : u⁻¹ ≤ 50 := by rw [inv_le_comm₀ hu_pos (by norm_num)]; linarith [hu.1]
    have hinv_log_le : (Real.log (X * u))⁻¹ ≤ 1 / 5 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hlogXu_ge5
    have hL1 : |-(Real.log (X * u))⁻¹ ^ 2 * u⁻¹| ≤ 40 / Real.log (N : ℝ) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (inv_nonneg.mpr hu_pos.le)]
      have hsq : (Real.log (X * u))⁻¹ ^ 2 ≤ (4 / Real.log (N : ℝ)) * (1 / 5) := by
        rw [sq]; exact mul_le_mul hL0.2 hinv_log_le (by positivity) (by positivity)
      calc (Real.log (X * u))⁻¹ ^ 2 * u⁻¹
          ≤ ((4 / Real.log (N : ℝ)) * (1 / 5)) * 50 :=
            mul_le_mul hsq hinv_u_le (by positivity) (by positivity)
        _ = 40 / Real.log (N : ℝ) := by ring
    have hL2 : |(2 * (Real.log (X * u))⁻¹ ^ 3 + (Real.log (X * u))⁻¹ ^ 2) * u⁻¹ ^ 2| ≤
        2800 / Real.log (N : ℝ) := by
      have hnn : 0 ≤ (2 * (Real.log (X * u))⁻¹ ^ 3 + (Real.log (X * u))⁻¹ ^ 2) * u⁻¹ ^ 2 := by
        positivity
      rw [abs_of_nonneg hnn]
      have hcube : (Real.log (X * u))⁻¹ ^ 3 ≤ (4 / Real.log (N : ℝ)) * (1 / 25) := by
        have h1 : (Real.log (X * u))⁻¹ ^ 2 ≤ 1 / 25 := by
          have := pow_le_pow_left₀ (by positivity) hinv_log_le 2
          linarith [show (1 / 5 : ℝ) ^ (2 : ℕ) = 1 / 25 by norm_num]
        calc (Real.log (X * u))⁻¹ ^ 3 = (Real.log (X * u))⁻¹ * (Real.log (X * u))⁻¹ ^ 2 := by ring
          _ ≤ (4 / Real.log (N : ℝ)) * (1 / 25) := mul_le_mul hL0.2 h1 (by positivity) (by positivity)
      have hsq : (Real.log (X * u))⁻¹ ^ 2 ≤ (4 / Real.log (N : ℝ)) * (1 / 5) := by
        rw [sq]; exact mul_le_mul hL0.2 hinv_log_le (by positivity) (by positivity)
      have hu2 : u⁻¹ ^ 2 ≤ 2500 := by
        have := pow_le_pow_left₀ (by positivity) hinv_u_le 2
        linarith [show (50 : ℝ) ^ (2 : ℕ) = 2500 by norm_num]
      have hbr : 2 * (Real.log (X * u))⁻¹ ^ 3 + (Real.log (X * u))⁻¹ ^ 2 ≤
          (4 / Real.log (N : ℝ)) * (7 / 25) := by linarith
      calc (2 * (Real.log (X * u))⁻¹ ^ 3 + (Real.log (X * u))⁻¹ ^ 2) * u⁻¹ ^ 2
          ≤ ((4 / Real.log (N : ℝ)) * (7 / 25)) * 2500 :=
            mul_le_mul hbr hu2 (by positivity) (by positivity)
        _ = 2800 / Real.log (N : ℝ) := by ring
    -- Bounds on F, F', F''
    have hF0 : |F u| ≤ 6 * Real.log (N : ℝ) := by
      dsimp only [F]
      have h1 : |bochnerReflected u| ≤ 47 / 10 := by
        unfold bochnerReflected
        rw [abs_of_nonneg (SmoothExplicitFormula.bochnerKernel_nonneg _)]
        exact SmoothExplicitFormula.bochnerKernel_le _
      have h2 : |bochnerLogReflected u| ≤ 94 / 5 := by
        unfold bochnerLogReflected
        rw [ite_eq_left (by linarith [hu.2]), abs_mul,
          abs_of_nonneg (SmoothExplicitFormula.bochnerKernel_nonneg _)]
        have hlog := abs_log_le_four_of_mem_Icc h1mu_Icc
        have hK := SmoothExplicitFormula.bochnerKernel_le (1 - u)
        nlinarith [SmoothExplicitFormula.bochnerKernel_nonneg (1 - u), abs_nonneg (Real.log (1 - u))]
      have htri := abs_add_le ((Real.log (N : ℝ)) * bochnerReflected u) (bochnerLogReflected u)
      rw [abs_mul, abs_of_pos hlogN_pos] at htri
      nlinarith
    have hK_bd := deriv_bochnerKernel_rpow_bounds h1mu_Icc
    have href_d1 : deriv bochnerReflected u = -deriv SmoothExplicitFormula.bochnerKernel (1 - u) := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      have h2 : HasDerivAt (fun y : ℝ => SmoothExplicitFormula.bochnerKernel (1 - y))
          (deriv SmoothExplicitFormula.bochnerKernel (1 - u) * (-1)) u :=
        (hK_d1.differentiableAt.hasDerivAt).comp u hsub
      change deriv (fun y : ℝ => SmoothExplicitFormula.bochnerKernel (1 - y)) u = _
      simpa using h2.deriv
    have href_d2 : deriv (deriv bochnerReflected) u = deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - u) := by
      have hd1_fn : deriv bochnerReflected = fun x => -deriv SmoothExplicitFormula.bochnerKernel (1 - x) := by
        ext x
        have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
        have h2 : HasDerivAt (fun y : ℝ => SmoothExplicitFormula.bochnerKernel (1 - y))
            (deriv SmoothExplicitFormula.bochnerKernel (1 - x) * (-1)) x :=
          (hK_d1.differentiableAt.hasDerivAt).comp x hsub
        change deriv (fun y : ℝ => SmoothExplicitFormula.bochnerKernel (1 - y)) x = _
        simpa using h2.deriv
      rw [hd1_fn]
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      have h2 : HasDerivAt (fun y : ℝ => -deriv SmoothExplicitFormula.bochnerKernel (1 - y))
          (-(deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - u) * (-1))) u :=
        ((hK_d2.differentiableAt.hasDerivAt).comp u hsub).fun_neg
      simpa using h2.deriv
    have hlogref_d1 : ∀ x : ℝ, x < 1 →
        deriv bochnerLogReflected x =
          -((1 - x)⁻¹ * SmoothExplicitFormula.bochnerKernel (1 - x) +
            Real.log (1 - x) * deriv SmoothExplicitFormula.bochnerKernel (1 - x)) := by
      intro x hx
      have h1mx : 0 < 1 - x := by linarith
      have hev : bochnerLogReflected =ᶠ[𝓝 x]
          (fun y => Real.log (1 - y) * SmoothExplicitFormula.bochnerKernel (1 - y)) := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        unfold bochnerLogReflected; rw [ite_eq_left (mem_Iio.mp hy)]
      rw [hev.deriv_eq]
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
        (Real.hasDerivAt_log h1mx.ne').comp x hsub
      have hK : HasDerivAt (fun y : ℝ => SmoothExplicitFormula.bochnerKernel (1 - y))
          (deriv SmoothExplicitFormula.bochnerKernel (1 - x) * (-1)) x :=
        (hK_d1.differentiableAt.hasDerivAt).comp x hsub
      rw [(hlog.fun_mul hK).deriv]; ring
    have hlogref_d2 : deriv (deriv bochnerLogReflected) u =
        -(1 - u)⁻¹ ^ 2 * SmoothExplicitFormula.bochnerKernel (1 - u) +
          2 * (1 - u)⁻¹ * deriv SmoothExplicitFormula.bochnerKernel (1 - u) +
          Real.log (1 - u) * deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - u) := by
      have hev : deriv bochnerLogReflected =ᶠ[𝓝 u]
          (fun x => -((1 - x)⁻¹ * SmoothExplicitFormula.bochnerKernel (1 - x) +
            Real.log (1 - x) * deriv SmoothExplicitFormula.bochnerKernel (1 - x))) := by
        filter_upwards [Iio_mem_nhds (by linarith [hu.2] : u < 1)] with x hx
        exact hlogref_d1 x (mem_Iio.mp hx)
      rw [hev.deriv_eq]
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      have hinv : HasDerivAt (fun y : ℝ => (1 - y)⁻¹) (-(1 - u)⁻¹ ^ 2 * (-1)) u :=
        ((hasDerivAt_inv h1mu_pos.ne').comp u hsub).congr_deriv (by rw [inv_pow])
      have hK : HasDerivAt (fun y : ℝ => SmoothExplicitFormula.bochnerKernel (1 - y))
          (deriv SmoothExplicitFormula.bochnerKernel (1 - u) * (-1)) u :=
        (hK_d1.differentiableAt.hasDerivAt).comp u hsub
      have hlog : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((1 - u)⁻¹ * (-1)) u :=
        (Real.hasDerivAt_log h1mu_pos.ne').comp u hsub
      have hK' : HasDerivAt (fun y : ℝ => deriv SmoothExplicitFormula.bochnerKernel (1 - y))
          (deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - u) * (-1)) u :=
        (hK_d2.differentiableAt.hasDerivAt).comp u hsub
      rw [(((hinv.fun_mul hK).fun_add (hlog.fun_mul hK')).fun_neg).deriv]; ring
    have hF1_eq : deriv F u = Real.log (N : ℝ) * deriv bochnerReflected u + deriv bochnerLogReflected u := by
      have hd1 := ((bochnerReflected_contDiff_two.differentiable (by norm_num) u).hasDerivAt.const_mul
        (Real.log (N : ℝ))).fun_add
        (bochnerLogReflected_contDiff_two.differentiable (by norm_num) u).hasDerivAt
      exact hd1.deriv
    have hF2_eq : deriv (deriv F) u =
        Real.log (N : ℝ) * deriv (deriv bochnerReflected) u + deriv (deriv bochnerLogReflected) u := by
      have hev : deriv F = fun x => Real.log (N : ℝ) * deriv bochnerReflected x + deriv bochnerLogReflected x := by
        ext x
        exact (((bochnerReflected_contDiff_two.differentiable (by norm_num) x).hasDerivAt.const_mul
          (Real.log (N : ℝ))).fun_add
          (bochnerLogReflected_contDiff_two.differentiable (by norm_num) x).hasDerivAt).deriv
      rw [hev]
      have hd2 := (((contDiff_one_deriv_of_contDiff_two bochnerReflected_contDiff_two).differentiable
          one_ne_zero u).hasDerivAt.const_mul (Real.log (N : ℝ))).fun_add
        ((contDiff_one_deriv_of_contDiff_two bochnerLogReflected_contDiff_two).differentiable
          one_ne_zero u).hasDerivAt
      exact hd2.deriv
    have h1mu_inv_le32 : (1 - u)⁻¹ ≤ (1 - u) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge h1mu_pos (by linarith [hu.1]) (by norm_num)
    have h1mu_inv2_le52 : (1 - u)⁻¹ ^ 2 ≤ (1 - u) ^ (-(5 / 2 : ℝ)) := by
      have h1 : (1 - u)⁻¹ ^ 2 = (1 - u) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul h1mu_pos.le]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_ge h1mu_pos (by linarith [hu.1]) (by norm_num)
    have h1mu_inv_32 : (1 - u)⁻¹ * (1 - u) ^ (-(3 / 2 : ℝ)) = (1 - u) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h1mu_pos]; norm_num
    have hlog1mu := abs_log_le_four_of_mem_Icc h1mu_Icc
    have hF1 : |deriv F u| ≤ 350 * Real.log (N : ℝ) * (1 - u) ^ (-(3 / 2 : ℝ)) := by
      rw [hF1_eq, href_d1, hlogref_d1 u (by linarith [hu.2])]
      have hK0 : SmoothExplicitFormula.bochnerKernel (1 - u) ≤ 47 / 10 :=
        SmoothExplicitFormula.bochnerKernel_le (1 - u)
      have hK0_nn : 0 ≤ SmoothExplicitFormula.bochnerKernel (1 - u) :=
        SmoothExplicitFormula.bochnerKernel_nonneg (1 - u)
      have h1 : |Real.log (N : ℝ) * -deriv SmoothExplicitFormula.bochnerKernel (1 - u)| ≤
          250 * Real.log (N : ℝ) * (1 - u) ^ (-(3 / 2 : ℝ)) := by
        rw [abs_mul, abs_neg, abs_of_pos hlogN_pos]
        have hm := mul_le_mul_of_nonneg_left hK_bd.1 hlogN_pos.le
        linarith
      have h2 : |((1 - u)⁻¹ * SmoothExplicitFormula.bochnerKernel (1 - u) +
          Real.log (1 - u) * deriv SmoothExplicitFormula.bochnerKernel (1 - u))| ≤
          1005 * (1 - u) ^ (-(3 / 2 : ℝ)) := by
        have ht := abs_add_le ((1 - u)⁻¹ * SmoothExplicitFormula.bochnerKernel (1 - u))
          (Real.log (1 - u) * deriv SmoothExplicitFormula.bochnerKernel (1 - u))
        rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr h1mu_pos.le), abs_of_nonneg hK0_nn] at ht
        have ha : (1 - u)⁻¹ * SmoothExplicitFormula.bochnerKernel (1 - u) ≤
            (47 / 10 : ℝ) * (1 - u) ^ (-(3 / 2 : ℝ)) := by
          have hm := mul_le_mul h1mu_inv_le32 hK0 hK0_nn (Real.rpow_nonneg h1mu_pos.le _)
          linarith
        have hb : |Real.log (1 - u)| * |deriv SmoothExplicitFormula.bochnerKernel (1 - u)| ≤
            1000 * (1 - u) ^ (-(3 / 2 : ℝ)) := by
          have hm := mul_le_mul hlog1mu hK_bd.1 (abs_nonneg _) (by norm_num)
          linarith
        linarith [Real.rpow_nonneg h1mu_pos.le (-(3 / 2 : ℝ))]
      have htri := abs_add_le
        (Real.log (N : ℝ) * -deriv SmoothExplicitFormula.bochnerKernel (1 - u))
        (-((1 - u)⁻¹ * SmoothExplicitFormula.bochnerKernel (1 - u) +
          Real.log (1 - u) * deriv SmoothExplicitFormula.bochnerKernel (1 - u)))
      rw [abs_neg] at htri
      have h1005 : 1005 * (1 - u) ^ (-(3 / 2 : ℝ)) ≤
          100 * Real.log (N : ℝ) * (1 - u) ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1mu_pos.le _)
      linarith
    have hF2 : |deriv (deriv F) u| ≤ 1200 * Real.log (N : ℝ) * (1 - u) ^ (-(5 / 2 : ℝ)) := by
      rw [hF2_eq, href_d2, hlogref_d2]
      have hK0 : SmoothExplicitFormula.bochnerKernel (1 - u) ≤ 47 / 10 :=
        SmoothExplicitFormula.bochnerKernel_le (1 - u)
      have hK0_nn : 0 ≤ SmoothExplicitFormula.bochnerKernel (1 - u) :=
        SmoothExplicitFormula.bochnerKernel_nonneg (1 - u)
      have h1 : |Real.log (N : ℝ) * deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - u)| ≤
          900 * Real.log (N : ℝ) * (1 - u) ^ (-(5 / 2 : ℝ)) := by
        rw [abs_mul, abs_of_pos hlogN_pos]
        have hm := mul_le_mul_of_nonneg_left hK_bd.2 hlogN_pos.le
        linarith
      have h2 : |-(1 - u)⁻¹ ^ 2 * SmoothExplicitFormula.bochnerKernel (1 - u) +
          2 * (1 - u)⁻¹ * deriv SmoothExplicitFormula.bochnerKernel (1 - u) +
          Real.log (1 - u) * deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - u)| ≤
          4200 * (1 - u) ^ (-(5 / 2 : ℝ)) := by
        have ht1 : |-(1 - u)⁻¹ ^ 2 * SmoothExplicitFormula.bochnerKernel (1 - u)| ≤
            (47 / 10 : ℝ) * (1 - u) ^ (-(5 / 2 : ℝ)) := by
          rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hK0_nn]
          have hm := mul_le_mul h1mu_inv2_le52 hK0 hK0_nn (Real.rpow_nonneg h1mu_pos.le _)
          linarith
        have ht2 : |2 * (1 - u)⁻¹ * deriv SmoothExplicitFormula.bochnerKernel (1 - u)| ≤
            500 * (1 - u) ^ (-(5 / 2 : ℝ)) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (inv_nonneg.mpr h1mu_pos.le)]
          calc 2 * (1 - u)⁻¹ * |deriv SmoothExplicitFormula.bochnerKernel (1 - u)|
              ≤ 2 * (1 - u)⁻¹ * (250 * (1 - u) ^ (-(3 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left hK_bd.1 (by positivity)
            _ = 500 * ((1 - u)⁻¹ * (1 - u) ^ (-(3 / 2 : ℝ))) := by ring
            _ = 500 * (1 - u) ^ (-(5 / 2 : ℝ)) := by rw [h1mu_inv_32]
        have ht3 : |Real.log (1 - u) * deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - u)| ≤
            3600 * (1 - u) ^ (-(5 / 2 : ℝ)) := by
          rw [abs_mul]
          have hm := mul_le_mul hlog1mu hK_bd.2 (abs_nonneg _) (by norm_num)
          linarith
        have htri1 := abs_add_le
          (-(1 - u)⁻¹ ^ 2 * SmoothExplicitFormula.bochnerKernel (1 - u) +
            2 * (1 - u)⁻¹ * deriv SmoothExplicitFormula.bochnerKernel (1 - u))
          (Real.log (1 - u) * deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - u))
        have htri2 := abs_add_le
          (-(1 - u)⁻¹ ^ 2 * SmoothExplicitFormula.bochnerKernel (1 - u))
          (2 * (1 - u)⁻¹ * deriv SmoothExplicitFormula.bochnerKernel (1 - u))
        linarith [Real.rpow_nonneg h1mu_pos.le (-(5 / 2 : ℝ))]
      have htri := abs_add_le
        (Real.log (N : ℝ) * deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - u))
        (-(1 - u)⁻¹ ^ 2 * SmoothExplicitFormula.bochnerKernel (1 - u) +
          2 * (1 - u)⁻¹ * deriv SmoothExplicitFormula.bochnerKernel (1 - u) +
          Real.log (1 - u) * deriv (deriv SmoothExplicitFormula.bochnerKernel) (1 - u))
      have h4200 : 4200 * (1 - u) ^ (-(5 / 2 : ℝ)) ≤
          300 * Real.log (N : ℝ) * (1 - u) ^ (-(5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1mu_pos.le _)
      linarith
    -- Assemble product-rule bound
    rw [hprod_d2]
    have ha : |deriv (deriv F) u * L u| ≤ 4800 * (1 - u) ^ (-(5 / 2 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hL0.1]
      calc |deriv (deriv F) u| * L u
          ≤ (1200 * Real.log (N : ℝ) * (1 - u) ^ (-(5 / 2 : ℝ))) * (4 / Real.log (N : ℝ)) :=
            mul_le_mul hF2 hL0.2 hL0.1 (by positivity)
        _ = 4800 * (1 - u) ^ (-(5 / 2 : ℝ)) := by field_simp [hlogN_pos.ne']; ring
    have hb : |2 * deriv F u * (-(Real.log (X * u))⁻¹ ^ 2 * u⁻¹)| ≤
        28000 * (1 - u) ^ (-(3 / 2 : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |deriv F u| * |-(Real.log (X * u))⁻¹ ^ 2 * u⁻¹|
          ≤ 2 * (350 * Real.log (N : ℝ) * (1 - u) ^ (-(3 / 2 : ℝ))) * (40 / Real.log (N : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hF1 (by norm_num)) hL1 (abs_nonneg _) (by positivity)
        _ = 28000 * (1 - u) ^ (-(3 / 2 : ℝ)) := by field_simp [hlogN_pos.ne']; ring
    have hc : |F u * ((2 * (Real.log (X * u))⁻¹ ^ 3 + (Real.log (X * u))⁻¹ ^ 2) * u⁻¹ ^ 2)| ≤ 16800 := by
      rw [abs_mul]
      calc |F u| * |(2 * (Real.log (X * u))⁻¹ ^ 3 + (Real.log (X * u))⁻¹ ^ 2) * u⁻¹ ^ 2|
          ≤ (6 * Real.log (N : ℝ)) * (2800 / Real.log (N : ℝ)) :=
            mul_le_mul hF0 hL2 (abs_nonneg _) (by positivity)
        _ = 16800 := by field_simp [hlogN_pos.ne']; ring
    have htri1 := abs_add_le
      (deriv (deriv F) u * L u + 2 * deriv F u * (-(Real.log (X * u))⁻¹ ^ 2 * u⁻¹))
      (F u * ((2 * (Real.log (X * u))⁻¹ ^ 3 + (Real.log (X * u))⁻¹ ^ 2) * u⁻¹ ^ 2))
    have htri2 := abs_add_le
      (deriv (deriv F) u * L u)
      (2 * deriv F u * (-(Real.log (X * u))⁻¹ ^ 2 * u⁻¹))
    linarith
  -- Integrate the pointwise bound over [1/50, 49/50]
  have hc_52 : ContinuousOn (fun u : ℝ => 4800 * (1 - u) ^ (-(5 / 2 : ℝ))) (Icc (1 / 50) (49 / 50)) := by
    refine continuousOn_const.mul fun u hu => ?_
    exact ((Real.continuousAt_rpow_const (1 - u) _ (Or.inl (by linarith [hu.2]))).comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hc_32 : ContinuousOn (fun u : ℝ => 28000 * (1 - u) ^ (-(3 / 2 : ℝ))) (Icc (1 / 50) (49 / 50)) := by
    refine continuousOn_const.mul fun u hu => ?_
    exact ((Real.continuousAt_rpow_const (1 - u) _ (Or.inl (by linarith [hu.2]))).comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hint_52 := hc_52.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)
  have hint_32 := hc_32.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)
  have hint_c : IntervalIntegrable (fun _ : ℝ => (16800 : ℝ)) volume (1 / 50) (49 / 50) :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)
    (hc2.abs.intervalIntegrable _ _) ((hint_52.add hint_32).add hint_c) hpt
  rw [intervalIntegral.integral_add (hint_52.add hint_32) hint_c,
    intervalIntegral.integral_add hint_52 hint_32,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith [integral_sub_rpow_neg_five_halves_le, integral_sub_rpow_neg_three_halves_le]

private lemma sum_inv_sqrt_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      have hm1_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsq_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
      have hdiff_sq : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring]
      rw [div_le_iff₀ hm1_pos]
      nlinarith
    linarith

private lemma sum_inv_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M with
  | zero => lia
  | succ m ih =>
    rcases eq_or_lt_of_le hM with heq | hgt
    · have hm0 : m = 0 := by lia
      subst hm0; simp
    · have hm1 : 1 ≤ m := by lia
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
      rw [hIcc, Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hratio_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
        have hlog := Real.one_sub_inv_le_log_of_pos hratio_pos
        rw [Real.log_div (by positivity) hm_pos.ne', inv_div] at hlog
        have heq : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          field_simp [show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity]
          push_cast; ring
        linarith
      linarith [ih hm1]

private lemma card_primeFactors_ge_le_three {N y : ℕ} (hN : 1 ≤ N) (hy : 2 ≤ y) (hNy : N ≤ y ^ 3) :
    (N.primeFactors.filter (y ≤ ·)).card ≤ 3 := by
  let S := N.primeFactors.filter (y ≤ ·)
  have hpow : y ^ S.card ≤ N := by
    have h1 : y ^ S.card = ∏ _p ∈ S, y := by rw [Finset.prod_const]
    have h2 : ∏ _p ∈ S, y ≤ ∏ p ∈ S, p :=
      Finset.prod_le_prod fun p hp => (Finset.mem_filter.mp hp).2
    have h3 : (∏ p ∈ S, p) ∣ N := by
      have hdvd : (∏ p ∈ S, p) ∣ (∏ p ∈ N.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset S N.primeFactors id (Finset.filter_subset _ _)
      exact hdvd.trans (Nat.prod_primeFactors_dvd N)
    exact (h1 ▸ h2).trans (Nat.le_of_dvd hN h3)
  exact (Nat.pow_le_pow_iff_right (by lia : 1 < y)).mp (hpow.trans hNy)

/-- Unordered `(p₁, p₂, p₃)` triples with `z ≤ p₁ < y`, `y ≤ p₂`, `y ≤ p₃`, `p₁ p₂ p₃ < N`,
coprime to `N`. -/
def bTriplesUnord (N z y : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Ico z y) ×ˢ ((Finset.Ico y N) ×ˢ (Finset.Ico y N))).filter
    fun ⟨p₁, p₂, p₃⟩ => p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ ¬ p₁ ∣ N ∧ ¬ p₂ ∣ N ∧ ¬ p₃ ∣ N ∧
      p₁ * p₂ * p₃ < N

/-- Diagonal triples `(p₁, p₂)` with `p₂ = p₃` in `bTriples N z y`. -/
def bTriplesDiag (N z y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico z y) ×ˢ (Finset.Ico y N)).filter
    fun ⟨p₁, p₂⟩ => p₁.Prime ∧ p₂.Prime ∧ ¬ p₁ ∣ N ∧ ¬ p₂ ∣ N ∧ p₁ * p₂ * p₂ < N

/-- Exact symmetrization identity `2 * bTripleCharSum = Unord + Diag`. -/
lemma two_mul_bTripleCharSum_eq_unord_add_diag (W : ℕ → ℝ) (N z y r : ℕ)
    (ψ : DirichletCharacter ℂ r) :
    (2 : ℂ) * bTripleCharSum W N z y r ψ =
      (∑ t ∈ bTriplesUnord N z y,
          (W (N - t.1 * t.2.1 * t.2.2) : ℂ) * ψ ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod r)) +
        ∑ t ∈ bTriplesDiag N z y,
          (W (N - t.1 * t.2 * t.2) : ℂ) * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r) := by
  let f : ℕ × ℕ × ℕ → ℂ := fun t =>
    (W (N - t.1 * t.2.1 * t.2.2) : ℂ) * ψ ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod r)
  have hle_eq : BuchstabSwitchingK2.bTriples N z y = (bTriplesUnord N z y).filter (fun t => t.2.1 ≤ t.2.2) := by
    ext ⟨p₁, p₂, p₃⟩
    simp only [BuchstabSwitchingK2.bTriples, bTriplesUnord, Finset.mem_filter,
      Finset.product_eq_sprod, Finset.mem_product]
    tauto
  have hsplit_unord : ∑ t ∈ bTriplesUnord N z y, f t =
      (∑ t ∈ (bTriplesUnord N z y).filter (fun t => t.2.1 ≤ t.2.2), f t) +
        ∑ t ∈ (bTriplesUnord N z y).filter (fun t => t.2.2 < t.2.1), f t := by
    have hnot : (bTriplesUnord N z y).filter (fun t => ¬ t.2.1 ≤ t.2.2) =
        (bTriplesUnord N z y).filter (fun t => t.2.2 < t.2.1) := by
      ext t; simp [not_le]
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  have hgt_eq_lt :
      ∑ t ∈ (bTriplesUnord N z y).filter (fun t => t.2.2 < t.2.1), f t =
      ∑ t ∈ (bTriplesUnord N z y).filter (fun t => t.2.1 < t.2.2), f t := by
    refine Finset.sum_bij (fun t _ => (t.1, t.2.2, t.2.1)) ?_ ?_ ?_ ?_
    · rintro ⟨p₁, p₂, p₃⟩ ht
      simp only [bTriplesUnord, Finset.mem_filter, Finset.mem_product] at ht ⊢
      rcases ht with ⟨⟨⟨h1, h2, h3⟩, hp1, hp2, hp3, hnd1, hnd2, hnd3, hmul⟩, hlt⟩
      refine ⟨⟨⟨h1, h3, h2⟩, hp1, hp3, hp2, hnd1, hnd3, hnd2, ?_⟩, hlt⟩
      linarith [show p₁ * p₃ * p₂ = p₁ * p₂ * p₃ by ring]
    · rintro ⟨a₁, a₂, a₃⟩ _ ⟨b₁, b₂, b₃⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1 (Prod.ext heq.2.2 heq.2.1)
    · rintro ⟨p₁, p₂, p₃⟩ ht
      refine ⟨(p₁, p₃, p₂), ?_, rfl⟩
      simp only [bTriplesUnord, Finset.mem_filter, Finset.mem_product] at ht ⊢
      rcases ht with ⟨⟨⟨h1, h2, h3⟩, hp1, hp2, hp3, hnd1, hnd2, hnd3, hmul⟩, hlt⟩
      refine ⟨⟨⟨h1, h3, h2⟩, hp1, hp3, hp2, hnd1, hnd3, hnd2, ?_⟩, hlt⟩
      linarith [show p₁ * p₃ * p₂ = p₁ * p₂ * p₃ by ring]
    · rintro ⟨p₁, p₂, p₃⟩ _
      dsimp only [f]
      rw [show p₁ * p₃ * p₂ = p₁ * p₂ * p₃ by ring]
  have hdiag_eq :
      ∑ t ∈ bTriplesDiag N z y, (W (N - t.1 * t.2 * t.2) : ℂ) * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r) =
      ∑ t ∈ (bTriplesUnord N z y).filter (fun t => t.2.1 = t.2.2), f t := by
    refine Finset.sum_bij (fun t _ => (t.1, t.2, t.2)) ?_ ?_ ?_ ?_
    · rintro ⟨p₁, p₂⟩ ht
      simp only [bTriplesDiag, bTriplesUnord, Finset.mem_filter, Finset.mem_product] at ht ⊢
      tauto
    · rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1 heq.2.1
    · rintro ⟨p₁, p₂, p₃⟩ ht
      simp only [bTriplesDiag, bTriplesUnord, Finset.mem_filter, Finset.mem_product] at ht ⊢
      rcases ht with ⟨⟨⟨h1, h2, _⟩, hp1, hp2, _, hnd1, hnd2, _, hmul⟩, rfl⟩
      exact ⟨(p₁, p₂), ⟨⟨h1, h2⟩, hp1, hp2, hnd1, hnd2, hmul⟩, rfl⟩
    · intro _ _; rfl
  have hle_split :
      ∑ t ∈ (bTriplesUnord N z y).filter (fun t => t.2.1 ≤ t.2.2), f t =
      (∑ t ∈ (bTriplesUnord N z y).filter (fun t => t.2.1 < t.2.2), f t) +
        ∑ t ∈ (bTriplesUnord N z y).filter (fun t => t.2.1 = t.2.2), f t := by
    have hdisj : Disjoint ((bTriplesUnord N z y).filter (fun t => t.2.1 < t.2.2))
        ((bTriplesUnord N z y).filter (fun t => t.2.1 = t.2.2)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.ne h2
    have hunion : (bTriplesUnord N z y).filter (fun t => t.2.1 ≤ t.2.2) =
        (bTriplesUnord N z y).filter (fun t => t.2.1 < t.2.2) ∪
          (bTriplesUnord N z y).filter (fun t => t.2.1 = t.2.2) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_union]; constructor
      · rintro ⟨ht, hle⟩; rcases lt_or_eq_of_le hle with h | h <;> [exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩]
      · rintro (⟨ht, h⟩ | ⟨ht, h⟩) <;> exact ⟨ht, h.le⟩
    rw [hunion, Finset.sum_union hdisj]
  unfold bTripleCharSum
  change (2 : ℂ) * ∑ t ∈ BuchstabSwitchingK2.bTriples N z y, f t = _
  rw [hle_eq, hsplit_unord, hgt_eq_lt, hdiag_eq]
  linear_combination hle_split

/-! ### Part 5c: Low-Conductor `bTripleCharSum` GRH Bound & Direct `3^ω(L)` Low/Defect Sums -/

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h1
  linarith

private lemma log_ten_pow_twenty_ge_forty : (40 : ℝ) ≤ Real.log ((10 : ℝ) ^ (20 : ℕ)) := by
  have hsq : ((10 : ℝ) ^ (20 : ℕ)) = ((10 : ℝ) ^ (10 : ℕ)) ^ (2 : ℕ) := by norm_num
  rw [hsq, Real.log_pow]
  push_cast
  linarith [log_ten_pow_ten_ge_twenty]

private lemma smoothedPrimeWeight_bochner_eq_log_mul_kernel {N p m : ℕ}
    (hN : 0 < N) (hm : 0 < m) (hp : 2 ≤ p) (hlt : m * p < N) :
    External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - m * p) =
      Real.log (p : ℝ) * bochnerLogDivKernel N ((N : ℝ) / (m : ℝ)) ((p : ℝ) / ((N : ℝ) / (m : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by lia : 0 < p)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by lia : 1 < p)
  set X : ℝ := (N : ℝ) / (m : ℝ)
  have hX_pos : 0 < X := div_pos hN_pos hm_pos
  set u : ℝ := (p : ℝ) / X
  have hu_eq : u = ((m * p : ℕ) : ℝ) / (N : ℝ) := by
    dsimp only [u, X]; rw [Nat.cast_mul]; field_simp [hN_pos.ne', hm_pos.ne']
  have hu_lt1 : u < 1 := by
    rw [hu_eq, div_lt_one hN_pos]; exact_mod_cast hlt
  have h1mu : 1 - u = ((N - m * p : ℕ) : ℝ) / (N : ℝ) := by
    rw [hu_eq, Nat.cast_sub hlt.le, sub_div, div_self hN_pos.ne']
  have h1mu_pos : 0 < 1 - u := by linarith
  have hlog_eq : Real.log ((N - m * p : ℕ) : ℝ) = Real.log (N : ℝ) + Real.log (1 - u) := by
    have hmul : ((N - m * p : ℕ) : ℝ) = (N : ℝ) * (1 - u) := by
      rw [h1mu]; field_simp [hN_pos.ne']
    rw [hmul, Real.log_mul hN_pos.ne' h1mu_pos.ne']
  have hW_eq : External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - m * p) =
      Real.log (N : ℝ) * bochnerReflected u + bochnerLogReflected u := by
    unfold External.smoothedPrimeWeight bochnerReflected bochnerLogReflected
    rw [ite_eq_left hu_lt1, hlog_eq, ← h1mu]
    ring
  rw [hW_eq]
  by_cases hlo : u ≤ 1 / 50
  · rw [bochnerReflected_supp_lo hlo, bochnerLogReflected_supp_lo hlo,
      bochnerLogDivKernel_supp_lo hlo]; ring
  · push Not at hlo
    unfold bochnerLogDivKernel
    rw [ite_eq_left (by linarith : (1 / 100 : ℝ) < u)]
    have hXu : X * u = (p : ℝ) := by dsimp only [u]; field_simp [hX_pos.ne']
    rw [hXu]
    have hlogp_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp_gt1).ne'
    field_simp [hlogp_ne]

set_option maxHeartbeats 800000 in
/-- Complete low-conductor GRH bound on `bTripleCharSum` for any primitive non-principal character
`ψ mod r` with `(r : ℝ) ≤ √(y - 1)`, parameterized by an upper bound `S1` on
`∑_{z ≤ p₁ < y, prime} 1 / p₁`. -/
theorem norm_bTripleCharSum_le_of_grh (hGRH : CitedPremises.UpstreamGRHPremise)
    {N z y r : ℕ} [NeZero r] (hy : 10 ^ 21 ≤ y) (hz : 2 ≤ z) (_hzy : z ≤ y)
    (hN : 10 ^ 10 ≤ N) (hNy : N ≤ y ^ 3)
    {S1 : ℝ} (hS1_nn : 0 ≤ S1)
    (hS1 : ∑ p₁ ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) ≤ S1)
    (ψ : DirichletCharacter ℂ r) (hprim : ψ.IsPrimitive) (hψ_ne1 : ψ ≠ 1)
    (hr_le : (r : ℝ) ≤ Real.sqrt (((y - 1 : ℕ) : ℝ))) :
    ‖bTripleCharSum (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N) N z y r ψ‖ ≤
      (Real.log (r : ℝ) + 12) *
        (2 * 10 ^ 8 * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) +
          2 * 10 ^ 10 * (y : ℝ) ^ (5 / 2 : ℝ)) := by
  set W : ℕ → ℝ := External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N
  have hN_pos : 0 < N := by lia
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by lia : 0 < y)
  have hy1_pos : (0 : ℝ) < ((y - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 0 < y - 1)
  have hy1_ge20 : (10 : ℝ) ^ (20 : ℕ) ≤ ((y - 1 : ℕ) : ℝ) := by
    have : 10 ^ 20 ≤ y - 1 := by lia
    exact_mod_cast this
  have hlogy1_ge40 : (40 : ℝ) ≤ Real.log (((y - 1 : ℕ) : ℝ)) :=
    log_ten_pow_twenty_ge_forty.trans (Real.log_le_log (by positivity) hy1_ge20)
  have hlogy_pos : 0 < Real.log (y : ℝ) := by
    have h1 : (40 : ℝ) ≤ Real.log (y : ℝ) :=
      hlogy1_ge40.trans (Real.log_le_log hy1_pos (by exact_mod_cast Nat.sub_le y 1))
    linarith
  have hlogN_le_3logy : Real.log (N : ℝ) ≤ 3 * Real.log (y : ℝ) := by
    have h := Real.log_le_log hNR_pos (by exact_mod_cast hNy : (N : ℝ) ≤ (y : ℝ) ^ (3 : ℕ))
    rwa [Real.log_pow] at h
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ N))
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ r))
  have hW_ub : ∀ n : ℕ, n < N → 0 ≤ W n ∧ W n ≤ (47 / 10 : ℝ) * Real.log (N : ℝ) := by
    intro n hn
    unfold W External.smoothedPrimeWeight
    have hK_nn := SmoothExplicitFormula.bochnerKernel_nonneg ((n : ℝ) / (N : ℝ))
    have hK_le := SmoothExplicitFormula.bochnerKernel_le ((n : ℝ) / (N : ℝ))
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hlogN_nn]
    · have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ n))
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by lia : 0 < n)) (by exact_mod_cast hn.le)
      exact ⟨mul_nonneg hlogn_nn hK_nn, by nlinarith⟩
  -- Auxiliary power bound: for any X ≥ y, (N : ℝ) ≤ (X / 50) ^ 4
  have hNX_of_ge_y : ∀ {X : ℝ}, (y : ℝ) ≤ X → (N : ℝ) ≤ (X / 50) ^ 4 := by
    intro X hXy
    have h50 : (50 : ℝ) ^ (4 : ℕ) ≤ (y : ℝ) := by
      have : 50 ^ 4 ≤ y := by lia
      exact_mod_cast this
    have hpow1 : (y : ℝ) ^ (3 : ℕ) ≤ (y : ℝ) ^ (4 : ℕ) / (50 : ℝ) ^ (4 : ℕ) := by
      rw [le_div_iff₀ (by positivity)]
      have hy3 : 0 ≤ (y : ℝ) ^ (3 : ℕ) := pow_nonneg hy_pos.le 3
      calc (y : ℝ) ^ (3 : ℕ) * (50 : ℝ) ^ (4 : ℕ)
          ≤ (y : ℝ) ^ (3 : ℕ) * (y : ℝ) := mul_le_mul_of_nonneg_left h50 hy3
        _ = (y : ℝ) ^ (4 : ℕ) := by ring
    have hpow2 : (y : ℝ) ^ (4 : ℕ) / (50 : ℝ) ^ (4 : ℕ) = ((y : ℝ) / 50) ^ (4 : ℕ) := by
      rw [div_pow]
    have hpow3 : ((y : ℝ) / 50) ^ (4 : ℕ) ≤ (X / 50) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hXy (by norm_num)) 4
    have hNyR : (N : ℝ) ≤ (y : ℝ) ^ (3 : ℕ) := by exact_mod_cast hNy
    linarith
  -- Step 1: Bound the diagonal sum bTriplesDiag
  have hdiag_le :
      ‖∑ t ∈ bTriplesDiag N z y,
          (W (N - t.1 * t.2 * t.2) : ℂ) * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r)‖ ≤
        100 * (y : ℝ) ^ (5 / 2 : ℝ) := by
    have h1 : ‖∑ t ∈ bTriplesDiag N z y,
          (W (N - t.1 * t.2 * t.2) : ℂ) * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r)‖ ≤
        ∑ p₁ ∈ Finset.Icc 1 y,
          ((47 / 10 : ℝ) * Real.log (N : ℝ)) * Real.sqrt ((N : ℝ) / (p₁ : ℝ)) := by
      have hfib : bTriplesDiag N z y =
          (Finset.Icc 1 y).biUnion fun p₁ => (bTriplesDiag N z y).filter (fun t => t.1 = p₁) := by
        ext ⟨p₁, p₂⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · intro h
          have hp1 := Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
          exact ⟨p₁, ⟨by lia, hp1.2.le⟩, h, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 y : Set ℕ)
          (fun p₁ => (bTriplesDiag N z y).filter (fun t => t.1 = p₁)) := by
        intro a _ b _ hab
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hab (h1.symm.trans h2)
      rw [hfib, Finset.sum_biUnion hdisj]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ hp₁ => ?_)
      have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp₁).1
      have hcard_p2 : (((bTriplesDiag N z y).filter (fun t => t.1 = p₁)).card : ℝ) ≤
          Real.sqrt ((N : ℝ) / (p₁ : ℝ)) := by
        have hsub : ((bTriplesDiag N z y).filter (fun t => t.1 = p₁)).image Prod.snd ⊆
            Finset.Icc 1 (Nat.floor (Real.sqrt ((N : ℝ) / (p₁ : ℝ)))) := by
          intro p₂ hp₂
          rcases Finset.mem_image.mp hp₂ with ⟨⟨q₁, q₂⟩, hq, rfl⟩
          have hq' := Finset.mem_filter.mp hq
          have hqd := Finset.mem_filter.mp hq'.1
          have hq1_eq : q₁ = p₁ := hq'.2
          have hmul_lt : p₁ * q₂ * q₂ < N := hq1_eq ▸ hqd.2.2.2.2.2
          have hq2_pos : 1 ≤ q₂ := hqd.2.2.1.pos
          have hsq : (q₂ : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) / (p₁ : ℝ) := by
            rw [le_div_iff₀ hp₁_pos]
            have hlt_r : ((p₁ * q₂ * q₂ : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hmul_lt
            rw [Nat.cast_mul, Nat.cast_mul] at hlt_r
            linarith [show (q₂ : ℝ) ^ (2 : ℕ) * (p₁ : ℝ) = (p₁ : ℝ) * (q₂ : ℝ) * (q₂ : ℝ) by ring]
          have hle_sqrt : (q₂ : ℝ) ≤ Real.sqrt ((N : ℝ) / (p₁ : ℝ)) := by
            rw [← Real.sqrt_sq (Nat.cast_nonneg q₂)]
            exact Real.sqrt_le_sqrt hsq
          exact Finset.mem_Icc.mpr ⟨hq2_pos, Nat.le_floor hle_sqrt⟩
        have hinj : Set.InjOn Prod.snd (((bTriplesDiag N z y).filter (fun t => t.1 = p₁)) : Set (ℕ × ℕ)) := by
          rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb h2
          have ha1 : a₁ = p₁ := (Finset.mem_filter.mp ha).2
          have hb1 : b₁ = p₁ := (Finset.mem_filter.mp hb).2
          exact Prod.ext (ha1.trans hb1.symm) h2
        have hc1 : ((bTriplesDiag N z y).filter (fun t => t.1 = p₁)).card ≤
            Nat.floor (Real.sqrt ((N : ℝ) / (p₁ : ℝ))) := by
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card hsub).trans (by simp)
        exact (by exact_mod_cast hc1 : _ ≤ (Nat.floor _ : ℝ)).trans (Nat.floor_le (Real.sqrt_nonneg _))
      calc ‖∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 = p₁),
              (W (N - t.1 * t.2 * t.2) : ℂ) * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r)‖
          ≤ ∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 = p₁),
              ((47 / 10 : ℝ) * Real.log (N : ℝ)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
            have htd := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
            have hsub_lt : N - t.1 * t.2 * t.2 < N :=
              Nat.sub_lt hN_pos (Nat.mul_pos (Nat.mul_pos htd.2.1.pos htd.2.2.1.pos) htd.2.2.1.pos)
            have hwb := hW_ub _ hsub_lt
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwb.1]
            calc W (N - t.1 * t.2 * t.2) * ‖ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r)‖
                ≤ W (N - t.1 * t.2 * t.2) * 1 := mul_le_mul_of_nonneg_left (ψ.norm_le_one _) hwb.1
              _ ≤ (47 / 10 : ℝ) * Real.log (N : ℝ) := by linarith
        _ = ((47 / 10 : ℝ) * Real.log (N : ℝ)) *
              (((bTriplesDiag N z y).filter (fun t => t.1 = p₁)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ((47 / 10 : ℝ) * Real.log (N : ℝ)) * Real.sqrt ((N : ℝ) / (p₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left hcard_p2 (by positivity)
    have h2 : ∑ p₁ ∈ Finset.Icc 1 y,
          ((47 / 10 : ℝ) * Real.log (N : ℝ)) * Real.sqrt ((N : ℝ) / (p₁ : ℝ)) ≤
        (47 / 5 : ℝ) * Real.log (N : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) := by
      have hfactor : ∑ p₁ ∈ Finset.Icc 1 y,
            ((47 / 10 : ℝ) * Real.log (N : ℝ)) * Real.sqrt ((N : ℝ) / (p₁ : ℝ)) =
          ((47 / 10 : ℝ) * Real.log (N : ℝ) * Real.sqrt (N : ℝ)) *
            ∑ p₁ ∈ Finset.Icc 1 y, (1 : ℝ) / Real.sqrt (p₁ : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Real.sqrt_div hNR_pos.le]; ring
      rw [hfactor]
      have hsum := sum_inv_sqrt_le y
      have hnn : 0 ≤ (47 / 10 : ℝ) * Real.log (N : ℝ) * Real.sqrt (N : ℝ) := by positivity
      calc ((47 / 10 : ℝ) * Real.log (N : ℝ) * Real.sqrt (N : ℝ)) *
              ∑ p₁ ∈ Finset.Icc 1 y, (1 : ℝ) / Real.sqrt (p₁ : ℝ)
          ≤ ((47 / 10 : ℝ) * Real.log (N : ℝ) * Real.sqrt (N : ℝ)) * (2 * Real.sqrt (y : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum hnn
        _ = (47 / 5 : ℝ) * Real.log (N : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) := by ring
    have hsqrtN_le : Real.sqrt (N : ℝ) ≤ (y : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have hNyR : (N : ℝ) ≤ (y : ℝ) ^ (3 : ℕ) := by exact_mod_cast hNy
      calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ ((y : ℝ) ^ (3 : ℕ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hNR_pos.le hNyR (by norm_num)
        _ = (y : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
    have h3 : (47 / 5 : ℝ) * Real.log (N : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) ≤
        100 * (y : ℝ) ^ (5 / 2 : ℝ) := by
      have hlog_le : Real.log (N : ℝ) ≤ 6 * Real.sqrt (y : ℝ) := by
        linarith [hlogN_le_3logy, log_le_two_mul_sqrt hy_pos]
      have hy52 : Real.sqrt (y : ℝ) * (y : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (y : ℝ) = (y : ℝ) ^ (5 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hy_pos, ← Real.rpow_add hy_pos]; norm_num
      have hprod : Real.log (N : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) ≤ 6 * (y : ℝ) ^ (5 / 2 : ℝ) := by
        calc Real.log (N : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ)
            ≤ (6 * Real.sqrt (y : ℝ)) * (y : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (y : ℝ) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul hlog_le hsqrtN_le (Real.sqrt_nonneg _) (by positivity))
                (Real.sqrt_nonneg _)
          _ = 6 * (Real.sqrt (y : ℝ) * (y : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (y : ℝ)) := by ring
          _ = 6 * (y : ℝ) ^ (5 / 2 : ℝ) := by rw [hy52]
      linarith [Real.rpow_nonneg hy_pos.le (5 / 2 : ℝ)]
    exact (h1.trans h2).trans h3
  -- Step 2: Bound the unordered sum bTriplesUnord via double application of norm_smooth_prime_char_sum_Ioc_le
  let P1 : Finset ℕ := (Finset.Ico z y).filter (fun p₁ => p₁.Prime ∧ ¬ p₁ ∣ N ∧ p₁ * y * y < N)
  let P2 : ℕ → Finset ℕ := fun p₁ =>
    (Finset.Ico y N).filter (fun p₂ => p₂.Prime ∧ ¬ p₂ ∣ N ∧ p₁ * p₂ * y < N)
  let P3 : ℕ → ℕ → Finset ℕ := fun p₁ p₂ =>
    (Finset.Ico y N).filter (fun p₃ => p₃.Prime ∧ ¬ p₃ ∣ N ∧ p₁ * p₂ * p₃ < N)
  have hunord_fib :
      ∑ t ∈ bTriplesUnord N z y,
          (W (N - t.1 * t.2.1 * t.2.2) : ℂ) * ψ ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod r) =
      ∑ p₁ ∈ P1, ψ (p₁ : ZMod r) *
        ∑ p₂ ∈ P2 p₁, ψ (p₂ : ZMod r) *
          ∑ p₃ ∈ P3 p₁ p₂, (W (N - p₁ * p₂ * p₃) : ℂ) * ψ (p₃ : ZMod r) := by
    have hset : bTriplesUnord N z y =
        (P1.sigma fun p₁ => (P2 p₁).sigma fun p₂ => P3 p₁ p₂).image
          (fun x => (x.1, x.2.1, x.2.2)) := by
      ext ⟨p₁, p₂, p₃⟩
      simp only [bTriplesUnord, P1, P2, P3, Finset.mem_filter, Finset.mem_product,
        Finset.mem_image, Finset.mem_sigma, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, hp1, hp2, hp3, hnd1, hnd2, hnd3, hmul⟩
        refine ⟨⟨p₁, ⟨p₂, p₃⟩⟩, ⟨⟨h1, hp1, hnd1, ?_⟩, ⟨h2, hp2, hnd2, ?_⟩,
          ⟨h3, hp3, hnd3, hmul⟩⟩, rfl⟩
        · have hle1 : p₁ * y * y ≤ p₁ * p₂ * p₃ := by
            have ha : p₁ * y ≤ p₁ * p₂ := Nat.mul_le_mul_left p₁ h2.1
            exact Nat.mul_le_mul ha h3.1
          lia
        · have hle2 : p₁ * p₂ * y ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul_left (p₁ * p₂) h3.1
          lia
      · rintro ⟨⟨q₁, ⟨q₂, q₃⟩⟩, ⟨⟨h1, hp1, hnd1, _⟩, ⟨h2, hp2, hnd2, _⟩,
          ⟨h3, hp3, hnd3, hmul⟩⟩, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact ⟨⟨h1, h2, h3⟩, hp1, hp2, hp3, hnd1, hnd2, hnd3, hmul⟩
    rw [hset, Finset.sum_image]
    · rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₃ _ => ?_
      push_cast; rw [map_mul, map_mul]; ring
    · rintro ⟨a₁, ⟨a₂, a₃⟩⟩ _ ⟨b₁, ⟨b₂, b₃⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩; rfl
  -- For fixed p₁ ∈ P1, p₂ ∈ P2 p₁, relate P3 p₁ p₂ to Ioc (y - 1) ⌊X⌋ plus ≤ 3 primes dividing N
  have hp3_step : ∀ p₁ ∈ P1, ∀ p₂ ∈ P2 p₁,
      let X : ℝ := (N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)
      ‖(∑ p₃ ∈ P3 p₁ p₂, (W (N - p₁ * p₂ * p₃) : ℂ) * ψ (p₃ : ZMod r)) +
        (bochnerLogDivKernel N X (((y - 1 : ℕ) : ℝ) / X) : ℂ) *
          thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ ≤
        3200000 * (32 * Real.log (r : ℝ) + 323) * Real.sqrt X +
          15 * Real.log (N : ℝ) := by
    intro p₁ hp₁ p₂ hp₂
    dsimp only
    set X : ℝ := (N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)
    have hp₁' := Finset.mem_filter.mp hp₁
    have hp₂' := Finset.mem_filter.mp hp₂
    have hm_pos : 0 < p₁ * p₂ := Nat.mul_pos hp₁'.2.1.pos hp₂'.2.1.pos
    have hXy : (y : ℝ) < X := by
      dsimp only [X]
      rw [lt_div_iff₀ (Nat.cast_pos.mpr hm_pos), Nat.cast_mul]
      have hlt : ((p₁ * p₂ * y : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hp₂'.2.2.2
      rw [Nat.cast_mul, Nat.cast_mul] at hlt; linarith
    have hX20 : (10 : ℝ) ^ (20 : ℕ) ≤ X := le_trans (by exact_mod_cast (by lia : 10 ^ 20 ≤ y)) hXy.le
    have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX20
    have hAX : (((y - 1 : ℕ) : ℝ)) ≤ X :=
      le_trans (by exact_mod_cast Nat.sub_le y 1) hXy.le
    have hNX : (N : ℝ) ≤ (X / 50) ^ 4 := hNX_of_ge_y hXy.le
    -- Compare P3 p₁ p₂ with Q3 := (Ioc (y - 1) ⌊X⌋).filter Nat.Prime
    let Q3 := (Finset.Ioc (y - 1) (Nat.floor X)).filter Nat.Prime
    have hP3_sub_Q3 : P3 p₁ p₂ ⊆ Q3 := by
      intro p₃ hp₃
      have hp₃' := Finset.mem_filter.mp hp₃
      have hge : y - 1 < p₃ := by have := (Finset.mem_Ico.mp hp₃'.1).1; lia
      have hle : p₃ ≤ Nat.floor X := Nat.le_floor <| by
        dsimp only [X]; rw [le_div_iff₀ (Nat.cast_pos.mpr hm_pos), Nat.cast_mul]
        have hlt : ((p₁ * p₂ * p₃ : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hp₃'.2.2.2
        rw [Nat.cast_mul, Nat.cast_mul] at hlt; linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hge, hle⟩, hp₃'.2.1⟩
    have hQ3_diff :
        (∑ p₃ ∈ Q3, (Real.log (p₃ : ℝ) : ℂ) * ψ (p₃ : ZMod r) *
            (bochnerLogDivKernel N X ((p₃ : ℝ) / X) : ℂ)) -
        (∑ p₃ ∈ P3 p₁ p₂, (W (N - p₁ * p₂ * p₃) : ℂ) * ψ (p₃ : ZMod r)) =
        ∑ p₃ ∈ Q3 \ P3 p₁ p₂, (Real.log (p₃ : ℝ) : ℂ) * ψ (p₃ : ZMod r) *
            (bochnerLogDivKernel N X ((p₃ : ℝ) / X) : ℂ) := by
      rw [← Finset.sum_sdiff hP3_sub_Q3]
      have hmatch : ∑ p₃ ∈ P3 p₁ p₂, (Real.log (p₃ : ℝ) : ℂ) * ψ (p₃ : ZMod r) *
            (bochnerLogDivKernel N X ((p₃ : ℝ) / X) : ℂ) =
          ∑ p₃ ∈ P3 p₁ p₂, (W (N - p₁ * p₂ * p₃) : ℂ) * ψ (p₃ : ZMod r) := by
        refine Finset.sum_congr rfl fun p₃ hp₃ => ?_
        have hp₃' := Finset.mem_filter.mp hp₃
        have heq := smoothedPrimeWeight_bochner_eq_log_mul_kernel hN_pos hm_pos hp₃'.2.1.two_le hp₃'.2.2.2
        dsimp only [W, X] at heq ⊢
        rw [Nat.cast_mul] at heq
        rw [heq]; push_cast; ring
      rw [hmatch]; ring
    -- Elements of Q3 \ P3 p₁ p₂ either have p₁ * p₂ * p₃ = N (so u = 1, kernel = 0) or p₃ ∣ N (≤ 3 primes)
    have hdiff_le : ‖∑ p₃ ∈ Q3 \ P3 p₁ p₂, (Real.log (p₃ : ℝ) : ℂ) * ψ (p₃ : ZMod r) *
          (bochnerLogDivKernel N X ((p₃ : ℝ) / X) : ℂ)‖ ≤ 15 * Real.log (N : ℝ) := by
      let D3 := (Q3 \ P3 p₁ p₂).filter (fun p₃ => p₁ * p₂ * p₃ < N)
      have hzero_eq :
          ∑ p₃ ∈ Q3 \ P3 p₁ p₂, (Real.log (p₃ : ℝ) : ℂ) * ψ (p₃ : ZMod r) *
              (bochnerLogDivKernel N X ((p₃ : ℝ) / X) : ℂ) =
          ∑ p₃ ∈ D3, (W (N - p₁ * p₂ * p₃) : ℂ) * ψ (p₃ : ZMod r) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Q3 \ P3 p₁ p₂) (fun p₃ => p₁ * p₂ * p₃ < N)]
        have hnot_lt : ∑ p₃ ∈ (Q3 \ P3 p₁ p₂).filter (fun p₃ => ¬ p₁ * p₂ * p₃ < N),
            (Real.log (p₃ : ℝ) : ℂ) * ψ (p₃ : ZMod r) *
              (bochnerLogDivKernel N X ((p₃ : ℝ) / X) : ℂ) = 0 := by
          refine Finset.sum_eq_zero fun p₃ hp₃ => ?_
          have hge : N ≤ p₁ * p₂ * p₃ := not_lt.mp (Finset.mem_filter.mp hp₃).2
          have hu1 : (1 : ℝ) ≤ (p₃ : ℝ) / X := by
            dsimp only [X]; rw [one_le_div hX_pos, div_le_iff₀ (Nat.cast_pos.mpr hm_pos), Nat.cast_mul]
            have hgeR : (N : ℝ) ≤ ((p₁ * p₂ * p₃ : ℕ) : ℝ) := by exact_mod_cast hge
            rw [Nat.cast_mul, Nat.cast_mul] at hgeR; linarith
          rw [bochnerLogDivKernel_supp_hi (by linarith), Complex.ofReal_zero, mul_zero]
        rw [hnot_lt, add_zero]
        refine Finset.sum_congr rfl fun p₃ hp₃ => ?_
        have hlt := (Finset.mem_filter.mp hp₃).2
        have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₃).1).1).2
        have heq := smoothedPrimeWeight_bochner_eq_log_mul_kernel hN_pos hm_pos hpr.two_le hlt
        dsimp only [W, X] at heq ⊢
        rw [Nat.cast_mul] at heq; rw [heq]; push_cast; ring
      have hD3_sub : D3 ⊆ N.primeFactors.filter (y ≤ ·) := by
        intro p₃ hp₃
        have hlt := (Finset.mem_filter.mp hp₃).2
        rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₃).1 with ⟨hQ, hnotP⟩
        have hpr := (Finset.mem_filter.mp hQ).2
        have hge : y ≤ p₃ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hQ).1).1; lia
        have hp3_ltN : p₃ < N := by
          have : 1 * p₃ ≤ p₁ * p₂ * p₃ := Nat.mul_le_mul_right p₃ hm_pos
          lia
        have hdvd : p₃ ∣ N := by
          by_contra hnd
          exact hnotP (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hp3_ltN⟩, hpr, hnd, hlt⟩)
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hN_pos.ne'⟩, hge⟩
      have hcard_D3 : (D3.card : ℝ) ≤ 3 := by
        exact_mod_cast (Finset.card_le_card hD3_sub).trans
          (card_primeFactors_ge_le_three hN_pos (by lia) hNy)
      rw [hzero_eq]
      calc ‖∑ p₃ ∈ D3, (W (N - p₁ * p₂ * p₃) : ℂ) * ψ (p₃ : ZMod r)‖
          ≤ ∑ _p₃ ∈ D3, ((47 / 10 : ℝ) * Real.log (N : ℝ)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₃ hp₃ => ?_)
            have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₃).1).1).2
            have hwb := hW_ub _ (Nat.sub_lt hN_pos (Nat.mul_pos hm_pos hpr.pos))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwb.1]
            calc W (N - p₁ * p₂ * p₃) * ‖ψ (p₃ : ZMod r)‖
                ≤ W (N - p₁ * p₂ * p₃) * 1 := mul_le_mul_of_nonneg_left (ψ.norm_le_one _) hwb.1
              _ ≤ (47 / 10 : ℝ) * Real.log (N : ℝ) := by linarith
        _ = (D3.card : ℝ) * ((47 / 10 : ℝ) * Real.log (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * ((47 / 10 : ℝ) * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_D3 (by positivity)
        _ ≤ 15 * Real.log (N : ℝ) := by linarith
    -- Apply norm_smooth_prime_char_sum_Ioc_le to Q3
    have hBT_nn : 0 ≤ (32 * Real.log (r : ℝ) + 323) * X ^ (3 / 2 : ℝ) := by positivity
    have hsmooth := norm_smooth_prime_char_sum_Ioc_le
      (bochnerLogDivKernel_contDiff_two (N := N) (le_trans (by norm_num) hX20))
      (fun u hu => bochnerLogDivKernel_supp_hi hu) hBT_nn
      (integral_abs_deriv2_bochnerLogDivKernel_le hN hX20 hNX)
      ψ (A := y - 1) (by lia) hAX fun t ht => by
        have ht20 : (10 : ℝ) ^ (20 : ℕ) ≤ t := hy1_ge20.trans ht.1
        have hr_t : (r : ℝ) ≤ Real.sqrt t := hr_le.trans (Real.sqrt_le_sqrt ht.1)
        have hbd := norm_cesaroTheta1Char_le_of_grh hGRH ht20 ψ hprim hψ_ne1 hr_t
        have hpow : t ^ (3 / 2 : ℝ) ≤ X ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) ht.2 (by norm_num)
        exact hbd.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    have hX32_div : X ^ (3 / 2 : ℝ) / X = Real.sqrt X := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one hX_pos.ne']; norm_num
    have hsmooth' :
        ‖(∑ p₃ ∈ Q3, (Real.log (p₃ : ℝ) : ℂ) * ψ (p₃ : ZMod r) *
            (bochnerLogDivKernel N X ((p₃ : ℝ) / X) : ℂ)) +
          (bochnerLogDivKernel N X (((y - 1 : ℕ) : ℝ) / X) : ℂ) *
            thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ ≤
          3200000 * (32 * Real.log (r : ℝ) + 323) * Real.sqrt X := by
      calc _ ≤ 2 * 1600000 * ((32 * Real.log (r : ℝ) + 323) * X ^ (3 / 2 : ℝ)) / X := hsmooth
        _ = 3200000 * (32 * Real.log (r : ℝ) + 323) * (X ^ (3 / 2 : ℝ) / X) := by ring
        _ = 3200000 * (32 * Real.log (r : ℝ) + 323) * Real.sqrt X := by rw [hX32_div]
    have hsplit_eq :
        (∑ p₃ ∈ P3 p₁ p₂, (W (N - p₁ * p₂ * p₃) : ℂ) * ψ (p₃ : ZMod r)) +
          (bochnerLogDivKernel N X (((y - 1 : ℕ) : ℝ) / X) : ℂ) *
            thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ =
        ((∑ p₃ ∈ Q3, (Real.log (p₃ : ℝ) : ℂ) * ψ (p₃ : ZMod r) *
            (bochnerLogDivKernel N X ((p₃ : ℝ) / X) : ℂ)) +
          (bochnerLogDivKernel N X (((y - 1 : ℕ) : ℝ) / X) : ℂ) *
            thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ) -
        ∑ p₃ ∈ Q3 \ P3 p₁ p₂, (Real.log (p₃ : ℝ) : ℂ) * ψ (p₃ : ZMod r) *
            (bochnerLogDivKernel N X ((p₃ : ℝ) / X) : ℂ) := by
      linear_combination -hQ3_diff
    rw [hsplit_eq]
    exact (norm_sub_le _ _).trans (add_le_add hsmooth' hdiff_le)
  -- Step 3: For each p₁ ∈ P1, bound the boundary p₂-sum via a SECOND application of norm_smooth_prime_char_sum_Ioc_le
  have hp2_bdry_step : ∀ p₁ ∈ P1,
      let Y : ℝ := (N : ℝ) / ((p₁ * (y - 1) : ℕ) : ℝ)
      ‖∑ p₂ ∈ P2 p₁, ψ (p₂ : ZMod r) *
          (bochnerLogDivKernel N ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))
            (((y - 1 : ℕ) : ℝ) / ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))) : ℂ)‖ ≤
        (1 / Real.log (((y - 1 : ℕ) : ℝ))) *
          (3200000 * (32 * Real.log (r : ℝ) + 323) * Real.sqrt Y +
            24 * ‖thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖) + 72 := by
    intro p₁ hp₁
    dsimp only
    set Y : ℝ := (N : ℝ) / ((p₁ * (y - 1) : ℕ) : ℝ)
    have hp₁' := Finset.mem_filter.mp hp₁
    have hp1_pos : 0 < p₁ := hp₁'.2.1.pos
    have hm1_pos : 0 < p₁ * (y - 1) := Nat.mul_pos hp1_pos (by lia)
    have hYy : (y : ℝ) < Y := by
      dsimp only [Y]; rw [lt_div_iff₀ (Nat.cast_pos.mpr hm1_pos)]
      have h1 : p₁ * (y - 1) * y < N := by
        have hle : p₁ * (y - 1) * y ≤ p₁ * y * y :=
          Nat.mul_le_mul_right y (Nat.mul_le_mul_left p₁ (Nat.sub_le y 1))
        exact lt_of_le_of_lt hle hp₁'.2.2.2
      have h1R : ((p₁ * (y - 1) * y : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_mul] at h1R; linarith
    have hY20 : (10 : ℝ) ^ (20 : ℕ) ≤ Y := le_trans (by exact_mod_cast (by lia : 10 ^ 20 ≤ y)) hYy.le
    have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) hY20
    have hAY : (((y - 1 : ℕ) : ℝ)) ≤ Y := le_trans (by exact_mod_cast Nat.sub_le y 1) hYy.le
    have hNY : (N : ℝ) ≤ (Y / 50) ^ 4 := hNX_of_ge_y hYy.le
    let Q2 := (Finset.Ioc (y - 1) (Nat.floor Y)).filter Nat.Prime
    have hP2_sub_Q2 : P2 p₁ ⊆ Q2 := by
      intro p₂ hp₂
      have hp₂' := Finset.mem_filter.mp hp₂
      have hge : y - 1 < p₂ := by have := (Finset.mem_Ico.mp hp₂'.1).1; lia
      have hle : p₂ ≤ Nat.floor Y := Nat.le_floor <| by
        dsimp only [Y]; rw [le_div_iff₀ (Nat.cast_pos.mpr hm1_pos)]
        have hlt : p₁ * (y - 1) * p₂ < N := by
          have h1 : p₁ * (y - 1) * p₂ ≤ p₁ * y * p₂ :=
            Nat.mul_le_mul_right p₂ (Nat.mul_le_mul_left p₁ (Nat.sub_le y 1))
          have h2 : p₁ * y * p₂ = p₁ * p₂ * y := by ring
          linarith [hp₂'.2.2.2]
        have hltR : ((p₁ * (y - 1) * p₂ : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hlt
        rw [Nat.cast_mul] at hltR; linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hge, hle⟩, hp₂'.2.1⟩
    -- Pointwise identity: bochnerLogDivKernel N X ((y-1)/X) = (log p₂ / log(y-1)) * bochnerLogDivKernel N Y (p₂/Y)
    have hker_eq : ∀ p₂ : ℕ, 2 ≤ p₂ →
        bochnerLogDivKernel N ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))
            (((y - 1 : ℕ) : ℝ) / ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))) =
          (Real.log (p₂ : ℝ) / Real.log (((y - 1 : ℕ) : ℝ))) *
            bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) := by
      intro p₂ hp2
      have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (by lia : 0 < p₂)
      have hp2_gt1 : (1 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (by lia : 1 < p₂)
      have hu_eq : (((y - 1 : ℕ) : ℝ) / ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))) = (p₂ : ℝ) / Y := by
        dsimp only [Y]; push_cast; field_simp [hNR_pos.ne', (Nat.cast_pos.mpr hp1_pos).ne', hy1_pos.ne', hp2_pos.ne']
      rw [hu_eq]
      unfold bochnerLogDivKernel
      split_ifs with hgt
      · have hX_mul : ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)) * ((p₂ : ℝ) / Y) = ((y - 1 : ℕ) : ℝ) := by
          dsimp only [Y]; push_cast
          field_simp [hNR_pos.ne', (Nat.cast_pos.mpr hp1_pos).ne', hy1_pos.ne', hp2_pos.ne']
        have hY_mul : Y * ((p₂ : ℝ) / Y) = (p₂ : ℝ) := mul_div_cancel₀ _ hY_pos.ne'
        rw [hX_mul, hY_mul]
        have hlogp2_ne : Real.log (p₂ : ℝ) ≠ 0 := (Real.log_pos hp2_gt1).ne'
        have hlogy1_ne : Real.log (((y - 1 : ℕ) : ℝ)) ≠ 0 := by linarith
        field_simp [hlogp2_ne, hlogy1_ne]
      · ring
    -- Elements of Q2 \ P2 p₁ either have p₁ * p₂ * y ≥ N (so p₂ / Y ≥ 49/50, kernel = 0) or p₂ ∣ N (≤ 3 primes)
    have hdiff_Q2 :
        ‖(∑ p₂ ∈ P2 p₁, ψ (p₂ : ZMod r) *
            (bochnerLogDivKernel N ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))
              (((y - 1 : ℕ) : ℝ) / ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))) : ℂ)) -
          ((1 / Real.log (((y - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            ∑ p₂ ∈ Q2, (Real.log (p₂ : ℝ) : ℂ) * ψ (p₂ : ZMod r) *
              (bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) : ℂ)‖ ≤ 72 := by
      have hP2_rw :
          ∑ p₂ ∈ P2 p₁, ψ (p₂ : ZMod r) *
            (bochnerLogDivKernel N ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))
              (((y - 1 : ℕ) : ℝ) / ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))) : ℂ) =
          ((1 / Real.log (((y - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
            ∑ p₂ ∈ P2 p₁, (Real.log (p₂ : ℝ) : ℂ) * ψ (p₂ : ZMod r) *
              (bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
        rw [hker_eq p₂ (Finset.mem_filter.mp hp₂).2.1.two_le]
        push_cast; ring
      rw [hP2_rw, ← mul_sub, ← Finset.sum_sdiff hP2_sub_Q2, sub_add_cancel_right, mul_neg, norm_neg]
      let D2 := (Q2 \ P2 p₁).filter (fun p₂ => p₁ * p₂ * y < N)
      have hzero_ge :
          ∑ p₂ ∈ Q2 \ P2 p₁, (Real.log (p₂ : ℝ) : ℂ) * ψ (p₂ : ZMod r) *
              (bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) : ℂ) =
          ∑ p₂ ∈ D2, (Real.log (p₂ : ℝ) : ℂ) * ψ (p₂ : ZMod r) *
              (bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) : ℂ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Q2 \ P2 p₁) (fun p₂ => p₁ * p₂ * y < N)]
        have hnot : ∑ p₂ ∈ (Q2 \ P2 p₁).filter (fun p₂ => ¬ p₁ * p₂ * y < N),
            (Real.log (p₂ : ℝ) : ℂ) * ψ (p₂ : ZMod r) *
              (bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) : ℂ) = 0 := by
          refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
          have hge : N ≤ p₁ * p₂ * y := not_lt.mp (Finset.mem_filter.mp hp₂).2
          have hu49 : (49 / 50 : ℝ) ≤ (p₂ : ℝ) / Y := by
            have h1 : ((y - 1 : ℕ) : ℝ) / (y : ℝ) ≤ (p₂ : ℝ) / Y := by
              dsimp only [Y]
              rw [div_le_div_iff₀ hy_pos hY_pos]
              have hgeR : (N : ℝ) ≤ ((p₁ * p₂ * y : ℕ) : ℝ) := by exact_mod_cast hge
              have hm1_posR : (0 : ℝ) < ((p₁ * (y - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hm1_pos
              have hmul : ((y - 1 : ℕ) : ℝ) * ((N : ℝ) / ((p₁ * (y - 1) : ℕ) : ℝ)) =
                  (N : ℝ) / (p₁ : ℝ) := by
                rw [Nat.cast_mul]; field_simp [hy1_pos.ne', (Nat.cast_pos.mpr hp1_pos).ne']
              rw [hmul, div_le_iff₀ (Nat.cast_pos.mpr hp1_pos)]
              rw [Nat.cast_mul, Nat.cast_mul] at hgeR; linarith
            have h2 : (49 / 50 : ℝ) ≤ ((y - 1 : ℕ) : ℝ) / (y : ℝ) := by
              rw [le_div_iff₀ hy_pos]
              have hy50 : (50 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by lia : 50 ≤ y)
              have hsub : ((y - 1 : ℕ) : ℝ) = (y : ℝ) - 1 := by
                rw [Nat.cast_sub (by lia : 1 ≤ y), Nat.cast_one]
              linarith
            linarith
          rw [bochnerLogDivKernel_supp_hi hu49, Complex.ofReal_zero, mul_zero]
        rw [hnot, add_zero]
      have hD2_sub : D2 ⊆ N.primeFactors.filter (y ≤ ·) := by
        intro p₂ hp₂
        have hlt := (Finset.mem_filter.mp hp₂).2
        rcases Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₂).1 with ⟨hQ, hnotP⟩
        have hpr := (Finset.mem_filter.mp hQ).2
        have hge : y ≤ p₂ := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hQ).1).1; lia
        have hp2_ltN : p₂ < N := by
          have : 1 * p₂ * 1 ≤ p₁ * p₂ * y :=
            Nat.mul_le_mul (Nat.mul_le_mul_right p₂ hp1_pos) (by lia)
          lia
        have hdvd : p₂ ∣ N := by
          by_contra hnd
          exact hnotP (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hp2_ltN⟩, hpr, hnd, hlt⟩)
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hN_pos.ne'⟩, hge⟩
      have hcard_D2 : (D2.card : ℝ) ≤ 3 := by
        exact_mod_cast (Finset.card_le_card hD2_sub).trans
          (card_primeFactors_ge_le_three hN_pos (by lia) hNy)
      rw [hzero_ge, Finset.mul_sum]
      calc ‖∑ p₂ ∈ D2, ((1 / Real.log (((y - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
              ((Real.log (p₂ : ℝ) : ℂ) * ψ (p₂ : ZMod r) *
                (bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) : ℂ))‖
          ≤ ∑ p₂ ∈ D2, 24 := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₂ hp₂ => ?_)
            have hlt := (Finset.mem_filter.mp hp₂).2
            have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp₂).1).1).2
            have hker := hker_eq p₂ hpr.two_le
            have hX2_ge : (y : ℝ) ≤ (N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ) := by
              rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hp1_pos hpr.pos)), Nat.cast_mul]
              have hltR : ((p₁ * p₂ * y : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hlt
              rw [Nat.cast_mul, Nat.cast_mul] at hltR; linarith
            have hbd24 := abs_bochnerLogDivKernel_le hN
              (le_trans (by exact_mod_cast (by lia : 10 ^ 20 ≤ y)) hX2_ge)
              (hNX_of_ge_y hX2_ge)
              (((y - 1 : ℕ) : ℝ) / ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)))
            have hterm_eq : ((1 / Real.log (((y - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
                ((Real.log (p₂ : ℝ) : ℂ) * ψ (p₂ : ZMod r) *
                  (bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) : ℂ)) =
                ψ (p₂ : ZMod r) * (bochnerLogDivKernel N ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))
                  (((y - 1 : ℕ) : ℝ) / ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))) : ℂ) := by
              rw [hker]; push_cast; ring
            rw [hterm_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc ‖ψ (p₂ : ZMod r)‖ * |bochnerLogDivKernel N _ _|
                ≤ 1 * 24 := mul_le_mul (ψ.norm_le_one _) hbd24 (abs_nonneg _) zero_le_one
              _ = 24 := one_mul _
        _ = (D2.card : ℝ) * 24 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * 24 := mul_le_mul_of_nonneg_right hcard_D2 (by norm_num)
        _ = 72 := by norm_num
    -- Apply norm_smooth_prime_char_sum_Ioc_le to Q2
    have hBT_nn : 0 ≤ (32 * Real.log (r : ℝ) + 323) * Y ^ (3 / 2 : ℝ) := by positivity
    have hsmooth := norm_smooth_prime_char_sum_Ioc_le
      (bochnerLogDivKernel_contDiff_two (N := N) (le_trans (by norm_num) hY20))
      (fun u hu => bochnerLogDivKernel_supp_hi hu) hBT_nn
      (integral_abs_deriv2_bochnerLogDivKernel_le hN hY20 hNY)
      ψ (A := y - 1) (by lia) hAY fun t ht => by
        have ht20 : (10 : ℝ) ^ (20 : ℕ) ≤ t := hy1_ge20.trans ht.1
        have hr_t : (r : ℝ) ≤ Real.sqrt t := hr_le.trans (Real.sqrt_le_sqrt ht.1)
        have hbd := norm_cesaroTheta1Char_le_of_grh hGRH ht20 ψ hprim hψ_ne1 hr_t
        have hpow : t ^ (3 / 2 : ℝ) ≤ Y ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) ht.2 (by norm_num)
        exact hbd.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    have hY32_div : Y ^ (3 / 2 : ℝ) / Y = Real.sqrt Y := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one hY_pos.ne']; norm_num
    have hQ2_le :
        ‖∑ p₂ ∈ Q2, (Real.log (p₂ : ℝ) : ℂ) * ψ (p₂ : ZMod r) *
            (bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) : ℂ)‖ ≤
          3200000 * (32 * Real.log (r : ℝ) + 323) * Real.sqrt Y +
            24 * ‖thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ := by
      have htri :
          ‖∑ p₂ ∈ Q2, (Real.log (p₂ : ℝ) : ℂ) * ψ (p₂ : ZMod r) *
              (bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) : ℂ)‖ ≤
          ‖(∑ p₂ ∈ Q2, (Real.log (p₂ : ℝ) : ℂ) * ψ (p₂ : ZMod r) *
              (bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) : ℂ)) +
            (bochnerLogDivKernel N Y (((y - 1 : ℕ) : ℝ) / Y) : ℂ) *
              thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ +
          ‖(bochnerLogDivKernel N Y (((y - 1 : ℕ) : ℝ) / Y) : ℂ) *
              thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ := by
        simpa using norm_sub_le
          ((∑ p₂ ∈ Q2, (Real.log (p₂ : ℝ) : ℂ) * ψ (p₂ : ZMod r) *
              (bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) : ℂ)) +
            (bochnerLogDivKernel N Y (((y - 1 : ℕ) : ℝ) / Y) : ℂ) *
              thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ)
          ((bochnerLogDivKernel N Y (((y - 1 : ℕ) : ℝ) / Y) : ℂ) *
            thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ)
      have hb_le : ‖(bochnerLogDivKernel N Y (((y - 1 : ℕ) : ℝ) / Y) : ℂ) *
            thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ ≤ 24 * ‖thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_bochnerLogDivKernel_le hN hY20 hNY _) (norm_nonneg _)
      have hs' : 2 * 1600000 * ((32 * Real.log (r : ℝ) + 323) * Y ^ (3 / 2 : ℝ)) / Y =
          3200000 * (32 * Real.log (r : ℝ) + 323) * Real.sqrt Y := by
        calc 2 * 1600000 * ((32 * Real.log (r : ℝ) + 323) * Y ^ (3 / 2 : ℝ)) / Y
            = 3200000 * (32 * Real.log (r : ℝ) + 323) * (Y ^ (3 / 2 : ℝ) / Y) := by ring
          _ = 3200000 * (32 * Real.log (r : ℝ) + 323) * Real.sqrt Y := by rw [hY32_div]
      linarith
    have htri_all := norm_add_le
      ((∑ p₂ ∈ P2 p₁, ψ (p₂ : ZMod r) *
          (bochnerLogDivKernel N ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))
            (((y - 1 : ℕ) : ℝ) / ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))) : ℂ)) -
        ((1 / Real.log (((y - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          ∑ p₂ ∈ Q2, (Real.log (p₂ : ℝ) : ℂ) * ψ (p₂ : ZMod r) *
            (bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) : ℂ))
      (((1 / Real.log (((y - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        ∑ p₂ ∈ Q2, (Real.log (p₂ : ℝ) : ℂ) * ψ (p₂ : ZMod r) *
          (bochnerLogDivKernel N Y ((p₂ : ℝ) / Y) : ℂ))
    rw [sub_add_cancel, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.log (((y - 1 : ℕ) : ℝ)))] at htri_all
    have hmul := mul_le_mul_of_nonneg_left hQ2_le
      (by positivity : (0 : ℝ) ≤ 1 / Real.log (((y - 1 : ℕ) : ℝ)))
    linarith
  -- Step 4: Combine interior p₃-error and boundary p₂-error across all p₁ ∈ P1
  have htheta_y1 := norm_thetaCharSharp_le_of_grh hGRH hy1_ge20 ψ hprim hψ_ne1 hr_le
  have hy1_le_y : (((y - 1 : ℕ) : ℝ)) ≤ (y : ℝ) := by exact_mod_cast Nat.sub_le y 1
  have htheta_y1' : ‖thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ ≤
      (96 * Real.log (r : ℝ) + 1060) * (y : ℝ) ^ (3 / 4 : ℝ) :=
    htheta_y1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hy1_pos.le hy1_le_y (by norm_num)) (by positivity))
  have hratio_le : (96 * Real.log (r : ℝ) + 1060) / Real.log (((y - 1 : ℕ) : ℝ)) ≤ 80 := by
    have hlogr_le : Real.log (r : ℝ) ≤ (1 / 2 : ℝ) * Real.log (((y - 1 : ℕ) : ℝ)) := by
      have h := Real.log_le_log (by exact_mod_cast (NeZero.one_le : 1 ≤ r)) hr_le
      rw [Real.log_sqrt hy1_pos.le] at h
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hunord_le :
      ‖∑ t ∈ bTriplesUnord N z y,
          (W (N - t.1 * t.2.1 * t.2.2) : ℂ) * ψ ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod r)‖ ≤
        (Real.log (r : ℝ) + 12) *
          (3 * 10 ^ 8 * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) +
            35 * 10 ^ 9 * (y : ℝ) ^ (5 / 2 : ℝ)) := by
    rw [hunord_fib]
    -- Split inner sum into (P3 + boundary) - boundary for each (p₁, p₂)
    have hrew : ∀ p₁ ∈ P1,
        ∑ p₂ ∈ P2 p₁, ψ (p₂ : ZMod r) *
          ∑ p₃ ∈ P3 p₁ p₂, (W (N - p₁ * p₂ * p₃) : ℂ) * ψ (p₃ : ZMod r) =
        (∑ p₂ ∈ P2 p₁, ψ (p₂ : ZMod r) *
          ((∑ p₃ ∈ P3 p₁ p₂, (W (N - p₁ * p₂ * p₃) : ℂ) * ψ (p₃ : ZMod r)) +
            (bochnerLogDivKernel N ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))
              (((y - 1 : ℕ) : ℝ) / ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))) : ℂ) *
              thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ)) -
        (∑ p₂ ∈ P2 p₁, ψ (p₂ : ZMod r) *
          (bochnerLogDivKernel N ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))
            (((y - 1 : ℕ) : ℝ) / ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))) : ℂ)) *
          thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ := by
      intro p₁ _
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p₂ _ => by ring
    have hper_p1 : ∀ p₁ ∈ P1,
        ‖ψ (p₁ : ZMod r) *
          ∑ p₂ ∈ P2 p₁, ψ (p₂ : ZMod r) *
            ∑ p₃ ∈ P3 p₁ p₂, (W (N - p₁ * p₂ * p₃) : ℂ) * ψ (p₃ : ZMod r)‖ ≤
        (3200000 * (32 * Real.log (r : ℝ) + 323) * (2 * (N : ℝ) / ((p₁ : ℝ) * Real.sqrt (y : ℝ))) +
          15 * Real.log (N : ℝ) * ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ)))) +
        (80 * 3200000 * (32 * Real.log (r : ℝ) + 323) * (2 * Real.sqrt ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ)))) *
            (y : ℝ) ^ (3 / 4 : ℝ) +
          (80 * 24 + 72) * (96 * Real.log (r : ℝ) + 1060) * (y : ℝ) ^ (3 / 2 : ℝ)) := by
      intro p₁ hp₁
      have hp₁' := Finset.mem_filter.mp hp₁
      have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp₁'.2.1.pos
      rw [norm_mul]
      have hψ1 : ‖ψ (p₁ : ZMod r)‖ ≤ 1 := ψ.norm_le_one _
      refine (mul_le_mul_of_nonneg_right hψ1 (norm_nonneg _)).trans ?_
      rw [one_mul, hrew p₁ hp₁]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · -- Sum of interior p₃ bounds over p₂ ∈ P2 p₁
        have hP2_sub : P2 p₁ ⊆ Finset.Icc 1 (N / (p₁ * y)) := by
          intro p₂ hp₂
          have hp₂' := Finset.mem_filter.mp hp₂
          have hle : p₂ ≤ N / (p₁ * y) :=
            (Nat.le_div_iff_mul_le (Nat.mul_pos hp₁'.2.1.pos (by lia))).mpr
              (by linarith [show p₂ * (p₁ * y) = p₁ * p₂ * y by ring, hp₂'.2.2.2])
          exact Finset.mem_Icc.mpr ⟨hp₂'.2.1.pos, hle⟩
        have hsum_sqrt_p2 : ∑ p₂ ∈ P2 p₁, Real.sqrt ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)) ≤
            2 * (N : ℝ) / ((p₁ : ℝ) * Real.sqrt (y : ℝ)) := by
          calc ∑ p₂ ∈ P2 p₁, Real.sqrt ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))
              ≤ ∑ p₂ ∈ Finset.Icc 1 (N / (p₁ * y)),
                  Real.sqrt ((N : ℝ) / (p₁ : ℝ)) * ((1 : ℝ) / Real.sqrt (p₂ : ℝ)) := by
                refine (Finset.sum_le_sum_of_subset_of_nonneg hP2_sub fun _ _ _ => Real.sqrt_nonneg _).trans_eq ?_
                refine Finset.sum_congr rfl fun p₂ _ => ?_
                rw [Nat.cast_mul, ← div_div, Real.sqrt_div (div_nonneg hNR_pos.le hp1_pos.le)]; ring
            _ = Real.sqrt ((N : ℝ) / (p₁ : ℝ)) *
                  ∑ p₂ ∈ Finset.Icc 1 (N / (p₁ * y)), (1 : ℝ) / Real.sqrt (p₂ : ℝ) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ Real.sqrt ((N : ℝ) / (p₁ : ℝ)) * (2 * Real.sqrt ((N / (p₁ * y) : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_inv_sqrt_le _) (Real.sqrt_nonneg _)
            _ ≤ Real.sqrt ((N : ℝ) / (p₁ : ℝ)) * (2 * Real.sqrt ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ)))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
                  (Real.sqrt_nonneg _)
                have hdiv := Nat.cast_div_le (α := ℝ) (m := N) (n := p₁ * y)
                rwa [Nat.cast_mul] at hdiv
            _ = 2 * (N : ℝ) / ((p₁ : ℝ) * Real.sqrt (y : ℝ)) := by
                rw [Real.sqrt_div hNR_pos.le, Real.sqrt_div hNR_pos.le, Real.sqrt_mul hp1_pos.le]
                have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNR_pos.le
                have hsqp : Real.sqrt (p₁ : ℝ) * Real.sqrt (p₁ : ℝ) = (p₁ : ℝ) := Real.mul_self_sqrt hp1_pos.le
                have hsqp_ne : Real.sqrt (p₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp1_pos).ne'
                have hsqy_ne : Real.sqrt (y : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
                field_simp [hp1_pos.ne', hsqp_ne, hsqy_ne]
                nlinarith [hsqN, hsqp]
        have hcard_p2 : ((P2 p₁).card : ℝ) ≤ (N : ℝ) / ((p₁ : ℝ) * (y : ℝ)) := by
          have hc : (P2 p₁).card ≤ N / (p₁ * y) :=
            (Finset.card_le_card hP2_sub).trans (by simp)
          have h1 : ((P2 p₁).card : ℝ) ≤ ((N / (p₁ * y) : ℕ) : ℝ) := by exact_mod_cast hc
          have h2 := Nat.cast_div_le (α := ℝ) (m := N) (n := p₁ * y)
          rw [Nat.cast_mul] at h2; exact h1.trans h2
        calc ‖∑ p₂ ∈ P2 p₁, ψ (p₂ : ZMod r) * _‖
            ≤ ∑ p₂ ∈ P2 p₁, (3200000 * (32 * Real.log (r : ℝ) + 323) *
                  Real.sqrt ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ)) + 15 * Real.log (N : ℝ)) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₂ hp₂ => ?_)
              rw [norm_mul]
              exact (mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (norm_nonneg _)).trans
                (by rw [one_mul]; exact hp3_step p₁ hp₁ p₂ hp₂)
          _ = 3200000 * (32 * Real.log (r : ℝ) + 323) *
                  (∑ p₂ ∈ P2 p₁, Real.sqrt ((N : ℝ) / ((p₁ * p₂ : ℕ) : ℝ))) +
                15 * Real.log (N : ℝ) * ((P2 p₁).card : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm (15 * _)]
          _ ≤ 3200000 * (32 * Real.log (r : ℝ) + 323) * (2 * (N : ℝ) / ((p₁ : ℝ) * Real.sqrt (y : ℝ))) +
                15 * Real.log (N : ℝ) * ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ))) :=
              add_le_add (mul_le_mul_of_nonneg_left hsum_sqrt_p2 (by positivity))
                (mul_le_mul_of_nonneg_left hcard_p2 (by positivity))
      · -- Boundary term for p₁
        rw [norm_mul]
        have hb2 := hp2_bdry_step p₁ hp₁
        have hsqrtY : Real.sqrt ((N : ℝ) / ((p₁ * (y - 1) : ℕ) : ℝ)) ≤
            2 * Real.sqrt ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ))) := by
          have hy_half : (1 / 2 : ℝ) * (y : ℝ) ≤ ((y - 1 : ℕ) : ℝ) := by
            have hsub : ((y - 1 : ℕ) : ℝ) = (y : ℝ) - 1 := by
              rw [Nat.cast_sub (by lia : 1 ≤ y), Nat.cast_one]
            have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by lia : 2 ≤ y)
            linarith
          have hdiv : (N : ℝ) / ((p₁ * (y - 1) : ℕ) : ℝ) ≤ 4 * ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ))) := by
            rw [Nat.cast_mul]
            have hden : (1 / 4 : ℝ) * ((p₁ : ℝ) * (y : ℝ)) ≤ (p₁ : ℝ) * ((y - 1 : ℕ) : ℝ) := by nlinarith
            rw [show 4 * ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ))) = (N : ℝ) / ((1 / 4 : ℝ) * ((p₁ : ℝ) * (y : ℝ))) by ring]
            exact div_le_div_of_nonneg_left hNR_pos.le (by positivity) hden
          calc Real.sqrt ((N : ℝ) / ((p₁ * (y - 1) : ℕ) : ℝ))
              ≤ Real.sqrt (4 * ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ)))) := Real.sqrt_le_sqrt hdiv
            _ = 2 * Real.sqrt ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ))) := by
                rw [Real.sqrt_mul (by norm_num)]; norm_num
        have hrat_y : ‖thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ / Real.log (((y - 1 : ℕ) : ℝ)) ≤
            80 * (y : ℝ) ^ (3 / 4 : ℝ) := by
          calc ‖thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ / Real.log (((y - 1 : ℕ) : ℝ))
              ≤ ((96 * Real.log (r : ℝ) + 1060) * (y : ℝ) ^ (3 / 4 : ℝ)) / Real.log (((y - 1 : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_right htheta_y1' (by linarith)
            _ = ((96 * Real.log (r : ℝ) + 1060) / Real.log (((y - 1 : ℕ) : ℝ))) * (y : ℝ) ^ (3 / 4 : ℝ) := by ring
            _ ≤ 80 * (y : ℝ) ^ (3 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_right hratio_le (Real.rpow_nonneg hy_pos.le _)
        have hy34_le_32 : (y : ℝ) ^ (3 / 4 : ℝ) ≤ (y : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by lia : 1 ≤ y)) (by norm_num)
        have hprod_y32 : (y : ℝ) ^ (3 / 4 : ℝ) * (y : ℝ) ^ (3 / 4 : ℝ) = (y : ℝ) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add hy_pos]; norm_num
        calc ‖∑ p₂ ∈ P2 p₁, _‖ * ‖thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖
            ≤ ((1 / Real.log (((y - 1 : ℕ) : ℝ))) *
                (3200000 * (32 * Real.log (r : ℝ) + 323) * Real.sqrt ((N : ℝ) / ((p₁ * (y - 1) : ℕ) : ℝ)) +
                  24 * ‖thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖) + 72) *
                ‖thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ :=
              mul_le_mul_of_nonneg_right hb2 (norm_nonneg _)
          _ = 3200000 * (32 * Real.log (r : ℝ) + 323) *
                  Real.sqrt ((N : ℝ) / ((p₁ * (y - 1) : ℕ) : ℝ)) *
                  (‖thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ / Real.log (((y - 1 : ℕ) : ℝ))) +
                24 * (‖thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ / Real.log (((y - 1 : ℕ) : ℝ))) *
                  ‖thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ +
                72 * ‖thetaCharSharp (((y - 1 : ℕ) : ℝ)) ψ‖ := by ring
          _ ≤ 3200000 * (32 * Real.log (r : ℝ) + 323) *
                  (2 * Real.sqrt ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ)))) * (80 * (y : ℝ) ^ (3 / 4 : ℝ)) +
                24 * (80 * (y : ℝ) ^ (3 / 4 : ℝ)) * ((96 * Real.log (r : ℝ) + 1060) * (y : ℝ) ^ (3 / 4 : ℝ)) +
                72 * ((96 * Real.log (r : ℝ) + 1060) * (y : ℝ) ^ (3 / 2 : ℝ)) := by
              refine add_le_add (add_le_add ?_ ?_) ?_
              · refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrtY (by positivity)) hrat_y
                  (div_nonneg (norm_nonneg _) (by linarith)) (by positivity)
              · refine mul_le_mul (mul_le_mul_of_nonneg_left hrat_y (by norm_num)) htheta_y1'
                  (norm_nonneg _) (by positivity)
              · exact mul_le_mul_of_nonneg_left
                  (htheta_y1'.trans (mul_le_mul_of_nonneg_left hy34_le_32 (by positivity))) (by norm_num)
          _ = 80 * 3200000 * (32 * Real.log (r : ℝ) + 323) *
                  (2 * Real.sqrt ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ)))) * (y : ℝ) ^ (3 / 4 : ℝ) +
                (80 * 24 + 72) * (96 * Real.log (r : ℝ) + 1060) * (y : ℝ) ^ (3 / 2 : ℝ) := by
              rw [show (24 : ℝ) * (80 * (y : ℝ) ^ (3 / 4 : ℝ)) *
                  ((96 * Real.log (r : ℝ) + 1060) * (y : ℝ) ^ (3 / 4 : ℝ)) =
                24 * 80 * (96 * Real.log (r : ℝ) + 1060) * ((y : ℝ) ^ (3 / 4 : ℝ) * (y : ℝ) ^ (3 / 4 : ℝ)) by ring,
                hprod_y32]
              ring
    -- Sum hper_p1 over p₁ ∈ P1 ⊆ Icc 1 y
    have hP1_sub : P1 ⊆ Finset.Icc 1 y := fun p₁ hp₁ => by
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp₁).1
      exact Finset.mem_Icc.mpr ⟨by lia, h1.2.le⟩
    have hP1_sub_pr : P1 ⊆ (Finset.Ico z y).filter Nat.Prime := fun p₁ hp₁ => by
      have h1 := Finset.mem_filter.mp hp₁
      exact Finset.mem_filter.mpr ⟨h1.1, h1.2.1⟩
    have hsum_inv_p1 : ∑ p₁ ∈ P1, (1 : ℝ) / (p₁ : ℝ) ≤ S1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hP1_sub_pr fun _ _ _ => by positivity).trans hS1
    have hsum_sqrt_p1 : ∑ p₁ ∈ P1, Real.sqrt ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ))) ≤
        2 * Real.sqrt (N : ℝ) := by
      calc ∑ p₁ ∈ P1, Real.sqrt ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ)))
          ≤ ∑ p₁ ∈ Finset.Icc 1 y, Real.sqrt ((N : ℝ) / (y : ℝ)) * ((1 : ℝ) / Real.sqrt (p₁ : ℝ)) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hP1_sub fun _ _ _ => Real.sqrt_nonneg _).trans_eq ?_
            refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [Real.sqrt_div hNR_pos.le, Real.sqrt_div hNR_pos.le, Real.sqrt_mul (Nat.cast_nonneg p₁)]; ring
        _ = Real.sqrt ((N : ℝ) / (y : ℝ)) * ∑ p₁ ∈ Finset.Icc 1 y, (1 : ℝ) / Real.sqrt (p₁ : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ Real.sqrt ((N : ℝ) / (y : ℝ)) * (2 * Real.sqrt (y : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sqrt_le y) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (N : ℝ) := by
            rw [Real.sqrt_div hNR_pos.le]; field_simp [(Real.sqrt_pos.mpr hy_pos).ne']
    have hcard_P1 : (P1.card : ℝ) ≤ (y : ℝ) := by
      exact_mod_cast (Finset.card_le_card hP1_sub).trans (by simp)
    have hsqrtN_y34 : Real.sqrt (N : ℝ) * (y : ℝ) ^ (3 / 4 : ℝ) ≤ (y : ℝ) ^ (5 / 2 : ℝ) := by
      have hsq : Real.sqrt (N : ℝ) ≤ (y : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have hNyR : (N : ℝ) ≤ (y : ℝ) ^ (3 : ℕ) := by exact_mod_cast hNy
        calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ ((y : ℝ) ^ (3 : ℕ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow hNR_pos.le hNyR (by norm_num)
          _ = (y : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]; norm_num
      have h94 : (y : ℝ) ^ (3 / 2 : ℝ) * (y : ℝ) ^ (3 / 4 : ℝ) = (y : ℝ) ^ (9 / 4 : ℝ) := by
        rw [← Real.rpow_add hy_pos]; norm_num
      have hle : (y : ℝ) ^ (9 / 4 : ℝ) ≤ (y : ℝ) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by lia : 1 ≤ y)) (by norm_num)
      exact (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hy_pos.le _)).trans (h94 ▸ hle)
    have hy_mul_y32 : (y : ℝ) * (y : ℝ) ^ (3 / 2 : ℝ) = (y : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hy_pos.le (by norm_num)]; norm_num
    have hlogN_div_y : Real.log (N : ℝ) / (y : ℝ) ≤ 6 / Real.sqrt (y : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ 6 * Real.sqrt (y : ℝ) := by
        linarith [hlogN_le_3logy, log_le_two_mul_sqrt hy_pos]
      rw [div_le_div_iff₀ hy_pos (Real.sqrt_pos.mpr hy_pos)]
      have hsq : Real.sqrt (y : ℝ) * Real.sqrt (y : ℝ) = (y : ℝ) := Real.mul_self_sqrt hy_pos.le
      nlinarith [Real.sqrt_nonneg (y : ℝ)]
    have hsum_all :
        ‖∑ p₁ ∈ P1, ψ (p₁ : ZMod r) *
            ∑ p₂ ∈ P2 p₁, ψ (p₂ : ZMod r) *
              ∑ p₃ ∈ P3 p₁ p₂, (W (N - p₁ * p₂ * p₃) : ℂ) * ψ (p₃ : ZMod r)‖ ≤
          (3200000 * (32 * Real.log (r : ℝ) + 323) * (2 * (N : ℝ) / Real.sqrt (y : ℝ)) +
              15 * (Real.log (N : ℝ) / (y : ℝ)) * (N : ℝ)) * S1 +
            80 * 3200000 * (32 * Real.log (r : ℝ) + 323) * 4 * (y : ℝ) ^ (5 / 2 : ℝ) +
            (80 * 24 + 72) * (96 * Real.log (r : ℝ) + 1060) * (y : ℝ) ^ (5 / 2 : ℝ) := by
      calc ‖∑ p₁ ∈ P1, _‖
          ≤ ∑ p₁ ∈ P1,
              ((3200000 * (32 * Real.log (r : ℝ) + 323) * (2 * (N : ℝ) / ((p₁ : ℝ) * Real.sqrt (y : ℝ))) +
                  15 * Real.log (N : ℝ) * ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ)))) +
                (80 * 3200000 * (32 * Real.log (r : ℝ) + 323) *
                    (2 * Real.sqrt ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ)))) * (y : ℝ) ^ (3 / 4 : ℝ) +
                  (80 * 24 + 72) * (96 * Real.log (r : ℝ) + 1060) * (y : ℝ) ^ (3 / 2 : ℝ))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hper_p1)
        _ = (3200000 * (32 * Real.log (r : ℝ) + 323) * (2 * (N : ℝ) / Real.sqrt (y : ℝ)) +
                15 * (Real.log (N : ℝ) / (y : ℝ)) * (N : ℝ)) * (∑ p₁ ∈ P1, (1 : ℝ) / (p₁ : ℝ)) +
              80 * 3200000 * (32 * Real.log (r : ℝ) + 323) * 2 * (y : ℝ) ^ (3 / 4 : ℝ) *
                (∑ p₁ ∈ P1, Real.sqrt ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ)))) +
              (80 * 24 + 72) * (96 * Real.log (r : ℝ) + 1060) * (P1.card : ℝ) * (y : ℝ) ^ (3 / 2 : ℝ) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            have ha : ∑ p₁ ∈ P1, 3200000 * (32 * Real.log (r : ℝ) + 323) *
                  (2 * (N : ℝ) / ((p₁ : ℝ) * Real.sqrt (y : ℝ))) =
                3200000 * (32 * Real.log (r : ℝ) + 323) * (2 * (N : ℝ) / Real.sqrt (y : ℝ)) *
                  ∑ p₁ ∈ P1, (1 : ℝ) / (p₁ : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => by ring
            have hb : ∑ p₁ ∈ P1, 15 * Real.log (N : ℝ) * ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ))) =
                15 * (Real.log (N : ℝ) / (y : ℝ)) * (N : ℝ) * ∑ p₁ ∈ P1, (1 : ℝ) / (p₁ : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => by ring
            have hc : ∑ p₁ ∈ P1, 80 * 3200000 * (32 * Real.log (r : ℝ) + 323) *
                  (2 * Real.sqrt ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ)))) * (y : ℝ) ^ (3 / 4 : ℝ) =
                80 * 3200000 * (32 * Real.log (r : ℝ) + 323) * 2 * (y : ℝ) ^ (3 / 4 : ℝ) *
                  ∑ p₁ ∈ P1, Real.sqrt ((N : ℝ) / ((p₁ : ℝ) * (y : ℝ))) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => by ring
            rw [ha, hb, hc]; ring
        _ ≤ (3200000 * (32 * Real.log (r : ℝ) + 323) * (2 * (N : ℝ) / Real.sqrt (y : ℝ)) +
                15 * (Real.log (N : ℝ) / (y : ℝ)) * (N : ℝ)) * S1 +
              80 * 3200000 * (32 * Real.log (r : ℝ) + 323) * 2 * (y : ℝ) ^ (3 / 4 : ℝ) *
                (2 * Real.sqrt (N : ℝ)) +
              (80 * 24 + 72) * (96 * Real.log (r : ℝ) + 1060) * (y : ℝ) * (y : ℝ) ^ (3 / 2 : ℝ) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul_of_nonneg_left hsum_inv_p1 (by positivity)
            · exact mul_le_mul_of_nonneg_left hsum_sqrt_p1 (by positivity)
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcard_P1 (by positivity)) (Real.rpow_nonneg hy_pos.le _)
        _ ≤ _ := by
            refine add_le_add (add_le_add le_rfl ?_) ?_
            · calc 80 * 3200000 * (32 * Real.log (r : ℝ) + 323) * 2 * (y : ℝ) ^ (3 / 4 : ℝ) *
                      (2 * Real.sqrt (N : ℝ))
                  = 80 * 3200000 * (32 * Real.log (r : ℝ) + 323) * 4 *
                      (Real.sqrt (N : ℝ) * (y : ℝ) ^ (3 / 4 : ℝ)) := by ring
                _ ≤ 80 * 3200000 * (32 * Real.log (r : ℝ) + 323) * 4 * (y : ℝ) ^ (5 / 2 : ℝ) :=
                    mul_le_mul_of_nonneg_left hsqrtN_y34 (by positivity)
            · rw [mul_assoc _ (y : ℝ) ((y : ℝ) ^ (3 / 2 : ℝ)), hy_mul_y32]
    have ht1 : (3200000 * (32 * Real.log (r : ℝ) + 323) * (2 * (N : ℝ) / Real.sqrt (y : ℝ)) +
          15 * (Real.log (N : ℝ) / (y : ℝ)) * (N : ℝ)) * S1 ≤
        3 * 10 ^ 8 * (Real.log (r : ℝ) + 12) * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) := by
      have h15 : 15 * (Real.log (N : ℝ) / (y : ℝ)) * (N : ℝ) ≤ 90 * ((N : ℝ) / Real.sqrt (y : ℝ)) := by
        calc 15 * (Real.log (N : ℝ) / (y : ℝ)) * (N : ℝ)
            ≤ 15 * (6 / Real.sqrt (y : ℝ)) * (N : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlogN_div_y (by norm_num : (0 : ℝ) ≤ 15)) hNR_pos.le
          _ = 90 * ((N : ℝ) / Real.sqrt (y : ℝ)) := by ring
      have hbr : 3200000 * (32 * Real.log (r : ℝ) + 323) * (2 * (N : ℝ) / Real.sqrt (y : ℝ)) +
            15 * (Real.log (N : ℝ) / (y : ℝ)) * (N : ℝ) ≤
          3 * 10 ^ 8 * (Real.log (r : ℝ) + 12) * ((N : ℝ) / Real.sqrt (y : ℝ)) := by
        have hcoeff : 6400000 * (32 * Real.log (r : ℝ) + 323) + 90 ≤
            3 * 10 ^ 8 * (Real.log (r : ℝ) + 12) := by
          clear * - hlogr_nn; linarith
        calc 3200000 * (32 * Real.log (r : ℝ) + 323) * (2 * (N : ℝ) / Real.sqrt (y : ℝ)) +
              15 * (Real.log (N : ℝ) / (y : ℝ)) * (N : ℝ)
            ≤ 6400000 * (32 * Real.log (r : ℝ) + 323) * ((N : ℝ) / Real.sqrt (y : ℝ)) +
              90 * ((N : ℝ) / Real.sqrt (y : ℝ)) := by
              refine add_le_add ?_ h15
              exact le_of_eq (by ring)
          _ = (6400000 * (32 * Real.log (r : ℝ) + 323) + 90) * ((N : ℝ) / Real.sqrt (y : ℝ)) := by ring
          _ ≤ 3 * 10 ^ 8 * (Real.log (r : ℝ) + 12) * ((N : ℝ) / Real.sqrt (y : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoeff (div_nonneg hNR_pos.le (Real.sqrt_nonneg _))
      calc (3200000 * (32 * Real.log (r : ℝ) + 323) * (2 * (N : ℝ) / Real.sqrt (y : ℝ)) +
              15 * (Real.log (N : ℝ) / (y : ℝ)) * (N : ℝ)) * S1
          ≤ 3 * 10 ^ 8 * (Real.log (r : ℝ) + 12) * ((N : ℝ) / Real.sqrt (y : ℝ)) * S1 :=
            mul_le_mul_of_nonneg_right hbr hS1_nn
        _ = 3 * 10 ^ 8 * (Real.log (r : ℝ) + 12) * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) := by
            ring
    have ht2 : 80 * 3200000 * (32 * Real.log (r : ℝ) + 323) * 4 * (y : ℝ) ^ (5 / 2 : ℝ) +
          (80 * 24 + 72) * (96 * Real.log (r : ℝ) + 1060) * (y : ℝ) ^ (5 / 2 : ℝ) ≤
        35 * 10 ^ 9 * (Real.log (r : ℝ) + 12) * (y : ℝ) ^ (5 / 2 : ℝ) := by
      have hcoeff : 80 * 3200000 * (32 * Real.log (r : ℝ) + 323) * 4 +
            (80 * 24 + 72) * (96 * Real.log (r : ℝ) + 1060) ≤
          35 * 10 ^ 9 * (Real.log (r : ℝ) + 12) := by
        clear * - hlogr_nn; linarith
      calc 80 * 3200000 * (32 * Real.log (r : ℝ) + 323) * 4 * (y : ℝ) ^ (5 / 2 : ℝ) +
            (80 * 24 + 72) * (96 * Real.log (r : ℝ) + 1060) * (y : ℝ) ^ (5 / 2 : ℝ)
          = (80 * 3200000 * (32 * Real.log (r : ℝ) + 323) * 4 +
              (80 * 24 + 72) * (96 * Real.log (r : ℝ) + 1060)) * (y : ℝ) ^ (5 / 2 : ℝ) := by ring
        _ ≤ 35 * 10 ^ 9 * (Real.log (r : ℝ) + 12) * (y : ℝ) ^ (5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hy_pos.le (5 / 2 : ℝ))
    calc _ ≤ (3200000 * (32 * Real.log (r : ℝ) + 323) * (2 * (N : ℝ) / Real.sqrt (y : ℝ)) +
                15 * (Real.log (N : ℝ) / (y : ℝ)) * (N : ℝ)) * S1 +
              (80 * 3200000 * (32 * Real.log (r : ℝ) + 323) * 4 * (y : ℝ) ^ (5 / 2 : ℝ) +
                (80 * 24 + 72) * (96 * Real.log (r : ℝ) + 1060) * (y : ℝ) ^ (5 / 2 : ℝ)) := by
            refine hsum_all.trans_eq (by ring)
      _ ≤ 3 * 10 ^ 8 * (Real.log (r : ℝ) + 12) * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) +
            35 * 10 ^ 9 * (Real.log (r : ℝ) + 12) * (y : ℝ) ^ (5 / 2 : ℝ) := add_le_add ht1 ht2
      _ = (Real.log (r : ℝ) + 12) *
            (3 * 10 ^ 8 * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) +
              35 * 10 ^ 9 * (y : ℝ) ^ (5 / 2 : ℝ)) := by ring
  -- Step 5: Combine via 2 * bTripleCharSum = Unord + Diag
  have h2eq := congrArg norm (two_mul_bTripleCharSum_eq_unord_add_diag W N z y r ψ)
  rw [norm_mul, Complex.norm_ofNat] at h2eq
  have htri : (2 : ℝ) * ‖bTripleCharSum W N z y r ψ‖ ≤
      (Real.log (r : ℝ) + 12) *
        (3 * 10 ^ 8 * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) +
          35 * 10 ^ 9 * (y : ℝ) ^ (5 / 2 : ℝ)) + 100 * (y : ℝ) ^ (5 / 2 : ℝ) := by
    have hna := norm_add_le
      (∑ t ∈ bTriplesUnord N z y, (W (N - t.1 * t.2.1 * t.2.2) : ℂ) * ψ ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod r))
      (∑ t ∈ bTriplesDiag N z y, (W (N - t.1 * t.2 * t.2) : ℂ) * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r))
    rw [← h2eq] at hna
    exact hna.trans (add_le_add hunord_le hdiag_le)
  have h100 : 100 * (y : ℝ) ^ (5 / 2 : ℝ) ≤ (Real.log (r : ℝ) + 12) * (5 * 10 ^ 9 * (y : ℝ) ^ (5 / 2 : ℝ)) := by
    have hc : (100 : ℝ) ≤ (Real.log (r : ℝ) + 12) * (5 * 10 ^ 9) := by clear * - hlogr_nn; linarith
    exact (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hy_pos.le (5 / 2 : ℝ))).trans_eq (by ring)
  have hnn_term : 0 ≤ (Real.log (r : ℝ) + 12) * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) := by
    positivity
  have hfinal : (2 : ℝ) * ‖bTripleCharSum W N z y r ψ‖ ≤
      (2 : ℝ) * ((Real.log (r : ℝ) + 12) *
        (2 * 10 ^ 8 * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) +
          2 * 10 ^ 10 * (y : ℝ) ^ (5 / 2 : ℝ))) := by
    have h1 := htri.trans (add_le_add_right h100 _)
    clear * - h1 hnn_term
    linarith
  clear * - hfinal
  linarith

open Classical in
/-- Low-conductor (`1 < r ≤ R₀`) piece of `weightedRemBSet W N z y d`. -/
def bSetLowRem (W : ℕ → ℝ) (N z y R₀ d : ℕ) : ℂ :=
  (1 / (Nat.totient d : ℂ)) *
    ∑ r ∈ d.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ψ (N : ZMod r)⁻¹ * bTripleCharSum W N z y r ψ

open Classical in
/-- High-conductor (`R₀ < r`) piece of `weightedRemBSet W N z y d`. -/
def bSetHighRem (W : ℕ → ℝ) (N z y R₀ d : ℕ) : ℂ :=
  (1 / (Nat.totient d : ℂ)) *
    ∑ r ∈ d.divisors.filter (fun r => R₀ < r),
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ψ (N : ZMod r)⁻¹ * bTripleCharSum W N z y r ψ

open Classical in
/-- Exact low/high/defect decomposition of `weightedRemBSet W N z y d` at cutoff `1 ≤ R₀`. -/
theorem weightedRemBSet_eq_low_add_high_sub_defect {W : ℕ → ℝ} {N z y D_B R₀ d : ℕ}
    (hR₀ : 1 ≤ R₀) (hd : d ∈ BuchstabSwitching.D_xi (bSievePrimes N y) D_B) :
    (BuchstabSwitchingK2.weightedRemBSet W N z y d : ℂ) =
      bSetLowRem W N z y R₀ d + bSetHighRem W N z y R₀ d - (bTripleCopDefect W N z y d : ℂ) := by
  rw [weightedRemBSet_eq_primitive_sub_defect hd]
  unfold bSetLowRem bSetHighRem
  rw [← mul_add]
  congr 2
  rw [← Finset.sum_filter_add_sum_filter_not (d.divisors.filter (1 < ·)) (fun r => r ≤ R₀)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r; simp only [Finset.mem_filter]; lia
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r; simp only [Finset.mem_filter]; lia

open Classical in
/-- Direct `3^ω(L)`-weighted low-conductor GRH bound (ZERO Cauchy–Schwarz loss!). -/
theorem sum_three_pow_omega_low_conductors_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {N z y D_B R₀ : ℕ} (hEven : Even N) (hDB : 1 ≤ D_B) (hR₀ : 1 ≤ R₀)
    (hy : 10 ^ 21 ≤ y) (hz : 2 ≤ z) (hzy : z ≤ y) (hN : 10 ^ 10 ≤ N) (hNy : N ≤ y ^ 3)
    {S1 : ℝ} (hS1_nn : 0 ≤ S1)
    (hS1 : ∑ p₁ ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) ≤ S1)
    (hR₀_le : (R₀ : ℝ) ≤ Real.sqrt (((y - 1 : ℕ) : ℝ)))
    (Dset : Finset ℕ) (hDset : Dset ⊆ BuchstabSwitching.D_xi (bSievePrimes N y) D_B) :
    ∑ L ∈ Dset, (3 : ℝ) ^ L.primeFactors.card *
        ‖bSetLowRem (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N) N z y R₀ L‖ ≤
      (1 / 16 : ℝ) * (R₀ : ℝ) * (Real.log (R₀ : ℝ) + 6) ^ 2 *
        (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6) *
        ((Real.log (R₀ : ℝ) + 12) *
          (2 * 10 ^ 8 * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) +
            2 * 10 ^ 10 * (y : ℝ) ^ (5 / 2 : ℝ))) := by
  set B_low : ℝ := (Real.log (R₀ : ℝ) + 12) *
    (2 * 10 ^ 8 * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) +
      2 * 10 ^ 10 * (y : ℝ) ^ (5 / 2 : ℝ))
  have hB_nn : 0 ≤ B_low := by
    have : 0 ≤ Real.log (R₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hR₀)
    dsimp only [B_low]; positivity
  -- Step 1: Bound each L-term by (3^ω(L) / φ(L)) * ∑_{r ∣ L, 1 < r ≤ R₀} φ(r) * B_low
  have hL_le : ∀ L ∈ Dset,
      (3 : ℝ) ^ L.primeFactors.card *
        ‖bSetLowRem (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N) N z y R₀ L‖ ≤
      B_low * ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
        ((3 : ℝ) ^ L.primeFactors.card / (Nat.totient L : ℝ)) * (Nat.totient r : ℝ) := by
    intro L hL
    unfold bSetLowRem
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hphi_nn : 0 ≤ 1 / (Nat.totient L : ℝ) := by positivity
    have hsum_r :
        ‖∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ψ (N : ZMod r)⁻¹ *
                bTripleCharSum (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N)
                  N z y r ψ‖ ≤
        ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀), (Nat.totient r : ℝ) * B_low := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      have hr' := Finset.mem_filter.mp hr
      have hr1 : 1 < r := hr'.2.1
      have hrR : r ≤ R₀ := hr'.2.2
      have : NeZero r := ⟨by lia⟩
      have hcard_prim : (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)).card : ℝ) ≤
          (Nat.totient r : ℝ) := by
        have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)).card ≤
            (Finset.univ : Finset (DirichletCharacter ℂ r)).card := Finset.card_filter_le _ _
        have h2 : (Finset.univ : Finset (DirichletCharacter ℂ r)).card = Nat.totient r := by
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
          exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
        exact_mod_cast (h2 ▸ h1)
      have hψ_le : ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖ψ (N : ZMod r)⁻¹ *
            bTripleCharSum (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N)
              N z y r ψ‖ ≤ B_low := by
        intro ψ hψ
        have hprim : ψ.IsPrimitive := (Finset.mem_filter.mp hψ).2
        have hne1 : ψ ≠ 1 := by
          intro h1; subst h1
          have hc : (1 : DirichletCharacter ℂ r).conductor = 1 := DirichletCharacter.conductor_one
          have hp : (1 : DirichletCharacter ℂ r).conductor = r := hprim
          lia
        have hr_sqrt : (r : ℝ) ≤ Real.sqrt (((y - 1 : ℕ) : ℝ)) :=
          (by exact_mod_cast hrR : (r : ℝ) ≤ (R₀ : ℝ)).trans hR₀_le
        have hbd := norm_bTripleCharSum_le_of_grh hGRH hy hz hzy hN hNy hS1_nn hS1 ψ hprim hne1 hr_sqrt
        have hlogr_le : Real.log (r : ℝ) ≤ Real.log (R₀ : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by lia : 0 < r)) (by exact_mod_cast hrR)
        have hB_mono : (Real.log (r : ℝ) + 12) *
              (2 * 10 ^ 8 * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) +
                2 * 10 ^ 10 * (y : ℝ) ^ (5 / 2 : ℝ)) ≤ B_low :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (norm_nonneg _)).trans
          (by rw [one_mul]; exact hbd.trans hB_mono)
      calc ‖∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive), _‖
          ≤ ∑ _ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive), B_low :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hψ_le)
        _ = (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)).card : ℝ) * B_low := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Nat.totient r : ℝ) * B_low := mul_le_mul_of_nonneg_right hcard_prim hB_nn
    calc (3 : ℝ) ^ L.primeFactors.card * ((1 / (Nat.totient L : ℝ)) * ‖∑ r ∈ _, _‖)
        ≤ (3 : ℝ) ^ L.primeFactors.card * ((1 / (Nat.totient L : ℝ)) *
            ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀), (Nat.totient r : ℝ) * B_low) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_r hphi_nn) (by positivity)
      _ = B_low * ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
            ((3 : ℝ) ^ L.primeFactors.card / (Nat.totient L : ℝ)) * (Nat.totient r : ℝ) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
  -- Step 2: Reindex (L, r) ↦ (r, m = L / r) using 3^ω(L)/φ(L) * φ(r) = 3^ω(r) * (3^ω(m)/φ(m))
  have hodd_sqf_D : ∀ L ∈ Dset, Odd L ∧ Squarefree L ∧ 1 ≤ L ∧ L ≤ D_B := by
    intro L hL
    have hL_mem := hDset hL
    have hpos := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime hL_mem
    have hsqf := BuchstabSwitching.squarefree_of_mem_D_xi bSievePrimes_prime hL_mem
    have hle := (BuchstabSwitching.mem_D_xi_iff _ _ _).mp hL_mem |>.2
    have hodd : Odd L := by
      refine Nat.odd_iff.mpr ?_
      by_contra hne
      have h2L : 2 ∣ L := Nat.dvd_of_mod_eq_zero (by lia)
      have h2mem := BuchstabSwitching.primeFactors_subset_of_mem_D_xi bSievePrimes_prime hL_mem
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2L, hpos.ne'⟩)
      have h2gt := bSievePrimes_gt_two hEven 2 h2mem
      lia
    exact ⟨hodd, hsqf, hpos, hle⟩
  let P_src : Finset (Σ L : ℕ, ℕ) := Dset.sigma fun L => L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀)
  let R_set : Finset ℕ := (Finset.Icc 1 R₀).filter (fun r => Odd r ∧ Squarefree r)
  let M_set : Finset ℕ := (Finset.Icc 1 D_B).filter (fun m => Odd m ∧ Squarefree m)
  have hswap :
      ∑ L ∈ Dset, ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
          ((3 : ℝ) ^ L.primeFactors.card / (Nat.totient L : ℝ)) * (Nat.totient r : ℝ) ≤
        (∑ r ∈ R_set, (3 : ℝ) ^ r.primeFactors.card) *
          (∑ m ∈ M_set, (3 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) := by
    have hsig : ∑ L ∈ Dset, ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
          ((3 : ℝ) ^ L.primeFactors.card / (Nat.totient L : ℝ)) * (Nat.totient r : ℝ) =
        ∑ x ∈ P_src, ((3 : ℝ) ^ x.1.primeFactors.card / (Nat.totient x.1 : ℝ)) * (Nat.totient x.2 : ℝ) :=
      Finset.sum_sigma' _ _ _
    rw [hsig]
    have hfac : ∀ x ∈ P_src,
        ((3 : ℝ) ^ x.1.primeFactors.card / (Nat.totient x.1 : ℝ)) * (Nat.totient x.2 : ℝ) =
          (3 : ℝ) ^ x.2.primeFactors.card * ((3 : ℝ) ^ (x.1 / x.2).primeFactors.card /
            (Nat.totient (x.1 / x.2) : ℝ)) := by
      rintro ⟨L, r⟩ hx
      simp only [P_src, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
      rcases hx with ⟨hL, ⟨hrL, hL0⟩, hr1, _⟩
      have hL_sqf := (hodd_sqf_D L hL).2.1
      have hcop : Nat.Coprime r (L / r) := by
        refine Nat.coprime_iff_gcd_eq_one.mpr ?_
        by_contra hne
        obtain ⟨p, hp_pr, hp_g⟩ := Nat.exists_prime_and_dvd hne
        have hsq : p * p ∣ L := by
          rw [← Nat.mul_div_cancel' hrL]
          exact mul_dvd_mul (hp_g.trans (Nat.gcd_dvd_left _ _)) (hp_g.trans (Nat.gcd_dvd_right _ _))
        exact hp_pr.ne_one (Nat.isUnit_iff.mp (hL_sqf p hsq))
      have hphi_eq : Nat.totient L = Nat.totient r * Nat.totient (L / r) := by
        conv_lhs => rw [← Nat.mul_div_cancel' hrL]
        exact Nat.totient_mul hcop
      have hcard_eq : L.primeFactors.card = r.primeFactors.card + (L / r).primeFactors.card := by
        have hmul : r * (L / r) = L := Nat.mul_div_cancel' hrL
        have hr0 : r ≠ 0 := by lia
        have hLr0 : L / r ≠ 0 := by
          have : 0 < L / r := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hrL) (by lia)
          lia
        conv_lhs => rw [← hmul]
        rw [Nat.Coprime.primeFactors_mul hcop, Finset.card_union_of_disjoint]
        exact hcop.disjoint_primeFactors
      have hphir_ne : (Nat.totient r : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by lia)).ne'
      rw [hphi_eq, hcard_eq, pow_add, Nat.cast_mul]
      field_simp [hphir_ne]
    rw [Finset.sum_congr rfl hfac]
    have himg : ∑ x ∈ P_src, (3 : ℝ) ^ x.2.primeFactors.card *
          ((3 : ℝ) ^ (x.1 / x.2).primeFactors.card / (Nat.totient (x.1 / x.2) : ℝ)) =
        ∑ y ∈ P_src.image (fun x : Σ L : ℕ, ℕ => (x.2, x.1 / x.2)),
          (3 : ℝ) ^ y.1.primeFactors.card * ((3 : ℝ) ^ y.2.primeFactors.card / (Nat.totient y.2 : ℝ)) := by
      rw [Finset.sum_image]
      rintro ⟨L₁, r₁⟩ hx₁ ⟨L₂, r₂⟩ hx₂ heq
      simp only [P_src, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx₁ hx₂
      have hr_eq : r₁ = r₂ := congrArg Prod.fst heq
      have hm_eq : L₁ / r₁ = L₂ / r₂ := congrArg Prod.snd heq
      subst hr_eq
      have hL_eq : L₁ = L₂ := by
        rw [← Nat.mul_div_cancel' hx₁.2.1.1, ← Nat.mul_div_cancel' hx₂.2.1.1, hm_eq]
      subst hL_eq; rfl
    have hsub : P_src.image (fun x : Σ L : ℕ, ℕ => (x.2, x.1 / x.2)) ⊆ R_set ×ˢ M_set := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨L, r⟩, hx, rfl⟩
      simp only [P_src, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
      rcases hx with ⟨hL, ⟨hrL, hL0⟩, hr1, hrR⟩
      rcases hodd_sqf_D L hL with ⟨hL_odd, hL_sqf, hL1, hLDB⟩
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by lia, hrR⟩,
          hL_odd.of_dvd_nat hrL, hL_sqf.squarefree_of_dvd hrL⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hL1 hrL) (by lia),
            (Nat.div_le_self L r).trans hLDB⟩,
          hL_odd.of_dvd_nat (Nat.div_dvd_of_dvd hrL),
          hL_sqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hrL)⟩⟩
    rw [himg]
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun y : ℕ × ℕ => (3 : ℝ) ^ y.1.primeFactors.card *
        ((3 : ℝ) ^ y.2.primeFactors.card / (Nat.totient y.2 : ℝ)))
      hsub fun _ _ _ => by positivity).trans_eq ?_
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only; exact (Finset.mul_sum _ _ _).symm
  have hR_bd : ∑ r ∈ R_set, (3 : ℝ) ^ r.primeFactors.card ≤
      (1 / 16 : ℝ) * (R₀ : ℝ) * (Real.log (R₀ : ℝ) + 6) ^ 2 := by
    have h := BuchstabSwitching.odd_squarefree_three_pow_omega_le (R₀ : ℝ) (by exact_mod_cast hR₀)
    simpa [R_set, Nat.floor_natCast] using h
  have hM_bd : ∑ m ∈ M_set, (3 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ) ≤
      BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6 := by
    have h := sum_odd_sqf_pow_omega_div_totient_le 3 (X := (D_B : ℝ)) (by exact_mod_cast hDB)
    simpa [M_set, Nat.floor_natCast, Nat.factorial] using h
  have hRM_le :
      (∑ r ∈ R_set, (3 : ℝ) ^ r.primeFactors.card) *
          (∑ m ∈ M_set, (3 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) ≤
        (1 / 16 : ℝ) * (R₀ : ℝ) * (Real.log (R₀ : ℝ) + 6) ^ 2 *
          (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6) :=
    mul_le_mul hR_bd hM_bd (Finset.sum_nonneg fun _ _ => by positivity)
      (by have : 0 ≤ Real.log (R₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hR₀); positivity)
  calc ∑ L ∈ Dset, (3 : ℝ) ^ L.primeFactors.card *
          ‖bSetLowRem (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N) N z y R₀ L‖
      ≤ ∑ L ∈ Dset, B_low * ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
          ((3 : ℝ) ^ L.primeFactors.card / (Nat.totient L : ℝ)) * (Nat.totient r : ℝ) :=
        Finset.sum_le_sum hL_le
    _ = B_low * ∑ L ∈ Dset, ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
          ((3 : ℝ) ^ L.primeFactors.card / (Nat.totient L : ℝ)) * (Nat.totient r : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ B_low * ((1 / 16 : ℝ) * (R₀ : ℝ) * (Real.log (R₀ : ℝ) + 6) ^ 2 *
          (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6)) :=
        mul_le_mul_of_nonneg_left (hswap.trans hRM_le) hB_nn
    _ = _ := by ring

/-- Direct `3^ω(d)`-weighted coprimality defect bound (ZERO Cauchy–Schwarz loss!). -/
theorem sum_three_pow_omega_bTripleCopDefect_le {W : ℕ → ℝ} {W_max : ℝ} {N z y D_B : ℕ}
    (hEven : Even N) (hz : 2 ≤ z) (hDB : 1 ≤ D_B)
    (hW_ub : ∀ n, W n ≤ W_max) (hW_max_nn : 0 ≤ W_max)
    (Dset : Finset ℕ) (hDset : Dset ⊆ BuchstabSwitching.D_xi (bSievePrimes N y) D_B) :
    ∑ d ∈ Dset, (3 : ℝ) ^ d.primeFactors.card * bTripleCopDefect W N z y d ≤
      3 * W_max *
        ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6) +
          (1 / 16 : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 6) ^ 2) / ((z : ℝ) - 1) := by
  have hsingle : ∀ d ∈ Dset,
      (3 : ℝ) ^ d.primeFactors.card * bTripleCopDefect W N z y d ≤
        ∑ p₁ ∈ d.primeFactors.filter (z ≤ ·),
          (3 * W_max / ((p₁ : ℝ) - 1)) *
            ((3 : ℝ) ^ (d / p₁).primeFactors.card * ((N : ℝ) / (d : ℝ) + 1)) := by
    intro d hd
    have hd_mem := hDset hd
    have hd_pos : 0 < d := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime hd_mem
    have hd_sqf : Squarefree d := BuchstabSwitching.squarefree_of_mem_D_xi bSievePrimes_prime hd_mem
    unfold bTripleCopDefect
    let S := (BuchstabSwitchingK2.bTriples N z y).filter
      (fun t => t.1 ∣ d ∧ (d / t.1) ∣ N - t.1 * t.2.1 * t.2.2)
    have hfiber : ∑ t ∈ S, W (N - t.1 * t.2.1 * t.2.2) / ((t.1 : ℝ) - 1) =
        ∑ p₁ ∈ d.primeFactors.filter (z ≤ ·),
          ∑ t ∈ S.filter (fun t => t.1 = p₁), W (N - t.1 * t.2.1 * t.2.2) / ((t.1 : ℝ) - 1) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun t ht => ?_) _
      have ht' := Finset.mem_filter.mp ht
      have hbt := Finset.mem_filter.mp ht'.1
      have hp1_ge : z ≤ t.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hbt.1).1).1
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hbt.2.2.1, ht'.2.1, hd_pos.ne'⟩, hp1_ge⟩
    rw [hfiber, Finset.mul_sum]
    refine Finset.sum_le_sum fun p₁ hp₁ => ?_
    have hp₁' := Finset.mem_filter.mp hp₁
    have hp₁_pr : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁'.1
    have hp₁_dvd : p₁ ∣ d := Nat.dvd_of_mem_primeFactors hp₁'.1
    have hd'_pos : 0 < d / p₁ := Nat.div_pos (Nat.le_of_dvd hd_pos hp₁_dvd) hp₁_pr.pos
    have hcop : Nat.Coprime p₁ (d / p₁) := by
      refine hp₁_pr.coprime_iff_not_dvd.mpr fun h => ?_
      rcases h with ⟨k, hk⟩
      have hsq_dvd : p₁ * p₁ ∣ d := ⟨k, by rw [← Nat.mul_div_cancel' hp₁_dvd, hk]; ring⟩
      exact hp₁_pr.ne_one (Nat.isUnit_iff.mp (hd_sqf p₁ hsq_dvd))
    have hcard_eq : d.primeFactors.card = 1 + (d / p₁).primeFactors.card := by
      have hmul : p₁ * (d / p₁) = d := Nat.mul_div_cancel' hp₁_dvd
      conv_lhs => rw [← hmul]
      rw [Nat.Coprime.primeFactors_mul hcop,
        Finset.card_union_of_disjoint hcop.disjoint_primeFactors, hp₁_pr.primeFactors,
        Finset.card_singleton]
    have hsub_fib : S.filter (fun t => t.1 = p₁) ⊆
        (BuchstabSwitchingK2.bTriples N z y).filter
          (fun t => t.1 = p₁ ∧ (d / p₁) ∣ N - t.1 * t.2.1 * t.2.2) := by
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      have htS := Finset.mem_filter.mp ht'.1
      exact Finset.mem_filter.mpr ⟨htS.1, ht'.2, ht'.2 ▸ htS.2.2⟩
    have hcard_le : (S.filter (fun t => t.1 = p₁)).card ≤ N / d + 1 := by
      have h1 := (Finset.card_le_card hsub_fib).trans
        (card_bTriples_fixed_p1_dvd (N := N) (z := z) (y := y) hp₁_pr hd'_pos hcop)
      rwa [Nat.mul_div_cancel' hp₁_dvd] at h1
    have hp1_sub_pos : (0 : ℝ) < (p₁ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁_pr.two_le
      linarith
    have hsum_le : ∑ t ∈ S.filter (fun t => t.1 = p₁), W (N - t.1 * t.2.1 * t.2.2) / ((t.1 : ℝ) - 1) ≤
        (W_max / ((p₁ : ℝ) - 1)) * ((N : ℝ) / (d : ℝ) + 1) := by
      calc _ ≤ ∑ _t ∈ S.filter (fun t => t.1 = p₁), W_max / ((p₁ : ℝ) - 1) := by
              refine Finset.sum_le_sum fun t ht => ?_
              rw [(Finset.mem_filter.mp ht).2]
              exact div_le_div_of_nonneg_right (hW_ub _) hp1_sub_pos.le
        _ = (W_max / ((p₁ : ℝ) - 1)) * ((S.filter (fun t => t.1 = p₁)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ (W_max / ((p₁ : ℝ) - 1)) * ((N : ℝ) / (d : ℝ) + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hW_max_nn hp1_sub_pos.le)
              have h1 : ((S.filter (fun t => t.1 = p₁)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
                exact_mod_cast hcard_le
              have h2 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
              linarith
    rw [hcard_eq, pow_add, pow_one]
    calc (3 : ℝ) * (3 : ℝ) ^ (d / p₁).primeFactors.card *
            ∑ t ∈ S.filter (fun t => t.1 = p₁), W (N - t.1 * t.2.1 * t.2.2) / ((t.1 : ℝ) - 1)
        ≤ (3 : ℝ) * (3 : ℝ) ^ (d / p₁).primeFactors.card *
            ((W_max / ((p₁ : ℝ) - 1)) * ((N : ℝ) / (d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (3 * W_max / ((p₁ : ℝ) - 1)) *
            ((3 : ℝ) ^ (d / p₁).primeFactors.card * ((N : ℝ) / (d : ℝ) + 1)) := by ring
  have hswap :
      ∑ d ∈ Dset, ∑ p₁ ∈ d.primeFactors.filter (z ≤ ·),
          (3 * W_max / ((p₁ : ℝ) - 1)) *
            ((3 : ℝ) ^ (d / p₁).primeFactors.card * ((N : ℝ) / (d : ℝ) + 1)) ≤
        ∑ p₁ ∈ Finset.Icc z D_B,
          (3 * W_max / ((p₁ : ℝ) - 1)) *
            ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m),
              (3 : ℝ) ^ d'.primeFactors.card * ((N : ℝ) / (((p₁ * d' : ℕ) : ℝ)) + 1) := by
    have hle_Icc : ∀ d ∈ Dset,
        ∑ p₁ ∈ d.primeFactors.filter (z ≤ ·),
          (3 * W_max / ((p₁ : ℝ) - 1)) * ((3 : ℝ) ^ (d / p₁).primeFactors.card * ((N : ℝ) / (d : ℝ) + 1)) =
        ∑ p₁ ∈ Finset.Icc z D_B,
          if p₁ ∈ d.primeFactors then
            (3 * W_max / ((p₁ : ℝ) - 1)) * ((3 : ℝ) ^ (d / p₁).primeFactors.card * ((N : ℝ) / (d : ℝ) + 1))
          else 0 := by
      intro d hd
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p₁; simp only [Finset.mem_filter, Finset.mem_Icc]; constructor
      · rintro ⟨hp1, hzle⟩
        have hd_le : d ≤ D_B := (BuchstabSwitching.mem_D_xi_iff _ _ _).mp (hDset hd) |>.2
        have hd_pos : 0 < d := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime (hDset hd)
        exact ⟨⟨hzle, (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hp1)).trans hd_le⟩, hp1⟩
      · rintro ⟨⟨hzle, _⟩, hp1⟩; exact ⟨hp1, hzle⟩
    rw [Finset.sum_congr rfl hle_Icc, Finset.sum_comm]
    refine Finset.sum_le_sum fun p₁ hp₁ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hp₁_pos : 0 < p₁ := by have := (Finset.mem_Icc.mp hp₁).1; lia
    have hp₁_sub_nn : 0 ≤ (p₁ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hp₁).1.trans' hz)
      linarith
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) hp₁_sub_nn)
    let Dp := Dset.filter (fun d => p₁ ∈ d.primeFactors)
    have himg_eq : ∑ d ∈ Dp, (3 : ℝ) ^ (d / p₁).primeFactors.card * ((N : ℝ) / (d : ℝ) + 1) =
        ∑ d' ∈ Dp.image (fun d => d / p₁),
          (3 : ℝ) ^ d'.primeFactors.card * ((N : ℝ) / (((p₁ * d' : ℕ) : ℝ)) + 1) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun d hd => ?_
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hd).2)]
      · intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hd₁).2),
          ← Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hd₂).2), heq]
    have himg_sub : Dp.image (fun d => d / p₁) ⊆
        (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m) := by
      intro d' hd'
      rcases Finset.mem_image.mp hd' with ⟨d, hd, rfl⟩
      have hd' := Finset.mem_filter.mp hd
      have hd_mem := hDset hd'.1
      have hd_le : d ≤ D_B := (BuchstabSwitching.mem_D_xi_iff _ _ _).mp hd_mem |>.2
      have hd_pos : 0 < d := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime hd_mem
      have hd_sqf : Squarefree d := BuchstabSwitching.squarefree_of_mem_D_xi bSievePrimes_prime hd_mem
      have hp1_dvd : p₁ ∣ d := Nat.dvd_of_mem_primeFactors hd'.2
      have hd_odd : Odd d := by
        refine Nat.odd_iff.mpr ?_
        by_contra hne
        have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by lia)
        have h2mem := BuchstabSwitching.primeFactors_subset_of_mem_D_xi bSievePrimes_prime hd_mem
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hd_pos.ne'⟩)
        have h2gt := bSievePrimes_gt_two hEven 2 h2mem
        lia
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.div_pos (Nat.le_of_dvd hd_pos hp1_dvd) hp₁_pos, Nat.div_le_div_right hd_le⟩,
        hd_odd.of_dvd_nat (Nat.div_dvd_of_dvd hp1_dvd),
        hd_sqf.squarefree_of_dvd (Nat.div_dvd_of_dvd hp1_dvd)⟩
    rw [himg_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
  have hinner : ∀ p₁ ∈ Finset.Icc z D_B,
      (3 * W_max / ((p₁ : ℝ) - 1)) *
          ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m),
            (3 : ℝ) ^ d'.primeFactors.card * ((N : ℝ) / (((p₁ * d' : ℕ) : ℝ)) + 1) ≤
        3 * W_max *
          ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6) +
            (1 / 16 : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 6) ^ 2) *
          ((1 : ℝ) / (((p₁ : ℝ) - 1) * (p₁ : ℝ))) := by
    intro p₁ hp₁
    have hp₁_ge : 2 ≤ p₁ := hz.trans (Finset.mem_Icc.mp hp₁).1
    have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by lia : 0 < p₁)
    have hp₁_sub_pos : (0 : ℝ) < (p₁ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁_ge
      linarith
    have hsplit :
        ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m),
            (3 : ℝ) ^ d'.primeFactors.card * ((N : ℝ) / (((p₁ * d' : ℕ) : ℝ)) + 1) =
        ((N : ℝ) / (p₁ : ℝ)) *
          (∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m),
            (3 : ℝ) ^ d'.primeFactors.card / (d' : ℝ)) +
        ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m),
          (3 : ℝ) ^ d'.primeFactors.card := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d' _ => ?_
      rw [Nat.cast_mul]; ring
    have hsum1 :
        ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m),
            (3 : ℝ) ^ d'.primeFactors.card / (d' : ℝ) ≤
          BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6 := by
      calc ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m),
              (3 : ℝ) ^ d'.primeFactors.card / (d' : ℝ)
          ≤ ∑ d' ∈ (Finset.Icc 1 D_B).filter (fun m => Odd m ∧ Squarefree m),
              (3 : ℝ) ^ d'.primeFactors.card / (d' : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun d' hd' => ?_) (fun _ _ _ => by positivity)
            simp only [Finset.mem_filter, Finset.mem_Icc] at hd' ⊢
            exact ⟨⟨hd'.1.1, hd'.1.2.trans (Nat.div_le_self D_B p₁)⟩, hd'.2⟩
        _ ≤ ∑ d' ∈ (Finset.Icc 1 D_B).filter (fun m => Odd m ∧ Squarefree m),
              (3 : ℝ) ^ d'.primeFactors.card / (Nat.totient d' : ℝ) := by
            refine Finset.sum_le_sum fun d' hd' => ?_
            have hd'1 : 1 ≤ d' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd').1).1
            have hphi_pos : (0 : ℝ) < (Nat.totient d' : ℝ) := by
              exact_mod_cast Nat.totient_pos.mpr (by lia)
            exact div_le_div_of_nonneg_left (by positivity) hphi_pos
              (by exact_mod_cast Nat.totient_le d')
        _ ≤ BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6 := by
            have h := sum_odd_sqf_pow_omega_div_totient_le 3 (X := (D_B : ℝ)) (by exact_mod_cast hDB)
            simpa [Nat.floor_natCast, Nat.factorial] using h
    have hlogDB_nn : 0 ≤ Real.log (D_B : ℝ) := Real.log_nonneg (by exact_mod_cast hDB)
    have hsum2 :
        ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m),
            (3 : ℝ) ^ d'.primeFactors.card ≤
          (1 / 16 : ℝ) * ((D_B : ℝ) / (p₁ : ℝ)) * (Real.log (D_B : ℝ) + 6) ^ 2 := by
      by_cases hq : D_B / p₁ = 0
      · simp only [hq, Finset.Icc_eq_empty (by lia : ¬(1 ≤ 0)), Finset.filter_empty, Finset.sum_empty]
        positivity
      · have hq1 : 1 ≤ D_B / p₁ := by lia
        have hq_le : ((D_B / p₁ : ℕ) : ℝ) ≤ (D_B : ℝ) / (p₁ : ℝ) := Nat.cast_div_le
        have hlog_q_nn : 0 ≤ Real.log ((D_B / p₁ : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hq1)
        have hlog_q_le : Real.log ((D_B / p₁ : ℕ) : ℝ) ≤ Real.log (D_B : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by lia : 0 < D_B / p₁))
            (by exact_mod_cast Nat.div_le_self D_B p₁)
        have h3 := BuchstabSwitching.odd_squarefree_three_pow_omega_le
          ((D_B / p₁ : ℕ) : ℝ) (by exact_mod_cast hq1)
        rw [Nat.floor_natCast] at h3
        refine h3.trans ?_
        have hsq : (Real.log ((D_B / p₁ : ℕ) : ℝ) + 6) ^ 2 ≤ (Real.log (D_B : ℝ) + 6) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        have h1 : (1 / 16 : ℝ) * ((D_B / p₁ : ℕ) : ℝ) ≤ (1 / 16 : ℝ) * ((D_B : ℝ) / (p₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_le (by positivity)
        exact mul_le_mul h1 hsq (by positivity) (by positivity)
    rw [hsplit]
    have hcomb :
        ((N : ℝ) / (p₁ : ℝ)) *
            (∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m),
              (3 : ℝ) ^ d'.primeFactors.card / (d' : ℝ)) +
          ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m),
            (3 : ℝ) ^ d'.primeFactors.card ≤
        ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6) +
          (1 / 16 : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 6) ^ 2) / (p₁ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsum1 (div_nonneg (Nat.cast_nonneg N) hp₁_pos.le)
      have h2 := add_le_add h1 hsum2
      refine h2.trans_eq ?_
      ring
    calc (3 * W_max / ((p₁ : ℝ) - 1)) *
            (((N : ℝ) / (p₁ : ℝ)) *
                (∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m),
                  (3 : ℝ) ^ d'.primeFactors.card / (d' : ℝ)) +
              ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m),
                (3 : ℝ) ^ d'.primeFactors.card)
        ≤ (3 * W_max / ((p₁ : ℝ) - 1)) *
            (((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6) +
              (1 / 16 : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 6) ^ 2) / (p₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hcomb (div_nonneg (by positivity) hp₁_sub_pos.le)
      _ = 3 * W_max *
            ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6) +
              (1 / 16 : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 6) ^ 2) *
            ((1 : ℝ) / (((p₁ : ℝ) - 1) * (p₁ : ℝ))) := by
          field_simp [hp₁_sub_pos.ne', hp₁_pos.ne']
  have hlogDB_nn : 0 ≤ Real.log (D_B : ℝ) := Real.log_nonneg (by exact_mod_cast hDB)
  have hH_pos : 0 ≤ BuchstabSwitching.H_tilde :=
    tsum_nonneg fun c => BuchstabSwitching.kappa_nonneg c
  have hcoeff_nn : 0 ≤ 3 * W_max *
      ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6) +
        (1 / 16 : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 6) ^ 2) := by positivity
  calc ∑ d ∈ Dset, (3 : ℝ) ^ d.primeFactors.card * bTripleCopDefect W N z y d
      ≤ ∑ d ∈ Dset, ∑ p₁ ∈ d.primeFactors.filter (z ≤ ·),
          (3 * W_max / ((p₁ : ℝ) - 1)) *
            ((3 : ℝ) ^ (d / p₁).primeFactors.card * ((N : ℝ) / (d : ℝ) + 1)) :=
        Finset.sum_le_sum hsingle
    _ ≤ ∑ p₁ ∈ Finset.Icc z D_B,
          (3 * W_max / ((p₁ : ℝ) - 1)) *
            ∑ d' ∈ (Finset.Icc 1 (D_B / p₁)).filter (fun m => Odd m ∧ Squarefree m),
              (3 : ℝ) ^ d'.primeFactors.card * ((N : ℝ) / (((p₁ * d' : ℕ) : ℝ)) + 1) := hswap
    _ ≤ ∑ p₁ ∈ Finset.Icc z D_B,
          3 * W_max *
            ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6) +
              (1 / 16 : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 6) ^ 2) *
            ((1 : ℝ) / (((p₁ : ℝ) - 1) * (p₁ : ℝ))) :=
        Finset.sum_le_sum hinner
    _ = 3 * W_max *
          ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6) +
            (1 / 16 : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 6) ^ 2) *
          ∑ p₁ ∈ Finset.Icc z D_B, (1 : ℝ) / (((p₁ : ℝ) - 1) * (p₁ : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * W_max *
          ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6) +
            (1 / 16 : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 6) ^ 2) *
          (1 / ((z : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (sum_inv_pred_mul_le hz) hcoeff_nn
    _ = _ := by ring

/-! ### Part 6: High-Conductor Semiprime Bilinear Dispersion & `3^ω(L)` Quadratic Bootstrap -/

/-- Explicit upper bound `BuchstabSwitching.H_tilde ≤ 7 / 5` obtained by extracting `{3, 5, 7, 11}`
and telescoping `∑_{k ≥ 13} 1 / (k * (k - 1)) ≤ 1 / 12`. -/
theorem H_tilde_le_seven_fifths : BuchstabSwitching.H_tilde ≤ 7 / 5 := by
  have hpartial : ∀ M : ℕ, BuchstabSwitching.H_tilde_partial M ≤ 7 / 5 := by
    intro M
    unfold BuchstabSwitching.H_tilde_partial
    set P : Finset ℕ := (Finset.range M).filter (fun p => p.Prime ∧ 2 < p)
    set S4 : Finset ℕ := {3, 5, 7, 11}
    have hsplit : ∏ p ∈ P, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) =
        (∏ p ∈ P ∩ S4, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) *
          (∏ p ∈ P \ S4, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
      have hdisj : Disjoint (P ∩ S4) (P \ S4) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
      have hunion : (P ∩ S4) ∪ (P \ S4) = P := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.prod_union hdisj, hunion]
    have hfac_ge1 : ∀ p : ℕ, 2 < p → (1 : ℝ) ≤ 1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have : (0 : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by positivity
      linarith
    have hS4_le : ∏ p ∈ P ∩ S4, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 127 / 100 := by
      have hsub : P ∩ S4 ⊆ S4 := Finset.inter_subset_right
      have hone_le : ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p) →
          (1 : ℝ) ≤ ∏ p ∈ s, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        intro s hs
        classical
        induction s using Finset.induction with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.prod_insert hat]
          have h1 := hfac_ge1 a (hs a (Finset.mem_insert_self a t))
          have h2 := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
          nlinarith
      have hle : ∏ p ∈ P ∩ S4, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
          ∏ p ∈ S4, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [← Finset.prod_sdiff hsub]
        refine le_mul_of_one_le_left
          (Finset.prod_nonneg fun p hp => zero_le_one.trans (hfac_ge1 p
            (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2.2))
          (hone_le (S4 \ (P ∩ S4)) fun p hp => by
            have h1 := (Finset.mem_sdiff.mp hp).1
            simp only [S4, Finset.mem_insert, Finset.mem_singleton] at h1; lia)
      refine hle.trans ?_
      have hval : ∏ p ∈ S4, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) =
          (1 + 1 / ((3 : ℝ) * (3 - 1))) * ((1 + 1 / ((5 : ℝ) * (5 - 1))) *
            ((1 + 1 / ((7 : ℝ) * (7 - 1))) * (1 + 1 / ((11 : ℝ) * (11 - 1))))) := by
        simp [S4]
      rw [hval]; norm_num
    have hbig_ge13 : ∀ p ∈ P \ S4, 13 ≤ p := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hpP, hpS4⟩
      have hp_pr : p.Prime := (Finset.mem_filter.mp hpP).2.1
      have hp2 : 2 < p := (Finset.mem_filter.mp hpP).2.2
      have hnot : p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 11 := by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hpS4
        exact ⟨hpS4.1, hpS4.2.1, hpS4.2.2.1, hpS4.2.2.2⟩
      by_contra hlt
      push Not at hlt
      have hcases : p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 := by lia
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp_pr
    have hbig_le : ∏ p ∈ P \ S4, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ Real.exp (1 / 12 : ℝ) := by
      have hprod_gen : ∀ (S : Finset ℕ), (∀ p ∈ S, 2 < p) →
          ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤
            ∏ p ∈ S, Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        intro S hS
        classical
        induction S using Finset.induction with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.prod_insert has]
          have ha_ge := hfac_ge1 a (hS a (Finset.mem_insert_self a s))
          have ha_le : 1 + 1 / ((a : ℝ) * ((a : ℝ) - 1)) ≤ Real.exp (1 / ((a : ℝ) * ((a : ℝ) - 1))) := by
            rw [add_comm]; exact Real.add_one_le_exp _
          have hs_nn : 0 ≤ ∏ p ∈ s, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            Finset.prod_nonneg fun p hp => zero_le_one.trans (hfac_ge1 p (hS p (Finset.mem_insert_of_mem hp)))
          exact mul_le_mul ha_le (ih fun p hp => hS p (Finset.mem_insert_of_mem hp)) hs_nn
            (zero_le_one.trans (ha_ge.trans ha_le))
      have hprod_exp := hprod_gen (P \ S4) fun p hp => by have := hbig_ge13 p hp; lia
      rw [← Real.exp_sum] at hprod_exp
      refine hprod_exp.trans (Real.exp_le_exp.mpr ?_)
      have hsub : P \ S4 ⊆ Finset.Icc 13 (13 + M) := by
        intro p hp
        have h13 := hbig_ge13 p hp
        have hM : p < M := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
        exact Finset.mem_Icc.mpr ⟨h13, by lia⟩
      have htel : ∀ n : ℕ, ∑ k ∈ Finset.Icc 13 (13 + n),
          (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 / 12 - 1 / ((13 + n : ℕ) : ℝ) := by
        intro n
        induction n with
        | zero => norm_num
        | succ m ihm =>
          have hI : Finset.Icc 13 (13 + (m + 1)) = insert (13 + (m + 1)) (Finset.Icc 13 (13 + m)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
          rw [hI, Finset.sum_insert (by simp), ihm]; push_cast; ring
      calc ∑ p ∈ P \ S4, 1 / ((p : ℝ) * ((p : ℝ) - 1))
          ≤ ∑ k ∈ Finset.Icc 13 (13 + M), 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => ?_
            have hk13 : (13 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
            positivity
        _ = ∑ k ∈ Finset.Icc 13 (13 + M), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk13 : (13 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have hk0 : (k : ℝ) ≠ 0 := by linarith
            have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
            field_simp; ring
        _ = 1 / 12 - 1 / ((13 + M : ℕ) : ℝ) := htel M
        _ ≤ 1 / 12 := by
            have : (0 : ℝ) ≤ 1 / ((13 + M : ℕ) : ℝ) := by positivity
            linarith
    have hexp12 : Real.exp (1 / 12 : ℝ) ≤ 12 / 11 := by
      have h1 : (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 12 : ℝ))]
      rw [Real.exp_neg] at h1
      have hexp_pos : 0 < Real.exp (1 / 12 : ℝ) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_left h1 hexp_pos.le
      rw [mul_inv_cancel₀ hexp_pos.ne'] at hmul
      linarith
    have hS4_nn : 0 ≤ ∏ p ∈ P ∩ S4, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
      Finset.prod_nonneg fun p hp =>
        zero_le_one.trans (hfac_ge1 p (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2.2)
    have hbig_nn : 0 ≤ ∏ p ∈ P \ S4, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
      Finset.prod_nonneg fun p hp => zero_le_one.trans (hfac_ge1 p (by have := hbig_ge13 p hp; lia))
    rw [hsplit]
    calc (∏ p ∈ P ∩ S4, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) *
            (∏ p ∈ P \ S4, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))))
        ≤ (127 / 100 : ℝ) * (12 / 11 : ℝ) :=
          mul_le_mul hS4_le (hbig_le.trans hexp12) hbig_nn (by norm_num)
      _ ≤ 7 / 5 := by norm_num
  have hsum_le : ∀ M : ℕ, ∑ b ∈ Finset.range M, BuchstabSwitching.kappa b ≤ 7 / 5 := by
    intro M
    set P : Finset ℕ := (Finset.range M).filter (fun p => p.Prime ∧ 2 < p)
    have hsub : (Finset.range M).filter (fun b => Odd b ∧ Squarefree b) ⊆
        P.powerset.image (fun T => ∏ p ∈ T, p) := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_powerset] at hb ⊢
      rcases hb with ⟨hbM, hb_odd, hb_sqf⟩
      refine ⟨b.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hb_sqf⟩
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := by
        rintro rfl; exact Nat.not_even_iff_odd.mpr hb_odd (even_iff_two_dvd.mpr hp_dvd)
      have hp_le : p ≤ b := Nat.le_of_dvd hb_sqf.ne_zero.bot_lt hp_dvd
      have hp2 : 2 ≤ p := hp_pr.two_le
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by lia), hp_pr, by lia⟩
    have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (P.powerset : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
      have h1 := BuchstabSwitching.primeFactors_prod_of_prime fun p hp =>
        (Finset.mem_filter.mp (hT₁ hp)).2.1
      have h2 := BuchstabSwitching.primeFactors_prod_of_prime fun p hp =>
        (Finset.mem_filter.mp (hT₂ hp)).2.1
      rw [← h1, ← h2, heq]
    have hsum_eq : ∑ b ∈ Finset.range M, BuchstabSwitching.kappa b =
        ∑ b ∈ (Finset.range M).filter (fun b => Odd b ∧ Squarefree b), BuchstabSwitching.kappa b := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold BuchstabSwitching.kappa; split_ifs <;> rfl
    calc ∑ b ∈ Finset.range M, BuchstabSwitching.kappa b
        = ∑ b ∈ (Finset.range M).filter (fun b => Odd b ∧ Squarefree b), BuchstabSwitching.kappa b := hsum_eq
      _ ≤ ∑ b ∈ P.powerset.image (fun T => ∏ p ∈ T, p), BuchstabSwitching.kappa b :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => BuchstabSwitching.kappa_nonneg _
      _ = ∑ T ∈ P.powerset, BuchstabSwitching.kappa (∏ p ∈ T, p) := Finset.sum_image hinj
      _ = ∑ T ∈ P.powerset, ∏ p ∈ T, (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.sum_congr rfl fun T hT => BuchstabSwitching.kappa_prod_of_primes fun p hp =>
            (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).2
      _ = BuchstabSwitching.H_tilde_partial M := by
          unfold BuchstabSwitching.H_tilde_partial; exact (Finset.prod_one_add P).symm
      _ ≤ 7 / 5 := hpartial M
  unfold BuchstabSwitching.H_tilde
  exact le_of_tendsto BuchstabSwitching.summable_kappa.hasSum.tendsto_sum_nat
    (Eventually.of_forall hsum_le)

/-- Simple prime-count bound from GRH (`CesaroExplicitFormula.abs_chebyshev_theta_sub_le`):
for `10 ^ 20 ≤ A ≤ B`, `π(B) - π(A) ≤ 2 * B / log A`. -/
theorem card_primes_Ico_le_of_grh (hGRH : CitedPremises.UpstreamGRHPremise)
    {A B : ℕ} (hA : 10 ^ 20 ≤ A) (hAB : A ≤ B) :
    (((Finset.Ico A B).filter Nat.Prime).card : ℝ) ≤ (2 * (B : ℝ)) / Real.log (A : ℝ) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by lia : 0 < A)
  have hB20 : (10 : ℝ) ^ (20 : ℕ) ≤ (B : ℝ) := by exact_mod_cast (hA.trans hAB)
  have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (by positivity) hB20
  have hlogA_pos : 0 < Real.log (A : ℝ) :=
    Real.log_pos (by exact_mod_cast (by lia : 1 < A))
  have hsub : (Finset.Ico A B).filter Nat.Prime ⊆ (Finset.Ioc 0 (Nat.floor (B : ℝ))).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ico] at hp
    rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast]
    exact ⟨⟨by lia, hp.1.2.le⟩, hp.2⟩
  have htheta_ub : Chebyshev.theta (B : ℝ) ≤ 2 * (B : ℝ) := by
    have hrh := SmoothExplicitFormula.abs_chebyshev_theta_sub_le
      (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH) hB20
    have h40 : 40 * (B : ℝ) ^ (3 / 4 : ℝ) ≤ (B : ℝ) := by
      have h14 : (40 : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) := by
        have h40_4 : (40 : ℝ) ^ (4 : ℕ) ≤ (B : ℝ) := le_trans (by norm_num) hB20
        calc (40 : ℝ) = ((40 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (B : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h40_4 (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hB_pos.le (3 / 4 : ℝ))
      have hsum : (B : ℝ) ^ (1 / 4 : ℝ) * (B : ℝ) ^ (3 / 4 : ℝ) = (B : ℝ) := by
        rw [← Real.rpow_add hB_pos]; norm_num
      linarith
    linarith [(abs_le.mp hrh).2]
  have hmul_le : (((Finset.Ico A B).filter Nat.Prime).card : ℝ) * Real.log (A : ℝ) ≤ 2 * (B : ℝ) := by
    calc (((Finset.Ico A B).filter Nat.Prime).card : ℝ) * Real.log (A : ℝ)
        = ∑ _p ∈ (Finset.Ico A B).filter Nat.Prime, Real.log (A : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ (Finset.Ico A B).filter Nat.Prime, Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            exact Real.log_le_log hA_pos (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
      _ ≤ ∑ p ∈ (Finset.Ioc 0 (Nat.floor (B : ℝ))).filter Nat.Prime, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
              Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
      _ = Chebyshev.theta (B : ℝ) := by unfold Chebyshev.theta; rfl
      _ ≤ 2 * (B : ℝ) := htheta_ub
  exact (le_div_iff₀ hlogA_pos).mpr hmul_le

/-- Ordered prefix prime pairs `(p₁, p₂)` with `p₁ ∈ [z, y)` and `p₂ ∈ [y, N)` not dividing `N`. -/
def bPrefixPairs (N z y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico z y).filter (fun p => p.Prime ∧ ¬ p ∣ N)) ×ˢ
    ((Finset.Ico y N).filter (fun p => p.Prime ∧ ¬ p ∣ N))

/-- Semiprimes `k = p₁ * p₂` arising from `bPrefixPairs N z y`. -/
def bPrefixSet (N z y : ℕ) : Finset ℕ :=
  (bPrefixPairs N z y).image (fun p => p.1 * p.2)

/-- Suffix primes `m = p₃ ∈ [y, N)` not dividing `N`. -/
def bSuffixSet (N y : ℕ) : Finset ℕ :=
  (Finset.Ico y N).filter (fun p => p.Prime ∧ ¬ p ∣ N)

/-- Unique prime-pair factorization on `bPrefixPairs N z y` (since `p₁ < y ≤ p₂`). -/
lemma bPrefixPairs_mul_injOn (N z y : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (bPrefixPairs N z y : Set (ℕ × ℕ)) := by
  intro p hp q hq hmul
  dsimp only at hmul
  simp only [bPrefixPairs, Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
    Finset.mem_Ico] at hp hq
  have h := ordered_semiprime_eq_of_mul_eq hp.1.2.1 hp.2.2.1 hq.1.2.1 hq.2.2.1
    (by lia) (by lia) hmul
  exact Prod.ext h.1 h.2

/-- Cardinality bound on `bPrefixSet N z y ∩ [0, V)` from GRH and `∑_{z ≤ p₁ < y} 1 / p₁ ≤ S1`. -/
theorem card_bPrefixSet_lt_le_of_grh (hGRH : CitedPremises.UpstreamGRHPremise)
    {N z y V : ℕ} (hy : 10 ^ 20 ≤ y) (_hzy : z ≤ y)
    {S1 : ℝ} (_hS1_nn : 0 ≤ S1)
    (hS1 : ∑ p₁ ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) ≤ S1) :
    (((bPrefixSet N z y).filter (· < V)).card : ℝ) ≤ (4 * S1 * (V : ℝ)) / Real.log (y : ℝ) := by
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by lia : 0 < y)
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < y))
  let P1 := (Finset.Ico z y).filter Nat.Prime
  let S_sig : Finset (Σ p₁ : ℕ, ℕ) :=
    P1.sigma fun p₁ => (Finset.Ico y ((V - 1) / p₁ + 1)).filter Nat.Prime
  have hsub : (bPrefixSet N z y).filter (· < V) ⊆ S_sig.image (fun x => x.1 * x.2) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hk_pre, hkV⟩
    rcases Finset.mem_image.mp hk_pre with ⟨⟨p₁, p₂⟩, hp, rfl⟩
    simp only [bPrefixPairs, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at hp
    refine Finset.mem_image.mpr ⟨⟨p₁, p₂⟩, ?_, rfl⟩
    simp only [S_sig, P1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ico]
    have hp1_pos : 0 < p₁ := hp.1.2.1.pos
    have hp2_le : p₂ ≤ (V - 1) / p₁ := by
      have h1 : p₁ * p₂ ≤ V - 1 := by lia
      exact (Nat.le_div_iff_mul_le hp1_pos).mpr (by rw [mul_comm]; exact h1)
    exact ⟨⟨hp.1.1, hp.1.2.1⟩, ⟨⟨hp.2.1.1, by lia⟩, hp.2.2.1⟩⟩
  have hcard_le : ((bPrefixSet N z y).filter (· < V)).card ≤
      ∑ p₁ ∈ P1, ((Finset.Ico y ((V - 1) / p₁ + 1)).filter Nat.Prime).card := by
    calc ((bPrefixSet N z y).filter (· < V)).card
        ≤ (S_sig.image (fun x => x.1 * x.2)).card := Finset.card_le_card hsub
      _ ≤ S_sig.card := Finset.card_image_le
      _ = ∑ p₁ ∈ P1, ((Finset.Ico y ((V - 1) / p₁ + 1)).filter Nat.Prime).card := Finset.card_sigma _ _
  have hper_p1 : ∀ p₁ ∈ P1,
      (((Finset.Ico y ((V - 1) / p₁ + 1)).filter Nat.Prime).card : ℝ) ≤
        (4 * ((V : ℝ) / (p₁ : ℝ))) / Real.log (y : ℝ) := by
    intro p₁ hp₁
    have hp1_pr := (Finset.mem_filter.mp hp₁).2
    by_cases hlt : (V - 1) / p₁ + 1 ≤ y
    · have hemp : Finset.Ico y ((V - 1) / p₁ + 1) = ∅ := Finset.Ico_eq_empty (by lia)
      rw [hemp, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      positivity
    · push Not at hlt
      have hbd := card_primes_Ico_le_of_grh hGRH hy hlt.le
      refine hbd.trans ?_
      refine div_le_div_of_nonneg_right ?_ hlogy_pos.le
      have hq_ge : 1 ≤ (V - 1) / p₁ := by lia
      have hq_le : (((V - 1) / p₁ : ℕ) : ℝ) ≤ (V : ℝ) / (p₁ : ℝ) := by
        calc (((V - 1) / p₁ : ℕ) : ℝ) ≤ ((V - 1 : ℕ) : ℝ) / (p₁ : ℝ) := Nat.cast_div_le
          _ ≤ (V : ℝ) / (p₁ : ℝ) := div_le_div_of_nonneg_right
                (by exact_mod_cast Nat.sub_le V 1) (Nat.cast_nonneg p₁)
      have h1_le : (1 : ℝ) ≤ (((V - 1) / p₁ : ℕ) : ℝ) := by exact_mod_cast hq_ge
      push_cast; linarith
  calc (((bPrefixSet N z y).filter (· < V)).card : ℝ)
      ≤ ∑ p₁ ∈ P1, (((Finset.Ico y ((V - 1) / p₁ + 1)).filter Nat.Prime).card : ℝ) := by
        exact_mod_cast hcard_le
    _ ≤ ∑ p₁ ∈ P1, (4 * ((V : ℝ) / (p₁ : ℝ))) / Real.log (y : ℝ) := Finset.sum_le_sum hper_p1
    _ = ((4 * (V : ℝ)) / Real.log (y : ℝ)) * ∑ p₁ ∈ P1, (1 : ℝ) / (p₁ : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ((4 * (V : ℝ)) / Real.log (y : ℝ)) * S1 :=
        mul_le_mul_of_nonneg_left hS1 (by positivity)
    _ = (4 * S1 * (V : ℝ)) / Real.log (y : ℝ) := by ring

/-- Character sum over the diagonal triples `bTriplesDiag N z y` (`p₂ = p₃`). -/
def bDiagCharSum (W : ℕ → ℝ) (N z y r : ℕ) (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ t ∈ bTriplesDiag N z y,
    (W (N - t.1 * t.2 * t.2) : ℂ) * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r)

/-- Character sum over the unordered triples `bTriplesUnord N z y`. -/
def bUnordCharSum (W : ℕ → ℝ) (N z y r : ℕ) (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ t ∈ bTriplesUnord N z y,
    (W (N - t.1 * t.2.1 * t.2.2) : ℂ) * ψ ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod r)

open Classical in
/-- Low-conductor (`1 < r ≤ R₀`) diagonal remainder piece. -/
def bDiagLowRem (W : ℕ → ℝ) (N z y R₀ d : ℕ) : ℂ :=
  (1 / (Nat.totient d : ℂ)) *
    ∑ r ∈ d.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ψ (N : ZMod r)⁻¹ * bDiagCharSum W N z y r ψ

open Classical in
/-- High-conductor (`R₀ < r`) diagonal remainder piece. -/
def bDiagHighRem (W : ℕ → ℝ) (N z y R₀ d : ℕ) : ℂ :=
  (1 / (Nat.totient d : ℂ)) *
    ∑ r ∈ d.divisors.filter (fun r => R₀ < r),
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ψ (N : ZMod r)⁻¹ * bDiagCharSum W N z y r ψ

open Classical in
/-- High-conductor (`R₀ < r`) unordered remainder piece. -/
def bUnordHighRem (W : ℕ → ℝ) (N z y R₀ d : ℕ) : ℂ :=
  (1 / (Nat.totient d : ℂ)) *
    ∑ r ∈ d.divisors.filter (fun r => R₀ < r),
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ψ (N : ZMod r)⁻¹ * bUnordCharSum W N z y r ψ

open Classical in
/-- Exact identity `2 * bSetHighRem = bUnordHighRem + bDiagHighRem`. -/
lemma two_mul_bSetHighRem_eq (W : ℕ → ℝ) (N z y R₀ d : ℕ) :
    (2 : ℂ) * bSetHighRem W N z y R₀ d =
      bUnordHighRem W N z y R₀ d + bDiagHighRem W N z y R₀ d := by
  unfold bSetHighRem bUnordHighRem bDiagHighRem
  rw [← mul_add, ← mul_assoc, mul_comm (2 : ℂ), mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have h2 := two_mul_bTripleCharSum_eq_unord_add_diag W N z y r ψ
  change (2 : ℂ) * bTripleCharSum W N z y r ψ =
    bUnordCharSum W N z y r ψ + bDiagCharSum W N z y r ψ at h2
  calc (2 : ℂ) * (ψ (N : ZMod r)⁻¹ * bTripleCharSum W N z y r ψ)
      = ψ (N : ZMod r)⁻¹ * ((2 : ℂ) * bTripleCharSum W N z y r ψ) := by ring
    _ = ψ (N : ZMod r)⁻¹ * (bUnordCharSum W N z y r ψ + bDiagCharSum W N z y r ψ) := by rw [h2]
    _ = ψ (N : ZMod r)⁻¹ * bUnordCharSum W N z y r ψ +
          ψ (N : ZMod r)⁻¹ * bDiagCharSum W N z y r ψ := by ring

/-- Cardinality of `bTriplesDiag N z y` is at most `2 * √N * √y`. -/
lemma card_bTriplesDiag_le (N z y : ℕ) :
    ((bTriplesDiag N z y).card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) := by
  let S : Finset (Σ p₁ : ℕ, ℕ) :=
    (Finset.Icc 1 y).sigma fun p₁ => Finset.Icc 1 (Nat.floor (Real.sqrt ((N : ℝ) / (p₁ : ℝ))))
  have hsub : bTriplesDiag N z y ⊆ S.image (fun x => (x.1, x.2)) := by
    intro t ht
    simp only [bTriplesDiag, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
    refine Finset.mem_image.mpr ⟨⟨t.1, t.2⟩, ?_, rfl⟩
    simp only [S, Finset.mem_sigma, Finset.mem_Icc]
    have hp1_pos : 0 < t.1 := ht.2.1.pos
    have hp2_pos : 0 < t.2 := ht.2.2.1.pos
    have hsq : ((t.2 : ℝ)) ^ 2 ≤ (N : ℝ) / (t.1 : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hp1_pos)]
      have hlt : ((t.1 * t.2 * t.2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast ht.2.2.2.2.2
      rw [Nat.cast_mul, Nat.cast_mul] at hlt; nlinarith
    have hle : t.2 ≤ Nat.floor (Real.sqrt ((N : ℝ) / (t.1 : ℝ))) :=
      Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg t.2) (by positivity)).mpr hsq)
    exact ⟨⟨by lia, ht.1.1.2.le⟩, ⟨by lia, hle⟩⟩
  have hcard : (bTriplesDiag N z y).card ≤
      ∑ p₁ ∈ Finset.Icc 1 y, Nat.floor (Real.sqrt ((N : ℝ) / (p₁ : ℝ))) := by
    calc (bTriplesDiag N z y).card
        ≤ (S.image (fun x => (x.1, x.2))).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
      _ = ∑ p₁ ∈ Finset.Icc 1 y, (Finset.Icc 1 (Nat.floor (Real.sqrt ((N : ℝ) / (p₁ : ℝ))))).card :=
          Finset.card_sigma _ _
      _ = ∑ p₁ ∈ Finset.Icc 1 y, Nat.floor (Real.sqrt ((N : ℝ) / (p₁ : ℝ))) := by simp
  calc ((bTriplesDiag N z y).card : ℝ)
      ≤ ∑ p₁ ∈ Finset.Icc 1 y, ((Nat.floor (Real.sqrt ((N : ℝ) / (p₁ : ℝ))) : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ ≤ ∑ p₁ ∈ Finset.Icc 1 y, Real.sqrt ((N : ℝ) / (p₁ : ℝ)) :=
        Finset.sum_le_sum fun p₁ _ => Nat.floor_le (Real.sqrt_nonneg _)
    _ = Real.sqrt (N : ℝ) * ∑ p₁ ∈ Finset.Icc 1 y, (1 : ℝ) / Real.sqrt (p₁ : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Real.sqrt_div (Nat.cast_nonneg N)]; ring
    _ ≤ Real.sqrt (N : ℝ) * (2 * Real.sqrt (y : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_le y) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) := by ring

/-- Pointwise bound on `bDiagCharSum` (`≤ W_max * 2 * √N * √y`). -/
lemma norm_bDiagCharSum_le {W : ℕ → ℝ} {W_max : ℝ} {N z y r : ℕ}
    (hW_ub : ∀ n < N, 0 ≤ W n ∧ W n ≤ W_max) (hW_max_nn : 0 ≤ W_max)
    (ψ : DirichletCharacter ℂ r) :
    ‖bDiagCharSum W N z y r ψ‖ ≤ W_max * (2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ)) := by
  unfold bDiagCharSum
  calc ‖∑ t ∈ bTriplesDiag N z y,
          (W (N - t.1 * t.2 * t.2) : ℂ) * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r)‖
      ≤ ∑ _t ∈ bTriplesDiag N z y, W_max := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
        have ht' := Finset.mem_filter.mp ht
        have hlt : t.1 * t.2 * t.2 < N := ht'.2.2.2.2.2
        have hpos : 0 < t.1 * t.2 * t.2 :=
          Nat.mul_pos (Nat.mul_pos ht'.2.1.pos ht'.2.2.1.pos) ht'.2.2.1.pos
        have hW := hW_ub (N - t.1 * t.2 * t.2) (by lia)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hW.1]
        exact (mul_le_mul_of_nonneg_left (ψ.norm_le_one _) hW.1).trans (by rw [mul_one]; exact hW.2)
    _ = ((bTriplesDiag N z y).card : ℝ) * W_max := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ)) * W_max :=
        mul_le_mul_of_nonneg_right (card_bTriplesDiag_le N z y) hW_max_nn
    _ = W_max * (2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ)) := by ring

open Classical in
/-- Direct bound on `∑ L ∈ Dset, ‖bDiagHighRem W N z y R₀ L‖` via the linear congruence
`p₁ * p₂² ≡ N (mod L)` in `p₁` (where `p₂ ≥ y` is coprime to `L`). -/
theorem sum_abs_bDiagHighRem_le {W : ℕ → ℝ} {W_max : ℝ} {N z y D_B R₀ : ℕ}
    (hEven : Even N) (hz : 2 ≤ z) (hDB : 1 ≤ D_B) (hR₀ : 1 ≤ R₀)
    (hW_ub : ∀ n < N, 0 ≤ W n ∧ W n ≤ W_max) (hW_max_nn : 0 ≤ W_max)
    (Dset : Finset ℕ) (hDset : Dset ⊆ BuchstabSwitching.D_xi (bSievePrimes N y) D_B) :
    ∑ L ∈ Dset, ‖bDiagHighRem W N z y R₀ L‖ ≤
      W_max * (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) +
        Real.sqrt ((N : ℝ) / (z : ℝ)) * (D_B : ℝ) / ((z : ℝ) - 1) +
        2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
          (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1)) * (1 + (R₀ : ℝ))) := by
  -- Step 1: For each L ∈ Dset, relate bDiagHighRem + bDiagLowRem to congruence count + defect - main/φ(L)
  have hdecomp : ∀ L ∈ Dset,
      ‖bDiagHighRem W N z y R₀ L‖ ≤
        (∑ t ∈ (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2), W (N - t.1 * t.2 * t.2)) +
        (∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L), W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1)) +
        (∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2)) / (Nat.totient L : ℝ) +
        ‖bDiagLowRem W N z y R₀ L‖ := by
    intro L hL
    have hL_mem := hDset hL
    have hL_pos : 0 < L := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime hL_mem
    have hL_sqf : Squarefree L := BuchstabSwitching.squarefree_of_mem_D_xi bSievePrimes_prime hL_mem
    have hCopNL : Nat.Coprime N L := by
      refine Nat.coprime_iff_gcd_eq_one.mpr ?_
      by_contra hne
      obtain ⟨q, hq_pr, hq_g⟩ := Nat.exists_prime_and_dvd hne
      have hqL : q ∣ L := hq_g.trans (Nat.gcd_dvd_right N L)
      have hqN : q ∣ N := hq_g.trans (Nat.gcd_dvd_left N L)
      have hq_mem := BuchstabSwitching.primeFactors_subset_of_mem_D_xi bSievePrimes_prime hL_mem
        (Nat.mem_primeFactors.mpr ⟨hq_pr, hqL, hL_pos.ne'⟩)
      exact (Finset.mem_filter.mp hq_mem).2.2 hqN
    have hfull_eq :
        bDiagLowRem W N z y R₀ L + bDiagHighRem W N z y R₀ L =
          (1 / (Nat.totient L : ℂ)) *
            ∑ r ∈ L.divisors.filter (1 < ·),
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                ψ (N : ZMod r)⁻¹ * bDiagCharSum W N z y r ψ := by
      unfold bDiagLowRem bDiagHighRem
      rw [← mul_add]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not (L.divisors.filter (1 < ·)) (fun r => r ≤ R₀)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_filter]; lia
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_filter]; lia
    -- Evaluate the full r > 1 primitive sum pointwise per t ∈ bTriplesDiag
    have heval :
        (1 / (Nat.totient L : ℂ)) *
            ∑ r ∈ L.divisors.filter (1 < ·),
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                ψ (N : ZMod r)⁻¹ * bDiagCharSum W N z y r ψ =
          (∑ t ∈ (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2),
            (W (N - t.1 * t.2 * t.2) : ℂ)) +
          (∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L ∧ (L / t.1) ∣ N - t.1 * t.2 * t.2),
            ((W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1) : ℝ) : ℂ)) -
          (((∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2)) / (Nat.totient L : ℝ) : ℝ) : ℂ) := by
      have hswap_t :
          (1 / (Nat.totient L : ℂ)) *
              ∑ r ∈ L.divisors.filter (1 < ·),
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                  ψ (N : ZMod r)⁻¹ * bDiagCharSum W N z y r ψ =
            ∑ t ∈ bTriplesDiag N z y, (W (N - t.1 * t.2 * t.2) : ℂ) *
              ((1 / (Nat.totient L : ℂ)) *
                ∑ r ∈ L.divisors.filter (1 < ·),
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                    ψ (N : ZMod r)⁻¹ * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r)) := by
        unfold bDiagCharSum
        simp_rw [Finset.mul_sum]
        have hstep1 :
            ∑ r ∈ L.divisors.filter (1 < ·),
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                  ∑ t ∈ bTriplesDiag N z y,
                    (1 / (Nat.totient L : ℂ)) *
                      (ψ (N : ZMod r)⁻¹ * ((W (N - t.1 * t.2 * t.2) : ℂ) * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r))) =
            ∑ r ∈ L.divisors.filter (1 < ·),
                ∑ t ∈ bTriplesDiag N z y,
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                    (1 / (Nat.totient L : ℂ)) *
                      (ψ (N : ZMod r)⁻¹ * ((W (N - t.1 * t.2 * t.2) : ℂ) * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr rfl fun ψ _ => by ring
      rw [hswap_t]
      have hpt : ∀ t ∈ bTriplesDiag N z y,
          (W (N - t.1 * t.2 * t.2) : ℂ) *
              ((1 / (Nat.totient L : ℂ)) *
                ∑ r ∈ L.divisors.filter (1 < ·),
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                    ψ (N : ZMod r)⁻¹ * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r)) =
            (if L ∣ N - t.1 * t.2 * t.2 then (W (N - t.1 * t.2 * t.2) : ℂ) else 0) +
            (if t.1 ∣ L ∧ (L / t.1) ∣ N - t.1 * t.2 * t.2 then
              ((W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1) : ℝ) : ℂ) else 0) -
            (W (N - t.1 * t.2 * t.2) : ℂ) / (Nat.totient L : ℂ) := by
        intro t ht
        have ht' := Finset.mem_filter.mp ht
        have hp1_pr := ht'.2.1
        have hp2_pr := ht'.2.2.1
        have hp1_ndN := ht'.2.2.2.1
        have hlt := ht'.2.2.2.2.2
        have hp2_ge : y ≤ t.2 := (Finset.mem_Ico.mp (Finset.mem_product.mp ht'.1).2).1
        have hcop_p2 : Nat.Coprime t.2 L := by
          refine hp2_pr.coprime_iff_not_dvd.mpr fun h => ?_
          have hmem := BuchstabSwitching.primeFactors_subset_of_mem_D_xi bSievePrimes_prime hL_mem
            (Nat.mem_primeFactors.mpr ⟨hp2_pr, h, hL_pos.ne'⟩)
          have hlt_y : t.2 < y := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
          lia
        by_cases hp1L : t.1 ∣ L
        · have hnot_L : ¬ L ∣ N - t.1 * t.2 * t.2 := by
            intro hL_dvd
            have hp1_sub : t.1 ∣ N - t.1 * t.2 * t.2 := hp1L.trans hL_dvd
            have hp1_mul : t.1 ∣ t.1 * t.2 * t.2 := ⟨t.2 * t.2, by ring⟩
            have hsum : N = (N - t.1 * t.2 * t.2) + t.1 * t.2 * t.2 := (Nat.sub_add_cancel hlt.le).symm
            exact hp1_ndN (hsum ▸ dvd_add hp1_sub hp1_mul)
          have hL'_pos : 0 < L / t.1 := Nat.div_pos (Nat.le_of_dvd hL_pos hp1L) hp1_pr.pos
          have hcop_p1L' : Nat.Coprime t.1 (L / t.1) := by
            refine hp1_pr.coprime_iff_not_dvd.mpr fun h => ?_
            rcases h with ⟨k, hk⟩
            have hsq : t.1 * t.1 ∣ L := ⟨k, by rw [← Nat.mul_div_cancel' hp1L, hk]; ring⟩
            exact hp1_pr.ne_one (Nat.isUnit_iff.mp (hL_sqf t.1 hsq))
          have hcop_mL' : Nat.Coprime (t.1 * t.2 * t.2) (L / t.1) :=
            (hcop_p1L'.mul_left (hcop_p2.coprime_dvd_right (Nat.div_dvd_of_dvd hp1L))).mul_left
              (hcop_p2.coprime_dvd_right (Nat.div_dvd_of_dvd hp1L))
          have hcop_NL' : Nat.Coprime N (L / t.1) :=
            hCopNL.coprime_dvd_right (Nat.div_dvd_of_dvd hp1L)
          have hdiv_filt : ∑ r ∈ L.divisors.filter (1 < ·),
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                  ψ (N : ZMod r)⁻¹ * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r) =
              ∑ r ∈ (L / t.1).divisors.filter (1 < ·),
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                  ψ (N : ZMod r)⁻¹ * ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r) := by
            have hsub_div : (L / t.1).divisors.filter (1 < ·) ⊆ L.divisors.filter (1 < ·) := by
              intro r hr
              rcases Finset.mem_filter.mp hr with ⟨hrd, hr1⟩
              exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
                ⟨(Nat.dvd_of_mem_divisors hrd).trans (Nat.div_dvd_of_dvd hp1L), hL_pos.ne'⟩, hr1⟩
            symm
            refine Finset.sum_subset hsub_div fun r hr hr_not => ?_
            refine Finset.sum_eq_zero fun ψ _ => ?_
            have hrL : r ∣ L := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
            have hp1_r : t.1 ∣ r := by
              by_contra hnd
              have hcop_p1r : Nat.Coprime t.1 r := hp1_pr.coprime_iff_not_dvd.mpr hnd
              have hrL' : r ∣ L / t.1 := by
                rw [← Nat.mul_div_cancel' hp1L] at hrL
                exact hcop_p1r.symm.dvd_of_dvd_mul_left hrL
              exact hr_not (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrL', hL'_pos.ne'⟩,
                (Finset.mem_filter.mp hr).2⟩)
            have hncop : ¬ Nat.Coprime (t.1 * t.2 * t.2) r := by
              intro hc
              have hd : t.1 ∣ Nat.gcd (t.1 * t.2 * t.2) r :=
                Nat.dvd_gcd ⟨t.2 * t.2, by ring⟩ hp1_r
              rw [hc.gcd_eq_one] at hd; exact hp1_pr.ne_one (Nat.dvd_one.mp hd)
            have h0 : ψ ((t.1 * t.2 * t.2 : ℕ) : ZMod r) = 0 :=
              ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime])
            rw [h0, mul_zero]
          rw [hdiv_filt]
          have hprim_L' := sum_primitive_gt_one_of_coprime hL'_pos hcop_NL' hcop_mL'
          have hphiL : Nat.totient L = (t.1 - 1) * Nat.totient (L / t.1) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hp1L]
            rw [Nat.totient_mul hcop_p1L', Nat.totient_prime hp1_pr]
          have hmod_iff : (N : ZMod (L / t.1)) = ((t.1 * t.2 * t.2 : ℕ) : ZMod (L / t.1)) ↔
              (L / t.1) ∣ N - t.1 * t.2 * t.2 := (dvd_sub_iff_zmod_eq hlt.le).symm
          have hp1_sub_ne : ((t.1 : ℝ) - 1 : ℂ) ≠ 0 := by
            have : (2 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast hp1_pr.two_le
            exact_mod_cast (by linarith : (t.1 : ℝ) - 1 ≠ 0)
          have hphiL'_ne : (Nat.totient (L / t.1) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hL'_pos).ne'
          have hcast_sub : (((t.1 - 1 : ℕ) : ℝ) : ℂ) = ((t.1 : ℝ) - 1 : ℂ) := by
            rw [Nat.cast_sub hp1_pr.one_le, Nat.cast_one]; push_cast; rfl
          rw [ite_eq_right hnot_L, zero_add, hprim_L', hphiL, Nat.cast_mul]
          simp only [hmod_iff]
          by_cases hdvd : (L / t.1) ∣ N - t.1 * t.2 * t.2
          · rw [ite_eq_left hdvd, ite_eq_left ⟨hp1L, hdvd⟩]
            have hsubC : ((t.1 - 1 : ℕ) : ℂ) = (t.1 : ℂ) - 1 := by
              rw [Nat.cast_sub hp1_pr.one_le, Nat.cast_one]
            rw [hsubC]; push_cast; field_simp [hp1_sub_ne, hphiL'_ne]
          · rw [ite_eq_right hdvd, ite_eq_right (fun h => hdvd h.2)]
            have hsubC : ((t.1 - 1 : ℕ) : ℂ) = (t.1 : ℂ) - 1 := by
              rw [Nat.cast_sub hp1_pr.one_le, Nat.cast_one]
            rw [hsubC]; field_simp [hp1_sub_ne, hphiL'_ne]; ring
        · have hcop_p1 : Nat.Coprime t.1 L := hp1_pr.coprime_iff_not_dvd.mpr hp1L
          have hcop_mL : Nat.Coprime (t.1 * t.2 * t.2) L := (hcop_p1.mul_left hcop_p2).mul_left hcop_p2
          have hprim_L := sum_primitive_gt_one_of_coprime hL_pos hCopNL hcop_mL
          have hmod_iff : (N : ZMod L) = ((t.1 * t.2 * t.2 : ℕ) : ZMod L) ↔
              L ∣ N - t.1 * t.2 * t.2 := (dvd_sub_iff_zmod_eq hlt.le).symm
          have hphiL_ne : (Nat.totient L : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hL_pos).ne'
          rw [hprim_L]
          simp only [hmod_iff, hp1L, false_and, ite_false, add_zero]
          by_cases hdvd : L ∣ N - t.1 * t.2 * t.2
          · simp only [hdvd, ite_true]; field_simp [hphiL_ne]
          · simp only [hdvd, ite_false]; field_simp [hphiL_ne]; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_div]
      push_cast; rfl
    have hhi_eq : bDiagHighRem W N z y R₀ L =
        ((∑ t ∈ (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2),
            (W (N - t.1 * t.2 * t.2) : ℂ)) +
          (∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L ∧ (L / t.1) ∣ N - t.1 * t.2 * t.2),
            ((W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1) : ℝ) : ℂ)) -
          (((∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2)) / (Nat.totient L : ℝ) : ℝ) : ℂ)) -
        bDiagLowRem W N z y R₀ L := by
      rw [← heval, ← hfull_eq]; ring
    rw [hhi_eq]
    have hW_nn_t : ∀ t ∈ bTriplesDiag N z y, 0 ≤ W (N - t.1 * t.2 * t.2) := fun t ht => by
      have ht' := Finset.mem_filter.mp ht
      have hpos : 0 < t.1 * t.2 * t.2 :=
        Nat.mul_pos (Nat.mul_pos ht'.2.1.pos ht'.2.2.1.pos) ht'.2.2.1.pos
      exact (hW_ub _ (by lia)).1
    have hnorm1 : ‖∑ t ∈ (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2),
          (W (N - t.1 * t.2 * t.2) : ℂ)‖ =
        ∑ t ∈ (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2),
          W (N - t.1 * t.2 * t.2) := by
      rw [← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun t ht => hW_nn_t t (Finset.mem_filter.mp ht).1)]
    have hnorm2 : ‖∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L ∧ (L / t.1) ∣ N - t.1 * t.2 * t.2),
          ((W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1) : ℝ) : ℂ)‖ ≤
        ∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L),
          W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1) := by
      have hnn : ∀ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L),
          0 ≤ W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1) := fun t ht => by
        have ht1 := (Finset.mem_filter.mp ht).1
        have hp1_2 : (2 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp ht1).2.1.two_le
        exact div_nonneg (hW_nn_t t ht1) (by linarith)
      rw [← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun t ht => by
          have ht' := Finset.mem_filter.mp ht
          exact hnn t (Finset.mem_filter.mpr ⟨ht'.1, ht'.2.1⟩))]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t ht _ => hnn t ht)
      have ht' := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨ht'.1, ht'.2.1⟩
    have hnorm3 : ‖(((∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2)) / (Nat.totient L : ℝ) : ℝ) : ℂ)‖ =
        (∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2)) / (Nat.totient L : ℝ) := by
      rw [Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (Finset.sum_nonneg hW_nn_t) (Nat.cast_nonneg _))]
    have htri1 := norm_sub_le
      ((∑ t ∈ (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2),
          (W (N - t.1 * t.2 * t.2) : ℂ)) +
        (∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L ∧ (L / t.1) ∣ N - t.1 * t.2 * t.2),
          ((W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1) : ℝ) : ℂ)) -
        (((∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2)) / (Nat.totient L : ℝ) : ℝ) : ℂ))
      (bDiagLowRem W N z y R₀ L)
    have htri2 := norm_sub_le
      ((∑ t ∈ (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2),
          (W (N - t.1 * t.2 * t.2) : ℂ)) +
        (∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L ∧ (L / t.1) ∣ N - t.1 * t.2 * t.2),
          ((W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1) : ℝ) : ℂ)))
      (((∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2)) / (Nat.totient L : ℝ) : ℝ) : ℂ)
    have htri3 := norm_add_le
      (∑ t ∈ (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2),
        (W (N - t.1 * t.2 * t.2) : ℂ))
      (∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L ∧ (L / t.1) ∣ N - t.1 * t.2 * t.2),
        ((W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1) : ℝ) : ℂ))
    linarith
  -- Step 2: Bound each of the 4 sums over L ∈ Dset
  -- (2a) Congruence count via p₁ * p₂² ≡ N (mod L) (p₂ coprime to L => unique p₁ mod L)
  have hsum1 :
      ∑ L ∈ Dset, ∑ t ∈ (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2),
          W (N - t.1 * t.2 * t.2) ≤
        W_max * (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (D_B : ℝ) + 1) + (D_B : ℝ))) := by
    have hper_L : ∀ L ∈ Dset,
        ∑ t ∈ (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2),
            W (N - t.1 * t.2 * t.2) ≤
          W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) / (L : ℝ) + 1) := by
      intro L hL
      have hL_mem := hDset hL
      have hL_pos : 0 < L := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime hL_mem
      let S := (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2)
      let P2 := Finset.Icc 1 (Nat.floor (Real.sqrt ((N : ℝ) / (z : ℝ))))
      have hcard_S : (S.card : ℝ) ≤ Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) / (L : ℝ) + 1) := by
        have hfib : S.card = ∑ p₂ ∈ P2, (S.filter (fun t => t.2 = p₂)).card := by
          refine Finset.card_eq_sum_card_fiberwise fun t ht => ?_
          have ht' := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
          have hz_le : z ≤ t.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp ht'.1).1).1
          have hsq : ((t.2 : ℝ)) ^ 2 ≤ (N : ℝ) / (z : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast (by lia : 0 < z))]
            have hlt : ((z * t.2 * t.2 : ℕ) : ℝ) < (N : ℝ) := by
              have h1 : z * t.2 * t.2 ≤ t.1 * t.2 * t.2 :=
                Nat.mul_le_mul_right t.2 (Nat.mul_le_mul_right t.2 hz_le)
              exact_mod_cast lt_of_le_of_lt h1 ht'.2.2.2.2.2
            rw [Nat.cast_mul, Nat.cast_mul] at hlt; nlinarith
          exact Finset.mem_Icc.mpr ⟨ht'.2.2.1.pos,
            Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg t.2) (by positivity)).mpr hsq)⟩
        have hper_p2 : ∀ p₂ ∈ P2, (S.filter (fun t => t.2 = p₂)).card ≤ y / L + 1 := by
          intro p₂ _
          by_cases hemp : (S.filter (fun t => t.2 = p₂)).Nonempty
          · rcases hemp with ⟨t₀, ht₀⟩
            have hcong : ∀ t ∈ S.filter (fun t => t.2 = p₂), t.1 % L = t₀.1 % L := by
              intro t ht
              have ht_S := (Finset.mem_filter.mp ht).1
              have ht_eq := (Finset.mem_filter.mp ht).2
              have ht₀_S := (Finset.mem_filter.mp ht₀).1
              have ht₀_eq := (Finset.mem_filter.mp ht₀).2
              have ht_b := Finset.mem_filter.mp (Finset.mem_filter.mp ht_S).1
              have ht₀_b := Finset.mem_filter.mp (Finset.mem_filter.mp ht₀_S).1
              have hp2_pr : p₂.Prime := ht_eq ▸ ht_b.2.2.1
              have hp2_ge : y ≤ p₂ := ht_eq ▸ (Finset.mem_Ico.mp (Finset.mem_product.mp ht_b.1).2).1
              have hcop_p2 : Nat.Coprime (p₂ * p₂) L := by
                have hc : Nat.Coprime p₂ L := hp2_pr.coprime_iff_not_dvd.mpr fun h => by
                  have hmem := BuchstabSwitching.primeFactors_subset_of_mem_D_xi bSievePrimes_prime hL_mem
                    (Nat.mem_primeFactors.mpr ⟨hp2_pr, h, hL_pos.ne'⟩)
                  have hlt_y : p₂ < y := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
                  lia
                exact hc.mul_left hc
              have hm1 : t.1 * (p₂ * p₂) ≡ N [MOD L] := by
                rw [← mul_assoc, ← ht_eq]
                exact (Nat.modEq_iff_dvd' ht_b.2.2.2.2.2.le).mpr (Finset.mem_filter.mp ht_S).2
              have hm0 : t₀.1 * (p₂ * p₂) ≡ N [MOD L] := by
                rw [← mul_assoc, ← ht₀_eq]
                exact (Nat.modEq_iff_dvd' ht₀_b.2.2.2.2.2.le).mpr (Finset.mem_filter.mp ht₀_S).2
              exact Nat.ModEq.cancel_right_of_coprime hcop_p2.symm (hm1.trans hm0.symm)
            have hinj : Set.InjOn (fun t : ℕ × ℕ => t.1 / L) (S.filter (fun t => t.2 = p₂) : Set (ℕ × ℕ)) := by
              intro a ha b hb heq
              dsimp only at heq
              have ha2 := (Finset.mem_filter.mp ha).2
              have hb2 := (Finset.mem_filter.mp hb).2
              have hmod : a.1 % L = b.1 % L := (hcong a ha).trans (hcong b hb).symm
              have ha1 : a.1 = b.1 := by
                rw [← Nat.div_add_mod a.1 L, ← Nat.div_add_mod b.1 L, heq, hmod]
              exact Prod.ext ha1 (ha2.trans hb2.symm)
            have himg : (S.filter (fun t => t.2 = p₂)).image (fun t => t.1 / L) ⊆ Finset.range (y / L + 1) := by
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
              have ht_lt : t.1 < y :=
                (Finset.mem_Ico.mp (Finset.mem_product.mp
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1).1).2
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht_lt.le))
            calc (S.filter (fun t => t.2 = p₂)).card
                = ((S.filter (fun t => t.2 = p₂)).image (fun t => t.1 / L)).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (Finset.range (y / L + 1)).card := Finset.card_le_card himg
              _ = y / L + 1 := Finset.card_range _
          · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; lia
        calc (S.card : ℝ)
            = ∑ p₂ ∈ P2, ((S.filter (fun t => t.2 = p₂)).card : ℝ) := by
              rw [hfib]; push_cast; rfl
          _ ≤ ∑ _p₂ ∈ P2, (((y / L : ℕ) : ℝ) + 1) := by
              refine Finset.sum_le_sum fun p₂ hp₂ => ?_
              exact_mod_cast hper_p2 p₂ hp₂
          _ = (P2.card : ℝ) * (((y / L : ℕ) : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) / (L : ℝ) + 1) := by
              have hP2 : (P2.card : ℝ) ≤ Real.sqrt ((N : ℝ) / (z : ℝ)) := by
                simp only [P2, Nat.card_Icc, Nat.add_sub_cancel]
                exact Nat.floor_le (Real.sqrt_nonneg _)
              have hyL : ((y / L : ℕ) : ℝ) + 1 ≤ (y : ℝ) / (L : ℝ) + 1 := by
                linarith [Nat.cast_div_le (m := y) (n := L) (α := ℝ)]
              exact mul_le_mul hP2 hyL (by positivity) (Real.sqrt_nonneg _)
      calc ∑ t ∈ S, W (N - t.1 * t.2 * t.2)
          ≤ ∑ _t ∈ S, W_max := Finset.sum_le_sum fun t ht => by
            have ht' := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
            have hpos : 0 < t.1 * t.2 * t.2 :=
              Nat.mul_pos (Nat.mul_pos ht'.2.1.pos ht'.2.2.1.pos) ht'.2.2.1.pos
            exact (hW_ub _ (by lia)).2
        _ = (S.card : ℝ) * W_max := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) / (L : ℝ) + 1)) * W_max :=
            mul_le_mul_of_nonneg_right hcard_S hW_max_nn
        _ = W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) / (L : ℝ) + 1) := by ring
    have hD_sub : Dset ⊆ Finset.Icc 1 D_B := fun L hL =>
      Finset.mem_Icc.mpr ⟨BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime (hDset hL),
        ((BuchstabSwitching.mem_D_xi_iff _ _ _).mp (hDset hL)).2⟩
    calc ∑ L ∈ Dset, ∑ t ∈ (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2),
            W (N - t.1 * t.2 * t.2)
        ≤ ∑ L ∈ Dset, W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) / (L : ℝ) + 1) :=
          Finset.sum_le_sum hper_L
      _ = W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) * ∑ L ∈ Dset, ((y : ℝ) / (L : ℝ) + 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) * ∑ L ∈ Finset.Icc 1 D_B, ((y : ℝ) / (L : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hD_sub fun _ _ _ => by positivity) (by positivity)
      _ = W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) *
            ((y : ℝ) * (∑ L ∈ Finset.Icc 1 D_B, (1 : ℝ) / (L : ℝ)) + (D_B : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
            mul_one, Finset.mul_sum]
          congr 2; refine Finset.sum_congr rfl fun L _ => by ring
      _ ≤ W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left (sum_inv_le_log_add_one hDB) (Nat.cast_nonneg y)) le_rfl)
            (by positivity)
      _ = _ := by ring
  -- (2b) Defect sum ∑_L ∑_{t ∈ bTriplesDiag, t.1 ∣ L} W / (t.1 - 1)
  have hsum2 :
      ∑ L ∈ Dset, ∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L),
          W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1) ≤
        W_max * (Real.sqrt ((N : ℝ) / (z : ℝ)) * (D_B : ℝ) / ((z : ℝ) - 1)) := by
    have hper_L : ∀ L ∈ Dset,
        ∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L),
            W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1) ≤
          ∑ p₁ ∈ L.primeFactors.filter (z ≤ ·),
            W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) / ((p₁ : ℝ) - 1) := by
      intro L hL
      have hL_pos : 0 < L := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime (hDset hL)
      let S := (bTriplesDiag N z y).filter (fun t => t.1 ∣ L)
      have hfib : ∑ t ∈ S, W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1) =
          ∑ p₁ ∈ L.primeFactors.filter (z ≤ ·),
            ∑ t ∈ S.filter (fun t => t.1 = p₁), W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun t ht => ?_) _
        have ht' := Finset.mem_filter.mp ht
        have hbt := Finset.mem_filter.mp ht'.1
        have hz_le : z ≤ t.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hbt.1).1).1
        exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hbt.2.1, ht'.2, hL_pos.ne'⟩, hz_le⟩
      rw [hfib]
      refine Finset.sum_le_sum fun p₁ hp₁ => ?_
      have hp1_ge : 2 ≤ p₁ := hz.trans (Finset.mem_filter.mp hp₁).2
      have hp1_sub : (0 : ℝ) < (p₁ : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_ge
        linarith
      have hcard : ((S.filter (fun t => t.1 = p₁)).card : ℝ) ≤ Real.sqrt ((N : ℝ) / (z : ℝ)) := by
        have hinj : Set.InjOn Prod.snd (S.filter (fun t => t.1 = p₁) : Set (ℕ × ℕ)) := by
          intro a ha b hb heq
          exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) heq
        have himg : (S.filter (fun t => t.1 = p₁)).image Prod.snd ⊆
            Finset.Icc 1 (Nat.floor (Real.sqrt ((N : ℝ) / (z : ℝ)))) := by
          intro p₂ hp₂
          rcases Finset.mem_image.mp hp₂ with ⟨t, ht, rfl⟩
          have ht' := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
          have hz_le : z ≤ t.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp ht'.1).1).1
          have hsq : ((t.2 : ℝ)) ^ 2 ≤ (N : ℝ) / (z : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast (by lia : 0 < z))]
            have hlt : ((z * t.2 * t.2 : ℕ) : ℝ) < (N : ℝ) := by
              have h1 : z * t.2 * t.2 ≤ t.1 * t.2 * t.2 :=
                Nat.mul_le_mul_right t.2 (Nat.mul_le_mul_right t.2 hz_le)
              exact_mod_cast lt_of_le_of_lt h1 ht'.2.2.2.2.2
            rw [Nat.cast_mul, Nat.cast_mul] at hlt; nlinarith
          exact Finset.mem_Icc.mpr ⟨ht'.2.2.1.pos,
            Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg t.2) (by positivity)).mpr hsq)⟩
        have hle_nat : (S.filter (fun t => t.1 = p₁)).card ≤ Nat.floor (Real.sqrt ((N : ℝ) / (z : ℝ))) := by
          calc (S.filter (fun t => t.1 = p₁)).card
              = ((S.filter (fun t => t.1 = p₁)).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 (Nat.floor (Real.sqrt ((N : ℝ) / (z : ℝ))))).card := Finset.card_le_card himg
            _ = Nat.floor (Real.sqrt ((N : ℝ) / (z : ℝ))) := by simp
        exact le_trans (by exact_mod_cast hle_nat) (Nat.floor_le (Real.sqrt_nonneg _))
      calc ∑ t ∈ S.filter (fun t => t.1 = p₁), W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1)
          ≤ ∑ _t ∈ S.filter (fun t => t.1 = p₁), W_max / ((p₁ : ℝ) - 1) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht' := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
            have hlt := ht'.2.2.2.2.2
            have hpos : 0 < t.1 * t.2 * t.2 :=
              Nat.mul_pos (Nat.mul_pos ht'.2.1.pos ht'.2.2.1.pos) ht'.2.2.1.pos
            have hW_le := (hW_ub _ (Nat.sub_lt (lt_trans hpos hlt) hpos)).2
            rw [(Finset.mem_filter.mp ht).2] at hW_le ⊢
            exact div_le_div_of_nonneg_right hW_le hp1_sub.le
        _ = ((S.filter (fun t => t.1 = p₁)).card : ℝ) * (W_max / ((p₁ : ℝ) - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.sqrt ((N : ℝ) / (z : ℝ)) * (W_max / ((p₁ : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hcard (div_nonneg hW_max_nn hp1_sub.le)
        _ = W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) / ((p₁ : ℝ) - 1) := by ring
    have hswap_p1 :
        ∑ L ∈ Dset, ∑ p₁ ∈ L.primeFactors.filter (z ≤ ·),
            W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) / ((p₁ : ℝ) - 1) ≤
          W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) * (D_B : ℝ) *
            ∑ p₁ ∈ Finset.Icc z D_B, (1 : ℝ) / (((p₁ : ℝ) - 1) * (p₁ : ℝ)) := by
      have hrew : ∀ L ∈ Dset,
          ∑ p₁ ∈ L.primeFactors.filter (z ≤ ·), W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) / ((p₁ : ℝ) - 1) =
          ∑ p₁ ∈ Finset.Icc z D_B,
            if p₁ ∈ L.primeFactors then W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) / ((p₁ : ℝ) - 1) else 0 := by
        intro L hL
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p₁; simp only [Finset.mem_filter, Finset.mem_Icc]; constructor
        · rintro ⟨hp1, hzle⟩
          have hL_le := ((BuchstabSwitching.mem_D_xi_iff _ _ _).mp (hDset hL)).2
          have hL_pos := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime (hDset hL)
          exact ⟨⟨hzle, (Nat.le_of_dvd hL_pos (Nat.dvd_of_mem_primeFactors hp1)).trans hL_le⟩, hp1⟩
        · rintro ⟨⟨hzle, _⟩, hp1⟩; exact ⟨hp1, hzle⟩
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun p₁ hp₁ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hp1_ge : 2 ≤ p₁ := hz.trans (Finset.mem_Icc.mp hp₁).1
      have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by lia : 0 < p₁)
      have hp1_sub : (0 : ℝ) < (p₁ : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_ge
        linarith
      have hcard_L : ((Dset.filter (fun L => p₁ ∈ L.primeFactors)).card : ℝ) ≤ (D_B : ℝ) / (p₁ : ℝ) := by
        have hinj : Set.InjOn (fun L : ℕ => L / p₁)
            (Dset.filter (fun L => p₁ ∈ L.primeFactors) : Set ℕ) := by
          intro a ha b hb heq
          dsimp only at heq
          rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp ha).2),
            ← Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hb).2), heq]
        have himg : (Dset.filter (fun L => p₁ ∈ L.primeFactors)).image (fun L => L / p₁) ⊆
            Finset.Icc 1 (D_B / p₁) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨L, hL, rfl⟩
          have hL' := Finset.mem_filter.mp hL
          have hL_pos := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime (hDset hL'.1)
          have hL_le := ((BuchstabSwitching.mem_D_xi_iff _ _ _).mp (hDset hL'.1)).2
          have hdvd := Nat.dvd_of_mem_primeFactors hL'.2
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hL_pos hdvd) (by lia),
            Nat.div_le_div_right hL_le⟩
        have hle_nat : (Dset.filter (fun L => p₁ ∈ L.primeFactors)).card ≤ D_B / p₁ := by
          calc (Dset.filter (fun L => p₁ ∈ L.primeFactors)).card
              = ((Dset.filter (fun L => p₁ ∈ L.primeFactors)).image (fun L => L / p₁)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 (D_B / p₁)).card := Finset.card_le_card himg
            _ = D_B / p₁ := by simp
        exact le_trans (by exact_mod_cast hle_nat) Nat.cast_div_le
      calc ((Dset.filter (fun L => p₁ ∈ L.primeFactors)).card : ℝ) *
              (W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) / ((p₁ : ℝ) - 1))
          ≤ ((D_B : ℝ) / (p₁ : ℝ)) * (W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) / ((p₁ : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right hcard_L (by positivity)
        _ = W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) * (D_B : ℝ) *
              (1 / (((p₁ : ℝ) - 1) * (p₁ : ℝ))) := by field_simp [hp1_pos.ne', hp1_sub.ne']
    calc ∑ L ∈ Dset, ∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L),
            W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1)
        ≤ ∑ L ∈ Dset, ∑ p₁ ∈ L.primeFactors.filter (z ≤ ·),
            W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) / ((p₁ : ℝ) - 1) := Finset.sum_le_sum hper_L
      _ ≤ W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) * (D_B : ℝ) *
            ∑ p₁ ∈ Finset.Icc z D_B, (1 : ℝ) / (((p₁ : ℝ) - 1) * (p₁ : ℝ)) := hswap_p1
      _ ≤ W_max * Real.sqrt ((N : ℝ) / (z : ℝ)) * (D_B : ℝ) * (1 / ((z : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_pred_mul_le hz) (by positivity)
      _ = _ := by ring
  -- Helper: Odd + squarefree + range for Dset
  have hodd_sqf_D : ∀ L ∈ Dset, Odd L ∧ Squarefree L ∧ 1 ≤ L ∧ L ≤ D_B := by
    intro L hL
    have hL_mem := hDset hL
    have hpos := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime hL_mem
    have hsqf := BuchstabSwitching.squarefree_of_mem_D_xi bSievePrimes_prime hL_mem
    have hle := ((BuchstabSwitching.mem_D_xi_iff _ _ _).mp hL_mem).2
    have hodd : Odd L := by
      refine Nat.odd_iff.mpr ?_
      by_contra hne
      have h2L : 2 ∣ L := Nat.dvd_of_mod_eq_zero (by lia)
      have h2mem := BuchstabSwitching.primeFactors_subset_of_mem_D_xi bSievePrimes_prime hL_mem
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2L, hpos.ne'⟩)
      have h2gt := bSievePrimes_gt_two hEven 2 h2mem
      lia
    exact ⟨hodd, hsqf, hpos, hle⟩
  have hinv_phi_sum : ∑ L ∈ Dset, (1 : ℝ) / (Nat.totient L : ℝ) ≤
      BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) := by
    have hsub : Dset ⊆ (Finset.Icc 1 D_B).filter (fun m => Odd m ∧ Squarefree m) := fun L hL => by
      rcases hodd_sqf_D L hL with ⟨ho, hs, h1, hle⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, ho, hs⟩
    have h1 := sum_odd_sqf_pow_omega_div_totient_le 1 (X := (D_B : ℝ)) (by exact_mod_cast hDB)
    simp only [Nat.floor_natCast, Nat.cast_one, one_pow, pow_one, Nat.factorial_one, div_one] at h1
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans h1
  -- (2c) Main-term/φ(L) sum
  have hsum3 :
      ∑ L ∈ Dset, (∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2)) / (Nat.totient L : ℝ) ≤
        W_max * (2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ)) *
          (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1)) := by
    have hW_diag : ∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2) ≤
        W_max * (2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ)) := by
      calc ∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2)
          ≤ ∑ _t ∈ bTriplesDiag N z y, W_max := Finset.sum_le_sum fun t ht => by
            have ht' := Finset.mem_filter.mp ht
            have hpos : 0 < t.1 * t.2 * t.2 :=
              Nat.mul_pos (Nat.mul_pos ht'.2.1.pos ht'.2.2.1.pos) ht'.2.2.1.pos
            exact (hW_ub _ (by lia)).2
        _ = ((bTriplesDiag N z y).card : ℝ) * W_max := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ)) * W_max :=
            mul_le_mul_of_nonneg_right (card_bTriplesDiag_le N z y) hW_max_nn
        _ = W_max * (2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ)) := by ring
    have hW_diag_nn : 0 ≤ ∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2) :=
      Finset.sum_nonneg fun t ht => by
        have ht' := Finset.mem_filter.mp ht
        have hpos : 0 < t.1 * t.2 * t.2 :=
          Nat.mul_pos (Nat.mul_pos ht'.2.1.pos ht'.2.2.1.pos) ht'.2.2.1.pos
        exact (hW_ub _ (by lia)).1
    have hpull : ∑ L ∈ Dset, (∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2)) / (Nat.totient L : ℝ) =
        (∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2)) * ∑ L ∈ Dset, (1 : ℝ) / (Nat.totient L : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull]
    exact mul_le_mul hW_diag hinv_phi_sum (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  -- (2d) Low-conductor diagonal sum
  have hsum4 :
      ∑ L ∈ Dset, ‖bDiagLowRem W N z y R₀ L‖ ≤
        W_max * (2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ)) *
          (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1)) * (R₀ : ℝ) := by
    set B_d : ℝ := W_max * (2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ))
    have hBd_nn : 0 ≤ B_d := by positivity
    have hL_le : ∀ L ∈ Dset,
        ‖bDiagLowRem W N z y R₀ L‖ ≤
          B_d * ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
            (Nat.totient r : ℝ) / (Nat.totient L : ℝ) := by
      intro L _
      unfold bDiagLowRem
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have hsr : ‖∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ψ (N : ZMod r)⁻¹ * bDiagCharSum W N z y r ψ‖ ≤
          ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀), (Nat.totient r : ℝ) * B_d := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
        have hr1 : 1 < r := (Finset.mem_filter.mp hr).2.1
        have : NeZero r := ⟨by lia⟩
        have hcard_prim : (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)).card : ℝ) ≤
            (Nat.totient r : ℝ) := by
          have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)).card ≤
              (Finset.univ : Finset (DirichletCharacter ℂ r)).card := Finset.card_filter_le _ _
          have h2 : (Finset.univ : Finset (DirichletCharacter ℂ r)).card = Nat.totient r := by
            rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
            exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
          exact_mod_cast (h2 ▸ h1)
        calc ‖∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive), _‖
            ≤ ∑ _ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive), B_d := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ => ?_)
              rw [norm_mul]
              exact (mul_le_mul (ψ.norm_le_one _) (norm_bDiagCharSum_le hW_ub hW_max_nn ψ)
                (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
          _ = (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)).card : ℝ) * B_d := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Nat.totient r : ℝ) * B_d := mul_le_mul_of_nonneg_right hcard_prim hBd_nn
      calc (1 / (Nat.totient L : ℝ)) * ‖∑ r ∈ _, _‖
          ≤ (1 / (Nat.totient L : ℝ)) *
              ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀), (Nat.totient r : ℝ) * B_d :=
            mul_le_mul_of_nonneg_left hsr (by positivity)
        _ = B_d * ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
              (Nat.totient r : ℝ) / (Nat.totient L : ℝ) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => by ring
    let P_src : Finset (Σ L : ℕ, ℕ) := Dset.sigma fun L => L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀)
    let M_set : Finset ℕ := (Finset.Icc 1 D_B).filter (fun m => Odd m ∧ Squarefree m)
    have hswap :
        ∑ L ∈ Dset, ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
            (Nat.totient r : ℝ) / (Nat.totient L : ℝ) ≤
          (R₀ : ℝ) * (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1)) := by
      rw [Finset.sum_sigma']
      have hfac : ∀ x ∈ P_src,
          (Nat.totient x.2 : ℝ) / (Nat.totient x.1 : ℝ) = (1 : ℝ) / (Nat.totient (x.1 / x.2) : ℝ) := by
        rintro ⟨L, r⟩ hx
        simp only [P_src, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
        rcases hx with ⟨hL, ⟨hrL, _⟩, hr1, _⟩
        have hL_sqf := (hodd_sqf_D L hL).2.1
        have hcop : Nat.Coprime r (L / r) := by
          refine Nat.coprime_iff_gcd_eq_one.mpr ?_
          by_contra hne
          obtain ⟨p, hp_pr, hp_g⟩ := Nat.exists_prime_and_dvd hne
          have hsq : p * p ∣ L := by
            rw [← Nat.mul_div_cancel' hrL]
            exact mul_dvd_mul (hp_g.trans (Nat.gcd_dvd_left _ _)) (hp_g.trans (Nat.gcd_dvd_right _ _))
          exact hp_pr.ne_one (Nat.isUnit_iff.mp (hL_sqf p hsq))
        have hphi : Nat.totient L = Nat.totient r * Nat.totient (L / r) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hrL]
          exact Nat.totient_mul hcop
        have hphir_ne : (Nat.totient r : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by lia)).ne'
        rw [hphi, Nat.cast_mul]; field_simp [hphir_ne]
      rw [Finset.sum_congr rfl hfac]
      have himg : ∑ x ∈ P_src, (1 : ℝ) / (Nat.totient (x.1 / x.2) : ℝ) =
          ∑ y ∈ P_src.image (fun x : Σ L : ℕ, ℕ => (x.2, x.1 / x.2)),
            (1 : ℝ) / (Nat.totient y.2 : ℝ) := by
        rw [Finset.sum_image]
        rintro ⟨L₁, r₁⟩ hx₁ ⟨L₂, r₂⟩ hx₂ heq
        simp only [P_src, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx₁ hx₂
        have hr_eq : r₁ = r₂ := congrArg Prod.fst heq
        have hm_eq : L₁ / r₁ = L₂ / r₂ := congrArg Prod.snd heq
        subst hr_eq
        have hL_eq : L₁ = L₂ := by
          rw [← Nat.mul_div_cancel' hx₁.2.1.1, ← Nat.mul_div_cancel' hx₂.2.1.1, hm_eq]
        subst hL_eq; rfl
      have hsub : P_src.image (fun x : Σ L : ℕ, ℕ => (x.2, x.1 / x.2)) ⊆ Finset.Icc 1 R₀ ×ˢ M_set := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨⟨L, r⟩, hx, rfl⟩
        simp only [P_src, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx
        rcases hx with ⟨hL, ⟨hrL, _⟩, hr1, hrR⟩
        rcases hodd_sqf_D L hL with ⟨ho, hs, h1, hle⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by lia, hrR⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hrL) (by lia),
            (Nat.div_le_self L r).trans hle⟩,
            ho.of_dvd_nat (Nat.div_dvd_of_dvd hrL), hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hrL)⟩⟩
      rw [himg]
      calc ∑ y ∈ P_src.image (fun x : Σ L : ℕ, ℕ => (x.2, x.1 / x.2)), (1 : ℝ) / (Nat.totient y.2 : ℝ)
          ≤ ∑ y ∈ Finset.Icc 1 R₀ ×ˢ M_set, (1 : ℝ) / (Nat.totient y.2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (R₀ : ℝ) * ∑ m ∈ M_set, (1 : ℝ) / (Nat.totient m : ℝ) := by
            rw [Finset.sum_product]
            dsimp only
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (R₀ : ℝ) * (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1)) := by
            have h1 := sum_odd_sqf_pow_omega_div_totient_le 1 (X := (D_B : ℝ)) (by exact_mod_cast hDB)
            simp only [Nat.floor_natCast, Nat.cast_one, one_pow, pow_one, Nat.factorial_one, div_one] at h1
            exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg R₀)
    calc ∑ L ∈ Dset, ‖bDiagLowRem W N z y R₀ L‖
        ≤ ∑ L ∈ Dset, B_d * ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
            (Nat.totient r : ℝ) / (Nat.totient L : ℝ) := Finset.sum_le_sum hL_le
      _ = B_d * ∑ L ∈ Dset, ∑ r ∈ L.divisors.filter (fun r => 1 < r ∧ r ≤ R₀),
            (Nat.totient r : ℝ) / (Nat.totient L : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ B_d * ((R₀ : ℝ) * (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hswap hBd_nn
      _ = _ := by dsimp only [B_d]; ring
  calc ∑ L ∈ Dset, ‖bDiagHighRem W N z y R₀ L‖
      ≤ ∑ L ∈ Dset,
          ((∑ t ∈ (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2), W (N - t.1 * t.2 * t.2)) +
          (∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L), W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1)) +
          (∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2)) / (Nat.totient L : ℝ) +
          ‖bDiagLowRem W N z y R₀ L‖) := Finset.sum_le_sum hdecomp
    _ = (∑ L ∈ Dset, ∑ t ∈ (bTriplesDiag N z y).filter (fun t => L ∣ N - t.1 * t.2 * t.2),
            W (N - t.1 * t.2 * t.2)) +
        (∑ L ∈ Dset, ∑ t ∈ (bTriplesDiag N z y).filter (fun t => t.1 ∣ L),
            W (N - t.1 * t.2 * t.2) / ((t.1 : ℝ) - 1)) +
        (∑ L ∈ Dset, (∑ t ∈ bTriplesDiag N z y, W (N - t.1 * t.2 * t.2)) / (Nat.totient L : ℝ)) +
        (∑ L ∈ Dset, ‖bDiagLowRem W N z y R₀ L‖) := by simp only [Finset.sum_add_distrib]
    _ ≤ _ := by
        have htot := add_le_add (add_le_add (add_le_add hsum1 hsum2) hsum3) hsum4
        exact htot.trans_eq (by ring)

/-- Dyadic-shell unordered character sum for `m = p₃ ∈ [U, 2 U)` and `k = p₁ * p₂ < V`. -/
def bUnordShellCharSum (N z y U V r : ℕ) (ψ : DirichletCharacter ℂ r) : ℂ :=
  ∑ m ∈ Finset.Ico U (U + U),
    ∑ k ∈ Finset.Ico 0 V,
      (if m ∈ bSuffixSet N y ∧ k ∈ bPrefixSet N z y ∧ m * k < N then
        (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - m * k) : ℂ)
      else 0) * ψ (m : ZMod r) * ψ (k : ZMod r)

/-- Exact decomposition of `bUnordCharSum` into dyadic `p₃`-shells `[y * 2^j, y * 2^(j+1))`. -/
lemma bUnordCharSum_eq_sum_shells {N z y r : ℕ} (hz : 1 ≤ z) (hy : 1 ≤ y)
    (ψ : DirichletCharacter ℂ r) :
    bUnordCharSum (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N) N z y r ψ =
      ∑ j ∈ Finset.range (Nat.clog 2 (N / (z * y * y) + 1)),
        bUnordShellCharSum N z y (y * 2 ^ j) (N / (y * 2 ^ j) + 1) r ψ := by
  set W := External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N
  set J : ℕ := Nat.clog 2 (N / (z * y * y) + 1)
  have h2J : N / (z * y * y) + 1 ≤ 2 ^ J := Nat.le_pow_clog (by norm_num) _
  -- Step 1: Rewrite bUnordCharSum via injective map (p₁, (p₂, p₃)) ↦ (p₃, p₁ * p₂)
  let S_mk : Finset (ℕ × ℕ) :=
    ((bSuffixSet N y) ×ˢ (bPrefixSet N z y)).filter (fun mk => mk.1 * mk.2 < N)
  have hbij : bUnordCharSum W N z y r ψ =
      ∑ mk ∈ S_mk, (W (N - mk.1 * mk.2) : ℂ) * ψ (mk.1 : ZMod r) * ψ (mk.2 : ZMod r) := by
    unfold bUnordCharSum
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => (t.2.2, t.1 * t.2.1))
        (bTriplesUnord N z y : Set (ℕ × ℕ × ℕ)) := by
      intro a ha b hb heq
      dsimp only at heq
      have h3 : a.2.2 = b.2.2 := congrArg Prod.fst heq
      have h12 : a.1 * a.2.1 = b.1 * b.2.1 := congrArg Prod.snd heq
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have hap : (a.1, a.2.1) ∈ bPrefixPairs N z y := by
        simp only [bPrefixPairs, Finset.mem_product, Finset.mem_filter]
        have ha_prod := Finset.mem_product.mp ha'.1
        have ha_prod2 := Finset.mem_product.mp ha_prod.2
        exact ⟨⟨ha_prod.1, ha'.2.1, ha'.2.2.2.2.1⟩, ⟨ha_prod2.1, ha'.2.2.1, ha'.2.2.2.2.2.1⟩⟩
      have hbp : (b.1, b.2.1) ∈ bPrefixPairs N z y := by
        simp only [bPrefixPairs, Finset.mem_product, Finset.mem_filter]
        have hb_prod := Finset.mem_product.mp hb'.1
        have hb_prod2 := Finset.mem_product.mp hb_prod.2
        exact ⟨⟨hb_prod.1, hb'.2.1, hb'.2.2.2.2.1⟩, ⟨hb_prod2.1, hb'.2.2.1, hb'.2.2.2.2.2.1⟩⟩
      have hpair : (a.1, a.2.1) = (b.1, b.2.1) := bPrefixPairs_mul_injOn N z y hap hbp h12
      exact Prod.ext (Prod.mk.inj hpair).1 (Prod.ext (Prod.mk.inj hpair).2 h3)
    have himg : (bTriplesUnord N z y).image (fun t => (t.2.2, t.1 * t.2.1)) = S_mk := by
      ext ⟨m, k⟩
      simp only [Finset.mem_image, S_mk, Finset.mem_filter, Finset.mem_product, bSuffixSet,
        bPrefixSet, bPrefixPairs, bTriplesUnord]
      constructor
      · rintro ⟨⟨p₁, p₂, p₃⟩, ⟨⟨h1, h2, h3⟩, hp1, hp2, hp3, hnd1, hnd2, hnd3, hmul⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨⟨⟨h3, hp3, hnd3⟩, ⟨(p₁, p₂), ⟨⟨h1, hp1, hnd1⟩, ⟨h2, hp2, hnd2⟩⟩, rfl⟩⟩, ?_⟩
        calc p₃ * (p₁ * p₂) = p₁ * p₂ * p₃ := by ring
          _ < N := hmul
      · rintro ⟨⟨⟨hm_ico, hm_pr, hm_nd⟩, ⟨⟨p₁, p₂⟩, ⟨⟨hp1_ico, hp1_pr, hp1_nd⟩, ⟨hp2_ico, hp2_pr, hp2_nd⟩⟩, rfl⟩⟩, hlt⟩
        refine ⟨(p₁, p₂, m), ⟨⟨hp1_ico, hp2_ico, hm_ico⟩, hp1_pr, hp2_pr, hm_pr, hp1_nd, hp2_nd, hm_nd, ?_⟩, rfl⟩
        calc p₁ * p₂ * m = m * (p₁ * p₂) := by ring
          _ < N := hlt
    rw [← himg, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only
    have hmul_eq : t.2.2 * (t.1 * t.2.1) = t.1 * t.2.1 * t.2.2 := by ring
    rw [hmul_eq]
    have hcast : ((t.1 * t.2.1 * t.2.2 : ℕ) : ZMod r) =
        (t.2.2 : ZMod r) * ((t.1 * t.2.1 : ℕ) : ZMod r) := by push_cast; ring
    rw [hcast, map_mul, ← mul_assoc]
  -- Step 2: Partition S_mk by dyadic shell of m ∈ [y * 2^j, y * 2^(j+1))
  have hS_mk_m : ∀ mk ∈ S_mk, y ≤ mk.1 ∧ mk.1 < y * 2 ^ J := by
    intro mk hmk
    rcases Finset.mem_filter.mp hmk with ⟨hprod, hlt⟩
    rcases Finset.mem_product.mp hprod with ⟨hm, hk⟩
    have hm_ge : y ≤ mk.1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1
    rcases Finset.mem_image.mp hk with ⟨⟨p₁, p₂⟩, hp, hkeq⟩
    simp only [bPrefixPairs, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at hp
    have hk_ge : z * y ≤ mk.2 := by
      rw [← hkeq]; exact Nat.mul_le_mul hp.1.1.1 hp.2.1.1
    have hzy_pos : 0 < z * y := Nat.mul_pos hz hy
    have hm_lt1 : mk.1 * (z * y) < N := lt_of_le_of_lt (Nat.mul_le_mul_left mk.1 hk_ge) hlt
    have hm_le_div : mk.1 ≤ N / (z * y) := by
      have h1 : mk.1 * (z * y) ≤ N := hm_lt1.le
      exact (Nat.le_div_iff_mul_le hzy_pos).mpr h1
    have hdiv_lt : N / (z * y) < y * (N / (z * y * y) + 1) := by
      have hdd : N / (z * y * y) = (N / (z * y)) / y := (Nat.div_div_eq_div_mul N (z * y) y).symm
      rw [hdd]
      exact Nat.lt_mul_div_succ (N / (z * y)) hy
    exact ⟨hm_ge, lt_of_le_of_lt hm_le_div (hdiv_lt.trans_le (Nat.mul_le_mul_left y h2J))⟩
  have hpart :
      ∑ j ∈ Finset.range J,
          bUnordShellCharSum N z y (y * 2 ^ j) (N / (y * 2 ^ j) + 1) r ψ =
        ∑ m ∈ Finset.Ico y (y * 2 ^ J),
          ∑ k ∈ (bPrefixSet N z y).filter (fun k => m * k < N),
            if m ∈ bSuffixSet N y then
              (W (N - m * k) : ℂ) * ψ (m : ZMod r) * ψ (k : ZMod r)
            else 0 := by
    have hshell_eq : ∀ j ∈ Finset.range J,
        bUnordShellCharSum N z y (y * 2 ^ j) (N / (y * 2 ^ j) + 1) r ψ =
          ∑ m ∈ Finset.Ico (y * 2 ^ j) (y * 2 ^ (j + 1)),
            ∑ k ∈ (bPrefixSet N z y).filter (fun k => m * k < N),
              if m ∈ bSuffixSet N y then
                (W (N - m * k) : ℂ) * ψ (m : ZMod r) * ψ (k : ZMod r)
              else 0 := by
      intro j _
      unfold bUnordShellCharSum
      have h2j : y * 2 ^ j + y * 2 ^ j = y * 2 ^ (j + 1) := by ring
      rw [h2j]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_ge : y * 2 ^ j ≤ m := (Finset.mem_Ico.mp hm).1
      have hsub_k : (bPrefixSet N z y).filter (fun k => m * k < N) ⊆ Finset.Ico 0 (N / (y * 2 ^ j) + 1) := by
        intro k hk
        have hlt := (Finset.mem_filter.mp hk).2
        have hUj_pos : 0 < y * 2 ^ j := Nat.mul_pos hy (by positivity)
        have hk_le : k ≤ N / (y * 2 ^ j) :=
          (Nat.le_div_iff_mul_le hUj_pos).mpr (by
            calc k * (y * 2 ^ j) = (y * 2 ^ j) * k := mul_comm _ _
              _ ≤ m * k := Nat.mul_le_mul_right k hm_ge
              _ ≤ N := hlt.le)
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by lia⟩
      by_cases hm_s : m ∈ bSuffixSet N y
      · symm
        refine Finset.sum_subset_zero_on_sdiff hsub_k (fun k hk => ?_) (fun k hk => ?_)
        · have hk_not := (Finset.mem_sdiff.mp hk).2
          have hcond : ¬ (m ∈ bSuffixSet N y ∧ k ∈ bPrefixSet N z y ∧ m * k < N) := by
            rintro ⟨_, hk1, hk2⟩; exact hk_not (Finset.mem_filter.mpr ⟨hk1, hk2⟩)
          rw [ite_eq_right hcond, zero_mul, zero_mul]
        · have hk' := Finset.mem_filter.mp hk
          rw [ite_eq_left hm_s, ite_eq_left ⟨hm_s, hk'.1, hk'.2⟩]
      · simp [hm_s]
    rw [Finset.sum_congr rfl hshell_eq]
    clear hshell_eq h2J hS_mk_m hbij
    induction J with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hle1 : y ≤ y * 2 ^ n := Nat.le_mul_of_pos_right y (by positivity)
      have hle2 : y * 2 ^ n ≤ y * 2 ^ (n + 1) :=
        Nat.mul_le_mul_left y (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
      exact (Finset.sum_Ico_consecutive _ hle1 hle2)
  rw [hbij, hpart]
  -- Match S_mk with the iterated sum over m ∈ Ico y (y * 2^J)
  have hS_mk_eq :
      ∑ mk ∈ S_mk, (W (N - mk.1 * mk.2) : ℂ) * ψ (mk.1 : ZMod r) * ψ (mk.2 : ZMod r) =
      ∑ m ∈ Finset.Ico y (y * 2 ^ J),
        ∑ k ∈ (bPrefixSet N z y).filter (fun k => m * k < N),
          if m ∈ bSuffixSet N y then
            (W (N - m * k) : ℂ) * ψ (m : ZMod r) * ψ (k : ZMod r)
          else 0 := by
    let P_src : Finset (ℕ × ℕ) :=
      ((Finset.Ico y (y * 2 ^ J)).filter (· ∈ bSuffixSet N y)) ×ˢ (bPrefixSet N z y)
    have hS_eq : S_mk = P_src.filter (fun mk => mk.1 * mk.2 < N) := by
      ext ⟨m, k⟩
      simp only [S_mk, P_src, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hm, hk⟩, hlt⟩
        have hrange := hS_mk_m (m, k) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm, hk⟩, hlt⟩)
        exact ⟨⟨⟨hrange, hm⟩, hk⟩, hlt⟩
      · rintro ⟨⟨⟨_, hm⟩, hk⟩, hlt⟩
        exact ⟨⟨hm, hk⟩, hlt⟩
    rw [hS_eq, Finset.sum_filter, Finset.sum_product]
    have hfilt_m :
        ∑ m ∈ (Finset.Ico y (y * 2 ^ J)).filter (· ∈ bSuffixSet N y),
            ∑ k ∈ bPrefixSet N z y,
              (if m * k < N then (W (N - m * k) : ℂ) * ψ (m : ZMod r) * ψ (k : ZMod r) else 0) =
        ∑ m ∈ Finset.Ico y (y * 2 ^ J),
          if m ∈ bSuffixSet N y then
            ∑ k ∈ bPrefixSet N z y,
              (if m * k < N then (W (N - m * k) : ℂ) * ψ (m : ZMod r) * ψ (k : ZMod r) else 0)
          else 0 := by rw [Finset.sum_filter]
    rw [hfilt_m]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m ∈ bSuffixSet N y
    · simp only [hm, ite_true, ← Finset.sum_filter]
    · simp [hm]
  exact hS_mk_eq

private lemma finset_sum_integrable {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun τ : ℝ => ∑ i ∈ s, f i τ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    have heq : (fun τ : ℝ => ∑ i ∈ insert a t, f i τ) = fun τ => f a τ + ∑ i ∈ t, f i τ := by
      funext τ; exact Finset.sum_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_sum_integral {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ τ : ℝ, (∑ i ∈ s, f i τ) = ∑ i ∈ s, ∫ τ : ℝ, f i τ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    have heq : (fun τ : ℝ => ∑ i ∈ insert a t, f i τ) = fun τ => f a τ + ∑ i ∈ t, f i τ := by
      funext τ; exact Finset.sum_insert hat
    rw [heq, integral_add (hf a (Finset.mem_insert_self a t))
      (finset_sum_integrable t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert hat]

private lemma finset_sum_continuous {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun τ : ℝ => ∑ i ∈ s, f i τ) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a t hat ih =>
    have heq : (fun τ : ℝ => ∑ i ∈ insert a t, f i τ) = fun τ => f a τ + ∑ i ∈ t, f i τ := by
      funext τ; exact Finset.sum_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

open Classical in
set_option maxHeartbeats 600000 in
/-- Single `(U, V)` shell, single conductor band `Icc R₁ R₂` bilinear dispersion bound via
`smoothedPrimeWeight_bochner_mellin_sep` on `Re(s) = 0` + `External.smoothedBilinearDispersion_band`. -/
theorem sum_band_bUnordShell_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {N z y U V R₁ R₂ : ℕ} (hN : 1 ≤ N) (_hz : 1 ≤ z) (hy : 10 ^ 20 ≤ y) (hzy : z ≤ y)
    (hUy : y ≤ U) (hR₁ : 1 ≤ R₁)
    {S1 : ℝ} (hS1_nn : 0 ≤ S1)
    (hS1 : ∑ p₁ ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) ≤ S1)
    (W_cond : ℕ → ℝ) (K_W : ℝ) (hKW_nn : 0 ≤ K_W)
    (hKW : ∀ r ∈ Finset.Icc R₁ R₂, (Nat.totient r : ℝ) * |W_cond r| ≤ K_W) :
    ∑ r ∈ Finset.Icc R₁ R₂, |W_cond r| *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖bUnordShellCharSum N z y U V r ψ‖ ≤
      (4200 * Real.log (N : ℝ) + 18000) * (K_W / (R₁ : ℝ)) *
        (Real.sqrt (U : ℝ) + (R₂ : ℝ)) * (Real.sqrt (V : ℝ) + (R₂ : ℝ)) *
        (4 * Real.sqrt S1 * Real.sqrt ((U : ℝ) * (V : ℝ)) / Real.log (y : ℝ)) := by
  have hN_pos : 0 < N := by lia
  have hU_pos : 0 < U := by lia
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < y))
  have href := bochnerReflected_mellin_l1_le
  have hlog := bochnerLogReflected_mellin_l1_le
  set K_hat : ℝ → ℂ := fun τ =>
    ((Real.log (N : ℝ) : ℂ) * mellin (fun t : ℝ => (bochnerReflected t : ℂ)) ((τ : ℂ) * I) +
      mellin (fun t : ℝ => (bochnerLogReflected t : ℂ)) ((τ : ℂ) * I)) *
      (N : ℂ) ^ ((τ : ℂ) * I)
  have hNpow_cont : Continuous (fun τ : ℝ => (N : ℂ) ^ ((τ : ℂ) * I)) :=
    Continuous.cpow continuous_const (Complex.continuous_ofReal.mul continuous_const)
      fun _ => Or.inl (by exact_mod_cast hN_pos)
  have hNpow_norm : ∀ τ : ℝ, ‖(N : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := fun τ => by
    have h1 := Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hN_pos : (0 : ℝ) < (N : ℝ))
      ((τ : ℂ) * I)
    simpa using h1
  have hK_int : Integrable K_hat := by
    have hsum : Integrable (fun τ : ℝ =>
        (Real.log (N : ℝ) : ℂ) * mellin (fun t : ℝ => (bochnerReflected t : ℂ)) ((τ : ℂ) * I) +
          mellin (fun t : ℝ => (bochnerLogReflected t : ℂ)) ((τ : ℂ) * I)) :=
      (href.1.const_mul _).add hlog.1
    refine hsum.norm.mono' (hsum.aestronglyMeasurable.mul hNpow_cont.aestronglyMeasurable)
      (Eventually.of_forall fun τ => ?_)
    rw [norm_mul, hNpow_norm, mul_one]
  have hK_l1 : (1 / (2 * Real.pi)) * ∫ τ : ℝ, ‖K_hat τ‖ ≤ 4200 * Real.log (N : ℝ) + 18000 := by
    have hpt : ∀ τ : ℝ, ‖K_hat τ‖ ≤
        Real.log (N : ℝ) * ‖mellin (fun t : ℝ => (bochnerReflected t : ℂ)) ((τ : ℂ) * I)‖ +
          ‖mellin (fun t : ℝ => (bochnerLogReflected t : ℂ)) ((τ : ℂ) * I)‖ := fun τ => by
      dsimp only [K_hat]
      rw [norm_mul, hNpow_norm, mul_one]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogN_nn]
    have hint_rhs : Integrable (fun τ : ℝ =>
        Real.log (N : ℝ) * ‖mellin (fun t : ℝ => (bochnerReflected t : ℂ)) ((τ : ℂ) * I)‖ +
          ‖mellin (fun t : ℝ => (bochnerLogReflected t : ℂ)) ((τ : ℂ) * I)‖) :=
      (href.1.norm.const_mul _).add hlog.1.norm
    have hmono := integral_mono hK_int.norm hint_rhs hpt
    rw [integral_add (href.1.norm.const_mul _) hlog.1.norm, integral_const_mul] at hmono
    have h2pi_nn : 0 ≤ 1 / (2 * Real.pi) := by positivity
    calc (1 / (2 * Real.pi)) * ∫ τ : ℝ, ‖K_hat τ‖
        ≤ (1 / (2 * Real.pi)) *
            ((Real.log (N : ℝ) * ∫ τ : ℝ, ‖mellin (fun t : ℝ => (bochnerReflected t : ℂ)) ((τ : ℂ) * I)‖) +
              (∫ τ : ℝ, ‖mellin (fun t : ℝ => (bochnerLogReflected t : ℂ)) ((τ : ℂ) * I)‖)) :=
          mul_le_mul_of_nonneg_left hmono h2pi_nn
      _ = Real.log (N : ℝ) * ((1 / (2 * Real.pi)) *
              ∫ τ : ℝ, ‖mellin (fun t : ℝ => (bochnerReflected t : ℂ)) ((τ : ℂ) * I)‖) +
            (1 / (2 * Real.pi)) *
              ∫ τ : ℝ, ‖mellin (fun t : ℝ => (bochnerLogReflected t : ℂ)) ((τ : ℂ) * I)‖ := by ring
      _ ≤ Real.log (N : ℝ) * 4200 + 18000 :=
          add_le_add (mul_le_mul_of_nonneg_left href.2 hlogN_nn) hlog.2
      _ = 4200 * Real.log (N : ℝ) + 18000 := by ring
  -- Define τ-dependent separable sequences a τ, b τ
  let a : ℝ → ℕ → ℂ := fun τ m => if m ∈ bSuffixSet N y then (m : ℂ) ^ (-((τ : ℂ) * I)) else 0
  let b : ℝ → ℕ → ℂ := fun τ k => if k ∈ bPrefixSet N z y then (k : ℂ) ^ (-((τ : ℂ) * I)) else 0
  have ha_cont : ∀ m : ℕ, Continuous (fun τ : ℝ => a τ m) := fun m => by
    dsimp only [a]
    by_cases hm : m ∈ bSuffixSet N y
    · simp only [hm, ite_true]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1; exact_mod_cast (by lia : 0 < m)
      exact Continuous.cpow continuous_const (Complex.continuous_ofReal.mul continuous_const).neg
        fun _ => Or.inl (by simpa using hm_pos)
    · simp [hm]; exact continuous_const
  have hb_cont : ∀ k : ℕ, Continuous (fun τ : ℝ => b τ k) := fun k => by
    dsimp only [b]
    by_cases hk : k ∈ bPrefixSet N z y
    · simp only [hk, ite_true]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        rcases Finset.mem_image.mp hk with ⟨⟨p₁, p₂⟩, hp, rfl⟩
        simp only [bPrefixPairs, Finset.mem_product, Finset.mem_filter] at hp
        exact_mod_cast Nat.mul_pos hp.1.2.1.pos hp.2.2.1.pos
      exact Continuous.cpow continuous_const (Complex.continuous_ofReal.mul continuous_const).neg
        fun _ => Or.inl (by simpa using hk_pos)
    · simp [hk]; exact continuous_const
  have ha_norm : ∀ τ : ℝ, ∀ m : ℕ, ‖a τ m‖ = if m ∈ bSuffixSet N y then 1 else 0 := fun τ m => by
    dsimp only [a]
    split_ifs with hm
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1; exact_mod_cast (by lia : 0 < m)
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hm_pos (-((τ : ℂ) * I))
    · simp
  have hb_norm : ∀ τ : ℝ, ∀ k : ℕ, ‖b τ k‖ = if k ∈ bPrefixSet N z y then 1 else 0 := fun τ k => by
    dsimp only [b]
    split_ifs with hk
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by
        rcases Finset.mem_image.mp hk with ⟨⟨p₁, p₂⟩, hp, rfl⟩
        simp only [bPrefixPairs, Finset.mem_product, Finset.mem_filter] at hp
        exact_mod_cast Nat.mul_pos hp.1.2.1.pos hp.2.2.1.pos
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hk_pos (-((τ : ℂ) * I))
    · simp
  -- Step 1: Express bUnordShellCharSum as a single τ-integral and bound its norm
  have hshell_norm : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r),
      ‖bUnordShellCharSum N z y U V r ψ‖ ≤
        (1 / (2 * Real.pi)) * ∫ τ : ℝ, ‖K_hat τ‖ *
          (‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ *
            ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖) := by
    intro r ψ
    have hterm_int : ∀ m ∈ Finset.Ico U (U + U), ∀ k ∈ Finset.Ico 0 V,
        Integrable (fun τ : ℝ => K_hat τ * (a τ m * ψ (m : ZMod r)) * (b τ k * ψ (k : ZMod r))) := by
      intro m _ k _
      have hc : Continuous (fun τ : ℝ => (a τ m * ψ (m : ZMod r)) * (b τ k * ψ (k : ZMod r))) :=
        ((ha_cont m).mul continuous_const).mul ((hb_cont k).mul continuous_const)
      refine hK_int.norm.mono'
        (by
          have heq : (fun τ : ℝ => K_hat τ * (a τ m * ψ (m : ZMod r)) * (b τ k * ψ (k : ZMod r))) =
              fun τ => K_hat τ * ((a τ m * ψ (m : ZMod r)) * (b τ k * ψ (k : ZMod r))) := by
            funext τ; ring
          rw [heq]; exact hK_int.aestronglyMeasurable.mul hc.aestronglyMeasurable)
        (Eventually.of_forall fun τ => ?_)
      have hnm : ‖K_hat τ * (a τ m * ψ (m : ZMod r)) * (b τ k * ψ (k : ZMod r))‖ =
          ‖K_hat τ‖ * (‖a τ m‖ * ‖ψ (m : ZMod r)‖) * (‖b τ k‖ * ‖ψ (k : ZMod r)‖) := by
        simp only [norm_mul]
      rw [hnm, ha_norm, hb_norm]
      have h1 : (if m ∈ bSuffixSet N y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have h2 : (if k ∈ bPrefixSet N z y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have h3 : ‖ψ (m : ZMod r)‖ ≤ 1 := ψ.norm_le_one _
      have h4 : ‖ψ (k : ZMod r)‖ ≤ 1 := ψ.norm_le_one _
      have hnn1 : 0 ≤ (if m ∈ bSuffixSet N y then (1 : ℝ) else 0) * ‖ψ (m : ZMod r)‖ := by
        split_ifs <;> positivity
      have hnn2 : 0 ≤ (if k ∈ bPrefixSet N z y then (1 : ℝ) else 0) * ‖ψ (k : ZMod r)‖ := by
        split_ifs <;> positivity
      have hb1 : (if m ∈ bSuffixSet N y then (1 : ℝ) else 0) * ‖ψ (m : ZMod r)‖ ≤ 1 := by
        have := mul_le_mul h1 h3 (norm_nonneg _) zero_le_one; linarith
      have hb2 : (if k ∈ bPrefixSet N z y then (1 : ℝ) else 0) * ‖ψ (k : ZMod r)‖ ≤ 1 := by
        have := mul_le_mul h2 h4 (norm_nonneg _) zero_le_one; linarith
      calc ‖K_hat τ‖ * ((if m ∈ bSuffixSet N y then 1 else 0) * ‖ψ (m : ZMod r)‖) *
              ((if k ∈ bPrefixSet N z y then 1 else 0) * ‖ψ (k : ZMod r)‖)
          ≤ ‖K_hat τ‖ * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb1 (norm_nonneg _)) hb2 hnn2 (by positivity)
        _ = ‖K_hat τ‖ := by ring
    have heq_int : bUnordShellCharSum N z y U V r ψ =
        (1 / (2 * (Real.pi : ℂ))) * ∫ τ : ℝ, K_hat τ *
          (∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)) *
          (∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)) := by
      unfold bUnordShellCharSum
      have hpt_mk : ∀ m ∈ Finset.Ico U (U + U), ∀ k ∈ Finset.Ico 0 V,
          (if m ∈ bSuffixSet N y ∧ k ∈ bPrefixSet N z y ∧ m * k < N then
            (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - m * k) : ℂ)
          else 0) * ψ (m : ZMod r) * ψ (k : ZMod r) =
          (1 / (2 * (Real.pi : ℂ))) * ∫ τ : ℝ,
            K_hat τ * (a τ m * ψ (m : ZMod r)) * (b τ k * ψ (k : ZMod r)) := by
        intro m _ k _
        by_cases hmk : m ∈ bSuffixSet N y ∧ k ∈ bPrefixSet N z y
        · rcases hmk with ⟨hm_s, hk_p⟩
          have hm_pos : 0 < m := by
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm_s).1).1; lia
          have hk_pos : 0 < k := by
            rcases Finset.mem_image.mp hk_p with ⟨⟨p₁, p₂⟩, hp, rfl⟩
            simp only [bPrefixPairs, Finset.mem_product, Finset.mem_filter] at hp
            exact Nat.mul_pos hp.1.2.1.pos hp.2.2.1.pos
          have hsep := smoothedPrimeWeight_bochner_mellin_sep hN_pos hm_pos hk_pos
          have hcond : (if m ∈ bSuffixSet N y ∧ k ∈ bPrefixSet N z y ∧ m * k < N then
              (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - m * k) : ℂ)
            else 0) =
            if m * k < N then
              (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - m * k) : ℂ)
            else 0 := by simp [hm_s, hk_p]
          rw [hcond, hsep]
          calc ((1 / (2 * (Real.pi : ℂ))) * ∫ τ : ℝ,
                  ((Real.log (N : ℝ) : ℂ) * mellin (fun t : ℝ => (bochnerReflected t : ℂ)) ((τ : ℂ) * I) +
                    mellin (fun t : ℝ => (bochnerLogReflected t : ℂ)) ((τ : ℂ) * I)) *
                    (N : ℂ) ^ ((τ : ℂ) * I) * (m : ℂ) ^ (-((τ : ℂ) * I)) * (k : ℂ) ^ (-((τ : ℂ) * I))) *
                  ψ (m : ZMod r) * ψ (k : ZMod r)
              = (1 / (2 * (Real.pi : ℂ))) * ((∫ τ : ℝ,
                  K_hat τ * (m : ℂ) ^ (-((τ : ℂ) * I)) * (k : ℂ) ^ (-((τ : ℂ) * I))) *
                  (ψ (m : ZMod r) * ψ (k : ZMod r))) := by ring
            _ = (1 / (2 * (Real.pi : ℂ))) * ∫ τ : ℝ,
                  K_hat τ * (m : ℂ) ^ (-((τ : ℂ) * I)) * (k : ℂ) ^ (-((τ : ℂ) * I)) *
                    (ψ (m : ZMod r) * ψ (k : ZMod r)) := by rw [← integral_mul_const]
            _ = (1 / (2 * (Real.pi : ℂ))) * ∫ τ : ℝ,
                  K_hat τ * (a τ m * ψ (m : ZMod r)) * (b τ k * ψ (k : ZMod r)) :=
                congrArg ((1 / (2 * (Real.pi : ℂ))) * ·)
                  (integral_congr_ae (Eventually.of_forall fun τ => by
                    simp only [a, b, hm_s, hk_p, ite_true]; ring))
        · have hzero_lhs : ¬ (m ∈ bSuffixSet N y ∧ k ∈ bPrefixSet N z y ∧ m * k < N) :=
            fun h => hmk ⟨h.1, h.2.1⟩
          have hzero_ab : ∀ τ : ℝ, K_hat τ * (a τ m * ψ (m : ZMod r)) * (b τ k * ψ (k : ZMod r)) = 0 := by
            intro τ
            by_cases hm_s : m ∈ bSuffixSet N y
            · have hk_p : k ∉ bPrefixSet N z y := fun h => hmk ⟨hm_s, h⟩
              simp [b, hk_p]
            · simp [a, hm_s]
          simp [hzero_lhs, hzero_ab]
      have h1 :
          ∑ m ∈ Finset.Ico U (U + U), ∑ k ∈ Finset.Ico 0 V,
            (if m ∈ bSuffixSet N y ∧ k ∈ bPrefixSet N z y ∧ m * k < N then
              (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - m * k) : ℂ)
            else 0) * ψ (m : ZMod r) * ψ (k : ZMod r) =
          (1 / (2 * (Real.pi : ℂ))) *
            ∑ m ∈ Finset.Ico U (U + U), ∑ k ∈ Finset.Ico 0 V,
              ∫ τ : ℝ, K_hat τ * (a τ m * ψ (m : ZMod r)) * (b τ k * ψ (k : ZMod r)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk => hpt_mk m hm k hk
      rw [h1]; congr 1
      have hinner : ∀ m ∈ Finset.Ico U (U + U),
          ∑ k ∈ Finset.Ico 0 V, ∫ τ : ℝ, K_hat τ * (a τ m * ψ (m : ZMod r)) * (b τ k * ψ (k : ZMod r)) =
            ∫ τ : ℝ, ∑ k ∈ Finset.Ico 0 V, K_hat τ * (a τ m * ψ (m : ZMod r)) * (b τ k * ψ (k : ZMod r)) :=
        fun m hm => (finset_sum_integral _ _ fun k hk => hterm_int m hm k hk).symm
      rw [Finset.sum_congr rfl hinner, ← finset_sum_integral _ _ fun m hm =>
        finset_sum_integrable _ _ fun k hk => hterm_int m hm k hk]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      dsimp only
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [heq_int, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    dsimp only
    have h1 := norm_mul (K_hat τ * ∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r))
      (∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r))
    have h2 := norm_mul (K_hat τ) (∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r))
    rw [h1, h2, mul_assoc]
  -- Step 2: Pull ∑_{r ∈ Icc R₁ R₂} ∑_ψ inside the τ-integral
  have hint_rψ : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r),
      Integrable (fun τ : ℝ => ‖K_hat τ‖ *
        (‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ *
          ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖)) := by
    intro r ψ
    have hc1 : Continuous (fun τ : ℝ => ‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖) :=
      (finset_sum_continuous _ _ fun m _ => (ha_cont m).mul continuous_const).norm
    have hc2 : Continuous (fun τ : ℝ => ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖) :=
      (finset_sum_continuous _ _ fun k _ => (hb_cont k).mul continuous_const).norm
    refine (hK_int.norm.mul_const ((U : ℝ) * (V : ℝ))).mono'
      (hK_int.norm.aestronglyMeasurable.mul (hc1.mul hc2).aestronglyMeasurable)
      (Eventually.of_forall fun τ => ?_)
    have hba : ‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ ≤ (U : ℝ) := by
      calc ‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖
          ≤ ∑ _m ∈ Finset.Ico U (U + U), (1 : ℝ) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            rw [norm_mul, ha_norm]
            have h1 : (if m ∈ bSuffixSet N y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
            exact (mul_le_mul h1 (ψ.norm_le_one _) (norm_nonneg _) zero_le_one).trans (by norm_num)
        _ = (U : ℝ) := by simp
    have hbb : ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖ ≤ (V : ℝ) := by
      calc ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖
          ≤ ∑ _k ∈ Finset.Ico 0 V, (1 : ℝ) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [norm_mul, hb_norm]
            have h1 : (if k ∈ bPrefixSet N z y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
            exact (mul_le_mul h1 (ψ.norm_le_one _) (norm_nonneg _) zero_le_one).trans (by norm_num)
        _ = (V : ℝ) := by simp
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hba hbb (norm_nonneg _) (Nat.cast_nonneg U))
      (norm_nonneg _)
  -- Step 3: Pointwise-in-τ band dispersion bound via smoothedBilinearDispersion_band
  set B_band : ℝ := (K_W / (R₁ : ℝ)) * (Real.sqrt (U : ℝ) + (R₂ : ℝ)) *
      (Real.sqrt (V : ℝ) + (R₂ : ℝ)) *
      (4 * Real.sqrt S1 * Real.sqrt ((U : ℝ) * (V : ℝ)) / Real.log (y : ℝ))
  have hB_tau : ∀ τ : ℝ,
      ∑ r ∈ Finset.Icc R₁ R₂, |W_cond r| *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ *
              ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖ ≤ B_band := by
    intro τ
    have hdisp := External.smoothedBilinearDispersion_band U U 0 V R₁ R₂ hR₁
      (a τ) (b τ) W_cond K_W hKW_nn hKW
    simp only [zero_add] at hdisp
    have hL1 : Real.sqrt ((U : ℝ) + (R₂ : ℝ) ^ 2) ≤ Real.sqrt (U : ℝ) + (R₂ : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq : Real.sqrt (U : ℝ) ^ 2 = (U : ℝ) := Real.sq_sqrt (Nat.cast_nonneg U)
      nlinarith [Real.sqrt_nonneg (U : ℝ), Nat.cast_nonneg (α := ℝ) R₂]
    have hL2 : Real.sqrt ((V : ℝ) + (R₂ : ℝ) ^ 2) ≤ Real.sqrt (V : ℝ) + (R₂ : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq : Real.sqrt (V : ℝ) ^ 2 = (V : ℝ) := Real.sq_sqrt (Nat.cast_nonneg V)
      nlinarith [Real.sqrt_nonneg (V : ℝ), Nat.cast_nonneg (α := ℝ) R₂]
    have ha_l2 : ∑ m ∈ Finset.Ico U (U + U), ‖a τ m‖ ^ 2 ≤ (4 * (U : ℝ)) / Real.log (y : ℝ) := by
      have heq : ∑ m ∈ Finset.Ico U (U + U), ‖a τ m‖ ^ 2 =
          (((Finset.Ico U (U + U)).filter (· ∈ bSuffixSet N y)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [ha_norm]; split_ifs <;> norm_num
      rw [heq]
      have hsub : (Finset.Ico U (U + U)).filter (· ∈ bSuffixSet N y) ⊆
          (Finset.Ico U (U + U)).filter Nat.Prime := fun m hm => by
        rcases Finset.mem_filter.mp hm with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨h1, (Finset.mem_filter.mp h2).2.1⟩
      have hcard := (by exact_mod_cast Finset.card_le_card hsub :
          (((Finset.Ico U (U + U)).filter (· ∈ bSuffixSet N y)).card : ℝ) ≤
            (((Finset.Ico U (U + U)).filter Nat.Prime).card : ℝ)).trans
        (card_primes_Ico_le_of_grh hGRH (hy.trans hUy) (by lia : U ≤ U + U))
      refine hcard.trans ?_
      have hlog_le : Real.log (y : ℝ) ≤ Real.log (U : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by lia : 0 < y)) (by exact_mod_cast hUy)
      calc 2 * ((U + U : ℕ) : ℝ) / Real.log (U : ℝ)
          = (4 * (U : ℝ)) / Real.log (U : ℝ) := by push_cast; ring
        _ ≤ (4 * (U : ℝ)) / Real.log (y : ℝ) := div_le_div_of_nonneg_left (by positivity) hlogy_pos hlog_le
    have hb_l2 : ∑ k ∈ Finset.Ico 0 V, ‖b τ k‖ ^ 2 ≤ (4 * S1 * (V : ℝ)) / Real.log (y : ℝ) := by
      have heq : ∑ k ∈ Finset.Ico 0 V, ‖b τ k‖ ^ 2 =
          (((Finset.Ico 0 V).filter (· ∈ bPrefixSet N z y)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [hb_norm]; split_ifs <;> norm_num
      rw [heq]
      have hset : (Finset.Ico 0 V).filter (· ∈ bPrefixSet N z y) = (bPrefixSet N z y).filter (· < V) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; lia
      rw [hset]
      exact card_bPrefixSet_lt_le_of_grh hGRH hy hzy hS1_nn hS1
    have hsqrt_ab :
        Real.sqrt (∑ m ∈ Finset.Ico U (U + U), ‖a τ m‖ ^ 2) *
          Real.sqrt (∑ k ∈ Finset.Ico 0 V, ‖b τ k‖ ^ 2) ≤
        4 * Real.sqrt S1 * Real.sqrt ((U : ℝ) * (V : ℝ)) / Real.log (y : ℝ) := by
      have h1 := Real.sqrt_le_sqrt ha_l2
      have h2 := Real.sqrt_le_sqrt hb_l2
      calc Real.sqrt (∑ m ∈ Finset.Ico U (U + U), ‖a τ m‖ ^ 2) *
              Real.sqrt (∑ k ∈ Finset.Ico 0 V, ‖b τ k‖ ^ 2)
          ≤ Real.sqrt ((4 * (U : ℝ)) / Real.log (y : ℝ)) *
              Real.sqrt ((4 * S1 * (V : ℝ)) / Real.log (y : ℝ)) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (((4 * (U : ℝ)) / Real.log (y : ℝ)) * ((4 * S1 * (V : ℝ)) / Real.log (y : ℝ))) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt ((4 / Real.log (y : ℝ)) ^ 2 * (S1 * ((U : ℝ) * (V : ℝ)))) := by
            congr 1; ring
        _ = (4 / Real.log (y : ℝ)) * Real.sqrt (S1 * ((U : ℝ) * (V : ℝ))) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        _ = 4 * Real.sqrt S1 * Real.sqrt ((U : ℝ) * (V : ℝ)) / Real.log (y : ℝ) := by
            rw [Real.sqrt_mul hS1_nn]; ring
    refine hdisp.trans ?_
    calc (K_W / (R₁ : ℝ)) * Real.sqrt ((U : ℝ) + (R₂ : ℝ) ^ 2) *
            Real.sqrt (∑ m ∈ Finset.Ico U (U + U), ‖a τ m‖ ^ 2) *
            Real.sqrt ((V : ℝ) + (R₂ : ℝ) ^ 2) *
            Real.sqrt (∑ k ∈ Finset.Ico 0 V, ‖b τ k‖ ^ 2)
        = (K_W / (R₁ : ℝ)) *
            (Real.sqrt ((U : ℝ) + (R₂ : ℝ) ^ 2) * Real.sqrt ((V : ℝ) + (R₂ : ℝ) ^ 2)) *
            (Real.sqrt (∑ m ∈ Finset.Ico U (U + U), ‖a τ m‖ ^ 2) *
              Real.sqrt (∑ k ∈ Finset.Ico 0 V, ‖b τ k‖ ^ 2)) := by ring
      _ ≤ (K_W / (R₁ : ℝ)) *
            ((Real.sqrt (U : ℝ) + (R₂ : ℝ)) * (Real.sqrt (V : ℝ) + (R₂ : ℝ))) *
            (4 * Real.sqrt S1 * Real.sqrt ((U : ℝ) * (V : ℝ)) / Real.log (y : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul hL1 hL2 (Real.sqrt_nonneg _) (by positivity)) (by positivity))
            hsqrt_ab (by positivity) (by positivity)
      _ = B_band := by dsimp only [B_band]; ring
  -- Step 4: Integrate over τ and apply hK_l1
  calc ∑ r ∈ Finset.Icc R₁ R₂, |W_cond r| *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖bUnordShellCharSum N z y U V r ψ‖
      ≤ ∑ r ∈ Finset.Icc R₁ R₂, |W_cond r| *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ((1 / (2 * Real.pi)) * ∫ τ : ℝ, ‖K_hat τ‖ *
              (‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ *
                ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖)) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ψ _ => hshell_norm r ψ) (abs_nonneg _)
    _ = (1 / (2 * Real.pi)) * ∫ τ : ℝ, ‖K_hat τ‖ *
          (∑ r ∈ Finset.Icc R₁ R₂, |W_cond r| *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ *
                ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖) := by
        have hpull1 : ∀ r ∈ Finset.Icc R₁ R₂,
            |W_cond r| * ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                ((1 / (2 * Real.pi)) * ∫ τ : ℝ, ‖K_hat τ‖ *
                  (‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ *
                    ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖)) =
            (1 / (2 * Real.pi)) * ∫ τ : ℝ, ‖K_hat τ‖ *
              (|W_cond r| * ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                ‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ *
                  ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖) := by
          intro r _
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm |W_cond r| (1 / (2 * Real.pi)), mul_assoc]
          congr 1
          rw [← finset_sum_integral _ _ fun ψ _ => hint_rψ r ψ, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
          dsimp only
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ψ _ => by ring
        rw [Finset.sum_congr rfl hpull1, ← Finset.mul_sum]
        congr 1
        have hint_r : ∀ r ∈ Finset.Icc R₁ R₂,
            Integrable (fun τ : ℝ => ‖K_hat τ‖ *
              (|W_cond r| * ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                ‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ *
                  ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖)) := fun r _ => by
          have heq : (fun τ : ℝ => ‖K_hat τ‖ *
              (|W_cond r| * ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                ‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ *
                  ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖)) =
              fun τ => |W_cond r| * ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                ‖K_hat τ‖ * (‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ *
                  ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖) := by
            funext τ
            rw [← mul_assoc, mul_comm ‖K_hat τ‖, mul_assoc, Finset.mul_sum]
          rw [heq]
          exact (finset_sum_integrable _ _ fun ψ _ => hint_rψ r ψ).const_mul _
        rw [← finset_sum_integral _ _ hint_r]
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        dsimp only
        rw [Finset.mul_sum]
    _ ≤ (1 / (2 * Real.pi)) * ∫ τ : ℝ, ‖K_hat τ‖ * B_band := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hint_lhs : Integrable (fun τ : ℝ => ‖K_hat τ‖ *
            (∑ r ∈ Finset.Icc R₁ R₂, |W_cond r| *
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                ‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ *
                  ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖)) := by
          have heq : (fun τ : ℝ => ‖K_hat τ‖ *
              (∑ r ∈ Finset.Icc R₁ R₂, |W_cond r| *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                  ‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ *
                    ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖)) =
              fun τ => ∑ r ∈ Finset.Icc R₁ R₂, |W_cond r| *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                  ‖K_hat τ‖ * (‖∑ m ∈ Finset.Ico U (U + U), a τ m * ψ (m : ZMod r)‖ *
                    ‖∑ k ∈ Finset.Ico 0 V, b τ k * ψ (k : ZMod r)‖) := by
            funext τ; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← mul_assoc, mul_comm ‖K_hat τ‖, mul_assoc, Finset.mul_sum]
          rw [heq]
          exact finset_sum_integrable _ _ fun r _ =>
            (finset_sum_integrable _ _ fun ψ _ => hint_rψ r ψ).const_mul _
        exact integral_mono hint_lhs (hK_int.norm.mul_const B_band) fun τ =>
          mul_le_mul_of_nonneg_left (hB_tau τ) (norm_nonneg _)
    _ = ((1 / (2 * Real.pi)) * ∫ τ : ℝ, ‖K_hat τ‖) * B_band := by
        rw [integral_mul_const]; ring
    _ ≤ (4200 * Real.log (N : ℝ) + 18000) * B_band :=
        mul_le_mul_of_nonneg_right hK_l1 (by dsimp only [B_band]; positivity)
    _ = _ := by dsimp only [B_band]; ring

private lemma nat_le_three_halves_log_pow_two (k : ℕ) :
    (k : ℝ) ≤ (3 / 2 : ℝ) * Real.log ((2 : ℝ) ^ k) := by
  rw [Real.log_pow]
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have hlt : Real.exp 2 < (8 : ℝ) := by
      have he := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith [Real.exp_pos 1]
    have hlog := Real.log_lt_log (Real.exp_pos 2) hlt
    rw [Real.log_exp, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

open Classical in
/-- Complete high-conductor (`R₀ < r ≤ D_B`) unordered bilinear dispersion bound over all
`L ∈ Dset ⊆ D_xi (bSievePrimes N y) D_B`. -/
theorem sum_abs_bUnordHighRem_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {N z y D_B R₀ : ℕ} (hEven : Even N) (hN : 1 ≤ N) (hz : 1 ≤ z)
    (hy : 10 ^ 20 ≤ y) (hzy : z ≤ y) (hDB : 1 ≤ D_B) (hR₀ : 1 ≤ R₀)
    (hzyN : z * y * y ≤ N)
    {S1 : ℝ} (hS1_nn : 0 ≤ S1)
    (hS1 : ∑ p₁ ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) ≤ S1)
    (Dset : Finset ℕ) (hDset : Dset ⊆ BuchstabSwitching.D_xi (bSievePrimes N y) D_B) :
    ∑ L ∈ Dset, ‖bUnordHighRem (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N)
          N z y R₀ L‖ ≤
      (4200 * Real.log (N : ℝ) + 18000) *
        (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1)) *
        ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
        (4 * Real.sqrt S1 * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
        (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
          6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) +
          8 * (D_B : ℝ)) := by
  set W := External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hlogDB_nn : 0 ≤ Real.log (D_B : ℝ) := Real.log_nonneg (by exact_mod_cast hDB)
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < y))
  have hH_nn : 0 ≤ BuchstabSwitching.H_tilde := BuchstabSwitching.H_tilde_nonneg
  have hN_zyy_ge1 : (1 : ℝ) ≤ (N : ℝ) / ((z * y * y : ℕ) : ℝ) := by
    rw [one_le_div (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hz (by lia : 0 < y)) (by lia : 0 < y))]
    exact_mod_cast hzyN
  have hlog_zyy_nn : 0 ≤ Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) := Real.log_nonneg hN_zyy_ge1
  -- Case 1: D_B ≤ R₀ => no divisors r > R₀ exist
  by_cases hDB_le : D_B ≤ R₀
  · have hzero : ∑ L ∈ Dset, ‖bUnordHighRem W N z y R₀ L‖ = 0 := by
      refine Finset.sum_eq_zero fun L hL => ?_
      have hL_le := ((BuchstabSwitching.mem_D_xi_iff _ _ _).mp (hDset hL)).2
      have hL_pos := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime (hDset hL)
      have hemp : L.divisors.filter (fun r => R₀ < r) = ∅ := by
        ext r; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hrL, _⟩, hrR⟩
        have := Nat.le_of_dvd hL_pos hrL; lia
      simp [bUnordHighRem, hemp]
    rw [hzero]; positivity
  push Not at hDB_le
  -- Step 1: Swap L ∈ Dset and r ∈ Icc (R₀ + 1) D_B, defining W_cond r = ∑_{L ∈ Dset, r ∣ L} 1 / φ(L)
  let W_cond : ℕ → ℝ := fun r =>
    ∑ L ∈ Dset.filter (r ∣ ·), (1 : ℝ) / (Nat.totient L : ℝ)
  set K_W : ℝ := BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1)
  have hKW_nn : 0 ≤ K_W := by dsimp only [K_W]; positivity
  have hodd_sqf_D : ∀ L ∈ Dset, Odd L ∧ Squarefree L ∧ 1 ≤ L ∧ L ≤ D_B := by
    intro L hL
    have hL_mem := hDset hL
    have hpos := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime hL_mem
    have hsqf := BuchstabSwitching.squarefree_of_mem_D_xi bSievePrimes_prime hL_mem
    have hle := ((BuchstabSwitching.mem_D_xi_iff _ _ _).mp hL_mem).2
    have hodd : Odd L := by
      refine Nat.odd_iff.mpr ?_
      by_contra hne
      have h2L : 2 ∣ L := Nat.dvd_of_mod_eq_zero (by lia)
      have h2mem := BuchstabSwitching.primeFactors_subset_of_mem_D_xi bSievePrimes_prime hL_mem
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2L, hpos.ne'⟩)
      have h2gt := bSievePrimes_gt_two hEven 2 h2mem
      lia
    exact ⟨hodd, hsqf, hpos, hle⟩
  have hKW : ∀ r ∈ Finset.Icc 1 D_B, (Nat.totient r : ℝ) * |W_cond r| ≤ K_W := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hW_nn : 0 ≤ W_cond r := Finset.sum_nonneg fun _ _ => by positivity
    rw [abs_of_nonneg hW_nn]
    dsimp only [W_cond]
    rw [Finset.mul_sum]
    have hrew : ∑ L ∈ Dset.filter (r ∣ ·), (Nat.totient r : ℝ) * ((1 : ℝ) / (Nat.totient L : ℝ)) =
        ∑ m ∈ (Dset.filter (r ∣ ·)).image (fun L => L / r), (1 : ℝ) / (Nat.totient m : ℝ) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun L hL => ?_
        rcases Finset.mem_filter.mp hL with ⟨hLD, hrL⟩
        have hL_sqf := (hodd_sqf_D L hLD).2.1
        have hcop : Nat.Coprime r (L / r) := by
          refine Nat.coprime_iff_gcd_eq_one.mpr ?_
          by_contra hne
          obtain ⟨p, hp_pr, hp_g⟩ := Nat.exists_prime_and_dvd hne
          have hsq : p * p ∣ L := by
            rw [← Nat.mul_div_cancel' hrL]
            exact mul_dvd_mul (hp_g.trans (Nat.gcd_dvd_left _ _)) (hp_g.trans (Nat.gcd_dvd_right _ _))
          exact hp_pr.ne_one (Nat.isUnit_iff.mp (hL_sqf p hsq))
        have hphi : Nat.totient L = Nat.totient r * Nat.totient (L / r) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hrL]
          exact Nat.totient_mul hcop
        have hphir_ne : (Nat.totient r : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by lia)).ne'
        rw [hphi, Nat.cast_mul]; field_simp [hphir_ne]
      · intro a ha b hb heq
        dsimp only at heq
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, heq]
    have hsub : (Dset.filter (r ∣ ·)).image (fun L => L / r) ⊆
        (Finset.Icc 1 D_B).filter (fun m => Odd m ∧ Squarefree m) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨L, hL, rfl⟩
      rcases Finset.mem_filter.mp hL with ⟨hLD, hrL⟩
      rcases hodd_sqf_D L hLD with ⟨ho, hs, h1, hle⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hrL) (by lia),
        (Nat.div_le_self L r).trans hle⟩,
        ho.of_dvd_nat (Nat.div_dvd_of_dvd hrL), hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hrL)⟩
    rw [hrew]
    have h1 := sum_odd_sqf_pow_omega_div_totient_le 1 (X := (D_B : ℝ)) (by exact_mod_cast hDB)
    simp only [Nat.floor_natCast, Nat.cast_one, one_pow, pow_one, Nat.factorial_one, div_one] at h1
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans h1
  have hswap_Lr :
      ∑ L ∈ Dset, ‖bUnordHighRem W N z y R₀ L‖ ≤
        ∑ r ∈ Finset.Icc (R₀ + 1) D_B, |W_cond r| *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖bUnordCharSum W N z y r ψ‖ := by
    have hper_L : ∀ L ∈ Dset, ‖bUnordHighRem W N z y R₀ L‖ ≤
        ∑ r ∈ Finset.Icc (R₀ + 1) D_B,
          if r ∣ L then
            ((1 : ℝ) / (Nat.totient L : ℝ)) *
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                ‖bUnordCharSum W N z y r ψ‖
          else 0 := by
      intro L hL
      unfold bUnordHighRem
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      have hsub_r : L.divisors.filter (fun r => R₀ < r) = (Finset.Icc (R₀ + 1) D_B).filter (· ∣ L) := by
        ext r; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
        have hL_pos := (hodd_sqf_D L hL).2.2.1
        have hL_le := (hodd_sqf_D L hL).2.2.2
        constructor
        · rintro ⟨⟨hrL, _⟩, hrR⟩
          exact ⟨⟨by lia, (Nat.le_of_dvd hL_pos hrL).trans hL_le⟩, hrL⟩
        · rintro ⟨⟨hrR, _⟩, hrL⟩
          exact ⟨⟨hrL, by lia⟩, by lia⟩
      rw [← Finset.sum_filter, ← hsub_r, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ => ?_)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (ψ.norm_le_one _) (norm_nonneg _)).trans (by rw [one_mul])
    calc ∑ L ∈ Dset, ‖bUnordHighRem W N z y R₀ L‖
        ≤ ∑ L ∈ Dset, ∑ r ∈ Finset.Icc (R₀ + 1) D_B,
            if r ∣ L then
              ((1 : ℝ) / (Nat.totient L : ℝ)) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
                  ‖bUnordCharSum W N z y r ψ‖
            else 0 := Finset.sum_le_sum hper_L
      _ = ∑ r ∈ Finset.Icc (R₀ + 1) D_B, |W_cond r| *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ‖bUnordCharSum W N z y r ψ‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_filter, ← Finset.sum_mul,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  -- Step 2: Split r ∈ Icc (R₀ + 1) D_B into dyadic conductor bands and bUnordCharSum into U-shells
  set J : ℕ := Nat.clog 2 (N / (z * y * y) + 1)
  set B_cnt : ℕ := Nat.clog 2 (D_B / (R₀ + 1) + 1)
  have hJ_pos : 1 ≤ J := by
    have hq : 1 ≤ N / (z * y * y) := Nat.div_pos hzyN (Nat.mul_pos (Nat.mul_pos hz (by lia : 0 < y)) (by lia : 0 < y))
    have h1 : 1 < N / (z * y * y) + 1 := by lia
    exact Nat.clog_pos (by norm_num) h1
  have hB_pos : 1 ≤ B_cnt := by
    have hq : 1 ≤ D_B / (R₀ + 1) := Nat.div_pos (by lia) (by lia)
    exact Nat.clog_pos (by norm_num) (by lia)
  have h2J_pred : 2 ^ (J - 1) ≤ N / (z * y * y) := by
    by_contra hgt
    push Not at hgt
    have hle : N / (z * y * y) + 1 ≤ 2 ^ (J - 1) := hgt
    have hclog : J ≤ J - 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
    lia
  have h2B_pred : 2 ^ (B_cnt - 1) ≤ D_B / (R₀ + 1) := by
    by_contra hgt
    push Not at hgt
    have hle : D_B / (R₀ + 1) + 1 ≤ 2 ^ (B_cnt - 1) := hgt
    have hclog : B_cnt ≤ B_cnt - 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
    lia
  have hJ_le : (J : ℝ) ≤ (3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1 := by
    have h1 := nat_le_three_halves_log_pow_two (J - 1)
    have h2 : ((2 : ℝ) ^ (J - 1)) ≤ (N : ℝ) / ((z * y * y : ℕ) : ℝ) := by
      calc ((2 : ℝ) ^ (J - 1)) = ((2 ^ (J - 1) : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((N / (z * y * y) : ℕ) : ℝ) := by exact_mod_cast h2J_pred
        _ ≤ (N : ℝ) / ((z * y * y : ℕ) : ℝ) := Nat.cast_div_le
    have hlog := Real.log_le_log (by positivity) h2
    have hJeq : (J : ℝ) = ((J - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hJ_pos, Nat.cast_one]; ring
    linarith
  have hB_le : (B_cnt : ℝ) ≤ (3 / 2 : ℝ) * Real.log (D_B : ℝ) + 1 := by
    have h1 := nat_le_three_halves_log_pow_two (B_cnt - 1)
    have h2 : ((2 : ℝ) ^ (B_cnt - 1)) ≤ (D_B : ℝ) := by
      calc ((2 : ℝ) ^ (B_cnt - 1)) = ((2 ^ (B_cnt - 1) : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((D_B / (R₀ + 1) : ℕ) : ℝ) := by exact_mod_cast h2B_pred
        _ ≤ (D_B : ℝ) := by exact_mod_cast Nat.div_le_self D_B (R₀ + 1)
    have hlog := Real.log_le_log (by positivity) h2
    have hBeq : (B_cnt : ℝ) = ((B_cnt - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hB_pos, Nat.cast_one]; ring
    linarith
  let R1 : ℕ → ℕ := fun b => (R₀ + 1) * 2 ^ b
  let R2 : ℕ → ℕ := fun b => min D_B (2 * R1 b - 1)
  -- Dyadic band covering of Icc (R₀ + 1) D_B
  have hband_cov : ∀ f : ℕ → ℝ, (∀ r, 0 ≤ f r) →
      ∑ r ∈ Finset.Icc (R₀ + 1) D_B, f r ≤
        ∑ b ∈ Finset.range B_cnt, ∑ r ∈ Finset.Icc (R1 b) (R2 b), f r := by
    intro f hf
    have hsub : Finset.Icc (R₀ + 1) D_B ⊆ (Finset.range B_cnt).biUnion (fun b => Finset.Icc (R1 b) (R2 b)) := by
      intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr_lo, hr_hi⟩
      set b : ℕ := Nat.log 2 (r / (R₀ + 1))
      have hq_pos : 1 ≤ r / (R₀ + 1) := Nat.div_pos hr_lo (by lia)
      have hb_le : 2 ^ b ≤ r / (R₀ + 1) := Nat.pow_log_le_self 2 (by lia)
      have hb_lt : r / (R₀ + 1) < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hb_mem : b < B_cnt := by
        have hlt2 : 2 ^ b < 2 ^ B_cnt := by
          have h1 : r / (R₀ + 1) ≤ D_B / (R₀ + 1) := Nat.div_le_div_right hr_hi
          have h2 : D_B / (R₀ + 1) + 1 ≤ 2 ^ B_cnt := Nat.le_pow_clog (by norm_num) _
          lia
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
      refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_range.mpr hb_mem, Finset.mem_Icc.mpr ⟨?_, le_min hr_hi ?_⟩⟩
      · calc R1 b = (R₀ + 1) * 2 ^ b := rfl
          _ ≤ (R₀ + 1) * (r / (R₀ + 1)) := Nat.mul_le_mul_left _ hb_le
          _ ≤ r := Nat.mul_div_le r (R₀ + 1)
      · have h1 : r < (R₀ + 1) * (r / (R₀ + 1) + 1) := Nat.lt_mul_div_succ r (by lia)
        have h2 : r / (R₀ + 1) + 1 ≤ 2 ^ (b + 1) := hb_lt
        have h3 : (R₀ + 1) * 2 ^ (b + 1) = 2 * R1 b := by dsimp only [R1]; ring
        have h4 : r < 2 * R1 b := lt_of_lt_of_le h1 ((Nat.mul_le_mul_left _ h2).trans_eq h3)
        exact Nat.le_sub_one_of_lt h4
    have hbiUnion_le : ∀ s : Finset ℕ,
        ∑ r ∈ s.biUnion (fun b => Finset.Icc (R1 b) (R2 b)), f r ≤
          ∑ b ∈ s, ∑ r ∈ Finset.Icc (R1 b) (R2 b), f r := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert has]
        have hun : ∑ r ∈ Finset.Icc (R1 a) (R2 a) ∪ s.biUnion (fun b => Finset.Icc (R1 b) (R2 b)), f r ≤
            (∑ r ∈ Finset.Icc (R1 a) (R2 a), f r) +
              ∑ r ∈ s.biUnion (fun b => Finset.Icc (R1 b) (R2 b)), f r := by
          have h := Finset.sum_union_inter (s₁ := Finset.Icc (R1 a) (R2 a))
            (s₂ := s.biUnion (fun b => Finset.Icc (R1 b) (R2 b))) (f := f)
          have hnn : 0 ≤ ∑ r ∈ Finset.Icc (R1 a) (R2 a) ∩
              s.biUnion (fun b => Finset.Icc (R1 b) (R2 b)), f r :=
            Finset.sum_nonneg fun r _ => hf r
          linarith
        exact hun.trans (add_le_add le_rfl ih)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hf r).trans
      (hbiUnion_le (Finset.range B_cnt))
  -- Per-(b, j) bound from sum_band_bUnordShell_le
  have hper_bj : ∀ b ∈ Finset.range B_cnt, ∀ j ∈ Finset.range J,
      ∑ r ∈ Finset.Icc (R1 b) (R2 b), |W_cond r| *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖bUnordShellCharSum N z y (y * 2 ^ j) (N / (y * 2 ^ j) + 1) r ψ‖ ≤
        (4200 * Real.log (N : ℝ) + 18000) * K_W *
          (4 * Real.sqrt S1 * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
          (Real.sqrt (2 * (N : ℝ)) / (R1 b : ℝ) + 6 * Real.sqrt ((N : ℝ) / (y : ℝ)) + 4 * (R1 b : ℝ)) := by
    intro b hb j hj
    set U := y * 2 ^ j
    set V := N / U + 1
    have hUy : y ≤ U := Nat.le_mul_of_pos_right y (by positivity)
    have hR1_pos : 1 ≤ R1 b := by dsimp only [R1]; exact Nat.mul_pos (by lia) (by positivity)
    have hKW_b : ∀ r ∈ Finset.Icc (R1 b) (R2 b), (Nat.totient r : ℝ) * |W_cond r| ≤ K_W := fun r hr => by
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
      exact hKW r (Finset.mem_Icc.mpr ⟨hR1_pos.trans hr1, hr2.trans (min_le_left _ _)⟩)
    have hsb := sum_band_bUnordShell_le (V := V) hGRH hN hz hy hzy hUy hR1_pos hS1_nn hS1 W_cond K_W hKW_nn hKW_b
    have h2j_le : 2 ^ j ≤ N / (z * y * y) :=
      (Nat.pow_le_pow_right (by norm_num) (by have := Finset.mem_range.mp hj; lia)).trans h2J_pred
    have hU_le : (U : ℝ) ≤ (N : ℝ) / (y : ℝ) := by
      have hU_nat : U * y ≤ N := by
        have h1 : z * (U * y) = z * y * y * 2 ^ j := by dsimp only [U]; ring
        have h2 : z * y * y * 2 ^ j ≤ z * y * y * (N / (z * y * y)) := Nat.mul_le_mul_left _ h2j_le
        have h3 : z * y * y * (N / (z * y * y)) ≤ N := Nat.mul_div_le N (z * y * y)
        have h4 : 1 * (U * y) ≤ z * (U * y) := Nat.mul_le_mul_right _ hz
        lia
      rw [le_div_iff₀ (by exact_mod_cast (by lia : 0 < y))]
      exact_mod_cast hU_nat
    have hU_le_N : U ≤ N := by
      have : U * 1 ≤ U * y := Nat.mul_le_mul_left U (by lia)
      have hU_nat : (U : ℝ) * (y : ℝ) ≤ (N : ℝ) := (le_div_iff₀ (by exact_mod_cast (by lia : 0 < y))).mp hU_le
      have hU_nat' : U * y ≤ N := by exact_mod_cast hU_nat
      lia
    have hq_ge1 : 1 ≤ N / U := Nat.div_pos hU_le_N (by dsimp only [U]; exact Nat.mul_pos (by lia) (by positivity))
    have hV_le_2NU : (V : ℝ) ≤ 2 * (N : ℝ) / (U : ℝ) := by
      have h1 : ((N / U : ℕ) : ℝ) ≤ (N : ℝ) / (U : ℝ) := Nat.cast_div_le
      have h2 : (1 : ℝ) ≤ ((N / U : ℕ) : ℝ) := by exact_mod_cast hq_ge1
      have h3 : (N : ℝ) / (U : ℝ) + (N : ℝ) / (U : ℝ) = 2 * (N : ℝ) / (U : ℝ) := by ring
      dsimp only [V]; push_cast; linarith
    have hUV_le : (U : ℝ) * (V : ℝ) ≤ 2 * (N : ℝ) := by
      have hU_posR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by lia : 0 < U)
      calc (U : ℝ) * (V : ℝ) ≤ (U : ℝ) * (2 * (N : ℝ) / (U : ℝ)) :=
            mul_le_mul_of_nonneg_left hV_le_2NU hU_posR.le
        _ = 2 * (N : ℝ) := by field_simp [hU_posR.ne']
    have hV_le_2Ny : (V : ℝ) ≤ 2 * (N : ℝ) / (y : ℝ) :=
      hV_le_2NU.trans (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by lia : 0 < y))
        (by exact_mod_cast hUy))
    have hR2_le : (R2 b : ℝ) ≤ 2 * (R1 b : ℝ) := by
      have h1 : R2 b ≤ 2 * R1 b := (min_le_right _ _).trans (Nat.sub_le _ _)
      exact_mod_cast h1
    have hprod_R : (1 / (R1 b : ℝ)) * (Real.sqrt (U : ℝ) + (R2 b : ℝ)) * (Real.sqrt (V : ℝ) + (R2 b : ℝ)) ≤
        Real.sqrt (2 * (N : ℝ)) / (R1 b : ℝ) + 6 * Real.sqrt ((N : ℝ) / (y : ℝ)) + 4 * (R1 b : ℝ) := by
      have hR1_posR : (0 : ℝ) < (R1 b : ℝ) := by exact_mod_cast (by lia : 0 < R1 b)
      have h1 : (Real.sqrt (U : ℝ) + (R2 b : ℝ)) * (Real.sqrt (V : ℝ) + (R2 b : ℝ)) ≤
          (Real.sqrt (U : ℝ) + 2 * (R1 b : ℝ)) * (Real.sqrt (V : ℝ) + 2 * (R1 b : ℝ)) :=
        mul_le_mul (add_le_add le_rfl hR2_le) (add_le_add le_rfl hR2_le) (by positivity) (by positivity)
      have hsq_uv : Real.sqrt (U : ℝ) * Real.sqrt (V : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg U)]; exact Real.sqrt_le_sqrt hUV_le
      have hsq_u : Real.sqrt (U : ℝ) ≤ Real.sqrt ((N : ℝ) / (y : ℝ)) := Real.sqrt_le_sqrt hU_le
      have hsq_v : Real.sqrt (V : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) / (y : ℝ)) := by
        calc Real.sqrt (V : ℝ) ≤ Real.sqrt (2 * ((N : ℝ) / (y : ℝ))) :=
              Real.sqrt_le_sqrt (by linarith [show 2 * ((N : ℝ) / (y : ℝ)) = 2 * (N : ℝ) / (y : ℝ) by ring])
          _ = Real.sqrt 2 * Real.sqrt ((N : ℝ) / (y : ℝ)) := Real.sqrt_mul (by norm_num) _
          _ ≤ 2 * Real.sqrt ((N : ℝ) / (y : ℝ)) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
      calc (1 / (R1 b : ℝ)) * (Real.sqrt (U : ℝ) + (R2 b : ℝ)) * (Real.sqrt (V : ℝ) + (R2 b : ℝ))
          ≤ (1 / (R1 b : ℝ)) * ((Real.sqrt (U : ℝ) + 2 * (R1 b : ℝ)) * (Real.sqrt (V : ℝ) + 2 * (R1 b : ℝ))) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (Real.sqrt (U : ℝ) * Real.sqrt (V : ℝ)) / (R1 b : ℝ) +
              2 * (Real.sqrt (U : ℝ) + Real.sqrt (V : ℝ)) + 4 * (R1 b : ℝ) := by
            field_simp [hR1_posR.ne']; ring
        _ ≤ Real.sqrt (2 * (N : ℝ)) / (R1 b : ℝ) + 6 * Real.sqrt ((N : ℝ) / (y : ℝ)) + 4 * (R1 b : ℝ) := by
            have hd := div_le_div_of_nonneg_right hsq_uv hR1_posR.le
            linarith
    have hsqrt_uv_le : Real.sqrt ((U : ℝ) * (V : ℝ)) ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_le_sqrt hUV_le
    refine hsb.trans ?_
    calc (4200 * Real.log (N : ℝ) + 18000) * (K_W / (R1 b : ℝ)) *
            (Real.sqrt (U : ℝ) + (R2 b : ℝ)) * (Real.sqrt (V : ℝ) + (R2 b : ℝ)) *
            (4 * Real.sqrt S1 * Real.sqrt ((U : ℝ) * (V : ℝ)) / Real.log (y : ℝ))
        = (4200 * Real.log (N : ℝ) + 18000) * K_W *
            (4 * Real.sqrt S1 * Real.sqrt ((U : ℝ) * (V : ℝ)) / Real.log (y : ℝ)) *
            ((1 / (R1 b : ℝ)) * (Real.sqrt (U : ℝ) + (R2 b : ℝ)) * (Real.sqrt (V : ℝ) + (R2 b : ℝ))) := by ring
      _ ≤ (4200 * Real.log (N : ℝ) + 18000) * K_W *
            (4 * Real.sqrt S1 * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
            (Real.sqrt (2 * (N : ℝ)) / (R1 b : ℝ) + 6 * Real.sqrt ((N : ℝ) / (y : ℝ)) + 4 * (R1 b : ℝ)) := by
          refine mul_le_mul ?_ hprod_R (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_uv_le (by positivity)) hlogy_pos.le
  -- Step 3: Geometric sums over b ∈ Finset.range B_cnt
  have hsum_inv_R1 : ∑ b ∈ Finset.range B_cnt, (1 : ℝ) / (R1 b : ℝ) ≤ 2 / (R₀ : ℝ) := by
    have hgeom : ∑ b ∈ Finset.range B_cnt, (1 / 2 : ℝ) ^ b ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hrew_g : ((1 / 2 : ℝ) ^ B_cnt - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ B_cnt := by ring
      rw [hrew_g]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ B_cnt := by positivity
      linarith
    have hrew : ∑ b ∈ Finset.range B_cnt, (1 : ℝ) / (R1 b : ℝ) =
        (1 / ((R₀ + 1 : ℕ) : ℝ)) * ∑ b ∈ Finset.range B_cnt, (1 / 2 : ℝ) ^ b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [R1]; push_cast; rw [one_div_pow]
      have hne1 : (R₀ : ℝ) + 1 ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ b ≠ 0 := by positivity
      field_simp [hne1, hne2]
    rw [hrew]
    calc (1 / ((R₀ + 1 : ℕ) : ℝ)) * ∑ b ∈ Finset.range B_cnt, (1 / 2 : ℝ) ^ b
        ≤ (1 / ((R₀ + 1 : ℕ) : ℝ)) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 / ((R₀ + 1 : ℕ) : ℝ) := by ring
      _ ≤ 2 / (R₀ : ℝ) := div_le_div_of_nonneg_left (by norm_num)
            (by exact_mod_cast (by lia : 0 < R₀)) (by exact_mod_cast Nat.le_succ R₀)
  have hsum_R1 : ∑ b ∈ Finset.range B_cnt, (R1 b : ℝ) ≤ 2 * (D_B : ℝ) := by
    have hgeom : ∑ b ∈ Finset.range B_cnt, (2 : ℝ) ^ b ≤ 2 * (2 : ℝ) ^ (B_cnt - 1) := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      have h2B : (2 : ℝ) ^ B_cnt = 2 * (2 : ℝ) ^ (B_cnt - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hB_pos, pow_succ']
      linarith
    have hrew : ∑ b ∈ Finset.range B_cnt, (R1 b : ℝ) =
        ((R₀ + 1 : ℕ) : ℝ) * ∑ b ∈ Finset.range B_cnt, (2 : ℝ) ^ b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [R1]; push_cast; rfl
    rw [hrew]
    calc ((R₀ + 1 : ℕ) : ℝ) * ∑ b ∈ Finset.range B_cnt, (2 : ℝ) ^ b
        ≤ ((R₀ + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (B_cnt - 1)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * (((R₀ + 1) * 2 ^ (B_cnt - 1) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 2 * (D_B : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact_mod_cast (Nat.mul_le_mul_left (R₀ + 1) h2B_pred).trans (Nat.mul_div_le D_B (R₀ + 1))
  -- Step 4: Assemble all sums over L, r, b, j
  have hshell_split : ∀ r ∈ Finset.Icc (R₀ + 1) D_B,
      |W_cond r| * ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖bUnordCharSum W N z y r ψ‖ ≤
        ∑ j ∈ Finset.range J, |W_cond r| *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖bUnordShellCharSum N z y (y * 2 ^ j) (N / (y * 2 ^ j) + 1) r ψ‖ := by
    intro r _
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ _ => ?_) (abs_nonneg _)
    rw [bUnordCharSum_eq_sum_shells hz (by lia : 1 ≤ y) ψ]
    exact norm_sum_le _ _
  calc ∑ L ∈ Dset, ‖bUnordHighRem W N z y R₀ L‖
      ≤ ∑ r ∈ Finset.Icc (R₀ + 1) D_B, |W_cond r| *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖bUnordCharSum W N z y r ψ‖ := hswap_Lr
    _ ≤ ∑ r ∈ Finset.Icc (R₀ + 1) D_B,
          ∑ j ∈ Finset.range J, |W_cond r| *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ‖bUnordShellCharSum N z y (y * 2 ^ j) (N / (y * 2 ^ j) + 1) r ψ‖ :=
        Finset.sum_le_sum hshell_split
    _ ≤ ∑ b ∈ Finset.range B_cnt, ∑ r ∈ Finset.Icc (R1 b) (R2 b),
          ∑ j ∈ Finset.range J, |W_cond r| *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ‖bUnordShellCharSum N z y (y * 2 ^ j) (N / (y * 2 ^ j) + 1) r ψ‖ :=
        hband_cov _ fun _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ = ∑ b ∈ Finset.range B_cnt, ∑ j ∈ Finset.range J,
          ∑ r ∈ Finset.Icc (R1 b) (R2 b), |W_cond r| *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ‖bUnordShellCharSum N z y (y * 2 ^ j) (N / (y * 2 ^ j) + 1) r ψ‖ := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ b ∈ Finset.range B_cnt, ∑ _j ∈ Finset.range J,
          (4200 * Real.log (N : ℝ) + 18000) * K_W *
            (4 * Real.sqrt S1 * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
            (Real.sqrt (2 * (N : ℝ)) / (R1 b : ℝ) + 6 * Real.sqrt ((N : ℝ) / (y : ℝ)) + 4 * (R1 b : ℝ)) :=
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun j hj => hper_bj b hb j hj
    _ = (4200 * Real.log (N : ℝ) + 18000) * K_W * (J : ℝ) *
          (4 * Real.sqrt S1 * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
          (Real.sqrt (2 * (N : ℝ)) * (∑ b ∈ Finset.range B_cnt, (1 : ℝ) / (R1 b : ℝ)) +
            6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * (B_cnt : ℝ) +
            4 * (∑ b ∈ Finset.range B_cnt, (R1 b : ℝ))) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hsum_b :
            ∑ b ∈ Finset.range B_cnt,
              (Real.sqrt (2 * (N : ℝ)) / (R1 b : ℝ) + 6 * Real.sqrt ((N : ℝ) / (y : ℝ)) + 4 * (R1 b : ℝ)) =
            Real.sqrt (2 * (N : ℝ)) * (∑ b ∈ Finset.range B_cnt, (1 : ℝ) / (R1 b : ℝ)) +
              6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * (B_cnt : ℝ) +
              4 * (∑ b ∈ Finset.range B_cnt, (R1 b : ℝ)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
          congr 1; congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          · ring
        rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_b]; ring
    _ ≤ (4200 * Real.log (N : ℝ) + 18000) * K_W *
          ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
          (4 * Real.sqrt S1 * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
          (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
            6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) +
            8 * (D_B : ℝ)) := by
        have hpart_b :
            Real.sqrt (2 * (N : ℝ)) * (∑ b ∈ Finset.range B_cnt, (1 : ℝ) / (R1 b : ℝ)) +
              6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * (B_cnt : ℝ) +
              4 * (∑ b ∈ Finset.range B_cnt, (R1 b : ℝ)) ≤
            2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
              6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) +
              8 * (D_B : ℝ) := by
          have ha : Real.sqrt (2 * (N : ℝ)) * (∑ b ∈ Finset.range B_cnt, (1 : ℝ) / (R1 b : ℝ)) ≤
              2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) :=
            (mul_le_mul_of_nonneg_left hsum_inv_R1 (Real.sqrt_nonneg _)).trans_eq (by ring)
          have hb := mul_le_mul_of_nonneg_left hB_le (by positivity : 0 ≤ 6 * Real.sqrt ((N : ℝ) / (y : ℝ)))
          have hc : 4 * (∑ b ∈ Finset.range B_cnt, (R1 b : ℝ)) ≤ 8 * (D_B : ℝ) :=
            (mul_le_mul_of_nonneg_left hsum_R1 (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
          linarith
        have hpart_J :
            (4200 * Real.log (N : ℝ) + 18000) * K_W * (J : ℝ) *
              (4 * Real.sqrt S1 * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) ≤
            (4200 * Real.log (N : ℝ) + 18000) * K_W *
              ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
              (4 * Real.sqrt S1 * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hJ_le (by positivity)) (by positivity)
        exact mul_le_mul hpart_J hpart_b (by positivity) (by positivity)

open Classical in
/-- Combined high-conductor bound `∑ L ∈ Dset, ‖bSetHighRem W N z y R₀ L‖` via
`2 * bSetHighRem = bUnordHighRem + bDiagHighRem`. -/
theorem sum_abs_bSetHighRem_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {N z y D_B R₀ : ℕ} (hEven : Even N) (hN : 1 ≤ N) (hz : 2 ≤ z)
    (hy : 10 ^ 20 ≤ y) (hzy : z ≤ y) (hDB : 1 ≤ D_B) (hR₀ : 1 ≤ R₀)
    (hzyN : z * y * y ≤ N)
    {S1 : ℝ} (hS1_nn : 0 ≤ S1)
    (hS1 : ∑ p₁ ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) ≤ S1)
    (Dset : Finset ℕ) (hDset : Dset ⊆ BuchstabSwitching.D_xi (bSievePrimes N y) D_B) :
    ∑ L ∈ Dset, ‖bSetHighRem (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N)
          N z y R₀ L‖ ≤
      (1 / 2 : ℝ) *
        ((4200 * Real.log (N : ℝ) + 18000) *
          (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1)) *
          ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
          (4 * Real.sqrt S1 * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
          (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
            6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) +
            8 * (D_B : ℝ)) +
        (47 / 10 : ℝ) * Real.log (N : ℝ) *
          (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) +
            Real.sqrt ((N : ℝ) / (z : ℝ)) * (D_B : ℝ) / ((z : ℝ) - 1) +
            2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
              (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1)) * (1 + (R₀ : ℝ)))) := by
  set W := External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hW_ub : ∀ n < N, 0 ≤ W n ∧ W n ≤ (47 / 10 : ℝ) * Real.log (N : ℝ) := fun n hn => by
    unfold W External.smoothedPrimeWeight
    have hK_nn := SmoothExplicitFormula.bochnerKernel_nonneg ((n : ℝ) / (N : ℝ))
    have hK_le := SmoothExplicitFormula.bochnerKernel_le ((n : ℝ) / (N : ℝ))
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hlogN_nn]
    · have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ n))
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by lia : 0 < n)) (by exact_mod_cast hn.le)
      exact ⟨mul_nonneg hlogn_nn hK_nn, by nlinarith⟩
  have h2_le : (2 : ℝ) * ∑ L ∈ Dset, ‖bSetHighRem W N z y R₀ L‖ ≤
      (∑ L ∈ Dset, ‖bUnordHighRem W N z y R₀ L‖) + ∑ L ∈ Dset, ‖bDiagHighRem W N z y R₀ L‖ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun L _ => ?_
    have h2 := congrArg norm (two_mul_bSetHighRem_eq W N z y R₀ L)
    rw [norm_mul, Complex.norm_ofNat] at h2
    rw [h2]; exact norm_add_le _ _
  have hu := sum_abs_bUnordHighRem_le hGRH hEven hN (by lia) hy hzy hDB hR₀ hzyN hS1_nn hS1 Dset hDset
  have hd := sum_abs_bDiagHighRem_le hEven hz hDB hR₀ hW_ub (by positivity) Dset hDset
  linarith

/-- Sharp trivial pointwise remainder bound `|weightedRemBSet W N z y d| ≤ W_max * N / φ(d)`
via `bSetDivisible ⊆ {b ∈ Ico 1 N | d ∣ b}` (ZERO `+ N^(2/3)` error and factor `1` not `2`!). -/
theorem abs_weightedRemBSet_le_div_totient {W : ℕ → ℝ} {W_max : ℝ} {N z y d : ℕ}
    (hd : 0 < d) (hW_ub : ∀ n < N, 0 ≤ W n ∧ W n ≤ W_max) (hW_max_nn : 0 ≤ W_max) :
    |BuchstabSwitchingK2.weightedRemBSet W N z y d| ≤ W_max * (N : ℝ) / (Nat.totient d : ℝ) := by
  unfold BuchstabSwitchingK2.weightedRemBSet
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hdiv_mem : ∀ b ∈ BuchstabSwitchingK2.bSetDivisible N z y d, 0 < b ∧ b < N ∧ d ∣ b := by
    intro b hb
    unfold BuchstabSwitchingK2.bSetDivisible at hb
    rcases Finset.mem_filter.mp hb with ⟨hb_set, hdb⟩
    unfold BuchstabSwitchingK2.bSet at hb_set
    rcases Finset.mem_image.mp hb_set with ⟨t, ht, rfl⟩
    have ht' := Finset.mem_filter.mp ht
    have hlt := ht'.2.2.2.2.2.2.2
    have hpos : 0 < t.1 * t.2.1 * t.2.2 :=
      Nat.mul_pos (Nat.mul_pos ht'.2.2.1.pos ht'.2.2.2.1.pos) ht'.2.2.2.2.1.pos
    exact ⟨by lia, by lia, hdb⟩
  have hset_mem : ∀ b ∈ BuchstabSwitchingK2.bSet N z y, 0 < b ∧ b < N := by
    intro b hb
    unfold BuchstabSwitchingK2.bSet at hb
    rcases Finset.mem_image.mp hb with ⟨t, ht, rfl⟩
    have ht' := Finset.mem_filter.mp ht
    have hlt := ht'.2.2.2.2.2.2.2
    have hpos : 0 < t.1 * t.2.1 * t.2.2 :=
      Nat.mul_pos (Nat.mul_pos ht'.2.2.1.pos ht'.2.2.2.1.pos) ht'.2.2.2.2.1.pos
    exact ⟨by lia, by lia⟩
  have hA_nn : 0 ≤ ∑ b ∈ BuchstabSwitchingK2.bSetDivisible N z y d, W b :=
    Finset.sum_nonneg fun b hb => (hW_ub b (hdiv_mem b hb).2.1).1
  have hB_nn : 0 ≤ (∑ b ∈ BuchstabSwitchingK2.bSet N z y, W b) / (Nat.totient d : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun b hb => (hW_ub b (hset_mem b hb).2).1) hphi_pos.le
  have hA_le : ∑ b ∈ BuchstabSwitchingK2.bSetDivisible N z y d, W b ≤
      W_max * (N : ℝ) / (Nat.totient d : ℝ) := by
    have hinj : Set.InjOn (fun b : ℕ => b / d) (BuchstabSwitchingK2.bSetDivisible N z y d : Set ℕ) := by
      intro a ha b hb heq
      dsimp only at heq
      rw [← Nat.mul_div_cancel' (hdiv_mem a ha).2.2, ← Nat.mul_div_cancel' (hdiv_mem b hb).2.2, heq]
    have himg : (BuchstabSwitchingK2.bSetDivisible N z y d).image (fun b => b / d) ⊆
        Finset.Icc 1 (N / d) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
      rcases hdiv_mem b hb with ⟨hb_pos, hbN, hdb⟩
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hb_pos hdb) hd, Nat.div_le_div_right hbN.le⟩
    have hcard : (BuchstabSwitchingK2.bSetDivisible N z y d).card ≤ N / d := by
      calc (BuchstabSwitchingK2.bSetDivisible N z y d).card
          = ((BuchstabSwitchingK2.bSetDivisible N z y d).image (fun b => b / d)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (N / d)).card := Finset.card_le_card himg
        _ = N / d := by simp
    calc ∑ b ∈ BuchstabSwitchingK2.bSetDivisible N z y d, W b
        ≤ ∑ _b ∈ BuchstabSwitchingK2.bSetDivisible N z y d, W_max :=
          Finset.sum_le_sum fun b hb => (hW_ub b (hdiv_mem b hb).2.1).2
      _ = ((BuchstabSwitchingK2.bSetDivisible N z y d).card : ℝ) * W_max := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N / d : ℕ) : ℝ) * W_max := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hW_max_nn
      _ ≤ ((N : ℝ) / (d : ℝ)) * W_max := mul_le_mul_of_nonneg_right Nat.cast_div_le hW_max_nn
      _ ≤ ((N : ℝ) / (Nat.totient d : ℝ)) * W_max :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hphi_pos (by exact_mod_cast Nat.totient_le d))
            hW_max_nn
      _ = W_max * (N : ℝ) / (Nat.totient d : ℝ) := by ring
  have hB_le : (∑ b ∈ BuchstabSwitchingK2.bSet N z y, W b) / (Nat.totient d : ℝ) ≤
      W_max * (N : ℝ) / (Nat.totient d : ℝ) := by
    have hcard : (BuchstabSwitchingK2.bSet N z y).card ≤ N := by
      have hsub : BuchstabSwitchingK2.bSet N z y ⊆ Finset.range N := fun b hb =>
        Finset.mem_range.mpr (hset_mem b hb).2
      exact (Finset.card_le_card hsub).trans (by simp)
    refine div_le_div_of_nonneg_right ?_ hphi_pos.le
    calc ∑ b ∈ BuchstabSwitchingK2.bSet N z y, W b
        ≤ ∑ _b ∈ BuchstabSwitchingK2.bSet N z y, W_max :=
          Finset.sum_le_sum fun b hb => (hW_ub b (hset_mem b hb).2).2
      _ = ((BuchstabSwitchingK2.bSet N z y).card : ℝ) * W_max := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * W_max := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hW_max_nn
      _ = W_max * (N : ℝ) := by ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open Classical in
/-- **Quadratic Bootstrap for `3^ω(L)`-Weighted Selberg `Λ²` Remainders** (ZERO Cauchy–Schwarz
applied to `L_ub` or `D_ub`!): combines `H_ub` (high conductors), `L_ub` (`3^ω`-weighted low
conductors), and `D_ub` (`3^ω`-weighted coprimality defect) into the sharp total bound
`2 * √(W_max * N * (H_tilde^9 * ((1/2) log D_B + 9)^9 / 362880) * H_ub) + 3 * L_ub + 3 * D_ub`. -/
theorem sum_three_pow_omega_mul_abs_weightedRemBSet_le
    {W : ℕ → ℝ} {W_max : ℝ} {N z y D_B R₀ : ℕ}
    (hEven : Even N) (hDB : 1 ≤ D_B) (hR₀ : 1 ≤ R₀)
    (hW_ub : ∀ n < N, 0 ≤ W n ∧ W n ≤ W_max) (hW_max_nn : 0 ≤ W_max)
    (Dset : Finset ℕ) (hDset : Dset ⊆ BuchstabSwitching.D_xi (bSievePrimes N y) D_B)
    {H_ub L_ub D_ub : ℝ}
    (hH_ub : ∑ L ∈ Dset, ‖bSetHighRem W N z y R₀ L‖ ≤ H_ub)
    (hL_ub : ∑ L ∈ Dset, (3 : ℝ) ^ L.primeFactors.card * ‖bSetLowRem W N z y R₀ L‖ ≤ L_ub)
    (hD_ub : ∑ L ∈ Dset, (3 : ℝ) ^ L.primeFactors.card * bTripleCopDefect W N z y L ≤ D_ub) :
    ∑ L ∈ Dset, (3 : ℝ) ^ L.primeFactors.card * |BuchstabSwitchingK2.weightedRemBSet W N z y L| ≤
      2 * Real.sqrt (W_max * (N : ℝ) *
            (BuchstabSwitching.H_tilde ^ 9 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 9) ^ 9 / 362880) *
            H_ub) +
        3 * L_ub + 3 * D_ub := by
  set H : ℝ := ∑ L ∈ Dset, (3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖
  set L_s : ℝ := ∑ L ∈ Dset, (3 : ℝ) ^ L.primeFactors.card * ‖bSetLowRem W N z y R₀ L‖
  set D_s : ℝ := ∑ L ∈ Dset, (3 : ℝ) ^ L.primeFactors.card * bTripleCopDefect W N z y L
  set M : ℝ := W_max * (N : ℝ) *
    (BuchstabSwitching.H_tilde ^ 9 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 9) ^ 9 / 362880)
  have hH_nn : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
  have hLs_nn : 0 ≤ L_s := Finset.sum_nonneg fun _ _ => by positivity
  have hD_pt_nn : ∀ L ∈ Dset, 0 ≤ bTripleCopDefect W N z y L := fun L _ =>
    Finset.sum_nonneg fun t ht => by
      have hbt := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
      have hpos : 0 < t.1 * t.2.1 * t.2.2 :=
        Nat.mul_pos (Nat.mul_pos hbt.2.2.1.pos hbt.2.2.2.1.pos) hbt.2.2.2.2.1.pos
      have hp1_2 : (2 : ℝ) ≤ (t.1 : ℝ) := by exact_mod_cast hbt.2.2.1.two_le
      exact div_nonneg (hW_ub _ (by lia)).1 (by linarith)
  have hDs_nn : 0 ≤ D_s := Finset.sum_nonneg fun L hL => mul_nonneg (by positivity) (hD_pt_nn L hL)
  have hH_ub_nn : 0 ≤ H_ub := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hH_ub
  -- Step 1: Bound ∑ L ∈ Dset, 9^ω(L) * |weightedRemBSet L| ≤ M
  have h9_le : ∑ L ∈ Dset, (9 : ℝ) ^ L.primeFactors.card * |BuchstabSwitchingK2.weightedRemBSet W N z y L| ≤ M := by
    have hsub : Dset ⊆ (Finset.Icc 1 D_B).filter (fun m => Odd m ∧ Squarefree m) := fun L hL => by
      have hL_mem := hDset hL
      have hpos := BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime hL_mem
      have hsqf := BuchstabSwitching.squarefree_of_mem_D_xi bSievePrimes_prime hL_mem
      have hle := ((BuchstabSwitching.mem_D_xi_iff _ _ _).mp hL_mem).2
      have hodd : Odd L := by
        refine Nat.odd_iff.mpr ?_
        by_contra hne
        have h2L : 2 ∣ L := Nat.dvd_of_mod_eq_zero (by lia)
        have h2mem := BuchstabSwitching.primeFactors_subset_of_mem_D_xi bSievePrimes_prime hL_mem
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2L, hpos.ne'⟩)
        have h2gt := bSievePrimes_gt_two hEven 2 h2mem
        lia
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hodd, hsqf⟩
    have h9 := sum_odd_sqf_pow_omega_div_totient_le 9 (X := (D_B : ℝ)) (by exact_mod_cast hDB)
    have hfac9 : (Nat.factorial 9 : ℝ) = 362880 := by norm_num [Nat.factorial]
    rw [Nat.floor_natCast, hfac9] at h9
    calc ∑ L ∈ Dset, (9 : ℝ) ^ L.primeFactors.card * |BuchstabSwitchingK2.weightedRemBSet W N z y L|
        ≤ ∑ L ∈ Dset, (9 : ℝ) ^ L.primeFactors.card * (W_max * (N : ℝ) / (Nat.totient L : ℝ)) :=
          Finset.sum_le_sum fun L hL => mul_le_mul_of_nonneg_left
            (abs_weightedRemBSet_le_div_totient
              (BuchstabSwitching.pos_of_mem_D_xi bSievePrimes_prime (hDset hL)) hW_ub hW_max_nn)
            (by positivity)
      _ = W_max * (N : ℝ) * ∑ L ∈ Dset, (9 : ℝ) ^ L.primeFactors.card / (Nat.totient L : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ W_max * (N : ℝ) *
            ∑ L ∈ (Finset.Icc 1 D_B).filter (fun m => Odd m ∧ Squarefree m),
              (9 : ℝ) ^ L.primeFactors.card / (Nat.totient L : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by positivity)
      _ ≤ M := mul_le_mul_of_nonneg_left (by simpa using h9) (by positivity)
  -- Step 2: Pointwise triangle inequality for high remainder and Cauchy–Schwarz bootstrap
  have hsqrt_add3 : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
    intro a b c ha hb hc
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsa := Real.sq_sqrt ha
    have hsb := Real.sq_sqrt hb
    have hsc := Real.sq_sqrt hc
    nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg c]
  have hH_split : H ≤
      (∑ L ∈ Dset, ((3 : ℝ) ^ L.primeFactors.card * Real.sqrt |BuchstabSwitchingK2.weightedRemBSet W N z y L|) *
          Real.sqrt ‖bSetHighRem W N z y R₀ L‖) +
      (∑ L ∈ Dset, Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetLowRem W N z y R₀ L‖) *
          Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖)) +
      (∑ L ∈ Dset, Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * bTripleCopDefect W N z y L) *
          Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖)) := by
    dsimp only [H]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun L hL => ?_
    have heq := weightedRemBSet_eq_low_add_high_sub_defect (W := W) (z := z) hR₀ (hDset hL)
    have hhi_eq : bSetHighRem W N z y R₀ L =
        (BuchstabSwitchingK2.weightedRemBSet W N z y L : ℂ) -
          bSetLowRem W N z y R₀ L + (bTripleCopDefect W N z y L : ℂ) := by
      linear_combination -heq
    have hhi_le : ‖bSetHighRem W N z y R₀ L‖ ≤
        |BuchstabSwitchingK2.weightedRemBSet W N z y L| + ‖bSetLowRem W N z y R₀ L‖ +
          bTripleCopDefect W N z y L := by
      rw [hhi_eq]
      have h1 := norm_add_le
        ((BuchstabSwitchingK2.weightedRemBSet W N z y L : ℂ) - bSetLowRem W N z y R₀ L)
        (bTripleCopDefect W N z y L : ℂ)
      have h2 := norm_sub_le (BuchstabSwitchingK2.weightedRemBSet W N z y L : ℂ) (bSetLowRem W N z y R₀ L)
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      rw [Complex.norm_real, Real.norm_of_nonneg (hD_pt_nn L hL)] at h1
      linarith
    have hsq_le := (Real.sqrt_le_sqrt hhi_le).trans
      (hsqrt_add3 (abs_nonneg _) (norm_nonneg _) (hD_pt_nn L hL))
    have hmul := mul_le_mul_of_nonneg_left hsq_le
      (by positivity : 0 ≤ (3 : ℝ) ^ L.primeFactors.card * Real.sqrt ‖bSetHighRem W N z y R₀ L‖)
    have hlhs : (3 : ℝ) ^ L.primeFactors.card * Real.sqrt ‖bSetHighRem W N z y R₀ L‖ *
        Real.sqrt ‖bSetHighRem W N z y R₀ L‖ =
        (3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖ := by
      rw [mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hrhs_eq :
        (3 : ℝ) ^ L.primeFactors.card * Real.sqrt ‖bSetHighRem W N z y R₀ L‖ *
          (Real.sqrt |BuchstabSwitchingK2.weightedRemBSet W N z y L| +
            Real.sqrt ‖bSetLowRem W N z y R₀ L‖ + Real.sqrt (bTripleCopDefect W N z y L)) =
        ((3 : ℝ) ^ L.primeFactors.card * Real.sqrt |BuchstabSwitchingK2.weightedRemBSet W N z y L|) *
            Real.sqrt ‖bSetHighRem W N z y R₀ L‖ +
          Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetLowRem W N z y R₀ L‖) *
            Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖) +
          Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * bTripleCopDefect W N z y L) *
            Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖) := by
      have h3_nn : (0 : ℝ) ≤ (3 : ℝ) ^ L.primeFactors.card := by positivity
      have h3_sq : Real.sqrt ((3 : ℝ) ^ L.primeFactors.card) * Real.sqrt ((3 : ℝ) ^ L.primeFactors.card) =
          (3 : ℝ) ^ L.primeFactors.card := Real.mul_self_sqrt h3_nn
      rw [Real.sqrt_mul h3_nn, Real.sqrt_mul h3_nn, Real.sqrt_mul h3_nn]
      calc (3 : ℝ) ^ L.primeFactors.card * Real.sqrt ‖bSetHighRem W N z y R₀ L‖ *
              (Real.sqrt |BuchstabSwitchingK2.weightedRemBSet W N z y L| +
                Real.sqrt ‖bSetLowRem W N z y R₀ L‖ + Real.sqrt (bTripleCopDefect W N z y L))
          = ((3 : ℝ) ^ L.primeFactors.card * Real.sqrt |BuchstabSwitchingK2.weightedRemBSet W N z y L|) *
              Real.sqrt ‖bSetHighRem W N z y R₀ L‖ +
            (Real.sqrt ((3 : ℝ) ^ L.primeFactors.card) * Real.sqrt ((3 : ℝ) ^ L.primeFactors.card)) *
              Real.sqrt ‖bSetLowRem W N z y R₀ L‖ * Real.sqrt ‖bSetHighRem W N z y R₀ L‖ +
            (Real.sqrt ((3 : ℝ) ^ L.primeFactors.card) * Real.sqrt ((3 : ℝ) ^ L.primeFactors.card)) *
              Real.sqrt (bTripleCopDefect W N z y L) * Real.sqrt ‖bSetHighRem W N z y R₀ L‖ := by
            rw [h3_sq]; ring
        _ = _ := by ring
    linarith
  -- Apply Cauchy–Schwarz to each of the 3 sums
  have hcs1 :
      ∑ L ∈ Dset, ((3 : ℝ) ^ L.primeFactors.card * Real.sqrt |BuchstabSwitchingK2.weightedRemBSet W N z y L|) *
          Real.sqrt ‖bSetHighRem W N z y R₀ L‖ ≤ Real.sqrt (M * H_ub) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Dset
      (fun L => (3 : ℝ) ^ L.primeFactors.card * Real.sqrt |BuchstabSwitchingK2.weightedRemBSet W N z y L|)
      (fun L => Real.sqrt ‖bSetHighRem W N z y R₀ L‖)
    have hsq1 : ∑ L ∈ Dset, ((3 : ℝ) ^ L.primeFactors.card *
          Real.sqrt |BuchstabSwitchingK2.weightedRemBSet W N z y L|) ^ 2 =
        ∑ L ∈ Dset, (9 : ℝ) ^ L.primeFactors.card * |BuchstabSwitchingK2.weightedRemBSet W N z y L| := by
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← pow_mul, mul_comm L.primeFactors.card 2, pow_mul]
      norm_num
    have hsq2 : ∑ L ∈ Dset, (Real.sqrt ‖bSetHighRem W N z y R₀ L‖) ^ 2 =
        ∑ L ∈ Dset, ‖bSetHighRem W N z y R₀ L‖ :=
      Finset.sum_congr rfl fun L _ => Real.sq_sqrt (norm_nonneg _)
    rw [hsq1, hsq2] at hcs
    have hprod : (∑ L ∈ Dset, (9 : ℝ) ^ L.primeFactors.card * |BuchstabSwitchingK2.weightedRemBSet W N z y L|) *
          (∑ L ∈ Dset, ‖bSetHighRem W N z y R₀ L‖) ≤ M * H_ub :=
      mul_le_mul h9_le hH_ub (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        ((Finset.sum_nonneg fun _ _ => by positivity).trans h9_le)
    exact (Real.le_sqrt_of_sq_le (hcs.trans hprod))
  have hcs2 :
      ∑ L ∈ Dset, Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetLowRem W N z y R₀ L‖) *
          Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖) ≤ L_s + H / 4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Dset
      (fun L => Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetLowRem W N z y R₀ L‖))
      (fun L => Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖))
    have hsq1 : ∑ L ∈ Dset, (Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetLowRem W N z y R₀ L‖)) ^ 2 = L_s :=
      Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (by positivity)
    have hsq2 : ∑ L ∈ Dset, (Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖)) ^ 2 = H :=
      Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (by positivity)
    rw [hsq1, hsq2] at hcs
    have h1 : ∑ L ∈ Dset, Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetLowRem W N z y R₀ L‖) *
          Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖) ≤
        Real.sqrt (L_s * H) := Real.le_sqrt_of_sq_le hcs
    have ham : Real.sqrt (L_s * H) ≤ L_s + H / 4 := by
      rw [Real.sqrt_mul hLs_nn]
      have : 0 ≤ (Real.sqrt L_s - Real.sqrt H / 2) ^ 2 := sq_nonneg _
      have hs1 := Real.sq_sqrt hLs_nn
      have hs2 := Real.sq_sqrt hH_nn
      nlinarith
    exact h1.trans ham
  have hcs3 :
      ∑ L ∈ Dset, Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * bTripleCopDefect W N z y L) *
          Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖) ≤ D_s + H / 4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Dset
      (fun L => Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * bTripleCopDefect W N z y L))
      (fun L => Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖))
    have hsq1 : ∑ L ∈ Dset, (Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * bTripleCopDefect W N z y L)) ^ 2 = D_s :=
      Finset.sum_congr rfl fun L hL => Real.sq_sqrt (mul_nonneg (by positivity) (hD_pt_nn L hL))
    have hsq2 : ∑ L ∈ Dset, (Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖)) ^ 2 = H :=
      Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (by positivity)
    rw [hsq1, hsq2] at hcs
    have h1 : ∑ L ∈ Dset, Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * bTripleCopDefect W N z y L) *
          Real.sqrt ((3 : ℝ) ^ L.primeFactors.card * ‖bSetHighRem W N z y R₀ L‖) ≤
        Real.sqrt (D_s * H) := Real.le_sqrt_of_sq_le hcs
    have ham : Real.sqrt (D_s * H) ≤ D_s + H / 4 := by
      rw [Real.sqrt_mul hDs_nn]
      have : 0 ≤ (Real.sqrt D_s - Real.sqrt H / 2) ^ 2 := sq_nonneg _
      have hs1 := Real.sq_sqrt hDs_nn
      have hs2 := Real.sq_sqrt hH_nn
      nlinarith
    exact h1.trans ham
  have hH_boot : H ≤ 2 * Real.sqrt (M * H_ub) + 2 * L_s + 2 * D_s := by linarith
  -- Step 3: Conclude ∑ 3^ω(L) * |weightedRemBSet L| ≤ H + L_s + D_s
  have htot_le : ∑ L ∈ Dset, (3 : ℝ) ^ L.primeFactors.card * |BuchstabSwitchingK2.weightedRemBSet W N z y L| ≤
      H + L_s + D_s := by
    dsimp only [H, L_s, D_s]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun L hL => ?_
    have heq := weightedRemBSet_eq_low_add_high_sub_defect (W := W) (z := z) hR₀ (hDset hL)
    have hrem_le : |BuchstabSwitchingK2.weightedRemBSet W N z y L| ≤
        ‖bSetHighRem W N z y R₀ L‖ + ‖bSetLowRem W N z y R₀ L‖ + bTripleCopDefect W N z y L := by
      have h1 := congrArg norm heq
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 := norm_sub_le (bSetLowRem W N z y R₀ L + bSetHighRem W N z y R₀ L)
        (bTripleCopDefect W N z y L : ℂ)
      have h3 := norm_add_le (bSetLowRem W N z y R₀ L) (bSetHighRem W N z y R₀ L)
      rw [Complex.norm_real, Real.norm_of_nonneg (hD_pt_nn L hL)] at h2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hrem_le (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ L.primeFactors.card)
    linarith
  linarith

open Classical in
/-- **Complete `3^ω(L)`-Weighted Pure-GRH Selberg `Λ²` Remainder Bound** on `sievedBSet N z y`
for arbitrary parameters `(N, z, y, D_B, R₀)` and prime-reciprocal bound `S1`. -/
theorem sum_three_pow_omega_bochner_rem_le (hGRH : CitedPremises.UpstreamGRHPremise)
    {N z y D_B R₀ : ℕ} (hEven : Even N) (hN : 10 ^ 10 ≤ N)
    (hz : 2 ≤ z) (hy : 10 ^ 21 ≤ y) (hzy : z ≤ y) (hNy : N ≤ y ^ 3) (hzyN : z * y * y ≤ N)
    (hDB : 1 ≤ D_B) (hR₀ : 1 ≤ R₀) (hR₀_le : (R₀ : ℝ) ≤ Real.sqrt (((y - 1 : ℕ) : ℝ)))
    {S1 : ℝ} (hS1_nn : 0 ≤ S1)
    (hS1 : ∑ p₁ ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) ≤ S1)
    (Dset : Finset ℕ) (hDset : Dset ⊆ BuchstabSwitching.D_xi (bSievePrimes N y) D_B) :
    ∑ L ∈ Dset, (3 : ℝ) ^ L.primeFactors.card *
        |BuchstabSwitchingK2.weightedRemBSet
          (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N) N z y L| ≤
      2 * Real.sqrt ((47 / 10 : ℝ) * Real.log (N : ℝ) * (N : ℝ) *
            (BuchstabSwitching.H_tilde ^ 9 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 9) ^ 9 / 362880) *
            ((1 / 2 : ℝ) *
              ((4200 * Real.log (N : ℝ) + 18000) *
                (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1)) *
                ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
                (4 * Real.sqrt S1 * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
                (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
                  6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (D_B : ℝ) + 1) +
                  8 * (D_B : ℝ)) +
              (47 / 10 : ℝ) * Real.log (N : ℝ) *
                (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (D_B : ℝ) + 1) + (D_B : ℝ)) +
                  Real.sqrt ((N : ℝ) / (z : ℝ)) * (D_B : ℝ) / ((z : ℝ) - 1) +
                  2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
                    (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 1)) * (1 + (R₀ : ℝ)))))) +
      3 * ((1 / 16 : ℝ) * (R₀ : ℝ) * (Real.log (R₀ : ℝ) + 6) ^ 2 *
            (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6) *
            ((Real.log (R₀ : ℝ) + 12) *
              (2 * 10 ^ 8 * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) +
                2 * 10 ^ 10 * (y : ℝ) ^ (5 / 2 : ℝ)))) +
      3 * (3 * ((47 / 10 : ℝ) * Real.log (N : ℝ)) *
            ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (D_B : ℝ) + 3) ^ 3 / 6) +
              (1 / 16 : ℝ) * (D_B : ℝ) * (Real.log (D_B : ℝ) + 6) ^ 2) / ((z : ℝ) - 1)) := by
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ N))
  have hW_ub : ∀ n < N,
      0 ≤ External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N n ∧
      External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N n ≤
        (47 / 10 : ℝ) * Real.log (N : ℝ) := fun n hn => by
    unfold External.smoothedPrimeWeight
    have hK_nn := SmoothExplicitFormula.bochnerKernel_nonneg ((n : ℝ) / (N : ℝ))
    have hK_le := SmoothExplicitFormula.bochnerKernel_le ((n : ℝ) / (N : ℝ))
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hlogN_nn]
    · have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ n))
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by lia : 0 < n)) (by exact_mod_cast hn.le)
      exact ⟨mul_nonneg hlogn_nn hK_nn, by nlinarith⟩
  have hW_all_ub : ∀ n : ℕ,
      External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N n ≤
        (47 / 10 : ℝ) * Real.log (N : ℝ) := fun n => by
    by_cases hn : n < N
    · exact (hW_ub n hn).2
    · unfold External.smoothedPrimeWeight
      have hge : (1 : ℝ) ≤ (n : ℝ) / (N : ℝ) :=
        (one_le_div (by exact_mod_cast (by lia : 0 < N))).mpr (by exact_mod_cast (not_lt.mp hn))
      have hK0 : SmoothExplicitFormula.bochnerKernel ((n : ℝ) / (N : ℝ)) = 0 :=
        SmoothExplicitFormula.bochnerKernel_supp_hi ((n : ℝ) / (N : ℝ)) (by linarith)
      rw [hK0, mul_zero]; positivity
  exact sum_three_pow_omega_mul_abs_weightedRemBSet_le hEven hDB hR₀ hW_ub (by positivity)
    Dset hDset
    (sum_abs_bSetHighRem_le hGRH hEven (by lia) hz (by lia) hzy hDB hR₀ hzyN hS1_nn hS1 Dset hDset)
    (sum_three_pow_omega_low_conductors_le hGRH hEven hDB hR₀ hy hz hzy hN hNy hS1_nn hS1 hR₀_le Dset hDset)
    (sum_three_pow_omega_bTripleCopDefect_le hEven hz hDB hW_all_ub (by positivity) Dset hDset)

/-! ### Part 7: Prime-Reciprocal Bounds, `I_B` Panel Enclosure & Final Pure-GRH Theorems -/

private lemma theta_nat_sub_pred {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.theta (n : ℝ) - Chebyshev.theta ((n - 1 : ℕ) : ℝ) =
      if n.Prime then Real.log (n : ℝ) else 0 := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hIoc : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; lia
  have hnot : n ∉ Finset.Ioc 0 (n - 1) := by simp
  rw [hIoc, Finset.filter_insert]
  split_ifs with hpr
  · rw [Finset.sum_insert (fun h => hnot (Finset.mem_filter.mp h).1)]; ring
  · ring

private lemma sum_by_parts_Ico {A B : ℕ} (_hA : 1 ≤ A) (hAB : A < B) (R : ℕ → ℝ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico A B, (R n - R (n - 1)) * f n =
      R (B - 1) * f (B - 1) - R (A - 1) * f A +
        ∑ n ∈ Finset.Ico A (B - 1), R n * (f n - f (n + 1)) := by
  have hB : ∃ k : ℕ, B = A + 1 + k := ⟨B - A - 1, by lia⟩
  rcases hB with ⟨k, rfl⟩
  induction k with
  | zero =>
    simp only [add_zero, Nat.add_sub_cancel, Finset.Ico_self, Finset.sum_empty]
    have hI : Finset.Ico A (A + 1) = {A} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; lia
    rw [hI, Finset.sum_singleton]; ring
  | succ m ih =>
    have hI1 : Finset.Ico A (A + 1 + (m + 1)) = insert (A + 1 + m) (Finset.Ico A (A + 1 + m)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    have hI2 : Finset.Ico A (A + 1 + (m + 1) - 1) = insert (A + m) (Finset.Ico A (A + 1 + m - 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
    rw [hI1, Finset.sum_insert (by simp), ih (by lia), hI2, Finset.sum_insert (by simp)]
    have hsub1 : A + 1 + m - 1 = A + m := by lia
    have hsub2 : A + 1 + (m + 1) - 1 = A + 1 + m := by lia
    have hsucc : A + m + 1 = A + 1 + m := by lia
    rw [hsub1, hsub2, hsucc]; ring

private lemma inv_mul_log_le_log_log_sub {n : ℕ} (hn : 4 ≤ n) :
    (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) ≤
      Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ)) := by
  have hn1_ge3 : (3 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 3 ≤ n - 1)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by lia : 1 ≤ n), Nat.cast_one]
  have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hderiv : ∀ t ∈ Set.uIcc (((n - 1 : ℕ) : ℝ)) (n : ℝ),
      HasDerivAt (fun x : ℝ => Real.log (Real.log x)) (1 / (t * Real.log t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have ht_ge3 : (3 : ℝ) ≤ t := hn1_ge3.trans ht.1
    have ht_pos : 0 < t := by linarith
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have h2 : HasDerivAt (fun x : ℝ => Real.log (Real.log x)) ((Real.log t)⁻¹ * t⁻¹) t :=
      (Real.hasDerivAt_log hlogt_pos.ne').comp t h1
    refine h2.congr_deriv ?_
    field_simp [ht_pos.ne', hlogt_pos.ne']
  have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * Real.log t)) (Set.Icc (((n - 1 : ℕ) : ℝ)) (n : ℝ)) := by
    refine continuousOn_const.div (continuousOn_id.mul (Real.continuousOn_log.mono fun t ht => ?_)) fun t ht => ?_
    · exact (by linarith [hn1_ge3.trans ht.1] : (0 : ℝ) < t).ne'
    · have ht3 : (3 : ℝ) ≤ t := hn1_ge3.trans ht.1
      exact mul_ne_zero (by linarith) (Real.log_pos (by linarith)).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc (μ := volume) hle)
  rw [← hftc]
  have hconst : (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) =
      ∫ _t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), (1 : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hcast]; ring
  rw [hconst]
  refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
    (hcont.intervalIntegrable_of_Icc (μ := volume) hle) fun t ht => ?_
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (hn1_ge3.trans ht.1)
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [hn1_ge3.trans ht.1])
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos ht_pos hlogt_pos)
    (mul_le_mul ht.2 (Real.log_le_log ht_pos ht.2) hlogt_pos.le (by linarith [ht.2]))

private lemma rpow_neg_five_quarters_le_sub {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hn1_ge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 1 ≤ n - 1)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by lia : 1 ≤ n), Nat.cast_one]
  have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hderiv : ∀ t ∈ Set.uIcc (((n - 1 : ℕ) : ℝ)) (n : ℝ),
      HasDerivAt (fun x : ℝ => -4 * x ^ (-(1 / 4 : ℝ))) (t ^ (-(5 / 4 : ℝ))) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hn1_ge1.trans ht.1)
    have h1 := (Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl ht_pos.ne')).const_mul (-4 : ℝ)
    refine h1.congr_deriv ?_
    have hexp : -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) := by norm_num
    rw [hexp]; ring
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-(5 / 4 : ℝ))) (Set.Icc (((n - 1 : ℕ) : ℝ)) (n : ℝ)) :=
    fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [hn1_ge1.trans ht.1]))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc (μ := volume) hle)
  have hrhs : ∫ t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), t ^ (-(5 / 4 : ℝ)) =
      4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
    rw [hftc]; ring
  rw [← hrhs]
  have hconst : (n : ℝ) ^ (-(5 / 4 : ℝ)) =
      ∫ _t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hcast]; ring
  rw [hconst]
  refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
    (hcont.intervalIntegrable_of_Icc (μ := volume) hle) fun t ht => ?_
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hn1_ge1.trans ht.1)
  have hpos := Real.rpow_le_rpow ht_pos.le ht.2 (by norm_num : (0 : ℝ) ≤ 5 / 4)
  rw [Real.rpow_neg (by linarith [ht.2]), Real.rpow_neg ht_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _) hpos

/-- Explicit Mertens-type prime-reciprocal interval upper bound directly from GRH
(`CesaroExplicitFormula.abs_chebyshev_theta_sub_le`), for all `(10 : ℝ) ^ 21 ≤ a ≤ b`. -/
theorem sum_prime_inv_Ico_le_of_grh (hGRH : CitedPremises.UpstreamGRHPremise)
    {a b : ℝ} (ha : (10 : ℝ) ^ (21 : ℕ) ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Finset.Ico (Nat.ceil a) (Nat.ceil b)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log b / Real.log a) + 500 / (a ^ (1 / 4 : ℝ) * Real.log a) := by
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hloga_ge40 : (40 : ℝ) ≤ Real.log a :=
    log_ten_pow_twenty_ge_forty.trans (Real.log_le_log (by positivity) (le_trans (by norm_num) ha))
  have hloga_pos : 0 < Real.log a := by linarith
  have hlogb_pos : 0 < Real.log b := lt_of_lt_of_le hloga_pos (Real.log_le_log ha_pos hab)
  have hlog_ratio_nn : 0 ≤ Real.log (Real.log b / Real.log a) :=
    Real.log_nonneg ((one_le_div hloga_pos).mpr (Real.log_le_log ha_pos hab))
  set A : ℕ := Nat.ceil a
  set B : ℕ := Nat.ceil b
  by_cases hAB : B ≤ A
  · rw [Finset.Ico_eq_empty (by lia), Finset.filter_empty, Finset.sum_empty]
    have : 0 ≤ 500 / (a ^ (1 / 4 : ℝ) * Real.log a) := by positivity
    linarith
  push Not at hAB
  have hA_ge21 : 10 ^ 21 ≤ A := by
    have : ((10 ^ 21 : ℕ) : ℝ) ≤ (A : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact ha.trans (Nat.le_ceil a)
    exact_mod_cast this
  have hAm1_ge20 : (10 : ℝ) ^ (20 : ℕ) ≤ ((A - 1 : ℕ) : ℝ) := by
    have : 10 ^ 20 ≤ A - 1 := by lia
    exact_mod_cast this
  let R : ℕ → ℝ := fun n => Chebyshev.theta (n : ℝ) - (n : ℝ)
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log (n : ℝ))
  have hR_bd : ∀ n : ℕ, A - 1 ≤ n → |R n| ≤ 40 * (n : ℝ) ^ (3 / 4 : ℝ) := fun n hn => by
    have hn20 : (10 : ℝ) ^ (20 : ℕ) ≤ (n : ℝ) := hAm1_ge20.trans (by exact_mod_cast hn)
    exact SmoothExplicitFormula.abs_chebyshev_theta_sub_le
      (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH) hn20
  have hsplit : ∑ p ∈ (Finset.Ico A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      (∑ n ∈ Finset.Ico A B, f n) + ∑ n ∈ Finset.Ico A B, (R n - R (n - 1)) * f n := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnA : A ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by lia : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < n))
    have hth := theta_nat_sub_pred (by lia : 1 ≤ n)
    have hdiff : R n - R (n - 1) = (if n.Prime then Real.log (n : ℝ) else 0) - 1 := by
      dsimp only [R]
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by lia : 1 ≤ n), Nat.cast_one]
      linarith
    rw [hdiff]; dsimp only [f]
    split_ifs <;> field_simp [hn_pos.ne', hlogn_pos.ne'] <;> ring
  -- Part 1: Main sum ∑_{n ∈ Ico A B} 1 / (n * log n)
  have hmain : ∑ n ∈ Finset.Ico A B, f n ≤
      Real.log (Real.log b / Real.log a) + 2 / (a ^ (1 / 4 : ℝ) * Real.log a) := by
    have htel : ∑ n ∈ Finset.Ico A B,
        (Real.log (Real.log (n : ℝ)) - Real.log (Real.log ((n - 1 : ℕ) : ℝ))) =
        Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log ((A - 1 : ℕ) : ℝ)) := by
      have hB : ∃ k : ℕ, B = A + 1 + k := ⟨B - A - 1, by lia⟩
      rcases hB with ⟨k, hk⟩
      rw [hk]; clear hk
      induction k with
      | zero =>
        have hI : Finset.Ico A (A + 1) = {A} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; lia
        simp [hI]
      | succ m ih =>
        have hI : Finset.Ico A (A + 1 + (m + 1)) = insert (A + 1 + m) (Finset.Ico A (A + 1 + m)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
        rw [hI, Finset.sum_insert (by simp), ih]
        have hs1 : A + 1 + (m + 1) - 1 = A + 1 + m := by lia
        have hs2 : A + 1 + m - 1 = A + m := by lia
        rw [hs1, hs2]; ring
    have hsum_le : ∑ n ∈ Finset.Ico A B, f n ≤
        Real.log (Real.log ((B - 1 : ℕ) : ℝ)) - Real.log (Real.log ((A - 1 : ℕ) : ℝ)) := by
      rw [← htel]
      exact Finset.sum_le_sum fun n hn => inv_mul_log_le_log_log_sub (by have := (Finset.mem_Ico.mp hn).1; lia)
    have hBm1_lt_b : ((B - 1 : ℕ) : ℝ) < b := by
      have hlt : B - 1 < Nat.ceil b := by lia
      exact Nat.lt_ceil.mp hlt
    have hBm1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 0 < B - 1)
    have hAm1_pos : (0 : ℝ) < ((A - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 0 < A - 1)
    have hAm1_ge : a - 1 ≤ ((A - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by lia : 1 ≤ A), Nat.cast_one]; linarith [Nat.le_ceil a]
    have hlog_B_le : Real.log (Real.log ((B - 1 : ℕ) : ℝ)) ≤ Real.log (Real.log b) :=
      Real.log_le_log (Real.log_pos (by exact_mod_cast (by lia : 1 < B - 1)))
        (Real.log_le_log hBm1_pos hBm1_lt_b.le)
    have hlog_Am1_ge : Real.log (Real.log a) - Real.log (Real.log ((A - 1 : ℕ) : ℝ)) ≤
        2 / (a ^ (1 / 4 : ℝ) * Real.log a) := by
      have hlogAm1_pos : 0 < Real.log ((A - 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by lia : 1 < A - 1))
      have hlogAm1_ge_half : Real.log a / 2 ≤ Real.log ((A - 1 : ℕ) : ℝ) := by
        have h1 : (40 : ℝ) ≤ Real.log ((A - 1 : ℕ) : ℝ) :=
          log_ten_pow_twenty_ge_forty.trans (Real.log_le_log (by positivity) hAm1_ge20)
        have h2 : a / 2 ≤ ((A - 1 : ℕ) : ℝ) := by linarith
        have h3 := Real.log_le_log (by positivity) h2
        rw [Real.log_div ha_pos.ne' (by norm_num)] at h3
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        linarith
      have hdiff_log : Real.log a - Real.log ((A - 1 : ℕ) : ℝ) ≤ 2 / a := by
        have ha_div : a / ((A - 1 : ℕ) : ℝ) ≤ 1 + 2 / a := by
          rw [div_le_iff₀ hAm1_pos]
          have h1 : a ≤ ((A - 1 : ℕ) : ℝ) + 1 := by linarith
          have h2 : a / 2 ≤ ((A - 1 : ℕ) : ℝ) := by linarith
          have h3 : (1 : ℝ) ≤ (2 / a) * ((A - 1 : ℕ) : ℝ) := by
            have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / a)
            have heq : 2 / a * (a / 2) = 1 := by field_simp [ha_pos.ne']
            linarith
          linarith
        have h := Real.log_le_sub_one_of_pos (div_pos ha_pos hAm1_pos)
        rw [Real.log_div ha_pos.ne' hAm1_pos.ne'] at h
        linarith
      have hdiff_ll : Real.log (Real.log a) - Real.log (Real.log ((A - 1 : ℕ) : ℝ)) ≤
          (Real.log a - Real.log ((A - 1 : ℕ) : ℝ)) / Real.log ((A - 1 : ℕ) : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hloga_pos hlogAm1_pos)
        rw [Real.log_div hloga_pos.ne' hlogAm1_pos.ne'] at h
        have heq : Real.log a / Real.log ((A - 1 : ℕ) : ℝ) - 1 =
            (Real.log a - Real.log ((A - 1 : ℕ) : ℝ)) / Real.log ((A - 1 : ℕ) : ℝ) := by
          field_simp [hlogAm1_pos.ne']
        linarith
      have ha_ge_a14 : 2 * a ^ (1 / 4 : ℝ) ≤ a := by
        have h34 : (2 : ℝ) ≤ a ^ (3 / 4 : ℝ) := by
          have h1 : (16 : ℝ) ≤ a := le_trans (by norm_num) ha
          calc (2 : ℝ) = ((16 : ℝ) ^ (1 / 4 : ℝ)) := by
                have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
                rw [h16, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ a ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
            _ ≤ a ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hprod : a ^ (3 / 4 : ℝ) * a ^ (1 / 4 : ℝ) = a := by
          rw [← Real.rpow_add ha_pos]; norm_num
        have hmul := mul_le_mul_of_nonneg_right h34 (Real.rpow_nonneg ha_pos.le (1 / 4 : ℝ))
        linarith
      calc Real.log (Real.log a) - Real.log (Real.log ((A - 1 : ℕ) : ℝ))
          ≤ (Real.log a - Real.log ((A - 1 : ℕ) : ℝ)) / Real.log ((A - 1 : ℕ) : ℝ) := hdiff_ll
        _ ≤ (2 / a) / (Real.log a / 2) :=
            div_le_div₀ (by positivity) hdiff_log (by positivity) hlogAm1_ge_half
        _ = 4 / (a * Real.log a) := by field_simp [ha_pos.ne', hloga_pos.ne']; ring
        _ ≤ 2 / (a ^ (1 / 4 : ℝ) * Real.log a) := by
            rw [div_le_div_iff₀ (mul_pos ha_pos hloga_pos) (mul_pos (Real.rpow_pos_of_pos ha_pos _) hloga_pos)]
            nlinarith [hloga_pos]
    rw [Real.log_div hlogb_pos.ne' hloga_pos.ne']
    linarith
  -- Part 2: Error sum via sum_by_parts_Ico
  have herr : ∑ n ∈ Finset.Ico A B, (R n - R (n - 1)) * f n ≤
      498 / (a ^ (1 / 4 : ℝ) * Real.log a) := by
    rw [sum_by_parts_Ico (by lia) hAB R f]
    have hA_ge_a : a ≤ (A : ℝ) := Nat.le_ceil a
    have hBm1_ge_a : a ≤ ((B - 1 : ℕ) : ℝ) := hA_ge_a.trans (by exact_mod_cast (by lia : A ≤ B - 1))
    have hbd1 : R (B - 1) * f (B - 1) ≤ 40 / (a ^ (1 / 4 : ℝ) * Real.log a) := by
      have hpos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := lt_of_lt_of_le ha_pos hBm1_ge_a
      have hlog_ge : Real.log a ≤ Real.log ((B - 1 : ℕ) : ℝ) := Real.log_le_log ha_pos hBm1_ge_a
      have hf_nn : 0 ≤ f (B - 1) := by dsimp only [f]; positivity
      calc R (B - 1) * f (B - 1)
          ≤ |R (B - 1)| * f (B - 1) := mul_le_mul_of_nonneg_right (le_abs_self _) hf_nn
        _ ≤ (40 * ((B - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) * (1 / (((B - 1 : ℕ) : ℝ) * Real.log ((B - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (hR_bd (B - 1) (by lia)) hf_nn
        _ = 40 / (((B - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * Real.log ((B - 1 : ℕ) : ℝ)) := by
            have h1 : ((B - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * ((B - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = ((B - 1 : ℕ) : ℝ) := by
              rw [← Real.rpow_add hpos]; norm_num
            have hne1 : ((B - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
            have hne2 : Real.log ((B - 1 : ℕ) : ℝ) ≠ 0 := (lt_of_lt_of_le hloga_pos hlog_ge).ne'
            field_simp [hpos.ne', hne1, hne2]; linarith
        _ ≤ 40 / (a ^ (1 / 4 : ℝ) * Real.log a) :=
            div_le_div_of_nonneg_left (by norm_num) (mul_pos (Real.rpow_pos_of_pos ha_pos _) hloga_pos)
              (mul_le_mul (Real.rpow_le_rpow ha_pos.le hBm1_ge_a (by norm_num)) hlog_ge hloga_pos.le
                (Real.rpow_nonneg hpos.le _))
    have hbd2 : -(R (A - 1) * f A) ≤ 40 / (a ^ (1 / 4 : ℝ) * Real.log a) := by
      have hA_pos : (0 : ℝ) < (A : ℝ) := lt_of_lt_of_le ha_pos hA_ge_a
      have hlog_ge : Real.log a ≤ Real.log (A : ℝ) := Real.log_le_log ha_pos hA_ge_a
      have hf_nn : 0 ≤ f A := by dsimp only [f]; positivity
      have hAm1_le_A : ((A - 1 : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast Nat.sub_le A 1
      calc -(R (A - 1) * f A)
          ≤ |R (A - 1)| * f A := by
            have := neg_le_abs (R (A - 1))
            have := mul_le_mul_of_nonneg_right this hf_nn
            linarith
        _ ≤ (40 * ((A - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) * (1 / ((A : ℝ) * Real.log (A : ℝ))) :=
            mul_le_mul_of_nonneg_right (hR_bd (A - 1) le_rfl) hf_nn
        _ ≤ (40 * (A : ℝ) ^ (3 / 4 : ℝ)) * (1 / ((A : ℝ) * Real.log (A : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hAm1_le_A (by norm_num))
                (by norm_num)) hf_nn
        _ = 40 / ((A : ℝ) ^ (1 / 4 : ℝ) * Real.log (A : ℝ)) := by
            have h1 : (A : ℝ) ^ (3 / 4 : ℝ) * (A : ℝ) ^ (1 / 4 : ℝ) = (A : ℝ) := by
              rw [← Real.rpow_add hA_pos]; norm_num
            have hne1 : (A : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
            have hne2 : Real.log (A : ℝ) ≠ 0 := (lt_of_lt_of_le hloga_pos hlog_ge).ne'
            field_simp [hA_pos.ne', hne1, hne2]; linarith
        _ ≤ 40 / (a ^ (1 / 4 : ℝ) * Real.log a) :=
            div_le_div_of_nonneg_left (by norm_num) (mul_pos (Real.rpow_pos_of_pos ha_pos _) hloga_pos)
              (mul_le_mul (Real.rpow_le_rpow ha_pos.le hA_ge_a (by norm_num)) hlog_ge hloga_pos.le
                (Real.rpow_nonneg hA_pos.le _))
    have hmid : ∑ n ∈ Finset.Ico A (B - 1), R n * (f n - f (n + 1)) ≤
        400 / (a ^ (1 / 4 : ℝ) * Real.log a) := by
      have hper : ∀ n ∈ Finset.Ico A (B - 1),
          R n * (f n - f (n + 1)) ≤
            (80 / Real.log a) * (4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ)))) := by
        intro n hn
        have hnA : A ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_ge_a : a ≤ (n : ℝ) := hA_ge_a.trans (by exact_mod_cast hnA)
        have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le ha_pos hn_ge_a
        have hlogn_ge : Real.log a ≤ Real.log (n : ℝ) := Real.log_le_log ha_pos hn_ge_a
        have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hloga_pos hlogn_ge
        have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) :=
          lt_of_lt_of_le hlogn_pos (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n))
        have hf_diff_nn : 0 ≤ f n - f (n + 1) := by
          dsimp only [f]
          have hle : (n : ℝ) * Real.log (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul (by exact_mod_cast Nat.le_succ n)
              (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)) hlogn_pos.le (by positivity)
          have := div_le_div_of_nonneg_left zero_le_one (mul_pos hn_pos hlogn_pos) hle
          linarith
        have hf_diff_le : f n - f (n + 1) ≤ 2 / ((n : ℝ) ^ 2 * Real.log a) := by
          dsimp only [f]
          have hlog_step : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
            have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn_pos)
            rw [Real.log_div (by positivity) hn_pos.ne'] at h
            have heq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
              push_cast; field_simp [hn_pos.ne']; ring
            linarith
          have h1 : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ) ≤
              2 * Real.log ((n + 1 : ℕ) : ℝ) := by
            have hmul : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
              have := mul_le_mul_of_nonneg_left hlog_step hn_pos.le
              have heq : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
              linarith
            have hlogn1_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
              Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
            have h1_le : (1 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by linarith
            push_cast at hmul h1_le ⊢
            linarith
          have heq : 1 / ((n : ℝ) * Real.log (n : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) =
              (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ)) /
                (((n : ℝ) * ((n + 1 : ℕ) : ℝ)) * (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) := by
            field_simp [hn_pos.ne', hlogn_pos.ne', hlogn1_pos.ne',
              (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
          rw [heq]
          calc (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ)) /
                  (((n : ℝ) * ((n + 1 : ℕ) : ℝ)) * (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)))
              ≤ (2 * Real.log ((n + 1 : ℕ) : ℝ)) /
                  (((n : ℝ) * ((n + 1 : ℕ) : ℝ)) * (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) :=
                div_le_div_of_nonneg_right h1 (by positivity)
            _ = 2 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
                field_simp [hn_pos.ne', hlogn_pos.ne', hlogn1_pos.ne',
                  (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
            _ ≤ 2 / ((n : ℝ) ^ 2 * Real.log a) := by
                refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
                have hnn : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
                exact mul_le_mul hnn hlogn_ge hloga_pos.le (by positivity)
        calc R n * (f n - f (n + 1))
            ≤ |R n| * (f n - f (n + 1)) := mul_le_mul_of_nonneg_right (le_abs_self _) hf_diff_nn
          _ ≤ (40 * (n : ℝ) ^ (3 / 4 : ℝ)) * (2 / ((n : ℝ) ^ 2 * Real.log a)) :=
              mul_le_mul (hR_bd n (by lia)) hf_diff_le hf_diff_nn (by positivity)
          _ = (80 / Real.log a) * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
              have hpow : (n : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
                rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]; norm_num
              rw [← hpow]; ring
          _ ≤ (80 / Real.log a) * (4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ)))) :=
              mul_le_mul_of_nonneg_left (rpow_neg_five_quarters_le_sub (by lia)) (by positivity)
      by_cases hemp : B - 1 ≤ A
      · rw [Finset.Ico_eq_empty (by lia), Finset.sum_empty]; positivity
      push Not at hemp
      have htel : ∑ n ∈ Finset.Ico A (B - 1),
          (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ))) =
          ((A - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - ((B - 2 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hB2 : ∃ k : ℕ, B - 1 = A + 1 + k := ⟨B - 1 - A - 1, by lia⟩
        rcases hB2 with ⟨k, hk⟩
        have hBm2 : B - 2 = A + k := by lia
        rw [hk, hBm2]; clear hk hBm2
        induction k with
        | zero =>
          have hI : Finset.Ico A (A + 1) = {A} := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; lia
          simp [hI]
        | succ m ih =>
          have hI : Finset.Ico A (A + 1 + (m + 1)) = insert (A + 1 + m) (Finset.Ico A (A + 1 + m)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
          rw [hI, Finset.sum_insert (by simp), ih]
          have hs : A + 1 + m - 1 = A + m := by lia
          have ha1 : A + (m + 1) = A + 1 + m := by lia
          rw [hs, ha1]; ring
      have hAm1_pow : ((A - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (5 / 4 : ℝ) * a ^ (-(1 / 4 : ℝ)) := by
        have h1 : (4 / 5 : ℝ) * a ≤ ((A - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by lia : 1 ≤ A), Nat.cast_one]; linarith [Nat.le_ceil a]
        have hpos1 : 0 < (4 / 5 : ℝ) * a := by positivity
        have hle := Real.rpow_le_rpow hpos1.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg ha_pos.le]
        have hinv := inv_anti₀ (Real.rpow_pos_of_pos hpos1 _) hle
        rw [Real.mul_rpow (by norm_num) ha_pos.le, mul_inv] at hinv
        have h45 : ((4 / 5 : ℝ) ^ (1 / 4 : ℝ))⁻¹ ≤ 5 / 4 := by
          have h4 : (4 / 5 : ℝ) ≤ (4 / 5 : ℝ) ^ (1 / 4 : ℝ) := by
            have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)
              (by norm_num : (1 / 4 : ℝ) ≤ 1)
            simpa using this
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 5) h4
          norm_num at this; exact this
        exact hinv.trans (mul_le_mul_of_nonneg_right h45 (by positivity))
      calc ∑ n ∈ Finset.Ico A (B - 1), R n * (f n - f (n + 1))
          ≤ ∑ n ∈ Finset.Ico A (B - 1),
              (80 / Real.log a) * (4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ)))) :=
            Finset.sum_le_sum hper
        _ = (320 / Real.log a) * ∑ n ∈ Finset.Ico A (B - 1),
              (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = (320 / Real.log a) * (((A - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - ((B - 2 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
            rw [htel]
        _ ≤ (320 / Real.log a) * ((5 / 4 : ℝ) * a ^ (-(1 / 4 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (0 : ℝ) ≤ ((B - 2 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
            linarith
        _ = 400 / (a ^ (1 / 4 : ℝ) * Real.log a) := by
            rw [Real.rpow_neg ha_pos.le]; field_simp [(Real.rpow_pos_of_pos ha_pos _).ne', hloga_pos.ne']; ring
    have h480 : (40 : ℝ) / (a ^ (1 / 4 : ℝ) * Real.log a) + 40 / (a ^ (1 / 4 : ℝ) * Real.log a) +
        400 / (a ^ (1 / 4 : ℝ) * Real.log a) ≤ 498 / (a ^ (1 / 4 : ℝ) * Real.log a) := by
      have h1 : (40 : ℝ) / (a ^ (1 / 4 : ℝ) * Real.log a) + 40 / (a ^ (1 / 4 : ℝ) * Real.log a) +
          400 / (a ^ (1 / 4 : ℝ) * Real.log a) = 480 / (a ^ (1 / 4 : ℝ) * Real.log a) := by ring
      rw [h1]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have h500 : (2 : ℝ) / (a ^ (1 / 4 : ℝ) * Real.log a) + 498 / (a ^ (1 / 4 : ℝ) * Real.log a) =
      500 / (a ^ (1 / 4 : ℝ) * Real.log a) := by ring
  rw [hsplit]; linarith

/-- Third-order sharp elementary upper bound `Real.log r ≤ (r - 1 / r) / 2` for all `1 ≤ r`. -/
lemma real_log_le_half_sub_inv {r : ℝ} (hr : 1 ≤ r) :
    Real.log r ≤ (r - 1 / r) / 2 := by
  let g : ℝ → ℝ := fun t => (t - 1 / t) / 2 - Real.log t
  have hg1 : g 1 = 0 := by simp [g]
  have hderiv : ∀ t ∈ Set.Icc (1 : ℝ) r,
      HasDerivAt g ((1 - 1 / t) ^ 2 / 2) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hd1 : HasDerivAt (fun x : ℝ => (x - x⁻¹) / 2) ((1 - -(t ^ 2)⁻¹) / 2) t :=
      ((hasDerivAt_id t).fun_sub (hasDerivAt_inv ht_pos.ne')).div_const 2
    have hd2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have hd3 : HasDerivAt (fun x : ℝ => (x - x⁻¹) / 2 - Real.log x) ((1 - 1 / t) ^ 2 / 2) t :=
      (hd1.fun_sub hd2).congr_deriv (by field_simp [ht_pos.ne']; ring)
    refine hd3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    dsimp only [g]; rw [one_div]
  have hmono : MonotoneOn g (Set.Icc (1 : ℝ) r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 r)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hderiv t (interior_subset ht)).deriv]
    positivity
  have h0 : g 1 ≤ g r := hmono ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
  rw [hg1] at h0
  dsimp only [g] at h0
  linarith

/-- Integral bound `∫_{1/50}^{49/50} |deriv bochnerReflected u| du ≤ 3600` directly from
`deriv_bochnerKernel_rpow_bounds`. -/
private lemma integral_abs_deriv_bochnerReflected_le :
    ∫ u in (1 / 50 : ℝ)..(49 / 50 : ℝ), |deriv bochnerReflected u| ≤ 3600 := by
  have hc : Continuous (deriv bochnerReflected) :=
    (contDiff_one_deriv_of_contDiff_two bochnerReflected_contDiff_two).continuous
  have hK_diff1 : Differentiable ℝ SmoothExplicitFormula.bochnerKernel :=
    SmoothExplicitFormula.bochnerKernel_admissible.contDiff_two.differentiable (by norm_num)
  have hbd : ∀ u ∈ Set.Icc (1 / 50 : ℝ) (49 / 50),
      |deriv bochnerReflected u| ≤ 250 * (1 - u) ^ (-(3 / 2 : ℝ)) := by
    intro u hu
    have hderiv_eq : deriv bochnerReflected u = -deriv SmoothExplicitFormula.bochnerKernel (1 - u) := by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1 : ℝ) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      have h2 : HasDerivAt (fun y : ℝ => SmoothExplicitFormula.bochnerKernel (1 - y))
          (deriv SmoothExplicitFormula.bochnerKernel (1 - u) * (-1)) u :=
        (hK_diff1.differentiableAt.hasDerivAt).comp u h1
      change deriv (fun y : ℝ => SmoothExplicitFormula.bochnerKernel (1 - y)) u = _
      simpa using h2.deriv
    rw [hderiv_eq, abs_neg]
    exact (deriv_bochnerKernel_rpow_bounds ⟨by linarith [hu.2], by linarith [hu.1]⟩).1
  have hcont_rhs : ContinuousOn (fun u : ℝ => 250 * (1 - u) ^ (-(3 / 2 : ℝ))) (Set.Icc (1 / 50) (49 / 50)) := by
    refine continuousOn_const.mul fun u hu => ?_
    have h1mu : 0 < 1 - u := by linarith [hu.2]
    exact ((Real.continuousAt_rpow_const (1 - u) _ (Or.inl h1mu.ne')).comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 50 : ℝ) ≤ 49 / 50)
    (hc.abs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) (by norm_num)) hbd
  rw [intervalIntegral.integral_const_mul] at hmono
  have hint : ∫ u in (1 / 50 : ℝ)..(49 / 50 : ℝ), (1 - u) ^ (-(3 / 2 : ℝ)) ≤ 14 := by
    have hderiv : ∀ u ∈ Set.uIcc (1 / 50 : ℝ) (49 / 50),
        HasDerivAt (fun x : ℝ => 2 * (1 - x) ^ (-(1 / 2 : ℝ))) ((1 - u) ^ (-(3 / 2 : ℝ))) u := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      have h1mu : 0 < 1 - u := by linarith [hu.2]
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1 : ℝ) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      have h2 := ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl h1mu.ne')).comp u h1).const_mul 2
      refine h2.congr_deriv ?_
      have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
      rw [hexp]; ring
    have hcont' : ContinuousOn (fun u : ℝ => (1 - u) ^ (-(3 / 2 : ℝ))) (Set.Icc (1 / 50) (49 / 50)) :=
      fun u hu => ((Real.continuousAt_rpow_const (1 - u) _ (Or.inl (by linarith [hu.2]))).comp
        (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont'.intervalIntegrable_of_Icc (μ := volume) (by norm_num))]
    have h50 : ((1 : ℝ) - 49 / 50) ^ (-(1 / 2 : ℝ)) = Real.sqrt 50 := by
      rw [show (1 : ℝ) - 49 / 50 = (50 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv, ← Real.sqrt_eq_rpow]
    have hsq50 : Real.sqrt 50 ≤ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hpos2 : (1 : ℝ) ≤ ((1 : ℝ) - 1 / 50) ^ (-(1 / 2 : ℝ)) := by
      rw [show (1 : ℝ) - 1 / 50 = (49 / 50 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
      have h1 : (49 / 50 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
      exact one_le_inv₀ (Real.rpow_pos_of_pos (by norm_num) _) |>.mpr h1
    linarith
  linarith

/-- Sharp GRH upper bound on the inner `p₃`-sum for fixed `m = p₁ * p₂` with `X = N / m ≥ 10 ^ 23`:
`∑_{p₃ prime, m * p₃ < N} W(N - m * p₃) ≤ (log N / log(X / 50)) * (X + 150000 * X^(3/4))`. -/
theorem sum_p3_bochner_le_of_grh (hGRH : CitedPremises.UpstreamGRHPremise)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hX : (10 : ℝ) ^ (23 : ℕ) ≤ (N : ℝ) / (m : ℝ)) :
    ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ m * p < N),
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - m * p₃) ≤
      (Real.log (N : ℝ) / Real.log (((N : ℝ) / (m : ℝ)) / 50)) *
        ((N : ℝ) / (m : ℝ) + 150000 * ((N : ℝ) / (m : ℝ)) ^ (3 / 4 : ℝ)) := by
  set X : ℝ := (N : ℝ) / (m : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by lia : 0 < m)
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hX50_ge : (10 : ℝ) ^ (21 : ℕ) ≤ X / 50 := by linarith
  have hlogX50_pos : 0 < Real.log (X / 50) :=
    Real.log_pos (lt_of_lt_of_le (by norm_num) hX50_ge)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  set A : ℕ := Nat.floor (X / 100)
  set B : ℕ := Nat.floor X + 1
  have hA_ge21 : 10 ^ 21 ≤ A := by
    have h1 : (10 : ℝ) ^ (21 : ℕ) ≤ X / 100 := by linarith
    exact Nat.le_floor (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact h1)
  have hA_ge20 : (10 : ℝ) ^ (20 : ℕ) ≤ ((A - 1 : ℕ) : ℝ) := by
    have h3 : 10 ^ 20 ≤ A - 1 := by lia
    exact_mod_cast h3
  have hAB : A < B := by
    have h1 : (A : ℝ) ≤ X / 100 := Nat.floor_le (by positivity)
    have h2 : X < (B : ℝ) := by
      dsimp only [B]; push_cast; exact Nat.lt_floor_add_one X
    have hlt : (A : ℝ) < (B : ℝ) := by linarith
    exact_mod_cast hlt
  -- Step 1: Bound ∑_{p₃} W(N - m * p₃) ≤ (log N / log(X/50)) * ∑_{n ∈ Ico A B, prime} log n * bochnerReflected(n / X)
  have hstep1 :
      ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ m * p < N),
          External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - m * p₃) ≤
        (Real.log (N : ℝ) / Real.log (X / 50)) *
          ∑ n ∈ (Finset.Ico A B).filter Nat.Prime, Real.log (n : ℝ) * bochnerReflected ((n : ℝ) / X) := by
    have hpt : ∀ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ m * p < N),
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - m * p₃) ≤
          (Real.log (N : ℝ) / Real.log (X / 50)) *
            (Real.log (p₃ : ℝ) * bochnerReflected ((p₃ : ℝ) / X)) := by
      intro p₃ hp₃
      have hp₃' := Finset.mem_filter.mp hp₃
      have hlt : m * p₃ < N := hp₃'.2.2
      have hu_eq : (p₃ : ℝ) / X = ((m * p₃ : ℕ) : ℝ) / (N : ℝ) := by
        dsimp only [X]; rw [Nat.cast_mul]; field_simp [hN_pos.ne', hm_pos.ne']
      have h1mu : 1 - (p₃ : ℝ) / X = ((N - m * p₃ : ℕ) : ℝ) / (N : ℝ) := by
        rw [hu_eq, Nat.cast_sub hlt.le, sub_div, div_self hN_pos.ne']
      unfold External.smoothedPrimeWeight bochnerReflected
      rw [← h1mu]
      by_cases hlo : (p₃ : ℝ) / X ≤ 1 / 50
      · have hK0 : SmoothExplicitFormula.bochnerKernel (1 - (p₃ : ℝ) / X) = 0 :=
          SmoothExplicitFormula.bochnerKernel_supp_hi _ (by linarith)
        rw [hK0, mul_zero, mul_zero, mul_zero]
      · push Not at hlo
        have hp3_gt : X / 50 < (p₃ : ℝ) := by
          have := (lt_div_iff₀ hX_pos).mp hlo; linarith
        have hlogp_ge : Real.log (X / 50) ≤ Real.log (p₃ : ℝ) :=
          Real.log_le_log (by positivity) hp3_gt.le
        have hK_nn : 0 ≤ SmoothExplicitFormula.bochnerKernel (1 - (p₃ : ℝ) / X) :=
          SmoothExplicitFormula.bochnerKernel_nonneg _
        have hlog_sub_le : Real.log ((N - m * p₃ : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by lia : 0 < N - m * p₃))
            (by exact_mod_cast Nat.sub_le N (m * p₃))
        have hratio : Real.log (N : ℝ) ≤ (Real.log (N : ℝ) / Real.log (X / 50)) * Real.log (p₃ : ℝ) := by
          calc Real.log (N : ℝ) = (Real.log (N : ℝ) / Real.log (X / 50)) * Real.log (X / 50) := by
                field_simp [hlogX50_pos.ne']
            _ ≤ (Real.log (N : ℝ) / Real.log (X / 50)) * Real.log (p₃ : ℝ) :=
                mul_le_mul_of_nonneg_left hlogp_ge (by positivity)
        calc Real.log ((N - m * p₃ : ℕ) : ℝ) * SmoothExplicitFormula.bochnerKernel (1 - (p₃ : ℝ) / X)
            ≤ Real.log (N : ℝ) * SmoothExplicitFormula.bochnerKernel (1 - (p₃ : ℝ) / X) :=
              mul_le_mul_of_nonneg_right hlog_sub_le hK_nn
          _ ≤ ((Real.log (N : ℝ) / Real.log (X / 50)) * Real.log (p₃ : ℝ)) *
                SmoothExplicitFormula.bochnerKernel (1 - (p₃ : ℝ) / X) :=
              mul_le_mul_of_nonneg_right hratio hK_nn
          _ = (Real.log (N : ℝ) / Real.log (X / 50)) *
                (Real.log (p₃ : ℝ) * SmoothExplicitFormula.bochnerKernel (1 - (p₃ : ℝ) / X)) := by ring
    calc ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ m * p < N),
            External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - m * p₃)
        ≤ ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ m * p < N),
            (Real.log (N : ℝ) / Real.log (X / 50)) *
              (Real.log (p₃ : ℝ) * bochnerReflected ((p₃ : ℝ) / X)) := Finset.sum_le_sum hpt
      _ = (Real.log (N : ℝ) / Real.log (X / 50)) *
            ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ m * p < N),
              Real.log (p₃ : ℝ) * bochnerReflected ((p₃ : ℝ) / X) := (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.log (N : ℝ) / Real.log (X / 50)) *
            ∑ n ∈ (Finset.Ico A B).filter Nat.Prime,
              Real.log (n : ℝ) * bochnerReflected ((n : ℝ) / X) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hzero_lo : ∀ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ m * p < N),
              p₃ ∉ (Finset.Ico A B).filter Nat.Prime →
              Real.log (p₃ : ℝ) * bochnerReflected ((p₃ : ℝ) / X) = 0 := by
            intro p₃ hp₃ hnot
            have hp₃' := Finset.mem_filter.mp hp₃
            have hlt_B : p₃ < B := by
              have hle_X : (p₃ : ℝ) ≤ X := by
                dsimp only [X]; rw [le_div_iff₀ hm_pos]
                have : ((m * p₃ : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hp₃'.2.2
                rw [Nat.cast_mul] at this; linarith
              have : p₃ ≤ Nat.floor X := Nat.le_floor hle_X
              lia
            have hp3_lt_A : p₃ < A := by
              by_contra hge
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by lia, hlt_B⟩, hp₃'.2.1⟩)
            have hu_lo : (p₃ : ℝ) / X ≤ 1 / 50 := by
              rw [div_le_iff₀ hX_pos]
              have h1 : (p₃ : ℝ) < (A : ℝ) := by exact_mod_cast hp3_lt_A
              have h2 : (A : ℝ) ≤ X / 100 := Nat.floor_le (by positivity)
              linarith
            rw [bochnerReflected_supp_lo hu_lo, mul_zero]
          have hsub_inter :
              ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ m * p < N),
                Real.log (p₃ : ℝ) * bochnerReflected ((p₃ : ℝ) / X) =
              ∑ p₃ ∈ ((Finset.Ico 2 N).filter (fun p => p.Prime ∧ m * p < N)) ∩
                  ((Finset.Ico A B).filter Nat.Prime),
                Real.log (p₃ : ℝ) * bochnerReflected ((p₃ : ℝ) / X) := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun p₃ hp₃ hnot => ?_
            exact hzero_lo p₃ hp₃ fun h => hnot (Finset.mem_inter.mpr ⟨hp₃, h⟩)
          rw [hsub_inter]
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun n hn _ => ?_
          exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hn).2.one_le))
            (SmoothExplicitFormula.bochnerKernel_nonneg _)
  -- Step 2: Evaluate ∑_{n ∈ Ico A B, prime} log n * bochnerReflected(n/X) via Chebyshev.theta
  let R : ℕ → ℝ := fun n => Chebyshev.theta (n : ℝ) - (n : ℝ)
  let g : ℕ → ℝ := fun n => bochnerReflected ((n : ℝ) / X)
  have hsplit2 : ∑ n ∈ (Finset.Ico A B).filter Nat.Prime, Real.log (n : ℝ) * g n =
      (∑ n ∈ Finset.Ico A B, g n) + ∑ n ∈ Finset.Ico A B, (R n - R (n - 1)) * g n := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; lia
    have hth := theta_nat_sub_pred hn1
    have hdiff : R n - R (n - 1) = (if n.Prime then Real.log (n : ℝ) else 0) - 1 := by
      dsimp only [R]
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
      linarith
    rw [hdiff]; split_ifs <;> ring
  have hc_g : Continuous (fun t : ℝ => bochnerReflected (t / X)) :=
    bochnerReflected_contDiff_two.continuous.comp (continuous_id.div_const X)
  have hc_dg : Continuous (fun t : ℝ => deriv bochnerReflected (t / X)) :=
    (contDiff_one_deriv_of_contDiff_two bochnerReflected_contDiff_two).continuous.comp
      (continuous_id.div_const X)
  have hderiv_g : ∀ t : ℝ, HasDerivAt (fun s : ℝ => bochnerReflected (s / X))
      (deriv bochnerReflected (t / X) / X) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s / X) (1 / X) t := (hasDerivAt_id t).div_const X
    have h2 := (bochnerReflected_contDiff_two.differentiable (by norm_num) (t / X)).hasDerivAt.comp t h1
    exact h2.congr_deriv (by ring)
  have hg_diff_le : ∀ a₁ b₁ : ℝ, a₁ ≤ b₁ →
      |bochnerReflected (b₁ / X) - bochnerReflected (a₁ / X)| ≤
        ∫ s in a₁..b₁, |deriv bochnerReflected (s / X)| / X := by
    intro a₁ b₁ hle
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv_g t)
      ((hc_dg.div_const X).intervalIntegrable a₁ b₁)
    rw [← hftc]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun s : ℝ => deriv bochnerReflected (s / X) / X) hle
    simpa only [Real.norm_eq_abs, abs_div, abs_of_pos hX_pos] using h1
  -- Integral of |deriv bochnerReflected (s/X)| / X on [a₁, b₁] ⊆ [0, X] is ≤ 3600
  have hint_dg_le : ∀ a₁ b₁ : ℝ, a₁ ≤ b₁ →
      ∫ s in a₁..b₁, |deriv bochnerReflected (s / X)| / X ≤ 3600 := by
    intro a₁ b₁ hle
    have hchange : ∫ s in a₁..b₁, |deriv bochnerReflected (s / X)| / X =
        ∫ u in (a₁ / X)..(b₁ / X), |deriv bochnerReflected u| := by
      have h := intervalIntegral.integral_comp_div (a := a₁) (b := b₁)
        (f := fun u : ℝ => |deriv bochnerReflected u|) hX_pos.ne'
      rw [smul_eq_mul] at h
      have heq : ∫ s in a₁..b₁, |deriv bochnerReflected (s / X)| / X =
          X⁻¹ * ∫ s in a₁..b₁, |deriv bochnerReflected (s / X)| := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ => by ring
      rw [heq, h]; field_simp [hX_pos.ne']
    rw [hchange]
    -- Restrict to [min(a₁/X, 1/50), max(b₁/X, 49/50)] and use support of deriv bochnerReflected on [1/50, 49/50]
    have hsupp_d : ∀ u : ℝ, u < 1 / 50 ∨ 49 / 50 < u → deriv bochnerReflected u = 0 := by
      rintro u (hlo | hhi)
      · have hev : bochnerReflected =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hlo] with x hx
          exact bochnerReflected_supp_lo hx.le
        rw [hev.deriv_eq, deriv_const]
      · have hev : bochnerReflected =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hhi] with x hx
          exact bochnerReflected_supp_hi hx.le
        rw [hev.deriv_eq, deriv_const]
    have hc_abs : Continuous (fun u : ℝ => |deriv bochnerReflected u|) :=
      (contDiff_one_deriv_of_contDiff_two bochnerReflected_contDiff_two).continuous.abs
    set L := min (a₁ / X) (1 / 50 : ℝ)
    set U := max (b₁ / X) (49 / 50 : ℝ)
    have hL_le : L ≤ a₁ / X := min_le_left _ _
    have hU_ge : b₁ / X ≤ U := le_max_left _ _
    have hle_div : a₁ / X ≤ b₁ / X := div_le_div_of_nonneg_right hle hX_pos.le
    have hstep_sub : ∫ u in (a₁ / X)..(b₁ / X), |deriv bochnerReflected u| ≤
        ∫ u in L..U, |deriv bochnerReflected u| := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc_abs.intervalIntegrable L (a₁ / X)) (hc_abs.intervalIntegrable (a₁ / X) (b₁ / X))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc_abs.intervalIntegrable L (b₁ / X)) (hc_abs.intervalIntegrable (b₁ / X) U)
      have hnn1 : 0 ≤ ∫ u in L..(a₁ / X), |deriv bochnerReflected u| :=
        intervalIntegral.integral_nonneg hL_le fun _ _ => abs_nonneg _
      have hnn2 : 0 ≤ ∫ u in (b₁ / X)..U, |deriv bochnerReflected u| :=
        intervalIntegral.integral_nonneg hU_ge fun _ _ => abs_nonneg _
      linarith
    have hLU_eq : ∫ u in L..U, |deriv bochnerReflected u| =
        ∫ u in (1 / 50 : ℝ)..(49 / 50 : ℝ), |deriv bochnerReflected u| := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc_abs.intervalIntegrable L (1 / 50)) (hc_abs.intervalIntegrable (1 / 50) (49 / 50))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc_abs.intervalIntegrable L (49 / 50)) (hc_abs.intervalIntegrable (49 / 50) U)
      have hz1 : ∫ u in L..(1 / 50 : ℝ), |deriv bochnerReflected u| = 0 := by
        rw [intervalIntegral.integral_of_le (min_le_right _ _),
          MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
        rw [hsupp_d u (Or.inl hu.2), abs_zero]
      have hz2 : ∫ u in (49 / 50 : ℝ)..U, |deriv bochnerReflected u| = 0 := by
        rw [intervalIntegral.integral_of_le (le_max_right _ _),
          MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
        rw [hsupp_d u (Or.inr hu.1), abs_zero]
      linarith
    exact hstep_sub.trans (hLU_eq ▸ integral_abs_deriv_bochnerReflected_le)
  -- (2a) Main sum ∑_{n ∈ Ico A B} g n ≤ X + 3600
  have hmain2 : ∑ n ∈ Finset.Ico A B, g n ≤ X + 3600 := by
    have hper : ∀ n ∈ Finset.Ico A B,
        g n ≤ (∫ t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), bochnerReflected (t / X)) +
          ∫ s in (((n - 1 : ℕ) : ℝ))..(n : ℝ), |deriv bochnerReflected (s / X)| / X := by
      intro n hn
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; lia
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hdiff_int : g n - ∫ t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), bochnerReflected (t / X) =
          ∫ t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), (bochnerReflected ((n : ℝ) / X) - bochnerReflected (t / X)) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hc_g.intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul, hcast]
        dsimp only [g]; ring
      have hle_int : ∫ t in (((n - 1 : ℕ) : ℝ))..(n : ℝ),
            (bochnerReflected ((n : ℝ) / X) - bochnerReflected (t / X)) ≤
          ∫ _t in (((n - 1 : ℕ) : ℝ))..(n : ℝ),
            (∫ s in (((n - 1 : ℕ) : ℝ))..(n : ℝ), |deriv bochnerReflected (s / X)| / X) := by
        refine intervalIntegral.integral_mono_on hle
          (intervalIntegrable_const.sub (hc_g.intervalIntegrable _ _)) intervalIntegrable_const fun t ht => ?_
        calc bochnerReflected ((n : ℝ) / X) - bochnerReflected (t / X)
            ≤ |bochnerReflected ((n : ℝ) / X) - bochnerReflected (t / X)| := le_abs_self _
          _ ≤ ∫ s in t..(n : ℝ), |deriv bochnerReflected (s / X)| / X := hg_diff_le t (n : ℝ) ht.2
          _ ≤ ∫ s in (((n - 1 : ℕ) : ℝ))..(n : ℝ), |deriv bochnerReflected (s / X)| / X := by
              have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
                ((hc_dg.abs.div_const X).intervalIntegrable ((n - 1 : ℕ) : ℝ) t)
                ((hc_dg.abs.div_const X).intervalIntegrable t (n : ℝ))
              have hnn : 0 ≤ ∫ s in (((n - 1 : ℕ) : ℝ))..t, |deriv bochnerReflected (s / X)| / X :=
                intervalIntegral.integral_nonneg ht.1 fun _ _ => by positivity
              linarith
      have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [hcast]; ring
      rw [intervalIntegral.integral_const, smul_eq_mul, hsub, one_mul] at hle_int
      linarith
    have hsum_adj : ∀ (F : ℝ → ℝ), Continuous F →
        ∑ n ∈ Finset.Ico A B, ∫ t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), F t =
          ∫ t in (((A - 1 : ℕ) : ℝ))..(((B - 1 : ℕ) : ℝ)), F t := by
      intro F hF
      have hB : ∃ k : ℕ, B = A + 1 + k := ⟨B - A - 1, by lia⟩
      rcases hB with ⟨k, hk⟩
      rw [hk]; clear hk
      induction k with
      | zero =>
        have hI : Finset.Ico A (A + 1) = {A} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; lia
        simp [hI]
      | succ j ih =>
        have hI : Finset.Ico A (A + 1 + (j + 1)) = insert (A + 1 + j) (Finset.Ico A (A + 1 + j)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
        rw [hI, Finset.sum_insert (by simp), ih]
        have hs1 : A + 1 + (j + 1) - 1 = A + 1 + j := by lia
        have hs2 : A + 1 + j - 1 = A + j := by lia
        rw [hs1, hs2, add_comm]
        exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)
    have hint_g_eq : ∫ t in (((A - 1 : ℕ) : ℝ))..(((B - 1 : ℕ) : ℝ)), bochnerReflected (t / X) = X := by
      have hchg : ∫ t in (((A - 1 : ℕ) : ℝ))..(((B - 1 : ℕ) : ℝ)), bochnerReflected (t / X) =
          X * ∫ u in ((((A - 1 : ℕ) : ℝ)) / X)..((((B - 1 : ℕ) : ℝ)) / X), bochnerReflected u := by
        have h := intervalIntegral.integral_comp_div (a := ((A - 1 : ℕ) : ℝ)) (b := ((B - 1 : ℕ) : ℝ))
          (f := bochnerReflected) hX_pos.ne'
        simpa [smul_eq_mul] using h
      rw [hchg]
      have hlo_le : ((A - 1 : ℕ) : ℝ) / X ≤ 1 / 50 := by
        rw [div_le_iff₀ hX_pos]
        have h1 : ((A - 1 : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast Nat.sub_le A 1
        have h2 : (A : ℝ) ≤ X / 100 := Nat.floor_le (by positivity)
        linarith
      have hhi_ge : (49 / 50 : ℝ) ≤ ((B - 1 : ℕ) : ℝ) / X := by
        rw [le_div_iff₀ hX_pos]
        have h1 : B - 1 = Nat.floor X := by lia
        rw [h1]; linarith [Nat.lt_floor_add_one X]
      have hint1 : ∫ u in ((((A - 1 : ℕ) : ℝ)) / X)..((((B - 1 : ℕ) : ℝ)) / X), bochnerReflected u =
          ∫ u in (1 / 50 : ℝ)..(49 / 50 : ℝ), bochnerReflected u := by
        have hc := bochnerReflected_contDiff_two.continuous
        have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable (((A - 1 : ℕ) : ℝ) / X) (1 / 50)) (hc.intervalIntegrable (1 / 50) (49 / 50))
        have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable (((A - 1 : ℕ) : ℝ) / X) (49 / 50)) (hc.intervalIntegrable (49 / 50) (((B - 1 : ℕ) : ℝ) / X))
        have hz1 : ∫ u in ((((A - 1 : ℕ) : ℝ)) / X)..(1 / 50 : ℝ), bochnerReflected u = 0 :=
          (intervalIntegral.integral_congr fun u hu => by
            rw [Set.uIcc_of_le hlo_le] at hu; exact bochnerReflected_supp_lo hu.2).trans intervalIntegral.integral_zero
        have hz2 : ∫ u in (49 / 50 : ℝ)..((((B - 1 : ℕ) : ℝ)) / X), bochnerReflected u = 0 :=
          (intervalIntegral.integral_congr fun u hu => by
            rw [Set.uIcc_of_le hhi_ge] at hu; exact bochnerReflected_supp_hi hu.1).trans intervalIntegral.integral_zero
        linarith
      have hint_eq1 : ∫ u in (1 / 50 : ℝ)..(49 / 50 : ℝ), bochnerReflected u = 1 := by
        have h1 : ∫ u in (0 : ℝ)..1, bochnerReflected u = 1 := by
          unfold bochnerReflected
          have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
            (f := SmoothExplicitFormula.bochnerKernel) (1 : ℝ)
          rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 0 = 1 by norm_num] at hcomp
          exact hcomp.trans SmoothExplicitFormula.integral_bochnerKernel
        have hc := bochnerReflected_contDiff_two.continuous
        have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable 0 (1 / 50)) (hc.intervalIntegrable (1 / 50) (49 / 50))
        have hb := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hc.intervalIntegrable 0 (49 / 50)) (hc.intervalIntegrable (49 / 50) 1)
        have hz1 : ∫ u in (0 : ℝ)..(1 / 50 : ℝ), bochnerReflected u = 0 :=
          (intervalIntegral.integral_congr fun u hu => by
            rw [Set.uIcc_of_le (by norm_num)] at hu; exact bochnerReflected_supp_lo hu.2).trans intervalIntegral.integral_zero
        have hz2 : ∫ u in (49 / 50 : ℝ)..1, bochnerReflected u = 0 :=
          (intervalIntegral.integral_congr fun u hu => by
            rw [Set.uIcc_of_le (by norm_num)] at hu; exact bochnerReflected_supp_hi hu.1).trans intervalIntegral.integral_zero
        linarith
      rw [hint1, hint_eq1, mul_one]
    calc ∑ n ∈ Finset.Ico A B, g n
        ≤ (∑ n ∈ Finset.Ico A B, ∫ t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), bochnerReflected (t / X)) +
          ∑ n ∈ Finset.Ico A B, ∫ s in (((n - 1 : ℕ) : ℝ))..(n : ℝ), |deriv bochnerReflected (s / X)| / X := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper
      _ = (∫ t in (((A - 1 : ℕ) : ℝ))..(((B - 1 : ℕ) : ℝ)), bochnerReflected (t / X)) +
          ∫ s in (((A - 1 : ℕ) : ℝ))..(((B - 1 : ℕ) : ℝ)), |deriv bochnerReflected (s / X)| / X := by
            rw [hsum_adj _ hc_g, hsum_adj _ (hc_dg.abs.div_const X)]
      _ ≤ X + 3600 := by
            rw [hint_g_eq]
            exact add_le_add le_rfl (hint_dg_le _ _ (by exact_mod_cast (by lia : A - 1 ≤ B - 1)))
  -- (2b) Error sum ∑_{n ∈ Ico A B} (R n - R (n - 1)) * g n ≤ 144000 * X^(3/4)
  have herr2 : ∑ n ∈ Finset.Ico A B, (R n - R (n - 1)) * g n ≤ 144000 * X ^ (3 / 4 : ℝ) := by
    rw [sum_by_parts_Ico (by lia) hAB R g]
    have hgA : g A = 0 := by
      dsimp only [g]
      refine bochnerReflected_supp_lo ?_
      rw [div_le_iff₀ hX_pos]; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ X / 100)]
    have hgB : g (B - 1) = 0 := by
      dsimp only [g]
      refine bochnerReflected_supp_hi ?_
      rw [le_div_iff₀ hX_pos]
      have h1 : B - 1 = Nat.floor X := by lia
      rw [h1]; linarith [Nat.lt_floor_add_one X]
    rw [hgA, hgB, mul_zero, mul_zero, sub_self, zero_add]
    have hper : ∀ n ∈ Finset.Ico A (B - 1),
        R n * (g n - g (n + 1)) ≤
          (40 * X ^ (3 / 4 : ℝ)) * ∫ s in (n : ℝ)..(((n + 1 : ℕ) : ℝ)), |deriv bochnerReflected (s / X)| / X := by
      intro n hn
      have hnA : A ≤ n := (Finset.mem_Ico.mp hn).1
      have hnB : n < B - 1 := (Finset.mem_Ico.mp hn).2
      have hn20 : (10 : ℝ) ^ (20 : ℕ) ≤ (n : ℝ) := hA_ge20.trans (by exact_mod_cast (by lia : A - 1 ≤ n))
      have hn_le_X : (n : ℝ) ≤ X :=
        (by exact_mod_cast (by lia : n ≤ Nat.floor X) : (n : ℝ) ≤ (Nat.floor X : ℝ)).trans (Nat.floor_le hX_pos.le)
      have hRn : |R n| ≤ 40 * X ^ (3 / 4 : ℝ) :=
        (SmoothExplicitFormula.abs_chebyshev_theta_sub_le
          (CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH) hn20).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_X (by norm_num)) (by norm_num))
      have hgd : |g n - g (n + 1)| ≤ ∫ s in (n : ℝ)..(((n + 1 : ℕ) : ℝ)), |deriv bochnerReflected (s / X)| / X := by
        rw [abs_sub_comm]
        exact hg_diff_le (n : ℝ) ((n + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.le_succ n)
      calc R n * (g n - g (n + 1)) ≤ |R n * (g n - g (n + 1))| := le_abs_self _
        _ = |R n| * |g n - g (n + 1)| := abs_mul _ _
        _ ≤ (40 * X ^ (3 / 4 : ℝ)) * ∫ s in (n : ℝ)..(((n + 1 : ℕ) : ℝ)), |deriv bochnerReflected (s / X)| / X :=
            mul_le_mul hRn hgd (abs_nonneg _) (by positivity)
    by_cases hemp : B - 1 ≤ A
    · rw [Finset.Ico_eq_empty (by lia), Finset.sum_empty]; positivity
    push Not at hemp
    have hsum_adj : ∑ n ∈ Finset.Ico A (B - 1),
        ∫ s in (n : ℝ)..(((n + 1 : ℕ) : ℝ)), |deriv bochnerReflected (s / X)| / X =
        ∫ s in (A : ℝ)..(((B - 1 : ℕ) : ℝ)), |deriv bochnerReflected (s / X)| / X := by
      have hB2 : ∃ k : ℕ, B - 1 = A + 1 + k := ⟨B - 1 - A - 1, by lia⟩
      rcases hB2 with ⟨k, hk⟩
      rw [hk]; clear hk
      induction k with
      | zero =>
        have hI : Finset.Ico A (A + 1) = {A} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; lia
        simp [hI]
      | succ j ih =>
        have hI : Finset.Ico A (A + 1 + (j + 1)) = insert (A + 1 + j) (Finset.Ico A (A + 1 + j)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
        rw [hI, Finset.sum_insert (by simp), ih, add_comm]
        have hsucc : A + 1 + j + 1 = A + 1 + (j + 1) := by lia
        rw [hsucc]
        exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hc_dg.abs.div_const X).intervalIntegrable _ _) ((hc_dg.abs.div_const X).intervalIntegrable _ _)
    calc ∑ n ∈ Finset.Ico A (B - 1), R n * (g n - g (n + 1))
        ≤ ∑ n ∈ Finset.Ico A (B - 1),
            (40 * X ^ (3 / 4 : ℝ)) * ∫ s in (n : ℝ)..(((n + 1 : ℕ) : ℝ)), |deriv bochnerReflected (s / X)| / X :=
          Finset.sum_le_sum hper
      _ = (40 * X ^ (3 / 4 : ℝ)) * ∑ n ∈ Finset.Ico A (B - 1),
            ∫ s in (n : ℝ)..(((n + 1 : ℕ) : ℝ)), |deriv bochnerReflected (s / X)| / X :=
          (Finset.mul_sum _ _ _).symm
      _ = (40 * X ^ (3 / 4 : ℝ)) * ∫ s in (A : ℝ)..(((B - 1 : ℕ) : ℝ)), |deriv bochnerReflected (s / X)| / X := by
          rw [hsum_adj]
      _ ≤ (40 * X ^ (3 / 4 : ℝ)) * 3600 :=
          mul_le_mul_of_nonneg_left (hint_dg_le _ _ (by exact_mod_cast hemp.le)) (by positivity)
      _ = 144000 * X ^ (3 / 4 : ℝ) := by ring
  have h3600_le : (3600 : ℝ) ≤ 6000 * X ^ (3 / 4 : ℝ) := by
    have h1 : (1 : ℝ) ≤ X ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change ∑ n ∈ (Finset.Ico A B).filter Nat.Prime, Real.log (n : ℝ) * g n ≤ _
  rw [hsplit2]; linarith

/-- Pure-`ℕ` integer-scaled `32 × 16` panel ceiling for `I_B` on `[908/10000, 1/3] × [1/3, (1-u)/2]`,
accounting for `+ 1 / 10^6` prime-reciprocal error per panel and `- 5 / 920` logarithmic shift. -/
private def bPanelTermCeil (i j : ℕ) : ℕ :=
  let ua := 21792 + 1819 * i
  let ub := 21792 + 1819 * (i + 1)
  let va := 2560000 + 1819 * (32 - i) * j
  let vb := 2560000 + 1819 * (32 - i) * (j + 1)
  let lu_num := (ub * ub - ua * ua) * 1000000 + 2 * ua * ub
  let lu_den := 2 * ua * ub * 1000000
  let lv_num := (vb * vb - va * va) * 1000000 + 2 * va * vb
  let lv_den := 2 * va * vb * 1000000
  let m_n := max (7680000 - 32 * ub - vb) (3840000 - 16 * ub)
  let d_n := 184 * m_n - 7680000
  let num := lu_num * lv_num * 1413120000
  let den := lu_den * lv_den * d_n
  (num * 1000000 + den - 1) / den

private lemma bPanelTermCeil_sum_le :
    (∑ i ∈ Finset.range 32, ∑ j ∈ Finset.range 16, bPanelTermCeil i j) ≤ 579500 := by
  decide

private lemma pow_le_pow_rpow {a : ℝ} {m n : ℕ} {q : ℝ} (ha : 1 ≤ a) (h : (m : ℝ) ≤ (n : ℝ) * q) :
    a ^ m ≤ (a ^ n) ^ q := by
  rw [← Real.rpow_natCast a m, ← Real.rpow_natCast a n, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le ha h

private lemma log_ten_pow_400_ge_920 : (920 : ℝ) ≤ Real.log ((10 : ℝ) ^ (400 : ℕ)) := by
  have h23 : (23 : ℝ) ≤ Real.log ((10 : ℝ) ^ (10 : ℕ)) := by
    have he := Real.exp_one_lt_d9
    have hpow : Real.exp (23 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ) := by
      have h1 : Real.exp (23 : ℝ) = (Real.exp 1) ^ (23 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      calc (Real.exp 1) ^ (23 : ℕ) ≤ (2718282 / 1000000 : ℝ) ^ (23 : ℕ) :=
            pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 23
        _ ≤ (10 : ℝ) ^ (10 : ℕ) := by norm_num
    have h := Real.log_le_log (Real.exp_pos 23) hpow
    rwa [Real.log_exp] at h
  have h400 : (10 : ℝ) ^ (400 : ℕ) = ((10 : ℝ) ^ (10 : ℕ)) ^ (40 : ℕ) := by rw [← pow_mul]
  rw [h400, Real.log_pow]
  push_cast; linarith

private lemma nat_ceil_div_mul_ge {a b : ℕ} (hb : 0 < b) :
    a ≤ ((a + b - 1) / b) * b := by
  have h1 := Nat.lt_mul_div_succ (a + b - 1) hb
  rw [mul_comm, Nat.succ_mul] at h1
  lia

private lemma log_ten_pow_400_le_924 : Real.log ((10 : ℝ) ^ (400 : ℕ)) ≤ 924 := by
  have h13 : Real.log ((10 : ℝ) ^ (13 : ℕ)) ≤ 30 := by
    have he := Real.exp_one_gt_d9
    have hpow : (10 : ℝ) ^ (13 : ℕ) ≤ Real.exp (30 : ℝ) := by
      have h1 : Real.exp (30 : ℝ) = (Real.exp 1) ^ (30 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      have h20 : (20 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (3 : ℕ) := by norm_num
      have h30 : ((2718 / 1000 : ℝ) ^ (3 : ℕ)) ^ (10 : ℕ) = (2718 / 1000 : ℝ) ^ (30 : ℕ) := by
        rw [← pow_mul]
      calc (10 : ℝ) ^ (13 : ℕ) ≤ (20 : ℝ) ^ (10 : ℕ) := by norm_num
        _ ≤ ((2718 / 1000 : ℝ) ^ (3 : ℕ)) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h20 10
        _ = (2718 / 1000 : ℝ) ^ (30 : ℕ) := h30
        _ ≤ (Real.exp 1) ^ (30 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 30
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_exp] at h
  rw [Real.log_pow] at h13 ⊢
  push_cast at h13 ⊢
  linarith

set_option maxHeartbeats 800000 in
/-- Sharp main-term `bTriples` upper bound at `N ≥ 10 ^ 400`, `z = ⌊N^(1/11)⌋`, `y = ⌈N^(1/3)⌉`:
`∑_{t ∈ bTriples N z y} W(N - p₁p₂p₃) ≤ (29 / 50) * N`, directly from GRH via the
`32 × 16` integer-scaled panel certificate `bPanelTermCeil_sum_le`. -/
theorem sum_bTriples_bochner_le_tail (hGRH : CitedPremises.UpstreamGRHPremise)
    {N : ℕ} (hN : 10 ^ 400 ≤ N) :
    let z := Nat.floor ((N : ℝ) ^ (1 / 11 : ℝ))
    let y := Nat.ceil ((N : ℝ) ^ (1 / 3 : ℝ))
    ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - t.1 * t.2.1 * t.2.2) ≤
      (29 / 50 : ℝ) * (N : ℝ) := by
  intro z y
  have hNR : (10 : ℝ) ^ (400 : ℕ) ≤ (N : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hN
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans hNR
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hlogN_ge920 : (920 : ℝ) ≤ Real.log (N : ℝ) :=
    log_ten_pow_400_ge_920.trans (Real.log_le_log (by positivity) hNR)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  -- Lower bound on z: N^(908/10000) ≤ z
  have hN_908_ge36 : (10 : ℝ) ^ (36 : ℕ) ≤ (N : ℝ) ^ (908 / 10000 : ℝ) :=
    (pow_le_pow_rpow (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hNR (by norm_num))
  have hz_ge_rpow : (N : ℝ) ^ (908 / 10000 : ℝ) ≤ (z : ℝ) := by
    have hgap : (11 / 10 : ℝ) ≤ (N : ℝ) ^ (12 / 110000 : ℝ) := by
      rw [Real.rpow_def_of_pos hN_pos]
      have h1 := Real.add_one_le_exp (Real.log (N : ℝ) * (12 / 110000 : ℝ))
      linarith
    have hmul : (N : ℝ) ^ (908 / 10000 : ℝ) + 1 ≤ (N : ℝ) ^ (1 / 11 : ℝ) := by
      have hprod : (N : ℝ) ^ (908 / 10000 : ℝ) * (N : ℝ) ^ (12 / 110000 : ℝ) = (N : ℝ) ^ (1 / 11 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have hge10 : (10 : ℝ) ≤ (N : ℝ) ^ (908 / 10000 : ℝ) := le_trans (by norm_num) hN_908_ge36
      have hle := mul_le_mul_of_nonneg_left hgap (Real.rpow_nonneg hN_pos.le (908 / 10000 : ℝ))
      linarith
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 11 : ℝ))
    dsimp only [z]; linarith
  have hy_ge3 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := Nat.le_ceil _
  have hN13_ge133 : (10 : ℝ) ^ (133 : ℕ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    (pow_le_pow_rpow (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hNR (by norm_num))
  -- Define 32 × 16 rational grid endpoints
  let ua_r : ℕ → ℝ := fun i => ((21792 + 1819 * i : ℕ) : ℝ) / 240000
  let ub_r : ℕ → ℝ := fun i => ((21792 + 1819 * (i + 1) : ℕ) : ℝ) / 240000
  let va_r : ℕ → ℕ → ℝ := fun i j => ((2560000 + 1819 * (32 - i) * j : ℕ) : ℝ) / 7680000
  let vb_r : ℕ → ℕ → ℝ := fun i j => ((2560000 + 1819 * (32 - i) * (j + 1) : ℕ) : ℝ) / 7680000
  let P1_pan : ℕ → Finset ℕ := fun i =>
    (Finset.Ico (Nat.ceil ((N : ℝ) ^ (ua_r i))) (Nat.ceil ((N : ℝ) ^ (ub_r i)))).filter Nat.Prime
  let P2_pan : ℕ → ℕ → Finset ℕ := fun i j =>
    (Finset.Ico (Nat.ceil ((N : ℝ) ^ (va_r i j))) (Nat.ceil ((N : ℝ) ^ (vb_r i j)))).filter Nat.Prime
  -- Step 1: Cover pairs (p₁, p₂) of bTriples by the 32 × 16 panels and bound inner p₃ sum
  let Pairs := ((Finset.Ico z y).filter Nat.Prime ×ˢ (Finset.Ico y N).filter Nat.Prime).filter
    (fun pq => pq.1 * pq.2 * pq.2 < N)
  have hfib_p12 :
      ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
          External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - t.1 * t.2.1 * t.2.2) ≤
        ∑ pq ∈ Pairs,
          ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
            External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) := by
    have hmap : ∀ t ∈ BuchstabSwitchingK2.bTriples N z y, (t.1, t.2.1) ∈ Pairs := by
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      have hprod := Finset.mem_product.mp ht'.1
      have hprod2 := Finset.mem_product.mp hprod.2
      have hp23 : t.2.1 ≤ t.2.2 := ht'.2.1
      have hlt : t.1 * t.2.1 * t.2.2 < N := ht'.2.2.2.2.2.2.2.2
      have hlt2 : t.1 * t.2.1 * t.2.1 < N :=
        lt_of_le_of_lt (Nat.mul_le_mul_left (t.1 * t.2.1) hp23) hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hprod.1, ht'.2.2.1⟩, Finset.mem_filter.mpr ⟨hprod2.1, ht'.2.2.2.1⟩⟩, hlt2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_le_sum fun pq _ => ?_
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => t.2.2)
        ((BuchstabSwitchingK2.bTriples N z y).filter (fun t => (t.1, t.2.1) = pq) : Set (ℕ × ℕ × ℕ)) := by
      intro a ha b hb heq
      dsimp only at heq
      have hae := (Finset.mem_filter.mp ha).2
      have hbe := (Finset.mem_filter.mp hb).2
      have h12 : (a.1, a.2.1) = (b.1, b.2.1) := hae.trans hbe.symm
      exact Prod.ext (Prod.mk.inj h12).1 (Prod.ext (Prod.mk.inj h12).2 heq)
    have himg_sub : ((BuchstabSwitchingK2.bTriples N z y).filter (fun t => (t.1, t.2.1) = pq)).image
        (fun t => t.2.2) ⊆ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N) := by
      intro p₃ hp₃
      rcases Finset.mem_image.mp hp₃ with ⟨t, ht, rfl⟩
      have ht' := Finset.mem_filter.mp ht
      have hbt := Finset.mem_filter.mp ht'.1
      have hp3_pr : t.2.2.Prime := hbt.2.2.2.2.1
      have hp3_lt : t.2.2 < N := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_product.mp hbt.1).2).2).2
      have hlt : t.1 * t.2.1 * t.2.2 < N := hbt.2.2.2.2.2.2.2.2
      rw [← (Prod.mk.inj ht'.2).1, ← (Prod.mk.inj ht'.2).2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp3_pr.two_le, hp3_lt⟩, hp3_pr, hlt⟩
    have hrew : ∑ t ∈ (BuchstabSwitchingK2.bTriples N z y).filter (fun t => (t.1, t.2.1) = pq),
          External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - t.1 * t.2.1 * t.2.2) =
        ∑ p₃ ∈ ((BuchstabSwitchingK2.bTriples N z y).filter (fun t => (t.1, t.2.1) = pq)).image (fun t => t.2.2),
          External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun t ht => ?_
      have he := (Finset.mem_filter.mp ht).2
      rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ =>
      External.smoothedPrimeWeight_nonneg SmoothExplicitFormula.bochnerKernel_admissible N _
  -- Step 2: Panel covering of Pairs
  have hcov_Pairs : Pairs ⊆ (Finset.range 32 ×ˢ Finset.range 16).biUnion
      (fun ij => (P1_pan ij.1 ×ˢ P2_pan ij.1 ij.2).filter (fun pq => pq.1 * pq.2 * pq.2 < N)) := by
    intro pq hpq
    rcases Finset.mem_filter.mp hpq with ⟨hprod, hlt2⟩
    rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hp1_ico, hp1_pr⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hp2_ico, hp2_pr⟩
    have hp1_lo : (N : ℝ) ^ (ua_r 0) ≤ (pq.1 : ℝ) := by
      have h0 : ua_r 0 = 908 / 10000 := by dsimp only [ua_r]; norm_num
      rw [h0]; exact hz_ge_rpow.trans (by exact_mod_cast (Finset.mem_Ico.mp hp1_ico).1)
    have hp1_hi : (pq.1 : ℝ) < (N : ℝ) ^ (ub_r 31) := by
      have h31 : ub_r 31 = 1 / 3 := by dsimp only [ub_r]; norm_num
      rw [h31]; exact Nat.lt_ceil.mp (Finset.mem_Ico.mp hp1_ico).2
    -- Pick unique panel index i < 32 via floor
    have hex_i : ∃ i ∈ Finset.range 32, (N : ℝ) ^ (ua_r i) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (N : ℝ) ^ (ub_r i) := by
      have hstep : ∀ k : ℕ, k ≤ 32 → (N : ℝ) ^ (ua_r 0) ≤ (pq.1 : ℝ) → (pq.1 : ℝ) < (N : ℝ) ^ (ua_r k) →
          ∃ i ∈ Finset.range k, (N : ℝ) ^ (ua_r i) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (N : ℝ) ^ (ub_r i) := by
        intro k
        induction k with
        | zero => intro _ h1 h2; linarith
        | succ m ih =>
          intro hm hlo hhi
          by_cases hlt : (pq.1 : ℝ) < (N : ℝ) ^ (ua_r m)
          · rcases ih (by lia) hlo hlt with ⟨i, hi, h1, h2⟩
            exact ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; lia), h1, h2⟩
          · push Not at hlt
            have heq : ub_r m = ua_r (m + 1) := rfl
            exact ⟨m, Finset.mem_range.mpr (by lia), hlt, heq ▸ hhi⟩
      have h32 : ua_r 32 = ub_r 31 := rfl
      exact hstep 32 le_rfl hp1_lo (h32 ▸ hp1_hi)
    rcases hex_i with ⟨i, hi, hp1_ge_i, hp1_lt_i⟩
    have hp2_lo : (N : ℝ) ^ (va_r i 0) ≤ (pq.2 : ℝ) := by
      have h0 : va_r i 0 = 1 / 3 := by dsimp only [va_r]; norm_num
      rw [h0]; exact hy_ge3.trans (by exact_mod_cast (Finset.mem_Ico.mp hp2_ico).1)
    have hp2_hi : (pq.2 : ℝ) < (N : ℝ) ^ (vb_r i 15) := by
      have hi32 : i < 32 := Finset.mem_range.mp hi
      have h15 : vb_r i 15 = (1 - ua_r i) / 2 := by
        dsimp only [vb_r, ua_r]
        have hsub : ((32 - i : ℕ) : ℝ) = 32 - (i : ℝ) := by rw [Nat.cast_sub hi32.le]; norm_num
        push_cast; rw [hsub]; ring
      rw [h15]
      have hsq : ((pq.2 : ℝ)) ^ 2 < (N : ℝ) ^ (1 - ua_r i) := by
        have hltR : ((pq.1 : ℝ) * ((pq.2 : ℝ) ^ 2)) < (N : ℝ) := by
          have : ((pq.1 * pq.2 * pq.2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hlt2
          rw [Nat.cast_mul, Nat.cast_mul] at this; linarith
        have hprod : (N : ℝ) ^ (ua_r i) * (pq.2 : ℝ) ^ 2 < (N : ℝ) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp1_ge_i (sq_nonneg _)) hltR
        have hdiv : (pq.2 : ℝ) ^ 2 < (N : ℝ) / (N : ℝ) ^ (ua_r i) :=
          (lt_div_iff₀ (Real.rpow_pos_of_pos hN_pos _)).mpr (by linarith)
        have hpow : (N : ℝ) / (N : ℝ) ^ (ua_r i) = (N : ℝ) ^ (1 - ua_r i) := by
          rw [Real.rpow_sub hN_pos, Real.rpow_one]
        rwa [hpow] at hdiv
      have hsq_rhs : ((N : ℝ) ^ ((1 - ua_r i) / 2)) ^ (2 : ℕ) = (N : ℝ) ^ (1 - ua_r i) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; norm_num
      have hlt_sq : (pq.2 : ℝ) ^ (2 : ℕ) < ((N : ℝ) ^ ((1 - ua_r i) / 2)) ^ (2 : ℕ) :=
        hsq_rhs.symm ▸ hsq
      exact lt_of_pow_lt_pow_left₀ 2 (Real.rpow_nonneg hN_pos.le _) hlt_sq
    have hex_j : ∃ j ∈ Finset.range 16, (N : ℝ) ^ (va_r i j) ≤ (pq.2 : ℝ) ∧ (pq.2 : ℝ) < (N : ℝ) ^ (vb_r i j) := by
      have hstep : ∀ k : ℕ, k ≤ 16 → (N : ℝ) ^ (va_r i 0) ≤ (pq.2 : ℝ) → (pq.2 : ℝ) < (N : ℝ) ^ (va_r i k) →
          ∃ j ∈ Finset.range k, (N : ℝ) ^ (va_r i j) ≤ (pq.2 : ℝ) ∧ (pq.2 : ℝ) < (N : ℝ) ^ (vb_r i j) := by
        intro k
        induction k with
        | zero => intro _ h1 h2; linarith
        | succ m ih =>
          intro hm hlo hhi
          by_cases hlt : (pq.2 : ℝ) < (N : ℝ) ^ (va_r i m)
          · rcases ih (by lia) hlo hlt with ⟨j, hj, h1, h2⟩
            exact ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; lia), h1, h2⟩
          · push Not at hlt
            have heq : vb_r i m = va_r i (m + 1) := rfl
            exact ⟨m, Finset.mem_range.mpr (by lia), hlt, heq ▸ hhi⟩
      have h16 : va_r i 16 = vb_r i 15 := rfl
      exact hstep 16 le_rfl hp2_lo (h16 ▸ hp2_hi)
    rcases hex_j with ⟨j, hj, hp2_ge_j, hp2_lt_j⟩
    refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hlt2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hp1_ge_i, Nat.lt_ceil.mpr hp1_lt_i⟩, hp1_pr⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hp2_ge_j, Nat.lt_ceil.mpr hp2_lt_j⟩, hp2_pr⟩
  -- Step 3: Per-panel upper bound ≤ (1 + 1 / 10^6) * (bPanelTermCeil i j / 10^6) * N
  have hlog50_lt4 : Real.log 50 < 4 := by
    have he := Real.exp_one_gt_d9
    have hpow : (50 : ℝ) < Real.exp 4 := by
      have h4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc (50 : ℝ) < (271 / 100 : ℝ) ^ (4 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have h := Real.log_lt_log (by norm_num) hpow
    rwa [Real.log_exp] at h
  have hper_panel : ∀ ij ∈ Finset.range 32 ×ˢ Finset.range 16,
      ∑ pq ∈ (P1_pan ij.1 ×ˢ P2_pan ij.1 ij.2).filter (fun pq => pq.1 * pq.2 * pq.2 < N),
          ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
            External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) ≤
        ((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ)) * ((bPanelTermCeil ij.1 ij.2 : ℝ) / 10 ^ 6) := by
    rintro ⟨i, j⟩ hij
    have hi32 : i < 32 := Finset.mem_range.mp (Finset.mem_product.mp hij).1
    have hj16 : j < 16 := Finset.mem_range.mp (Finset.mem_product.mp hij).2
    set ua_n : ℕ := 21792 + 1819 * i
    set ub_n : ℕ := 21792 + 1819 * (i + 1)
    set va_n : ℕ := 2560000 + 1819 * (32 - i) * j
    set vb_n : ℕ := 2560000 + 1819 * (32 - i) * (j + 1)
    set m_n : ℕ := max (7680000 - 32 * ub_n - vb_n) (3840000 - 16 * ub_n)
    set d_n : ℕ := 184 * m_n - 7680000
    have hua_ge : 21792 ≤ ua_n := by dsimp only [ua_n]; lia
    have hub_le : ub_n ≤ 80000 := by dsimp only [ub_n]; lia
    have hva_ge : 2560000 ≤ va_n := by dsimp only [va_n]; lia
    have hvb_le : vb_n ≤ 7680000 := by
      dsimp only [vb_n]
      have h1 : (32 - i) * (j + 1) ≤ 32 * 16 := Nat.mul_le_mul (by lia) (by lia)
      lia
    have h3840_gt : 2560000 ≤ 3840000 - 16 * ub_n := by lia
    have hm_ge : 2560000 ≤ m_n := le_trans h3840_gt (le_max_right _ _)
    have hd_pos_nat : 0 < d_n := by dsimp only [d_n]; lia
    set denom : ℝ := (d_n : ℝ) / 1413120000
    have hdenom_pos : 0 < denom := by dsimp only [denom]; exact div_pos (Nat.cast_pos.mpr hd_pos_nat) (by norm_num)
    have hdenom_eq : denom = max (1 - ub_r i - vb_r i j) ((1 - ub_r i) / 2) - 5 / 920 := by
      have hm_eq : (m_n : ℝ) / 7680000 = max (1 - ub_r i - vb_r i j) ((1 - ub_r i) / 2) := by
        have h1 : ((3840000 - 16 * ub_n : ℕ) : ℝ) / 7680000 = (1 - ub_r i) / 2 := by
          rw [Nat.cast_sub (by lia : 16 * ub_n ≤ 3840000), Nat.cast_mul]
          dsimp only [ub_r, ub_n]; push_cast; ring
        have h2 : max (1 - ub_r i - vb_r i j) ((1 - ub_r i) / 2) =
            max (((7680000 - 32 * ub_n - vb_n : ℕ) : ℝ) / 7680000) ((1 - ub_r i) / 2) := by
          by_cases hle : 32 * ub_n + vb_n ≤ 7680000
          · congr 1
            rw [Nat.cast_sub (by lia : vb_n ≤ 7680000 - 32 * ub_n), Nat.cast_sub (by lia : 32 * ub_n ≤ 7680000),
              Nat.cast_mul]
            dsimp only [ub_r, vb_r, ub_n, vb_n]; push_cast; ring
          · push Not at hle
            have hzero : 7680000 - 32 * ub_n - vb_n = 0 := by lia
            rw [hzero, Nat.cast_zero, zero_div]
            have hneg : 1 - ub_r i - vb_r i j ≤ 0 := by
              have hltR : (7680000 : ℝ) < ((32 * ub_n + vb_n : ℕ) : ℝ) := by exact_mod_cast hle
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hltR
              have hub_eq : ub_r i = (ub_n : ℝ) / 240000 := rfl
              have hvb_eq : vb_r i j = (vb_n : ℝ) / 7680000 := rfl
              rw [hub_eq, hvb_eq]; linarith
            have hpos2 : 0 ≤ (1 - ub_r i) / 2 := by
              have hub_eq : ub_r i = (ub_n : ℝ) / 240000 := rfl
              have : (ub_n : ℝ) ≤ 80000 := by exact_mod_cast hub_le
              rw [hub_eq]; linarith
            rw [max_eq_right (hneg.trans hpos2), max_eq_right hpos2]
        have hmax_div : max (((7680000 - 32 * ub_n - vb_n : ℕ) : ℝ) / 7680000)
              (((3840000 - 16 * ub_n : ℕ) : ℝ) / 7680000) = (m_n : ℝ) / 7680000 := by
          dsimp only [m_n]
          rcases le_total (7680000 - 32 * ub_n - vb_n) (3840000 - 16 * ub_n) with h | h
          · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))]
          · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))]
        rw [h2, ← h1, hmax_div]
      dsimp only [denom, d_n]
      rw [Nat.cast_sub (by lia : 7680000 ≤ 184 * m_n), Nat.cast_mul]
      push_cast
      have hdiv : ((184 : ℝ) * (m_n : ℝ) - 7680000) / 1413120000 = (m_n : ℝ) / 7680000 - 5 / 920 := by ring
      rw [hdiv, hm_eq]
    -- Per-(p₁, p₂) bound inside panel (i, j)
    have hper_pq : ∀ pq ∈ (P1_pan i ×ˢ P2_pan i j).filter (fun pq => pq.1 * pq.2 * pq.2 < N),
        ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
            External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) ≤
          ((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ) / denom) * ((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ)) := by
      intro pq hpq
      rcases Finset.mem_filter.mp hpq with ⟨hprod, hlt2⟩
      rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
      have hp1_pr := (Finset.mem_filter.mp hp1).2
      have hp2_pr := (Finset.mem_filter.mp hp2).2
      have hp1_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1
      have hp2_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1
      have hp1_lt : (pq.1 : ℝ) < (N : ℝ) ^ (ub_r i) := Nat.lt_ceil.mp hp1_ico.2
      have hp2_lt : (pq.2 : ℝ) < (N : ℝ) ^ (vb_r i j) := Nat.lt_ceil.mp hp2_ico.2
      have hp2_ge : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (pq.2 : ℝ) := by
        have hle_v : (1 / 3 : ℝ) ≤ va_r i j := by
          have hva_eq : va_r i j = (va_n : ℝ) / 7680000 := rfl
          have : (2560000 : ℝ) ≤ (va_n : ℝ) := by exact_mod_cast hva_ge
          rw [hva_eq]; linarith
        exact (Real.rpow_le_rpow_of_exponent_le hN1 hle_v).trans
          ((Nat.le_ceil _).trans (by exact_mod_cast hp2_ico.1))
      set m : ℕ := pq.1 * pq.2
      have hm_pos : 1 ≤ m := Nat.mul_pos hp1_pr.pos hp2_pr.pos
      set X : ℝ := (N : ℝ) / (m : ℝ)
      have hX_gt_p2 : (pq.2 : ℝ) < X := by
        dsimp only [X, m]; rw [lt_div_iff₀ (by exact_mod_cast hm_pos), Nat.cast_mul]
        have hltR : ((pq.1 * pq.2 * pq.2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hlt2
        rw [Nat.cast_mul, Nat.cast_mul] at hltR; linarith
      have hX_ge133 : (10 : ℝ) ^ (133 : ℕ) ≤ X := hN13_ge133.trans (hp2_ge.trans hX_gt_p2.le)
      have hX_ge23 : (10 : ℝ) ^ (23 : ℕ) ≤ X := le_trans (by norm_num) hX_ge133
      have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge133
      have hp3 := sum_p3_bochner_le_of_grh hGRH (by lia) hm_pos hX_ge23
      -- Bound X + 150000 * X^(3/4) ≤ (1 + 1/10^6) * X
      have hX_err : X + 150000 * X ^ (3 / 4 : ℝ) ≤ (1 + 1 / 10 ^ 6 : ℝ) * X := by
        have h14 : (150000 * 10 ^ 6 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
          have hpow4 : (150000 * 10 ^ 6 : ℝ) ^ (4 : ℕ) ≤ X := le_trans (by norm_num) hX_ge133
          calc (150000 * 10 ^ 6 : ℝ) = ((150000 * 10 ^ 6 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_natCast (150000 * 10 ^ 6 : ℝ) 4, ← Real.rpow_mul (by positivity)]; norm_num
            _ ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
        have hprod : X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) = X := by rw [← Real.rpow_add hX_pos]; norm_num
        have hmul := mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hX_pos.le (3 / 4 : ℝ))
        linarith
      -- Lower bound log(X / 50) ≥ denom * log N
      have hlogX50_ge : denom * Real.log (N : ℝ) ≤ Real.log (X / 50) := by
        have hp1_pos : (0 : ℝ) < (pq.1 : ℝ) := by exact_mod_cast hp1_pr.pos
        have hp2_pos : (0 : ℝ) < (pq.2 : ℝ) := by exact_mod_cast hp2_pr.pos
        have hlogp1 : Real.log (pq.1 : ℝ) ≤ ub_r i * Real.log (N : ℝ) := by
          have h := Real.log_le_log hp1_pos hp1_lt.le
          rwa [Real.log_rpow hN_pos] at h
        have hlogp2 : Real.log (pq.2 : ℝ) ≤ vb_r i j * Real.log (N : ℝ) := by
          have h := Real.log_le_log hp2_pos hp2_lt.le
          rwa [Real.log_rpow hN_pos] at h
        have hlogX_eq : Real.log X = Real.log (N : ℝ) - Real.log (pq.1 : ℝ) - Real.log (pq.2 : ℝ) := by
          dsimp only [X, m]
          rw [Nat.cast_mul, Real.log_div hN_pos.ne' (mul_pos hp1_pos hp2_pos).ne',
            Real.log_mul hp1_pos.ne' hp2_pos.ne']; ring
        have hlogX_ge1 : (1 - ub_r i - vb_r i j) * Real.log (N : ℝ) ≤ Real.log X := by linarith
        have hlogX_ge2 : ((1 - ub_r i) / 2) * Real.log (N : ℝ) ≤ Real.log X := by
          have hlt_log : Real.log (pq.2 : ℝ) ≤ Real.log X := Real.log_le_log hp2_pos hX_gt_p2.le
          linarith
        have hlogX_max : max (1 - ub_r i - vb_r i j) ((1 - ub_r i) / 2) * Real.log (N : ℝ) ≤ Real.log X := by
          rcases le_total (1 - ub_r i - vb_r i j) ((1 - ub_r i) / 2) with h | h
          · rw [max_eq_right h]; exact hlogX_ge2
          · rw [max_eq_left h]; exact hlogX_ge1
        rw [Real.log_div hX_pos.ne' (by norm_num), hdenom_eq]
        have h5 : Real.log 50 ≤ (5 / 920 : ℝ) * Real.log (N : ℝ) := by linarith
        linarith
      have hrat : Real.log (N : ℝ) / Real.log (X / 50) ≤ 1 / denom := by
        rw [div_le_div_iff₀ (lt_of_lt_of_le (mul_pos hdenom_pos hlogN_pos) hlogX50_ge) hdenom_pos]
        linarith
      refine hp3.trans ?_
      calc (Real.log (N : ℝ) / Real.log (X / 50)) * (X + 150000 * X ^ (3 / 4 : ℝ))
          ≤ (1 / denom) * ((1 + 1 / 10 ^ 6 : ℝ) * X) :=
            mul_le_mul hrat hX_err (by positivity) (by positivity)
        _ = ((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ) / denom) * ((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ)) := by
            dsimp only [X, m]; rw [Nat.cast_mul]; ring
    -- Bound panel prime-reciprocal sums via sum_prime_inv_Ico_le_of_grh + real_log_le_half_sub_inv
    have hS1_pan : ∑ p₁ ∈ P1_pan i, (1 : ℝ) / (p₁ : ℝ) ≤
        ((ub_r i / ua_r i - ua_r i / ub_r i) / 2 + 1 / 10 ^ 6) := by
      have hua_pos : 0 < ua_r i := by
        dsimp only [ua_r]; exact div_pos (by exact_mod_cast (by lia : 0 < ua_n)) (by norm_num)
      have hub_ge : ua_r i ≤ ub_r i := by
        dsimp only [ua_r, ub_r]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by lia : ua_n ≤ ub_n)) (by norm_num)
      have ha_ge36 : (10 : ℝ) ^ (36 : ℕ) ≤ (N : ℝ) ^ (ua_r i) :=
        hN_908_ge36.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by
          have hua_eq : ua_r i = (ua_n : ℝ) / 240000 := rfl
          have : (21792 : ℝ) ≤ (ua_n : ℝ) := by exact_mod_cast hua_ge
          rw [hua_eq]; linarith))
      have ha_ge21 : (10 : ℝ) ^ (21 : ℕ) ≤ (N : ℝ) ^ (ua_r i) := le_trans (by norm_num) ha_ge36
      have hle_ab : (N : ℝ) ^ (ua_r i) ≤ (N : ℝ) ^ (ub_r i) :=
        Real.rpow_le_rpow_of_exponent_le hN1 hub_ge
      have hgrh := sum_prime_inv_Ico_le_of_grh hGRH ha_ge21 hle_ab
      have hrat_eq : Real.log ((N : ℝ) ^ (ub_r i)) / Real.log ((N : ℝ) ^ (ua_r i)) = ub_r i / ua_r i := by
        rw [Real.log_rpow hN_pos, Real.log_rpow hN_pos]
        field_simp [hlogN_pos.ne', hua_pos.ne']
      rw [hrat_eq] at hgrh
      have hlog_ub : Real.log (ub_r i / ua_r i) ≤ (ub_r i / ua_r i - ua_r i / ub_r i) / 2 := by
        have h1 := real_log_le_half_sub_inv ((one_le_div hua_pos).mpr hub_ge)
        rwa [one_div_div] at h1
      have herr_le : 500 / (((N : ℝ) ^ (ua_r i)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (ua_r i))) ≤ 1 / 10 ^ 6 := by
        have h14 : (10 : ℝ) ^ (9 : ℕ) ≤ ((N : ℝ) ^ (ua_r i)) ^ (1 / 4 : ℝ) :=
          (pow_le_pow_rpow (by norm_num) (by norm_num)).trans
            (Real.rpow_le_rpow (by positivity) ha_ge36 (by norm_num))
        have hlg : (1 : ℝ) ≤ Real.log ((N : ℝ) ^ (ua_r i)) := by
          rw [Real.log_rpow hN_pos]
          have hua_ge_r : (908 / 10000 : ℝ) ≤ ua_r i := by
            have hua_eq : ua_r i = (ua_n : ℝ) / 240000 := rfl
            have : (21792 : ℝ) ≤ (ua_n : ℝ) := by exact_mod_cast hua_ge
            rw [hua_eq]; linarith
          calc (1 : ℝ) ≤ (908 / 10000 : ℝ) * 920 := by norm_num
            _ ≤ ua_r i * Real.log (N : ℝ) := mul_le_mul hua_ge_r hlogN_ge920 (by norm_num) hua_pos.le
        have hprod : (10 : ℝ) ^ (9 : ℕ) ≤ ((N : ℝ) ^ (ua_r i)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (ua_r i)) := by
          calc (10 : ℝ) ^ (9 : ℕ) = (10 : ℝ) ^ (9 : ℕ) * 1 := by ring
            _ ≤ ((N : ℝ) ^ (ua_r i)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (ua_r i)) :=
                mul_le_mul h14 hlg zero_le_one (by positivity)
        rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hprod) (by norm_num)]
        linarith
      exact hgrh.trans (by linarith)
    have hS2_pan : ∑ p₂ ∈ P2_pan i j, (1 : ℝ) / (p₂ : ℝ) ≤
        ((vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 + 1 / 10 ^ 6) := by
      have hva_pos : 0 < va_r i j := by
        dsimp only [va_r]; exact div_pos (by exact_mod_cast (by lia : 0 < va_n)) (by norm_num)
      have hvb_ge : va_r i j ≤ vb_r i j := by
        dsimp only [va_r, vb_r]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by lia : va_n ≤ vb_n)) (by norm_num)
      have ha_ge133 : (10 : ℝ) ^ (133 : ℕ) ≤ (N : ℝ) ^ (va_r i j) :=
        hN13_ge133.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by
          have hva_eq : va_r i j = (va_n : ℝ) / 7680000 := rfl
          have : (2560000 : ℝ) ≤ (va_n : ℝ) := by exact_mod_cast hva_ge
          rw [hva_eq]; linarith))
      have ha_ge21 : (10 : ℝ) ^ (21 : ℕ) ≤ (N : ℝ) ^ (va_r i j) := le_trans (by norm_num) ha_ge133
      have hle_ab : (N : ℝ) ^ (va_r i j) ≤ (N : ℝ) ^ (vb_r i j) :=
        Real.rpow_le_rpow_of_exponent_le hN1 hvb_ge
      have hgrh := sum_prime_inv_Ico_le_of_grh hGRH ha_ge21 hle_ab
      have hrat_eq : Real.log ((N : ℝ) ^ (vb_r i j)) / Real.log ((N : ℝ) ^ (va_r i j)) = vb_r i j / va_r i j := by
        rw [Real.log_rpow hN_pos, Real.log_rpow hN_pos]
        field_simp [hlogN_pos.ne', hva_pos.ne']
      rw [hrat_eq] at hgrh
      have hlog_vb : Real.log (vb_r i j / va_r i j) ≤ (vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 := by
        have h1 := real_log_le_half_sub_inv ((one_le_div hva_pos).mpr hvb_ge)
        rwa [one_div_div] at h1
      have herr_le : 500 / (((N : ℝ) ^ (va_r i j)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (va_r i j))) ≤ 1 / 10 ^ 6 := by
        have h14 : (10 : ℝ) ^ (9 : ℕ) ≤ ((N : ℝ) ^ (va_r i j)) ^ (1 / 4 : ℝ) := by
          have h36 : (10 : ℝ) ^ (36 : ℕ) ≤ (N : ℝ) ^ (va_r i j) := le_trans (by norm_num) ha_ge133
          exact (pow_le_pow_rpow (by norm_num) (by norm_num)).trans
            (Real.rpow_le_rpow (by positivity) h36 (by norm_num))
        have hlg : (1 : ℝ) ≤ Real.log ((N : ℝ) ^ (va_r i j)) := by
          rw [Real.log_rpow hN_pos]
          have hva_ge_r : (1 / 3 : ℝ) ≤ va_r i j := by
            have hva_eq : va_r i j = (va_n : ℝ) / 7680000 := rfl
            have : (2560000 : ℝ) ≤ (va_n : ℝ) := by exact_mod_cast hva_ge
            rw [hva_eq]; linarith
          calc (1 : ℝ) ≤ (1 / 3 : ℝ) * 920 := by norm_num
            _ ≤ va_r i j * Real.log (N : ℝ) := mul_le_mul hva_ge_r hlogN_ge920 (by norm_num) hva_pos.le
        have hprod : (10 : ℝ) ^ (9 : ℕ) ≤ ((N : ℝ) ^ (va_r i j)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (va_r i j)) := by
          calc (10 : ℝ) ^ (9 : ℕ) = (10 : ℝ) ^ (9 : ℕ) * 1 := by ring
            _ ≤ ((N : ℝ) ^ (va_r i j)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (va_r i j)) :=
                mul_le_mul h14 hlg zero_le_one (by positivity)
        rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hprod) (by norm_num)]
        linarith
      exact hgrh.trans (by linarith)
    -- Match the rational panel value against bPanelTermCeil i j / 10^6
    have hceil_bound :
        (((ub_r i / ua_r i - ua_r i / ub_r i) / 2 + 1 / 10 ^ 6) *
          ((vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 + 1 / 10 ^ 6)) / denom ≤
        (bPanelTermCeil i j : ℝ) / 10 ^ 6 := by
      set lu_num : ℕ := (ub_n * ub_n - ua_n * ua_n) * 1000000 + 2 * ua_n * ub_n
      set lu_den : ℕ := 2 * ua_n * ub_n * 1000000
      set lv_num : ℕ := (vb_n * vb_n - va_n * va_n) * 1000000 + 2 * va_n * vb_n
      set lv_den : ℕ := 2 * va_n * vb_n * 1000000
      set num : ℕ := lu_num * lv_num * 1413120000
      set den : ℕ := lu_den * lv_den * d_n
      have hlu_den_pos : 0 < lu_den := by dsimp only [lu_den, ua_n, ub_n]; positivity
      have hlv_den_pos : 0 < lv_den := by dsimp only [lv_den, va_n, vb_n]; positivity
      have hden_pos : 0 < den := Nat.mul_pos (Nat.mul_pos hlu_den_pos hlv_den_pos) hd_pos_nat
      have hlu_eq : (ub_r i / ua_r i - ua_r i / ub_r i) / 2 + 1 / 10 ^ 6 = (lu_num : ℝ) / (lu_den : ℝ) := by
        have hua_ne : (ua_n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
        have hub_ne : (ub_n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
        have hsq_le : ua_n * ua_n ≤ ub_n * ub_n := Nat.mul_le_mul (by lia) (by lia)
        have hua_eq : ua_r i = (ua_n : ℝ) / 240000 := rfl
        have hub_eq : ub_r i = (ub_n : ℝ) / 240000 := rfl
        have hlu_cast : (lu_num : ℝ) = ((ub_n : ℝ) * (ub_n : ℝ) - (ua_n : ℝ) * (ua_n : ℝ)) * 1000000 +
            2 * (ua_n : ℝ) * (ub_n : ℝ) := by
          dsimp only [lu_num]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsq_le]; push_cast; ring
        have hden_cast : (lu_den : ℝ) = 2 * (ua_n : ℝ) * (ub_n : ℝ) * 1000000 := by
          dsimp only [lu_den]; push_cast; ring
        rw [hua_eq, hub_eq, hlu_cast, hden_cast]; field_simp [hua_ne, hub_ne]; ring
      have hlv_eq : (vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 + 1 / 10 ^ 6 = (lv_num : ℝ) / (lv_den : ℝ) := by
        have hva_ne : (va_n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
        have hvb_ne : (vb_n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
        have hsq_le : va_n * va_n ≤ vb_n * vb_n := Nat.mul_le_mul (by lia) (by lia)
        have hva_eq : va_r i j = (va_n : ℝ) / 7680000 := rfl
        have hvb_eq : vb_r i j = (vb_n : ℝ) / 7680000 := rfl
        have hlv_cast : (lv_num : ℝ) = ((vb_n : ℝ) * (vb_n : ℝ) - (va_n : ℝ) * (va_n : ℝ)) * 1000000 +
            2 * (va_n : ℝ) * (vb_n : ℝ) := by
          dsimp only [lv_num]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsq_le]; push_cast; ring
        have hden_cast : (lv_den : ℝ) = 2 * (va_n : ℝ) * (vb_n : ℝ) * 1000000 := by
          dsimp only [lv_den]; push_cast; ring
        rw [hva_eq, hvb_eq, hlv_cast, hden_cast]; field_simp [hva_ne, hvb_ne]; ring
      have hfrac_eq : (((ub_r i / ua_r i - ua_r i / ub_r i) / 2 + 1 / 10 ^ 6) *
            ((vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 + 1 / 10 ^ 6)) / denom =
          (num : ℝ) / (den : ℝ) := by
        rw [hlu_eq, hlv_eq]
        dsimp only [denom, num, den]; push_cast
        field_simp [(Nat.cast_pos.mpr hlu_den_pos).ne', (Nat.cast_pos.mpr hlv_den_pos).ne',
          (Nat.cast_pos.mpr hd_pos_nat).ne']
      rw [hfrac_eq]
      have hceil_nat : num * 1000000 ≤ bPanelTermCeil i j * den := by
        dsimp only [bPanelTermCeil]
        exact nat_ceil_div_mul_ge hden_pos
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hden_pos) (by norm_num)]
      have : ((num * 1000000 : ℕ) : ℝ) ≤ ((bPanelTermCeil i j * den : ℕ) : ℝ) := by exact_mod_cast hceil_nat
      push_cast at this; linarith
    calc ∑ pq ∈ (P1_pan i ×ˢ P2_pan i j).filter (fun pq => pq.1 * pq.2 * pq.2 < N),
            ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
              External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃)
        ≤ ∑ pq ∈ (P1_pan i ×ˢ P2_pan i j).filter (fun pq => pq.1 * pq.2 * pq.2 < N),
            ((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ) / denom) * ((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ)) :=
          Finset.sum_le_sum hper_pq
      _ ≤ ∑ pq ∈ P1_pan i ×ˢ P2_pan i j,
            ((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ) / denom) * ((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = ((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ) / denom) *
            ((∑ p₁ ∈ P1_pan i, (1 : ℝ) / (p₁ : ℝ)) * (∑ p₂ ∈ P2_pan i j, (1 : ℝ) / (p₂ : ℝ))) := by
          rw [Finset.sum_product]
          have h1 : ∀ p₁ ∈ P1_pan i,
              ∑ p₂ ∈ P2_pan i j,
                ((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ) / denom) * ((1 : ℝ) / (p₁ : ℝ)) * ((1 : ℝ) / (p₂ : ℝ)) =
              (((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ) / denom) * ((1 : ℝ) / (p₁ : ℝ))) *
                (∑ p₂ ∈ P2_pan i j, (1 : ℝ) / (p₂ : ℝ)) := fun p₁ _ => (Finset.mul_sum _ _ _).symm
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ ((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ) / denom) *
            (((ub_r i / ua_r i - ua_r i / ub_r i) / 2 + 1 / 10 ^ 6) *
              ((vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 + 1 / 10 ^ 6)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hS1_pan hS2_pan (Finset.sum_nonneg fun _ _ => by positivity)
              ((Finset.sum_nonneg fun _ _ => by positivity).trans hS1_pan))
            (by positivity)
      _ = ((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ)) *
            ((((ub_r i / ua_r i - ua_r i / ub_r i) / 2 + 1 / 10 ^ 6) *
              ((vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 + 1 / 10 ^ 6)) / denom) := by ring
      _ ≤ ((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ)) * ((bPanelTermCeil i j : ℝ) / 10 ^ 6) :=
          mul_le_mul_of_nonneg_left hceil_bound (by positivity)
  -- Step 4: Sum over all 32 × 16 panels and apply bPanelTermCeil_sum_le
  have hbiUnion_le : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ),
      (∀ x, 0 ≤ f x) → ∑ x ∈ s.biUnion F, f x ≤ ∑ ij ∈ s, ∑ x ∈ F ij, f x := by
    intro s F f hf
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hat]
      have hun : ∑ x ∈ F a ∪ t.biUnion F, f x ≤ (∑ x ∈ F a, f x) + ∑ x ∈ t.biUnion F, f x := by
        have h := Finset.sum_union_inter (s₁ := F a) (s₂ := t.biUnion F) (f := f)
        have hnn : 0 ≤ ∑ x ∈ F a ∩ t.biUnion F, f x := Finset.sum_nonneg fun x _ => hf x
        linarith
      exact hun.trans (add_le_add le_rfl ih)
  have hW_nn : ∀ pq : ℕ × ℕ,
      0 ≤ ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) :=
    fun _ => Finset.sum_nonneg fun _ _ =>
      External.smoothedPrimeWeight_nonneg SmoothExplicitFormula.bochnerKernel_admissible N _
  calc ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
          External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - t.1 * t.2.1 * t.2.2)
      ≤ ∑ pq ∈ Pairs,
          ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
            External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) := hfib_p12
    _ ≤ ∑ pq ∈ (Finset.range 32 ×ˢ Finset.range 16).biUnion
            (fun ij => (P1_pan ij.1 ×ˢ P2_pan ij.1 ij.2).filter (fun pq => pq.1 * pq.2 * pq.2 < N)),
          ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
            External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov_Pairs fun pq _ _ => hW_nn pq
    _ ≤ ∑ ij ∈ Finset.range 32 ×ˢ Finset.range 16,
          ∑ pq ∈ (P1_pan ij.1 ×ˢ P2_pan ij.1 ij.2).filter (fun pq => pq.1 * pq.2 * pq.2 < N),
            ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
              External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) :=
        hbiUnion_le _ _ _ hW_nn
    _ ≤ ∑ ij ∈ Finset.range 32 ×ˢ Finset.range 16,
          ((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ)) * ((bPanelTermCeil ij.1 ij.2 : ℝ) / 10 ^ 6) :=
        Finset.sum_le_sum hper_panel
    _ = ((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ)) *
          ((∑ i ∈ Finset.range 32, ∑ j ∈ Finset.range 16, bPanelTermCeil i j : ℕ) : ℝ) / 10 ^ 6 := by
        rw [← Finset.mul_sum, Finset.sum_product]
        simp_rw [← Finset.sum_div]
        push_cast; ring
    _ ≤ ((1 + 1 / 10 ^ 6 : ℝ) * (N : ℝ)) * (579500 : ℝ) / 10 ^ 6 := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast bPanelTermCeil_sum_le) (by positivity))
          (by norm_num)
    _ = ((1 + 1 / 10 ^ 6 : ℝ) * 579500 / 10 ^ 6) * (N : ℝ) := by ring
    _ ≤ (29 / 50 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hN_pos.le

/-- Elementary monotonicity: `(Real.log x) ^ k / x ^ α` is antitone on `[X₀, ∞)` whenever
`2 ≤ X₀` and `(k : ℝ) ≤ α * Real.log X₀`. Zero calculus required! -/
lemma log_pow_div_rpow_anti {k : ℕ} {α X₀ x : ℝ}
    (hX₀ : 2 ≤ X₀) (hXx : X₀ ≤ x) (hkα : (k : ℝ) ≤ α * Real.log X₀) :
    (Real.log x) ^ k / x ^ α ≤ (Real.log X₀) ^ k / X₀ ^ α := by
  have hX₀_gt1 : 1 < X₀ := lt_of_lt_of_le (by norm_num) hX₀
  have hX₀_pos : 0 < X₀ := lt_trans zero_lt_one hX₀_gt1
  have hx_pos : 0 < x := lt_of_lt_of_le hX₀_pos hXx
  set t₀ : ℝ := Real.log X₀
  set t : ℝ := Real.log x
  have ht₀_pos : 0 < t₀ := Real.log_pos hX₀_gt1
  have htle : t₀ ≤ t := Real.log_le_log hX₀_pos hXx
  have h1 : t / t₀ ≤ Real.exp ((t - t₀) / t₀) := by
    have he := Real.add_one_le_exp ((t - t₀) / t₀)
    have hrew : (t - t₀) / t₀ + 1 = t / t₀ := by field_simp [ht₀_pos.ne']; ring
    linarith
  have h2 : (t / t₀) ^ k ≤ Real.exp (α * (t - t₀)) := by
    calc (t / t₀) ^ k ≤ (Real.exp ((t - t₀) / t₀)) ^ k :=
          pow_le_pow_left₀ (div_nonneg (ht₀_pos.le.trans htle) ht₀_pos.le) h1 k
      _ = Real.exp ((k : ℝ) * ((t - t₀) / t₀)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (α * (t - t₀)) := by
          refine Real.exp_le_exp.mpr ?_
          have hdiv : (k : ℝ) / t₀ ≤ α := (div_le_iff₀ ht₀_pos).mpr hkα
          have hmul := mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr htle)
          linarith [show (k : ℝ) * ((t - t₀) / t₀) = ((k : ℝ) / t₀) * (t - t₀) by ring]
  have hxα : x ^ α = X₀ ^ α * Real.exp (α * (t - t₀)) := by
    rw [Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hX₀_pos, ← Real.exp_add]
    congr 1; dsimp only [t, t₀]; ring
  rw [hxα, div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hX₀_pos _) (Real.exp_pos _))
    (Real.rpow_pos_of_pos hX₀_pos _)]
  have hpow_le : t ^ k ≤ t₀ ^ k * Real.exp (α * (t - t₀)) := by
    rw [div_pow] at h2
    rw [mul_comm]
    exact (div_le_iff₀ (pow_pos ht₀_pos k)).mp h2
  have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_pos_of_pos hX₀_pos α).le
  linarith

open Classical in
/-- **Parametric Pure-GRH Smoothed `B`-Set Selberg `Λ²` Upper Bound**:
combines `smallPrimes_bochner_sum_eq_zero`, `selberg_bSet_upper_bound`, and
`sum_three_pow_omega_bochner_rem_le` for arbitrary parameters `(N, z, y, xi, R₀)`. -/
theorem smoothedBSet_selberg_upper_parametric (hGRH : CitedPremises.UpstreamGRHPremise)
    {N z y xi R₀ : ℕ} (hEven : Even N) (hN : 10 ^ 10 ≤ N)
    (hz : 2 ≤ z) (hy : 10 ^ 21 ≤ y) (hzy : z ≤ y) (hNy : N ≤ y ^ 3) (hzyN : z * y * y ≤ N)
    (hy50 : (y : ℝ) ≤ (1 / 50 : ℝ) * (N : ℝ))
    (hxi : 1 ≤ xi) (hR₀ : 1 ≤ R₀) (hR₀_le : (R₀ : ℝ) ≤ Real.sqrt (((y - 1 : ℕ) : ℝ)))
    {S1 I_B_ub : ℝ} (hS1_nn : 0 ≤ S1)
    (hS1 : ∑ p₁ ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) ≤ S1)
    (hIB : ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - t.1 * t.2.1 * t.2.2) ≤
      I_B_ub * (N : ℝ)) :
    (∑ b ∈ BuchstabSwitchingK2.sievedBSet N z y,
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N b) +
      (∑ p ∈ BuchstabSwitchingK2.smallPrimes N y,
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p) ≤
      (I_B_ub * (N : ℝ)) / BuchstabSwitching.J_N N y (xi : ℝ) +
        (2 * Real.sqrt ((47 / 10 : ℝ) * Real.log (N : ℝ) * (N : ℝ) *
              (BuchstabSwitching.H_tilde ^ 9 * ((1 / 2 : ℝ) * Real.log ((xi ^ 2 : ℕ) : ℝ) + 9) ^ 9 / 362880) *
              ((1 / 2 : ℝ) *
                ((4200 * Real.log (N : ℝ) + 18000) *
                  (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log ((xi ^ 2 : ℕ) : ℝ) + 1)) *
                  ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
                  (4 * Real.sqrt S1 * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
                  (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
                    6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log ((xi ^ 2 : ℕ) : ℝ) + 1) +
                    8 * ((xi ^ 2 : ℕ) : ℝ)) +
                (47 / 10 : ℝ) * Real.log (N : ℝ) *
                  (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log ((xi ^ 2 : ℕ) : ℝ) + 1) + ((xi ^ 2 : ℕ) : ℝ)) +
                    Real.sqrt ((N : ℝ) / (z : ℝ)) * ((xi ^ 2 : ℕ) : ℝ) / ((z : ℝ) - 1) +
                    2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
                      (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log ((xi ^ 2 : ℕ) : ℝ) + 1)) * (1 + (R₀ : ℝ)))))) +
        3 * ((1 / 16 : ℝ) * (R₀ : ℝ) * (Real.log (R₀ : ℝ) + 6) ^ 2 *
              (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log ((xi ^ 2 : ℕ) : ℝ) + 3) ^ 3 / 6) *
              ((Real.log (R₀ : ℝ) + 12) *
                (2 * 10 ^ 8 * ((N : ℝ) * S1 / Real.sqrt (y : ℝ)) +
                  2 * 10 ^ 10 * (y : ℝ) ^ (5 / 2 : ℝ)))) +
        3 * (3 * ((47 / 10 : ℝ) * Real.log (N : ℝ)) *
              ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log ((xi ^ 2 : ℕ) : ℝ) + 3) ^ 3 / 6) +
                (1 / 16 : ℝ) * ((xi ^ 2 : ℕ) : ℝ) * (Real.log ((xi ^ 2 : ℕ) : ℝ) + 6) ^ 2) / ((z : ℝ) - 1))) := by
  rw [smallPrimes_bochner_sum_eq_zero (by lia) hy50, add_zero]
  have hsel := selberg_bSet_upper_bound (z := z) (y := y) hEven hxi
    (External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N)
    (External.smoothedPrimeWeight_nonneg SmoothExplicitFormula.bochnerKernel_admissible N)
  have hJN_nn : 0 ≤ BuchstabSwitching.J_N N y (xi : ℝ) := by
    unfold BuchstabSwitching.J_N
    apply BuchstabSwitching.selbergJ_nonneg
    · intro p hp; exact (Finset.mem_filter.mp hp).2.1
    · intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
      exact ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hmain := div_le_div_of_nonneg_right hIB hJN_nn
  have hrem := sum_three_pow_omega_bochner_rem_le hGRH hEven hN hz hy hzy hNy hzyN
    (by exact Nat.one_le_pow 2 xi hxi) hR₀ hR₀_le hS1_nn hS1
    (BuchstabSwitching.D_xi (bSievePrimes N y) (xi ^ 2)) subset_rfl
  linarith

open Classical in
set_option maxHeartbeats 1600000 in
/-- **Main Pure-GRH Tail Theorem (`N ≥ 10 ^ 400`, `z = ⌊N^(1/11)⌋`, `y = ⌈N^(1/3)⌉`, `xi = ⌊N^(1/5)⌋`)**:
proves completely premise-free from `hGRH : CitedPremises.UpstreamGRHPremise` (ZERO external
prime-reciprocal or Euler-product assumptions!) that:
```
(∑ b ∈ sievedBSet N z y, W b) + (∑ p ∈ smallPrimes N y, W p)
  ≤ ((29 / 50) * N) / J_N N y xi + (13 / 200) * (N / log N).
``` -/
theorem smoothedBSet_selberg_upper_tail (hGRH : CitedPremises.UpstreamGRHPremise)
    {N : ℕ} (hEven : Even N) (hN : 10 ^ 400 ≤ N) :
    let z := Nat.floor ((N : ℝ) ^ (1 / 11 : ℝ))
    let y := Nat.ceil ((N : ℝ) ^ (1 / 3 : ℝ))
    let xi := Nat.floor ((N : ℝ) ^ (1 / 5 : ℝ))
    (∑ b ∈ BuchstabSwitchingK2.sievedBSet N z y,
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N b) +
      (∑ p ∈ BuchstabSwitchingK2.smallPrimes N y,
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p) ≤
      ((29 / 50 : ℝ) * (N : ℝ)) / BuchstabSwitching.J_N N y (xi : ℝ) +
        (13 / 200 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by
  intro z y xi
  set R₀ : ℕ := Nat.floor ((N : ℝ) ^ (1 / 10 : ℝ))
  have hNR : (10 : ℝ) ^ (400 : ℕ) ≤ (N : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hN
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have hNR_ge10 : (10 : ℝ) ≤ (10 : ℝ) ^ (400 : ℕ) := by
    have h : (10 : ℝ) ^ (1 : ℕ) ≤ (10 : ℝ) ^ (400 : ℕ) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 1 ≤ 400)
    simpa only [pow_one] using h
  have hNR_ge2 : (2 : ℝ) ≤ (10 : ℝ) ^ (400 : ℕ) := le_trans (by norm_num) hNR_ge10
  have hNR_ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ (400 : ℕ) := le_trans (by norm_num) hNR_ge10
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := hNR_ge1.trans hNR
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hlogN_ge920 : (920 : ℝ) ≤ Real.log (N : ℝ) :=
    log_ten_pow_400_ge_920.trans (Real.log_le_log (by positivity) hNR)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  -- Basic power enclosures for z, y, xi, R₀
  have hN11_ge36 : (10 : ℝ) ^ (36 : ℕ) ≤ (N : ℝ) ^ (1 / 11 : ℝ) :=
    (pow_le_pow_rpow (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hNR (by norm_num))
  have hN10_ge40 : (10 : ℝ) ^ (40 : ℕ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    (pow_le_pow_rpow (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hNR (by norm_num))
  have hN5_ge80 : (10 : ℝ) ^ (80 : ℕ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
    (pow_le_pow_rpow (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hNR (by norm_num))
  have hN3_ge133 : (10 : ℝ) ^ (133 : ℕ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
    (pow_le_pow_rpow (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hNR (by norm_num))
  have hz_le : (z : ℝ) ≤ (N : ℝ) ^ (1 / 11 : ℝ) := Nat.floor_le (by positivity)
  have hz_ge : (99 / 100 : ℝ) * (N : ℝ) ^ (1 / 11 : ℝ) ≤ (z : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 11 : ℝ)); dsimp only [z]; linarith
  have hz_ge2 : 2 ≤ z := by
    have h1 : (2 : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast h1
  have hy_ge : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := Nat.le_ceil _
  have hy_le : (y : ℝ) ≤ (101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hcl := Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le (1 / 3 : ℝ)); dsimp only [y]; linarith
  have hy_ge21 : 10 ^ 21 ≤ y := by
    have h1 : ((10 ^ 21 : ℕ) : ℝ) ≤ (y : ℝ) := by push_cast; linarith
    exact_mod_cast h1
  have hzy : z ≤ y := by
    have hle : (N : ℝ) ^ (1 / 11 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h1 : (z : ℝ) ≤ (y : ℝ) := hz_le.trans (hle.trans hy_ge)
    exact_mod_cast h1
  have hNy : N ≤ y ^ 3 := by
    have h1 : (N : ℝ) ≤ (y : ℝ) ^ (3 : ℕ) := by
      have hpow : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (N : ℝ) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hN_pos.le]; norm_num
      rw [← hpow]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hy_ge 3
    exact_mod_cast h1
  have hzyN : z * y * y ≤ N := by
    have h1 : ((z * y * y : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have hprod : (N : ℝ) ^ (1 / 11 : ℝ) * ((101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) *
          ((101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) =
          (101 / 100 : ℝ) ^ 2 * (N : ℝ) ^ (25 / 33 : ℝ) := by
        have hp : (N : ℝ) ^ (1 / 11 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) =
            (N : ℝ) ^ (25 / 33 : ℝ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
        linarith
      have hgap : (101 / 100 : ℝ) ^ 2 ≤ (N : ℝ) ^ (8 / 33 : ℝ) := by
        have h10 : (10 : ℝ) ^ (20 : ℕ) ≤ (N : ℝ) ^ (8 / 33 : ℝ) :=
          (pow_le_pow_rpow (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hNR (by norm_num))
        linarith
      have hmul : (z : ℝ) * (y : ℝ) * (y : ℝ) ≤ (101 / 100 : ℝ) ^ 2 * (N : ℝ) ^ (25 / 33 : ℝ) := by
        have h12 := mul_le_mul hz_le hy_le (Nat.cast_nonneg y) (Real.rpow_nonneg hN_pos.le _)
        have h123 := mul_le_mul h12 hy_le (Nat.cast_nonneg y) (by positivity)
        linarith
      have hfin : (101 / 100 : ℝ) ^ 2 * (N : ℝ) ^ (25 / 33 : ℝ) ≤ (N : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hN_pos.le (25 / 33 : ℝ))
        have hs : (N : ℝ) ^ (8 / 33 : ℝ) * (N : ℝ) ^ (25 / 33 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        linarith
      linarith
    exact_mod_cast h1
  have hy50 : (y : ℝ) ≤ (1 / 50 : ℝ) * (N : ℝ) := by
    have h23 : (100 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 : (10 : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
        (pow_le_pow_rpow (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hNR (by norm_num))
      linarith [show (10 : ℝ) ^ (2 : ℕ) = 100 by norm_num]
    have hprod : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hmul : 100 * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_left h23 (Real.rpow_nonneg hN_pos.le (1 / 3 : ℝ))
      linarith [show (N : ℝ) ^ (1 / 3 : ℝ) * 100 = 100 * (N : ℝ) ^ (1 / 3 : ℝ) by ring]
    have hN13_nn : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hN_pos.le (1 / 3 : ℝ)
    calc (y : ℝ) ≤ (101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := hy_le
      _ ≤ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hN13_nn
      _ = (1 / 50 : ℝ) * (100 * (N : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ (1 / 50 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hmul (by norm_num)
  have hxi_le : (xi : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hxi1 : 1 ≤ xi := by
    have h1 : (1 : ℝ) ≤ (xi : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 5 : ℝ)); dsimp only [xi]; linarith
    exact_mod_cast h1
  have hR₀_le_rpow : (R₀ : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hR₀_ge : (99 / 100 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) ≤ (R₀ : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 10 : ℝ)); dsimp only [R₀]; linarith
  have hR₀_1 : 1 ≤ R₀ := by
    have h1 : (1 : ℝ) ≤ (R₀ : ℝ) := by linarith
    exact_mod_cast h1
  have hR₀_sqrt : (R₀ : ℝ) ≤ Real.sqrt (((y - 1 : ℕ) : ℝ)) := by
    refine Real.le_sqrt (Nat.cast_nonneg R₀) (Nat.cast_nonneg _) |>.mpr ?_
    have hsq : (R₀ : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
      calc (R₀ : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 10 : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg R₀) hR₀_le_rpow 2
        _ = (N : ℝ) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; norm_num
    have h5_3 : (N : ℝ) ^ (1 / 5 : ℝ) + 1 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      have hgap : (2 : ℝ) ≤ (N : ℝ) ^ (2 / 15 : ℝ) := by
        have h1 : (10 : ℝ) ^ (50 : ℕ) ≤ (N : ℝ) ^ (2 / 15 : ℝ) :=
          (pow_le_pow_rpow (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hNR (by norm_num))
        linarith
      have hprod : (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (2 / 15 : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hgap (Real.rpow_nonneg hN_pos.le (1 / 5 : ℝ))
      linarith
    have hsub : ((y - 1 : ℕ) : ℝ) = (y : ℝ) - 1 := by rw [Nat.cast_sub (by lia : 1 ≤ y), Nat.cast_one]
    linarith
  -- Prime-reciprocal bound S1 = 135 / 100 on [z, y) directly from GRH
  have hS1 : ∑ p₁ ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) ≤ 135 / 100 := by
    have hN_908_ge36 : (10 : ℝ) ^ (36 : ℕ) ≤ (N : ℝ) ^ (908 / 10000 : ℝ) :=
      (pow_le_pow_rpow (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hNR (by norm_num))
    have hz_ge_908 : (N : ℝ) ^ (908 / 10000 : ℝ) ≤ (z : ℝ) := by
      have hgap : (11 / 10 : ℝ) ≤ (N : ℝ) ^ (12 / 110000 : ℝ) := by
        rw [Real.rpow_def_of_pos hN_pos]
        linarith [Real.add_one_le_exp (Real.log (N : ℝ) * (12 / 110000 : ℝ))]
      have hprod : (N : ℝ) ^ (908 / 10000 : ℝ) * (N : ℝ) ^ (12 / 110000 : ℝ) = (N : ℝ) ^ (1 / 11 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have hge10 : (10 : ℝ) ≤ (N : ℝ) ^ (908 / 10000 : ℝ) := le_trans (by norm_num) hN_908_ge36
      have hmul : (11 / 10 : ℝ) * (N : ℝ) ^ (908 / 10000 : ℝ) ≤ (N : ℝ) ^ (1 / 11 : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hgap (Real.rpow_nonneg hN_pos.le (908 / 10000 : ℝ))
        linarith [show (N : ℝ) ^ (908 / 10000 : ℝ) * (11 / 10 : ℝ) =
          (11 / 10 : ℝ) * (N : ℝ) ^ (908 / 10000 : ℝ) by ring]
      have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 11 : ℝ))
      dsimp only [z]; linarith
    have hsub : (Finset.Ico z y).filter Nat.Prime ⊆
        (Finset.Ico (Nat.ceil ((N : ℝ) ^ (908 / 10000 : ℝ))) (Nat.ceil ((N : ℝ) ^ (1 / 3 : ℝ)))).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hico, hpr⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨(Nat.ceil_le.mpr hz_ge_908).trans (Finset.mem_Ico.mp hico).1, (Finset.mem_Ico.mp hico).2⟩, hpr⟩
    have hgrh := sum_prime_inv_Ico_le_of_grh hGRH (le_trans (by norm_num) hN_908_ge36)
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (908 / 10000 : ℝ) ≤ 1 / 3))
    have hrat_eq : Real.log ((N : ℝ) ^ (1 / 3 : ℝ)) / Real.log ((N : ℝ) ^ (908 / 10000 : ℝ)) = 10000 / 2724 := by
      rw [Real.log_rpow hN_pos, Real.log_rpow hN_pos]; field_simp [hlogN_pos.ne']; ring
    rw [hrat_eq] at hgrh
    have hlog_le : Real.log (10000 / 2724 : ℝ) ≤ 134 / 100 := by
      have he := Real.exp_one_gt_d9
      have hpow : (10000 / 2724 : ℝ) ^ (3 : ℕ) ≤ Real.exp (4 : ℝ) := by
        have h1 : Real.exp (4 : ℝ) = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        rw [h1]
        calc (10000 / 2724 : ℝ) ^ (3 : ℕ) ≤ (271 / 100 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      have h := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_exp] at h
      push_cast at h; linarith
    have herr_le : 500 / (((N : ℝ) ^ (908 / 10000 : ℝ)) ^ (1 / 4 : ℝ) *
        Real.log ((N : ℝ) ^ (908 / 10000 : ℝ))) ≤ 1 / 100 := by
      have h14 : (10 : ℝ) ^ (9 : ℕ) ≤ ((N : ℝ) ^ (908 / 10000 : ℝ)) ^ (1 / 4 : ℝ) :=
        (pow_le_pow_rpow (by norm_num) (by norm_num)).trans
          (Real.rpow_le_rpow (by positivity) hN_908_ge36 (by norm_num))
      have hlg : (1 : ℝ) ≤ Real.log ((N : ℝ) ^ (908 / 10000 : ℝ)) := by
        rw [Real.log_rpow hN_pos]; linarith
      have hprod : (10 : ℝ) ^ (9 : ℕ) ≤ ((N : ℝ) ^ (908 / 10000 : ℝ)) ^ (1 / 4 : ℝ) *
          Real.log ((N : ℝ) ^ (908 / 10000 : ℝ)) := by
        calc (10 : ℝ) ^ (9 : ℕ) = (10 : ℝ) ^ (9 : ℕ) * 1 := by ring
          _ ≤ ((N : ℝ) ^ (908 / 10000 : ℝ)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (908 / 10000 : ℝ)) :=
              mul_le_mul h14 hlg zero_le_one (by positivity)
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hprod) (by norm_num)]
      linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (hgrh.trans (by linarith))
  -- Apply parametric theorem and bound the remainder ≤ (13 / 200) * (N / log N)
  have hparam := smoothedBSet_selberg_upper_parametric hGRH hEven (by lia) hz_ge2 hy_ge21 hzy hNy hzyN
    hy50 hxi1 hR₀_1 hR₀_sqrt (by norm_num : (0 : ℝ) ≤ 135 / 100) hS1 (sum_bTriples_bochner_le_tail hGRH hN)
  refine hparam.trans (add_le_add le_rfl ?_)
  clear hparam
  -- Bound each of the 3 remainder terms using log_pow_div_rpow_anti + H_tilde ≤ 7 / 5
  set L : ℝ := Real.log (N : ℝ)
  set DB : ℕ := xi ^ 2
  have hDB_le : (DB : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
    dsimp only [DB]; push_cast
    calc (xi : ℝ) ^ (2 : ℕ) ≤ ((N : ℝ) ^ (1 / 5 : ℝ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg xi) hxi_le 2
      _ = (N : ℝ) ^ (2 / 5 : ℝ) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; norm_num
  have hDB1 : (1 : ℝ) ≤ (DB : ℝ) := by exact_mod_cast Nat.one_le_pow 2 xi hxi1
  have hlogDB_le : Real.log (DB : ℝ) ≤ (2 / 5 : ℝ) * L := by
    have h := Real.log_le_log (by linarith) hDB_le
    rwa [Real.log_rpow hN_pos] at h
  have hlogDB_nn : 0 ≤ Real.log (DB : ℝ) := Real.log_nonneg hDB1
  have hlogR0_le : Real.log (R₀ : ℝ) ≤ (1 / 10 : ℝ) * L := by
    have h := Real.log_le_log (by exact_mod_cast (by lia : 0 < R₀)) hR₀_le_rpow
    rwa [Real.log_rpow hN_pos] at h
  have hlogR0_nn : 0 ≤ Real.log (R₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hR₀_1)
  have hlogy_ge : (1 / 3 : ℝ) * L ≤ Real.log (y : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hy_ge
    rwa [Real.log_rpow hN_pos] at h
  have hlogy_pos : 0 < Real.log (y : ℝ) := by linarith
  have hH_le : BuchstabSwitching.H_tilde ≤ 7 / 5 := H_tilde_le_seven_fifths
  have hH_nn : 0 ≤ BuchstabSwitching.H_tilde := BuchstabSwitching.H_tilde_nonneg
  -- Three monotone decay ratios at N ≥ 10^400:
  have hrat_20 : L ^ 7 / (N : ℝ) ^ (1 / 20 : ℝ) ≤ (924 : ℝ) ^ 7 / (10 : ℝ) ^ (20 : ℕ) := by
    have hanti := log_pow_div_rpow_anti (k := 7) (α := 1 / 20) (X₀ := (10 : ℝ) ^ (400 : ℕ))
      hNR_ge2 hNR (by linarith [log_ten_pow_400_ge_920])
    have hden : ((10 : ℝ) ^ (400 : ℕ)) ^ (1 / 20 : ℝ) = (10 : ℝ) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 400, ← Real.rpow_natCast (10 : ℝ) 20, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hden] at hanti
    exact hanti.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_nonneg hNR_ge1) log_ten_pow_400_le_924 7) (by positivity))
  have hrat_15 : L ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ) ≤ (924 : ℝ) ^ 7 / ((46 / 10 : ℝ) * (10 : ℝ) ^ (26 : ℕ)) := by
    have hanti := log_pow_div_rpow_anti (k := 7) (α := 1 / 15) (X₀ := (10 : ℝ) ^ (400 : ℕ))
      hNR_ge2 hNR (by linarith [log_ten_pow_400_ge_920])
    have hden : (46 / 10 : ℝ) * (10 : ℝ) ^ (26 : ℕ) ≤ ((10 : ℝ) ^ (400 : ℕ)) ^ (1 / 15 : ℝ) := by
      have h3 : ((46 / 10 : ℝ) * (10 : ℝ) ^ (26 : ℕ)) ^ (3 : ℕ) ≤ (((10 : ℝ) ^ (400 : ℕ)) ^ (1 / 15 : ℝ)) ^ (3 : ℕ) := by
        have h80 : (((10 : ℝ) ^ (400 : ℕ)) ^ (1 / 15 : ℝ)) ^ (3 : ℕ) = (10 : ℝ) ^ (80 : ℕ) := by
          rw [← Real.rpow_natCast (((10 : ℝ) ^ (400 : ℕ)) ^ (1 / 15 : ℝ)) 3,
            ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (10 : ℝ) 400,
            ← Real.rpow_natCast (10 : ℝ) 80, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [h80]
        calc ((46 / 10 : ℝ) * (10 : ℝ) ^ (26 : ℕ)) ^ (3 : ℕ)
            = (46 / 10 : ℝ) ^ (3 : ℕ) * ((10 : ℝ) ^ (26 : ℕ)) ^ (3 : ℕ) := by ring
          _ ≤ (10 : ℝ) ^ (2 : ℕ) * (10 : ℝ) ^ (78 : ℕ) := by
              rw [← pow_mul]
              exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (10 : ℝ) ^ (80 : ℕ) := by rw [← pow_add]
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (Real.rpow_nonneg (by positivity) _) h3
    exact hanti.trans (div_le_div₀ (by positivity)
      (pow_le_pow_left₀ (Real.log_nonneg hNR_ge1) log_ten_pow_400_le_924 7) (by positivity) hden)
  have hrat_11 : L ^ 6 / (N : ℝ) ^ (1 / 11 : ℝ) ≤ (924 : ℝ) ^ 6 / (10 : ℝ) ^ (36 : ℕ) := by
    have hanti := log_pow_div_rpow_anti (k := 6) (α := 1 / 11) (X₀ := (10 : ℝ) ^ (400 : ℕ))
      hNR_ge2 hNR (by linarith [log_ten_pow_400_ge_920])
    have hden : (10 : ℝ) ^ (36 : ℕ) ≤ ((10 : ℝ) ^ (400 : ℕ)) ^ (1 / 11 : ℝ) :=
      pow_le_pow_rpow (by norm_num) (by norm_num)
    exact hanti.trans (div_le_div₀ (by positivity)
      (pow_le_pow_left₀ (Real.log_nonneg hNR_ge1) log_ten_pow_400_le_924 6) (by positivity) hden)
  -- Bound Term 1: 2 * √(M * H_ub) ≤ (38 / 1000) * (N / L)
  have hterm1 :
      2 * Real.sqrt ((47 / 10 : ℝ) * L * (N : ℝ) *
            (BuchstabSwitching.H_tilde ^ 9 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 9) ^ 9 / 362880) *
            ((1 / 2 : ℝ) *
              ((4200 * L + 18000) *
                (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) *
                ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
                (4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
                (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
                  6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) +
                  8 * (DB : ℝ)) +
              (47 / 10 : ℝ) * L *
                (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) +
                  Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) +
                  2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
                    (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ)))))) ≤
        (38 / 1000 : ℝ) * ((N : ℝ) / L) := by
    -- M ≤ (47/10) * (7/5)^9 * (21/100)^9 / 362880 * L^10 * N
    have hM_le : (47 / 10 : ℝ) * L * (N : ℝ) *
          (BuchstabSwitching.H_tilde ^ 9 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 9) ^ 9 / 362880) ≤
        ((47 / 10 : ℝ) * (7 / 5 : ℝ) ^ 9 * (21 / 100 : ℝ) ^ 9 / 362880) * (L ^ 10 * (N : ℝ)) := by
      have h9a : BuchstabSwitching.H_tilde ^ 9 ≤ (7 / 5 : ℝ) ^ 9 := pow_le_pow_left₀ hH_nn hH_le 9
      have h9b : ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 9) ^ 9 ≤ ((21 / 100 : ℝ) * L) ^ 9 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 9
      have h9 := mul_le_mul h9a h9b (by positivity) (by positivity)
      have hdiv := div_le_div_of_nonneg_right h9 (by norm_num : (0 : ℝ) ≤ 362880)
      have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (47 / 10 : ℝ) * L * (N : ℝ))
      refine hm.trans_eq ?_; ring
    -- Unordered H factor ≤ 96000 * L^2 * N^(9/10)
    have hU_le :
        (4200 * L + 18000) *
          (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) *
          ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
          (4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
          (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
            6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) +
            8 * (DB : ℝ)) ≤
        96000 * (L ^ 2 * (N : ℝ) ^ (9 / 10 : ℝ)) := by
      have hf1 : 4200 * L + 18000 ≤ 4220 * L := by linarith
      have hf2 : BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1) ≤
          (7 / 5 : ℝ) * ((202 / 1000 : ℝ) * L) :=
        mul_le_mul hH_le (by linarith) (by linarith) (by norm_num)
      have hf3 : (3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1 ≤ (365 / 1000 : ℝ) * L := by
        have hzyy_ge : (99 / 100 : ℝ) * (N : ℝ) ^ (25 / 33 : ℝ) ≤ ((z * y * y : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_mul]
          have h1 := mul_le_mul hz_ge hy_ge (Real.rpow_nonneg hN_pos.le _) (by positivity)
          have h2 := mul_le_mul h1 hy_ge (Real.rpow_nonneg hN_pos.le _) (by positivity)
          have hp : (N : ℝ) ^ (1 / 11 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) =
              (N : ℝ) ^ (25 / 33 : ℝ) := by rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
          linarith
        have hdiv : (N : ℝ) / ((z * y * y : ℕ) : ℝ) ≤ (100 / 99 : ℝ) * (N : ℝ) ^ (8 / 33 : ℝ) := by
          have h1 := div_le_div_of_nonneg_left hN_pos.le (by positivity) hzyy_ge
          have h2 : (N : ℝ) / ((99 / 100 : ℝ) * (N : ℝ) ^ (25 / 33 : ℝ)) =
              (100 / 99 : ℝ) * (N : ℝ) ^ (8 / 33 : ℝ) := by
            have hp : (N : ℝ) / (N : ℝ) ^ (25 / 33 : ℝ) = (N : ℝ) ^ (8 / 33 : ℝ) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
              rw [← Real.rpow_sub hN_pos]; norm_num
            rw [← hp]; ring
          linarith
        have hlog : Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) ≤ (8 / 33 : ℝ) * L + 1 / 50 := by
          have h1 := Real.log_le_log
            (div_pos hN_pos (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (by lia : 0 < z) (by lia : 0 < y)) (by lia : 0 < y)))
            hdiv
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN_pos _).ne', Real.log_rpow hN_pos] at h1
          have h100 : Real.log (100 / 99 : ℝ) ≤ 1 / 50 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)]
          linarith
        linarith
      have hf4 : 4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ) ≤
          (4 * (117 / 100 : ℝ) * (1415 / 1000 : ℝ) * 3) * ((N : ℝ) ^ (1 / 2 : ℝ) / L) := by
        have hsq1 : Real.sqrt (135 / 100 : ℝ) ≤ 117 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hsq2 : Real.sqrt (2 * (N : ℝ)) ≤ (1415 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)]
          have h2 : Real.sqrt 2 ≤ 1415 / 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le _)
        have hnum : 4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) ≤
            (4 * (117 / 100 : ℝ) * (1415 / 1000 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          have h := mul_le_mul (mul_le_mul_of_nonneg_left hsq1 (by norm_num : (0 : ℝ) ≤ 4)) hsq2
            (Real.sqrt_nonneg _) (by positivity)
          linarith
        exact (div_le_div₀ (by positivity) hnum (by positivity) hlogy_ge).trans_eq (by ring)
      have hf5 : 2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
            6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) +
            8 * (DB : ℝ) ≤ 11 * (N : ℝ) ^ (2 / 5 : ℝ) := by
        have ha : 2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) ≤ (29 / 10 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := by
          have hsq2 : Real.sqrt (2 * (N : ℝ)) ≤ (1415 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)]
            have h2 : Real.sqrt 2 ≤ 1415 / 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le _)
          have hdiv := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq2 (by norm_num : (0 : ℝ) ≤ 2))
            (by positivity) hR₀_ge
          have hpow : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 / 10 : ℝ) = (N : ℝ) ^ (2 / 5 : ℝ) := by
            rw [← Real.rpow_sub hN_pos]; norm_num
          have hrew : (2 * ((1415 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ))) / ((99 / 100 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) =
              (2 * (1415 / 1000 : ℝ) / (99 / 100 : ℝ)) * (N : ℝ) ^ (2 / 5 : ℝ) := by
            rw [← hpow]; ring
          rw [hrew] at hdiv
          exact hdiv.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hN_pos.le _))
        have hb : 6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) ≤
            (1 / 10 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := by
          have hny : Real.sqrt ((N : ℝ) / (y : ℝ)) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            have h1 : (N : ℝ) / (y : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
              have := div_le_div_of_nonneg_left hN_pos.le (Real.rpow_pos_of_pos hN_pos _) hy_ge
              have hp : (N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
                rw [← Real.rpow_sub hN_pos]; norm_num
              linarith
            calc ((N : ℝ) / (y : ℝ)) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) h1 (by norm_num)
              _ = (N : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul hN_pos.le]; norm_num
          have hlog_fac : (3 / 2 : ℝ) * Real.log (DB : ℝ) + 1 ≤ L := by linarith
          have hL_le : 6 * L ≤ (1 / 10 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) := by
            have hL1 : L / (N : ℝ) ^ (1 / 15 : ℝ) ≤ L ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
              calc L = L * 1 := (mul_one L).symm
                _ ≤ L * L ^ 6 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hlogN_pos.le
                _ = L ^ 7 := by ring
            have hL2 : L / (N : ℝ) ^ (1 / 15 : ℝ) ≤ 1 / 100 :=
              hL1.trans (hrat_15.trans (by norm_num))
            have hL3 := (div_le_iff₀ (Real.rpow_pos_of_pos hN_pos (1 / 15 : ℝ))).mp hL2
            linarith
          have hprod : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) = (N : ℝ) ^ (2 / 5 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; norm_num
          calc 6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1)
              ≤ 6 * (N : ℝ) ^ (1 / 3 : ℝ) * L :=
                mul_le_mul (mul_le_mul_of_nonneg_left hny (by norm_num)) hlog_fac (by linarith) (by positivity)
            _ = (N : ℝ) ^ (1 / 3 : ℝ) * (6 * L) := by ring
            _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * ((1 / 10 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ)) :=
                mul_le_mul_of_nonneg_left hL_le (Real.rpow_nonneg hN_pos.le _)
            _ = (1 / 10 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := by rw [← hprod]; ring
        linarith
      have hf3_nn : 0 ≤ (3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1 := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) / ((z * y * y : ℕ) : ℝ) :=
          (one_le_div (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (by lia : 0 < z) (by lia : 0 < y)) (by lia : 0 < y))).mpr
            (by exact_mod_cast hzyN)
        linarith [Real.log_nonneg h1]
      have hf5_nn : 0 ≤ 2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
          6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) + 8 * (DB : ℝ) :=
        add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))) (by positivity)
      have h12345 := mul_le_mul
        (mul_le_mul (mul_le_mul (mul_le_mul hf1 hf2 (mul_nonneg hH_nn (by linarith)) (by positivity)) hf3 hf3_nn (by positivity))
          hf4 (by positivity) (by positivity))
        hf5 hf5_nn (by positivity)
      have hpow910 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have hrew : (4220 * L * ((7 / 5 : ℝ) * ((202 / 1000 : ℝ) * L)) * ((365 / 1000 : ℝ) * L) *
            ((4 * (117 / 100 : ℝ) * (1415 / 1000 : ℝ) * 3) * ((N : ℝ) ^ (1 / 2 : ℝ) / L)) *
            (11 * (N : ℝ) ^ (2 / 5 : ℝ))) =
          (4220 * (7 / 5 : ℝ) * (202 / 1000 : ℝ) * (365 / 1000 : ℝ) *
            (4 * (117 / 100 : ℝ) * (1415 / 1000 : ℝ) * 3) * 11) * (L ^ 2 * (N : ℝ) ^ (9 / 10 : ℝ)) := by
        rw [← hpow910]; field_simp [hlogN_pos.ne']
      rw [hrew] at h12345
      exact h12345.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    -- Diagonal H factor ≤ 1000 * L^2 * N^(9/10) (actually 10^(-20) smaller!)
    have hD_le :
        (47 / 10 : ℝ) * L *
          (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) +
            Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) +
            2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
              (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ))) ≤
        1000 * (L ^ 2 * (N : ℝ) ^ (9 / 10 : ℝ)) := by
      have hsqrtNz : Real.sqrt ((N : ℝ) / (z : ℝ)) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow (by positivity) (div_le_self hN_pos.le (by exact_mod_cast (by lia : 1 ≤ z))) (by norm_num)
      have h1 : (y : ℝ) * (Real.log (DB : ℝ) + 1) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
        have hlg : Real.log (DB : ℝ) + 1 ≤ L := by linarith
        have hL_le : (101 / 100 : ℝ) * L ≤ (N : ℝ) ^ (1 / 15 : ℝ) := by
          have hL1 : L / (N : ℝ) ^ (1 / 15 : ℝ) ≤ L ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
            calc L = L * 1 := (mul_one L).symm
              _ ≤ L * L ^ 6 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hlogN_pos.le
              _ = L ^ 7 := by ring
          have hL2 := (div_le_iff₀ (Real.rpow_pos_of_pos hN_pos (1 / 15 : ℝ))).mp
            (hL1.trans (hrat_15.trans (by norm_num : (924 : ℝ) ^ 7 / ((46 / 10 : ℝ) * (10 : ℝ) ^ (26 : ℕ)) ≤ 1 / 10)))
          linarith
        have hprod : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) = (N : ℝ) ^ (2 / 5 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        calc (y : ℝ) * (Real.log (DB : ℝ) + 1) ≤ ((101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) * L :=
              mul_le_mul hy_le hlg (by linarith) (by positivity)
          _ = (N : ℝ) ^ (1 / 3 : ℝ) * ((101 / 100 : ℝ) * L) := by ring
          _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) :=
              mul_le_mul_of_nonneg_left hL_le (Real.rpow_nonneg hN_pos.le _)
          _ = (N : ℝ) ^ (2 / 5 : ℝ) := hprod
      have h2 : Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
        have h2z : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge2
        have hzm1 : (1 : ℝ) ≤ (z : ℝ) - 1 := by linarith
        have hpow910 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        calc Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1)
            ≤ Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) := div_le_self (by positivity) hzm1
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) :=
              mul_le_mul hsqrtNz hDB_le (Nat.cast_nonneg DB) (by positivity)
          _ = (N : ℝ) ^ (9 / 10 : ℝ) := hpow910
      have h3 : 2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
            (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ)) ≤
          10 * L * (N : ℝ) ^ (9 / 10 : ℝ) := by
        have hsy : Real.sqrt (y : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 6 : ℝ) := by
          calc Real.sqrt (y : ℝ) ≤ Real.sqrt ((101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) := Real.sqrt_le_sqrt hy_le
            _ = Real.sqrt (101 / 100 : ℝ) * Real.sqrt ((N : ℝ) ^ (1 / 3 : ℝ)) := Real.sqrt_mul (by norm_num) _
            _ ≤ 2 * (N : ℝ) ^ (1 / 6 : ℝ) := by
                have hs1 : Real.sqrt (101 / 100 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
                have hs2 : Real.sqrt ((N : ℝ) ^ (1 / 3 : ℝ)) = (N : ℝ) ^ (1 / 6 : ℝ) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; norm_num
                rw [hs2]; exact mul_le_mul_of_nonneg_right hs1 (by positivity)
        have h1R0 : 1 + (R₀ : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 10 : ℝ) := by linarith
        have hHfac : BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1) ≤ (1 / 2 : ℝ) * L := by
          have := mul_le_mul hH_le (show (1 / 2 : ℝ) * Real.log (DB : ℝ) + 1 ≤ (1 / 4 : ℝ) * L by linarith)
            (by linarith) (by norm_num)
          linarith
        have hpow_le : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        rw [Real.sqrt_eq_rpow]
        calc 2 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (y : ℝ) *
              (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ))
            ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (2 * (N : ℝ) ^ (1 / 6 : ℝ)) *
              ((1 / 2 : ℝ) * L) * (2 * (N : ℝ) ^ (1 / 10 : ℝ)) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsy (by positivity))
                hHfac (by positivity) (by positivity)) h1R0 (by positivity) (by positivity)
          _ = 4 * L * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) := by ring
          _ ≤ 10 * L * (N : ℝ) ^ (9 / 10 : ℝ) := by
              have hm := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 4 * L)
              have hnn : 0 ≤ L * (N : ℝ) ^ (9 / 10 : ℝ) := by positivity
              linarith
      have hpow910 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have hbr1 : Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) ≤
          2 * (N : ℝ) ^ (9 / 10 : ℝ) := by
        calc Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ))
            ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (2 * (N : ℝ) ^ (2 / 5 : ℝ)) :=
              mul_le_mul hsqrtNz (by linarith) (by positivity) (by positivity)
          _ = 2 * (N : ℝ) ^ (9 / 10 : ℝ) := by rw [← hpow910]; ring
      have hbr_tot :
          Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) +
            Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) +
            2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
              (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ)) ≤
          13 * L * (N : ℝ) ^ (9 / 10 : ℝ) := by
        have h1L : (N : ℝ) ^ (9 / 10 : ℝ) ≤ L * (N : ℝ) ^ (9 / 10 : ℝ) := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L by linarith) (Real.rpow_nonneg hN_pos.le (9 / 10 : ℝ))
          linarith
        linarith
      have hm := mul_le_mul_of_nonneg_left hbr_tot (by positivity : 0 ≤ (47 / 10 : ℝ) * L)
      have hnn : 0 ≤ L ^ 2 * (N : ℝ) ^ (9 / 10 : ℝ) := by positivity
      linarith
    have hH_tot :
        (1 / 2 : ℝ) *
          ((4200 * L + 18000) *
            (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) *
            ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
            (4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
            (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
              6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) +
              8 * (DB : ℝ)) +
          (47 / 10 : ℝ) * L *
            (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) +
              Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) +
              2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
                (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ)))) ≤
        48500 * (L ^ 2 * (N : ℝ) ^ (9 / 10 : ℝ)) := by linarith
    set c_M : ℝ := (47 / 10 : ℝ) * (7 / 5 : ℝ) ^ 9 * (21 / 100 : ℝ) ^ 9 / 362880
    have hH_lhs_nn : 0 ≤ (1 / 2 : ℝ) *
          ((4200 * L + 18000) *
            (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) *
            ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
            (4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
            (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
              6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) +
              8 * (DB : ℝ)) +
          (47 / 10 : ℝ) * L *
            (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) +
              Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) +
              2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
                (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ)))) := by
      have hf3_nn : 0 ≤ (3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1 := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) / ((z * y * y : ℕ) : ℝ) :=
          (one_le_div (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (by lia : 0 < z) (by lia : 0 < y)) (by lia : 0 < y))).mpr
            (by exact_mod_cast hzyN)
        linarith [Real.log_nonneg h1]
      have hzm1_nn : (0 : ℝ) ≤ (z : ℝ) - 1 := by
        have h2z : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge2
        linarith
      have hU_nn : 0 ≤ (4200 * L + 18000) *
            (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) *
            ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
            (4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
            (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
              6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) +
              8 * (DB : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (mul_nonneg hH_nn (by linarith))) hf3_nn)
          (by positivity))
          (add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))) (by positivity))
      have hD_nn : 0 ≤ (47 / 10 : ℝ) * L *
            (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) +
              Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) +
              2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
                (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ))) :=
        mul_nonneg (by positivity)
          (add_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg y) (by linarith)) (Nat.cast_nonneg DB)))
            (div_nonneg (by positivity) hzm1_nn))
            (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hH_nn (by linarith))) (by linarith)))
      linarith
    have hprod_MH := mul_le_mul hM_le hH_tot hH_lhs_nn (by dsimp only [c_M]; positivity)
    have hpow_19 : (N : ℝ) * (N : ℝ) ^ (9 / 10 : ℝ) = ((N : ℝ) ^ (19 / 20 : ℝ)) ^ (2 : ℕ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos, ← Real.rpow_natCast ((N : ℝ) ^ (19 / 20 : ℝ)) 2,
        ← Real.rpow_mul hN_pos.le]; norm_num
    have hprod_rew : c_M * (L ^ 10 * (N : ℝ)) * (48500 * (L ^ 2 * (N : ℝ) ^ (9 / 10 : ℝ))) =
        (c_M * 48500) * (L ^ 6 * (N : ℝ) ^ (19 / 20 : ℝ)) ^ 2 := by
      rw [mul_pow, ← hpow_19]; ring
    rw [hprod_rew] at hprod_MH
    have hsqrt_le : 2 * Real.sqrt ((c_M * 48500) * (L ^ 6 * (N : ℝ) ^ (19 / 20 : ℝ)) ^ 2) ≤
        (65 / 10000 : ℝ) * (L ^ 6 * (N : ℝ) ^ (19 / 20 : ℝ)) := by
      rw [Real.sqrt_mul (by dsimp only [c_M]; positivity), Real.sqrt_sq (by positivity)]
      have hc : 2 * Real.sqrt (c_M * 48500) ≤ 65 / 10000 := by
        have hsq : c_M * 48500 ≤ (65 / 20000 : ℝ) ^ 2 := by dsimp only [c_M]; norm_num
        have := Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
        linarith
      calc 2 * (Real.sqrt (c_M * 48500) * (L ^ 6 * (N : ℝ) ^ (19 / 20 : ℝ)))
          = (2 * Real.sqrt (c_M * 48500)) * (L ^ 6 * (N : ℝ) ^ (19 / 20 : ℝ)) := by ring
        _ ≤ (65 / 10000 : ℝ) * (L ^ 6 * (N : ℝ) ^ (19 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
    have hN_split : L ^ 6 * (N : ℝ) ^ (19 / 20 : ℝ) = (L ^ 7 / (N : ℝ) ^ (1 / 20 : ℝ)) * ((N : ℝ) / L) := by
      have h1 : (N : ℝ) ^ (19 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      field_simp [hlogN_pos.ne', (Real.rpow_pos_of_pos hN_pos (1 / 20 : ℝ)).ne']
      linarith [show L ^ 6 * (N : ℝ) ^ (19 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) * L =
        L ^ 7 * ((N : ℝ) ^ (19 / 20 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ)) by ring]
    calc _ ≤ 2 * Real.sqrt ((c_M * 48500) * (L ^ 6 * (N : ℝ) ^ (19 / 20 : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_MH) (by norm_num)
      _ ≤ (65 / 10000 : ℝ) * (L ^ 6 * (N : ℝ) ^ (19 / 20 : ℝ)) := hsqrt_le
      _ = (65 / 10000 : ℝ) * (L ^ 7 / (N : ℝ) ^ (1 / 20 : ℝ)) * ((N : ℝ) / L) := by rw [hN_split]; ring
      _ ≤ (65 / 10000 : ℝ) * ((924 : ℝ) ^ 7 / (10 : ℝ) ^ (20 : ℕ)) * ((N : ℝ) / L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_20 (by norm_num)) (by positivity)
      _ ≤ (38 / 1000 : ℝ) * ((N : ℝ) / L) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  -- Bound Term 2: 3 * L_ub ≤ (26 / 1000) * (N / L)
  have hterm2 :
      3 * ((1 / 16 : ℝ) * (R₀ : ℝ) * (Real.log (R₀ : ℝ) + 6) ^ 2 *
            (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6) *
            ((Real.log (R₀ : ℝ) + 12) *
              (2 * 10 ^ 8 * ((N : ℝ) * (135 / 100 : ℝ) / Real.sqrt (y : ℝ)) +
                2 * 10 ^ 10 * (y : ℝ) ^ (5 / 2 : ℝ)))) ≤
        (26 / 1000 : ℝ) * ((N : ℝ) / L) := by
    have hf1 : (1 / 16 : ℝ) * (R₀ : ℝ) * (Real.log (R₀ : ℝ) + 6) ^ 2 ≤
        (1 / 16 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) * ((107 / 1000 : ℝ) * L) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hR₀_le_rpow (by norm_num))
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) (by positivity)
    have hf2 : BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6 ≤
        (7 / 5 : ℝ) ^ 3 * ((204 / 1000 : ℝ) * L) ^ 3 / 6 :=
      div_le_div_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ hH_nn hH_le 3) (pow_le_pow_left₀ (by linarith) (by linarith) 3)
          (by positivity) (by positivity)) (by norm_num)
    have hf3 : 2 * 10 ^ 8 * ((N : ℝ) * (135 / 100 : ℝ) / Real.sqrt (y : ℝ)) +
          2 * 10 ^ 10 * (y : ℝ) ^ (5 / 2 : ℝ) ≤ (21 / 10 : ℝ) * 10 ^ 10 * (N : ℝ) ^ (5 / 6 : ℝ) := by
      have hsy : (N : ℝ) ^ (1 / 6 : ℝ) ≤ Real.sqrt (y : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc (N : ℝ) ^ (1 / 6 : ℝ) = ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul hN_pos.le]; norm_num
          _ ≤ (y : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hy_ge (by norm_num)
      have hdiv : (N : ℝ) / Real.sqrt (y : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by
        have := div_le_div_of_nonneg_left hN_pos.le (Real.rpow_pos_of_pos hN_pos _) hsy
        have hp : (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) = (N : ℝ) ^ (5 / 6 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_sub hN_pos]; norm_num
        linarith
      have hy52 : (y : ℝ) ^ (5 / 2 : ℝ) ≤ (103 / 100 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) := by
        calc (y : ℝ) ^ (5 / 2 : ℝ) ≤ ((101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) ^ (5 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg y) hy_le (by norm_num)
          _ = (101 / 100 : ℝ) ^ (5 / 2 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (5 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ (103 / 100 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) := by
              have h52 : (101 / 100 : ℝ) ^ (5 / 2 : ℝ) ≤ 103 / 100 := by
                have h2 : ((101 / 100 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) ≤ (103 / 100 : ℝ) ^ (2 : ℕ) := by
                  have h5 : ((101 / 100 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) = (101 / 100 : ℝ) ^ (5 : ℕ) := by
                    rw [← Real.rpow_natCast ((101 / 100 : ℝ) ^ (5 / 2 : ℝ)) 2,
                      ← Real.rpow_mul (by norm_num),
                      show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
                      Real.rpow_natCast]
                  rw [h5]; norm_num
                exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) h2
              have hp : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (5 / 2 : ℝ) = (N : ℝ) ^ (5 / 6 : ℝ) := by
                rw [← Real.rpow_mul hN_pos.le]; norm_num
              rw [hp]; exact mul_le_mul_of_nonneg_right h52 (by positivity)
      have ha : 2 * 10 ^ 8 * ((N : ℝ) * (135 / 100 : ℝ) / Real.sqrt (y : ℝ)) ≤
          2 * 10 ^ 8 * (135 / 100 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 8 * (135 / 100 : ℝ))
        linarith [show 2 * 10 ^ 8 * ((N : ℝ) * (135 / 100 : ℝ) / Real.sqrt (y : ℝ)) =
          2 * 10 ^ 8 * (135 / 100 : ℝ) * ((N : ℝ) / Real.sqrt (y : ℝ)) by ring]
      have hN56_nn : (0 : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_nonneg hN_pos.le (5 / 6 : ℝ)
      linarith
    have hmul_all := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hf1 hf2 (by positivity) (by positivity))
        (mul_le_mul (show Real.log (R₀ : ℝ) + 12 ≤ (114 / 1000 : ℝ) * L by linarith) hf3 (by positivity) (by positivity))
        (by positivity) (by positivity))
      (by norm_num : (0 : ℝ) ≤ 3)
    have hpow1415 : (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) = (N : ℝ) ^ (14 / 15 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hN_split : L ^ 6 * (N : ℝ) ^ (14 / 15 : ℝ) = (L ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ)) * ((N : ℝ) / L) := by
      have h1 : (N : ℝ) ^ (14 / 15 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      field_simp [hlogN_pos.ne', (Real.rpow_pos_of_pos hN_pos (1 / 15 : ℝ)).ne']
      linarith [show L ^ 6 * (N : ℝ) ^ (14 / 15 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) * L =
        L ^ 7 * ((N : ℝ) ^ (14 / 15 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ)) by ring]
    set c_L : ℝ := 3 * (1 / 16 : ℝ) * (107 / 1000 : ℝ) ^ 2 * ((7 / 5 : ℝ) ^ 3 * (204 / 1000 : ℝ) ^ 3 / 6) *
      (114 / 1000 : ℝ) * ((21 / 10 : ℝ) * 10 ^ 10)
    have hrew : 3 * ((1 / 16 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) * ((107 / 1000 : ℝ) * L) ^ 2 *
          ((7 / 5 : ℝ) ^ 3 * ((204 / 1000 : ℝ) * L) ^ 3 / 6) *
          ((114 / 1000 : ℝ) * L * ((21 / 10 : ℝ) * 10 ^ 10 * (N : ℝ) ^ (5 / 6 : ℝ)))) =
        c_L * (L ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ)) * ((N : ℝ) / L) := by
      rw [mul_assoc c_L, ← hN_split, ← hpow1415]; dsimp only [c_L]; ring
    rw [hrew] at hmul_all
    calc _ ≤ c_L * (L ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ)) * ((N : ℝ) / L) := hmul_all
      _ ≤ c_L * ((924 : ℝ) ^ 7 / ((46 / 10 : ℝ) * (10 : ℝ) ^ (26 : ℕ))) * ((N : ℝ) / L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_15 (by dsimp only [c_L]; positivity))
            (by positivity)
      _ ≤ (26 / 1000 : ℝ) * ((N : ℝ) / L) :=
          mul_le_mul_of_nonneg_right (by dsimp only [c_L]; norm_num) (by positivity)
  -- Bound Term 3: 3 * D_ub ≤ (1 / 1000) * (N / L)
  have hterm3 :
      3 * (3 * ((47 / 10 : ℝ) * L) *
            ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6) +
              (1 / 16 : ℝ) * (DB : ℝ) * (Real.log (DB : ℝ) + 6) ^ 2) / ((z : ℝ) - 1)) ≤
        (1 / 1000 : ℝ) * ((N : ℝ) / L) := by
    have hzm1 : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 11 : ℝ) ≤ (z : ℝ) - 1 := by linarith
    have hnum1 : BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6 ≤ L ^ 3 := by
      have h := div_le_div_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ hH_nn hH_le 3)
          (pow_le_pow_left₀ (by linarith) (show (1 / 2 : ℝ) * Real.log (DB : ℝ) + 3 ≤ L by linarith) 3)
          (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 6)
      have hle : (7 / 5 : ℝ) ^ 3 * L ^ 3 / 6 ≤ L ^ 3 := by
        have := mul_le_mul_of_nonneg_right (by norm_num : (7 / 5 : ℝ) ^ 3 / 6 ≤ 1) (pow_nonneg hlogN_pos.le 3)
        linarith
      exact h.trans hle
    have hnum2 : (1 / 16 : ℝ) * (DB : ℝ) * (Real.log (DB : ℝ) + 6) ^ 2 ≤ (N : ℝ) * L ^ 3 := by
      have hDB_N : (DB : ℝ) ≤ (N : ℝ) :=
        hDB_le.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 5 : ℝ) ≤ 1)).trans_eq (Real.rpow_one (N : ℝ)))
      have hL2 : (Real.log (DB : ℝ) + 6) ^ 2 ≤ L ^ 3 := by
        have h1 : Real.log (DB : ℝ) + 6 ≤ L := by linarith
        have h2 : (Real.log (DB : ℝ) + 6) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
        calc (Real.log (DB : ℝ) + 6) ^ 2 ≤ L ^ 2 := h2
          _ = L ^ 2 * 1 := (mul_one _).symm
          _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg L)
          _ = L ^ 3 := by ring
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hDB_N (by norm_num : (0 : ℝ) ≤ 1 / 16)) hL2
        (by positivity) (by positivity)
      linarith [show (0 : ℝ) ≤ (N : ℝ) * L ^ 3 by positivity]
    have hnum_tot : 3 * ((47 / 10 : ℝ) * L) *
          ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6) +
            (1 / 16 : ℝ) * (DB : ℝ) * (Real.log (DB : ℝ) + 6) ^ 2) ≤
        30 * L ^ 4 * (N : ℝ) := by
      have hbr : (N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6) +
            (1 / 16 : ℝ) * (DB : ℝ) * (Real.log (DB : ℝ) + 6) ^ 2 ≤ 2 * (N : ℝ) * L ^ 3 := by
        have := mul_le_mul_of_nonneg_left hnum1 hN_pos.le; linarith
      have hm := mul_le_mul_of_nonneg_left hbr (by positivity : 0 ≤ 3 * ((47 / 10 : ℝ) * L))
      linarith [show (0 : ℝ) ≤ L ^ 4 * (N : ℝ) by positivity]
    have hdiv := div_le_div₀ (by positivity) hnum_tot (by positivity) hzm1
    have hN_split : (30 * L ^ 4 * (N : ℝ)) / ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 11 : ℝ)) =
        (60 / L) * (L ^ 6 / (N : ℝ) ^ (1 / 11 : ℝ)) * ((N : ℝ) / L) := by
      field_simp [hlogN_pos.ne', (Real.rpow_pos_of_pos hN_pos (1 / 11 : ℝ)).ne']; ring
    rw [hN_split] at hdiv
    have h60L : 60 / L ≤ 1 := (div_le_one hlogN_pos).mpr (by linarith)
    calc 3 * (3 * ((47 / 10 : ℝ) * L) *
            ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6) +
              (1 / 16 : ℝ) * (DB : ℝ) * (Real.log (DB : ℝ) + 6) ^ 2) / ((z : ℝ) - 1))
        ≤ 3 * ((60 / L) * (L ^ 6 / (N : ℝ) ^ (1 / 11 : ℝ)) * ((N : ℝ) / L)) :=
          mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ ≤ 3 * (1 * ((924 : ℝ) ^ 6 / (10 : ℝ) ^ (36 : ℕ)) * ((N : ℝ) / L)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul h60L hrat_11 (by positivity) zero_le_one) (by positivity))
            (by norm_num)
      _ = (3 * ((924 : ℝ) ^ 6 / (10 : ℝ) ^ (36 : ℕ))) * ((N : ℝ) / L) := by ring
      _ ≤ (1 / 1000 : ℝ) * ((N : ℝ) / L) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

open Classical in
/-- **Pure-GRH Tail Corollary (Explicit `VN N y / (V_lb * J_odd_lb)` Form)**:
combines `smoothedBSet_selberg_upper_tail` with `VN_mul_JN_ge_of_VN_two_lb` for any explicit
Euler-product lower bound `0 < V_lb ≤ External.VN 2 y` (e.g., from Module 1). -/
theorem smoothedBSet_selberg_upper_tail_with_VN_two_lb (hGRH : CitedPremises.UpstreamGRHPremise)
    {N : ℕ} (hEven : Even N) (hN : 10 ^ 400 ≤ N)
    {V_lb : ℝ} (hV_pos : 0 < V_lb)
    (hV_lb : V_lb ≤ BuchstabSwitching.External.VN 2 (Nat.ceil ((N : ℝ) ^ (1 / 3 : ℝ))))
    (hJ_pos : 0 < BuchstabSwitching.H_0 *
        ((1 / 2 : ℝ) * Real.log ((Nat.floor ((N : ℝ) ^ (1 / 5 : ℝ)) : ℕ) : ℝ) + BuchstabSwitching.alpha0) -
      BuchstabSwitching.C_J * ((Nat.floor ((N : ℝ) ^ (1 / 5 : ℝ)) : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) :
    let z := Nat.floor ((N : ℝ) ^ (1 / 11 : ℝ))
    let y := Nat.ceil ((N : ℝ) ^ (1 / 3 : ℝ))
    let xi := Nat.floor ((N : ℝ) ^ (1 / 5 : ℝ))
    (∑ b ∈ BuchstabSwitchingK2.sievedBSet N z y,
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N b) +
      (∑ p ∈ BuchstabSwitchingK2.smallPrimes N y,
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p) ≤
      ((29 / 50 : ℝ) * (N : ℝ) * BuchstabSwitching.External.VN N y) /
          (V_lb * (BuchstabSwitching.H_0 * ((1 / 2 : ℝ) * Real.log (xi : ℝ) + BuchstabSwitching.alpha0) -
            BuchstabSwitching.C_J * (xi : ℝ) ^ (-(1 / 4 : ℝ)))) +
        (13 / 200 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by
  intro z y xi
  have hNR : (10 : ℝ) ^ (400 : ℕ) ≤ (N : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hN
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
    have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ (400 : ℕ) := by
      have h : (10 : ℝ) ^ (1 : ℕ) ≤ (10 : ℝ) ^ (400 : ℕ) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 1 ≤ 400)
      simpa only [pow_one] using h
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 10) (h10.trans hNR)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hN_gt1
  have hxi1 : 1 ≤ xi := by
    have h1 : (10 : ℝ) ^ (80 : ℕ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
      (pow_le_pow_rpow (by norm_num) (by norm_num)).trans (Real.rpow_le_rpow (by positivity) hNR (by norm_num))
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 5 : ℝ))
    have h2 : (1 : ℝ) ≤ (xi : ℝ) := by dsimp only [xi]; linarith
    exact_mod_cast h2
  have hxi_lt_y : xi < y := by
    have h1 : (xi : ℝ) < (y : ℝ) := by
      have hfl : (xi : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
      have hcl : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := Nat.le_ceil _
      have hlt : (N : ℝ) ^ (1 / 5 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hN_gt1 (by norm_num)
      linarith
    exact_mod_cast h1
  have hVN_JN := VN_mul_JN_ge_of_VN_two_lb hEven hxi1 hxi_lt_y hV_pos.le hV_lb
  have hVN_pos : 0 < BuchstabSwitching.External.VN N y := by
    unfold BuchstabSwitching.External.VN
    refine Finset.prod_pos fun p hp => ?_
    have hp_pr := (Finset.mem_filter.mp hp).2.1
    have hp_nd := (Finset.mem_filter.mp hp).2.2
    have h2N : 2 ∣ N := even_iff_two_dvd.mp hEven
    have hp2 : p ≠ 2 := fun h => hp_nd (h ▸ h2N)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast lt_of_le_of_ne hp_pr.two_le hp2.symm
    have : (1 : ℝ) / ((p : ℝ) - 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hJN_pos : 0 < BuchstabSwitching.J_N N y (xi : ℝ) := by
    have hprod_pos : 0 < BuchstabSwitching.External.VN N y * BuchstabSwitching.J_N N y (xi : ℝ) :=
      lt_of_lt_of_le (mul_pos hV_pos hJ_pos) hVN_JN
    exact pos_of_mul_pos_right hprod_pos hVN_pos.le
  have hinv : (1 : ℝ) / BuchstabSwitching.J_N N y (xi : ℝ) ≤
      BuchstabSwitching.External.VN N y /
        (V_lb * (BuchstabSwitching.H_0 * ((1 / 2 : ℝ) * Real.log (xi : ℝ) + BuchstabSwitching.alpha0) -
          BuchstabSwitching.C_J * (xi : ℝ) ^ (-(1 / 4 : ℝ)))) := by
    rw [div_le_div_iff₀ hJN_pos (mul_pos hV_pos hJ_pos)]
    linarith
  have hmain := smoothedBSet_selberg_upper_tail hGRH hEven hN
  refine hmain.trans (add_le_add ?_ le_rfl)
  calc ((29 / 50 : ℝ) * (N : ℝ)) / BuchstabSwitching.J_N N y (xi : ℝ)
      = ((29 / 50 : ℝ) * (N : ℝ)) * (1 / BuchstabSwitching.J_N N y (xi : ℝ)) := by ring
    _ ≤ ((29 / 50 : ℝ) * (N : ℝ)) *
          (BuchstabSwitching.External.VN N y /
            (V_lb * (BuchstabSwitching.H_0 * ((1 / 2 : ℝ) * Real.log (xi : ℝ) + BuchstabSwitching.alpha0) -
              BuchstabSwitching.C_J * (xi : ℝ) ^ (-(1 / 4 : ℝ))))) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring


/-! ## Part 8: Pure-GRH `B`-Side Tail Closure (`N ≥ 10 ^ 25000`) -/

private lemma pow_le_pow_rpow' {a : ℝ} {m n : ℕ} {q : ℝ} (ha : 1 ≤ a) (h : (m : ℝ) ≤ (n : ℝ) * q) :
    a ^ m ≤ (a ^ n) ^ q := by
  rw [← Real.rpow_natCast a m, ← Real.rpow_natCast a n, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le ha h

private lemma nat_ceil_div_mul_ge' {a b : ℕ} (hb : 0 < b) :
    a ≤ ((a + b - 1) / b) * b := by
  have h1 := Nat.lt_mul_div_succ (a + b - 1) hb
  rw [mul_comm, Nat.succ_mul] at h1
  lia

private lemma finset_prod_le_prod_nat {ι : Type*} {s : Finset ι} {f g : ι → ℕ}
    (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact Nat.mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih fun i hi => hfg i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_le_prod_real {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hg_nn : 0 ≤ g a := le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)) hg_nn

private lemma finset_prod_le_one_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa only [Finset.prod_const_one] using finset_prod_le_prod_real hf0 hf1

private lemma rpow_neg_three_halves_le_sub {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
      2 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hn1_ge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by lia : 1 ≤ n - 1)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by lia : 1 ≤ n), Nat.cast_one]
  have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hderiv : ∀ t ∈ Set.uIcc (((n - 1 : ℕ) : ℝ)) (n : ℝ),
      HasDerivAt (fun x : ℝ => -2 * x ^ (-(1 / 2 : ℝ))) (t ^ (-(3 / 2 : ℝ))) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hn1_ge1.trans ht.1)
    have h1 := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht_pos.ne')).const_mul (-2 : ℝ)
    refine h1.congr_deriv ?_
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Set.Icc (((n - 1 : ℕ) : ℝ)) (n : ℝ)) :=
    fun t ht => (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [hn1_ge1.trans ht.1]))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hle)
  have hrhs : ∫ t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), t ^ (-(3 / 2 : ℝ)) =
      2 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [hftc]; ring
  rw [← hrhs, ← Real.rpow_neg (Nat.cast_nonneg n)]
  have hconst : (n : ℝ) ^ (-(3 / 2 : ℝ)) =
      ∫ _t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hcast]; ring
  rw [hconst]
  refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
    (hcont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hle) fun t ht => ?_
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hn1_ge1.trans ht.1)
  have hpos := Real.rpow_le_rpow ht_pos.le ht.2 (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [Real.rpow_neg (by linarith [ht.2]), Real.rpow_neg ht_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _) hpos

private lemma tsum_inv_rpow_three_halves_le_three :
    (∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) ≤ 3 := by
  have hz32 : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine hz32.tsum_le_of_sum_range_le fun M => ?_
  rcases le_or_gt M 2 with hM | hM
  · interval_cases M
    · simp
    · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · have htel : ∀ k : ℕ,
        ∑ n ∈ Finset.range (k + 2), ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
          3 - 2 * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro k
      induction k with
      | zero =>
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
        norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hstep := rpow_neg_three_halves_le_sub (n := m + 2) (by lia)
        have hsub : m + 2 - 1 = m + 1 := by lia
        rw [hsub] at hstep
        linarith
    have hM_eq : M = (M - 2) + 2 := by lia
    rw [hM_eq]
    have h := htel (M - 2)
    have hnn : (0 : ℝ) ≤ 2 * (((M - 2) + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    linarith

/-- Explicit premise-free upper bound `BuchstabSwitching.C_J ≤ 10 ^ 14`. -/
theorem C_J_le_ten_pow_fourteen : BuchstabSwitching.C_J ≤ (10 : ℝ) ^ (14 : ℕ) := by
  have hHq : BuchstabSwitching.H_quarter ≤ (10 : ℝ) ^ (13 : ℕ) := by
    unfold BuchstabSwitching.H_quarter
    refine BuchstabSwitching.summable_abs_h_J_mul_rpow.tsum_le_of_sum_range_le fun M => ?_
    set P : Finset ℕ := (Finset.range M).filter (fun p => p.Prime ∧ 2 < p)
    have hP : ∀ p ∈ P, p.Prime ∧ 2 < p := fun p hp => (Finset.mem_filter.mp hp).2
    have hsub : (Finset.range M).filter (fun b => Odd b ∧ ∀ p ∈ b.primeFactors, b.factorization p ≤ 2) ⊆
        BuchstabSwitching.B_cubefree P := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_range, BuchstabSwitching.B_cubefree, Finset.mem_Icc] at hb ⊢
      rcases hb with ⟨hbM, hb_odd, hb_fac⟩
      have hb0 : b ≠ 0 := by intro h0; subst h0; exact absurd hb_odd (by decide)
      have hb_pf : b.primeFactors ⊆ P := by
        intro p hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hp_ne2 : p ≠ 2 := by
          intro h2; subst h2
          exact Nat.not_even_iff_odd.mpr hb_odd (even_iff_two_dvd.mpr hp_dvd)
        have hp_le : p ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hp_dvd
        have hp_ge2 : 2 ≤ p := hp_prime.two_le
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by lia), hp_prime, by lia⟩
      have hb_le : b ≤ ∏ p ∈ P, p ^ 2 := by
        have h_eq : b = ∏ p ∈ b.primeFactors, p ^ b.factorization p :=
          Nat.prod_primeFactors_pow_factorization hb0
        calc b = ∏ p ∈ b.primeFactors, p ^ b.factorization p := h_eq
          _ ≤ ∏ p ∈ b.primeFactors, p ^ 2 :=
              finset_prod_le_prod_nat fun p hp =>
                Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hb_fac p hp)
          _ ≤ ∏ p ∈ P, p ^ 2 := by
              have hle_prod : ∀ s t : Finset ℕ, s ⊆ t → (∀ p ∈ t, 1 ≤ p ^ 2) →
                  ∏ p ∈ s, p ^ 2 ≤ ∏ p ∈ t, p ^ 2 := by
                intro s t hst ht1
                rw [← Finset.prod_sdiff hst]
                exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun p hp => ht1 p (Finset.mem_sdiff.mp hp).1)
              exact hle_prod _ _ hb_pf fun p hp => Nat.one_le_pow 2 p (hP p hp).1.pos
      exact ⟨⟨Nat.pos_of_ne_zero hb0, hb_le⟩, hb_odd, hb_pf, hb_fac⟩
    have hsum_eq : ∑ b ∈ Finset.range M, |BuchstabSwitching.h_J b| * (b : ℝ) ^ (1 / 4 : ℝ) =
        ∑ b ∈ (Finset.range M).filter (fun b => Odd b ∧ ∀ p ∈ b.primeFactors, b.factorization p ≤ 2),
          |BuchstabSwitching.h_J b| * (b : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs with hcond
      · rfl
      · have hh0 : BuchstabSwitching.h_J b = 0 := by
          unfold BuchstabSwitching.h_J
          split_ifs
          rfl
        rw [hh0, abs_zero, zero_mul]
    have hprod_le : ∏ p ∈ P, (1 + (2 * (p : ℝ) ^ (1 / 4 : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ)) /
          ((p : ℝ) * ((p : ℝ) - 2))) ≤ Real.exp 27 := by
      have h1 : ∏ p ∈ P, (1 + (2 * (p : ℝ) ^ (1 / 4 : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ)) /
            ((p : ℝ) * ((p : ℝ) - 2))) ≤
          ∏ p ∈ P, Real.exp ((2 * (p : ℝ) ^ (1 / 4 : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ)) /
            ((p : ℝ) * ((p : ℝ) - 2))) := by
        refine finset_prod_le_prod_real (fun p hp => ?_) (fun p _ => ?_)
        · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).2
          have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          positivity
        · rw [add_comm]; exact Real.add_one_le_exp _
      rw [← Real.exp_sum] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hpt : ∀ p ∈ P, (2 * (p : ℝ) ^ (1 / 4 : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ)) /
          ((p : ℝ) * ((p : ℝ) - 2)) ≤ 9 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        intro p hp
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).2
        have hr1 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hnum : 2 * (p : ℝ) ^ (1 / 4 : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ) ≤ 3 * (p : ℝ) ^ (1 / 2 : ℝ) := by linarith
        have hden : (p : ℝ) ^ 2 / 3 ≤ (p : ℝ) * ((p : ℝ) - 2) := by nlinarith
        have hrpow_id : (p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ 2 = ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_sub (by positivity),
            ← Real.rpow_neg (by positivity)]
          congr 1; norm_num
        have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
        calc (2 * (p : ℝ) ^ (1 / 4 : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 2))
            ≤ (3 * (p : ℝ) ^ (1 / 2 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 2)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ (3 * (p : ℝ) ^ (1 / 2 : ℝ)) / ((p : ℝ) ^ 2 / 3) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = 9 * ((p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ 2) := by ring
          _ = 9 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hrpow_id]
      have hz32 : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      calc ∑ p ∈ P, (2 * (p : ℝ) ^ (1 / 4 : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 2))
          ≤ ∑ p ∈ P, 9 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := Finset.sum_le_sum hpt
        _ = 9 * ∑ p ∈ P, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := (Finset.mul_sum P _ _).symm
        _ ≤ 9 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left (hz32.sum_le_tsum P (fun _ _ => by positivity)) (by norm_num)
        _ ≤ 9 * 3 := mul_le_mul_of_nonneg_left tsum_inv_rpow_three_halves_le_three (by norm_num)
        _ = 27 := by norm_num
    have hexp27 : Real.exp 27 ≤ (10 : ℝ) ^ (13 : ℕ) := by
      have he := Real.exp_one_lt_d9
      have h1 : Real.exp 27 = (Real.exp 1) ^ (27 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      calc (Real.exp 1) ^ (27 : ℕ) ≤ (3 : ℝ) ^ (27 : ℕ) :=
            pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 27
        _ ≤ (10 : ℝ) ^ (13 : ℕ) := by norm_num
    calc ∑ b ∈ Finset.range M, |BuchstabSwitching.h_J b| * (b : ℝ) ^ (1 / 4 : ℝ)
        = ∑ b ∈ (Finset.range M).filter (fun b => Odd b ∧ ∀ p ∈ b.primeFactors, b.factorization p ≤ 2),
            |BuchstabSwitching.h_J b| * (b : ℝ) ^ (1 / 4 : ℝ) := hsum_eq
      _ ≤ ∑ b ∈ BuchstabSwitching.B_cubefree P, |BuchstabSwitching.h_J b| * (b : ℝ) ^ (1 / 4 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∏ p ∈ P, (1 + (2 * (p : ℝ) ^ (1 / 4 : ℝ) + (p : ℝ) ^ (1 / 2 : ℝ)) /
            ((p : ℝ) * ((p : ℝ) - 2))) := BuchstabSwitching.sum_B_cubefree_abs_rpow P hP
      _ ≤ Real.exp 27 := hprod_le
      _ ≤ (10 : ℝ) ^ (13 : ℕ) := hexp27
  have halpha_le : BuchstabSwitching.alpha0 ≤ 1 := by
    unfold BuchstabSwitching.alpha0
    have h1 := (BuchstabSwitching.harmonic_sub_log_sub_eulerMascheroni_bounds 1 (by norm_num)).1
    have hh1 : (harmonic 1 : ℚ) = 1 := by unfold harmonic; simp
    rw [hh1, Rat.cast_one] at h1
    simp only [Nat.cast_one, Real.log_one, sub_zero] at h1
    linarith [Real.log_two_lt_d9]
  unfold BuchstabSwitching.C_J BuchstabSwitching.C_F0
  have hsum : BuchstabSwitching.alpha0 + (78 / 100 : ℝ) ≤ 2 := by linarith
  have hHq_nn := BuchstabSwitching.H_quarter_nonneg
  calc (BuchstabSwitching.alpha0 + (78 / 100 : ℝ)) * BuchstabSwitching.H_quarter
      ≤ 2 * (10 : ℝ) ^ (13 : ℕ) :=
        mul_le_mul hsum hHq hHq_nn (by norm_num)
    _ ≤ (10 : ℝ) ^ (14 : ℕ) := by norm_num

/-- Pure-`ℕ` `64 × 32` panel ceiling for `I_B` on `[1/11, 1/3] × [1/3, (1-u)/2]` at `N ≥ 10 ^ 25000`,
scaled by `10 ^ 9` with `+ 1 / 10^9` prime-reciprocal error per panel and `- 2 / 16896` log shift. -/
private def bPanelTermCeil64 (i j : ℕ) : ℕ :=
  let ua := 24 + i
  let ub := 25 + i
  let va := 5632 + (64 - i) * j
  let vb := 5632 + (64 - i) * (j + 1)
  let lu_num := (ub * ub - ua * ua) * 1000000000 + 2 * ua * ub
  let lu_den := 2 * ua * ub * 1000000000
  let lv_num := (vb * vb - va * va) * 1000000000 + 2 * va * vb
  let lv_den := 2 * va * vb * 1000000000
  let m_n := max (16896 - 64 * ub - vb) (8448 - 32 * ub)
  let d_n := m_n - 2
  let num := lu_num * lv_num * 16896
  let den := lu_den * lv_den * d_n
  (num * 1000000000 + den - 1) / den

private lemma bPanelTermCeil64_chunk0 :
    (∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 32, bPanelTermCeil64 i j) ≤ 292320000 := by decide

private lemma bPanelTermCeil64_chunk1 :
    (∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 32, bPanelTermCeil64 (16 + i) j) ≤ 157720000 := by decide

private lemma bPanelTermCeil64_chunk2 :
    (∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 32, bPanelTermCeil64 (32 + i) j) ≤ 82515000 := by decide

private lemma bPanelTermCeil64_chunk3 :
    (∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 32, bPanelTermCeil64 (48 + i) j) ≤ 26880000 := by decide

private lemma bPanelTermCeil64_sum_le :
    (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 32, bPanelTermCeil64 i j) ≤ 559435000 := by
  have h1 : (∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 32, bPanelTermCeil64 i j) =
      (∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 32, bPanelTermCeil64 i j) +
      (∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 32, bPanelTermCeil64 (16 + i) j) +
      (∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 32, bPanelTermCeil64 (32 + i) j) +
      (∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 32, bPanelTermCeil64 (48 + i) j) := by
    rw [show (64 : ℕ) = 48 + 16 by norm_num, Finset.sum_range_add,
      show (48 : ℕ) = 32 + 16 by norm_num, Finset.sum_range_add,
      show (32 : ℕ) = 16 + 16 by norm_num, Finset.sum_range_add]
  rw [h1]
  have c0 := bPanelTermCeil64_chunk0
  have c1 := bPanelTermCeil64_chunk1
  have c2 := bPanelTermCeil64_chunk2
  have c3 := bPanelTermCeil64_chunk3
  lia

private lemma log_ten_pow_25000_ge_57500 : (57500 : ℝ) ≤ Real.log ((10 : ℝ) ^ (25000 : ℕ)) := by
  have h23 : (23 : ℝ) ≤ Real.log ((10 : ℝ) ^ (10 : ℕ)) := by
    have he := Real.exp_one_lt_d9
    have hpow : Real.exp (23 : ℝ) ≤ (10 : ℝ) ^ (10 : ℕ) := by
      have h1 : Real.exp (23 : ℝ) = (Real.exp 1) ^ (23 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      calc (Real.exp 1) ^ (23 : ℕ) ≤ (2718282 / 1000000 : ℝ) ^ (23 : ℕ) :=
            pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 23
        _ ≤ (10 : ℝ) ^ (10 : ℕ) := by norm_num
    have h := Real.log_le_log (Real.exp_pos 23) hpow
    rwa [Real.log_exp] at h
  rw [Real.log_pow] at h23 ⊢
  push_cast at h23 ⊢
  linarith

private lemma log_ten_pow_25000_le_57700 : Real.log ((10 : ℝ) ^ (25000 : ℕ)) ≤ 57700 := by
  have h13 : Real.log ((10 : ℝ) ^ (13 : ℕ)) ≤ 30 := by
    have he := Real.exp_one_gt_d9
    have hpow : (10 : ℝ) ^ (13 : ℕ) ≤ Real.exp (30 : ℝ) := by
      have h1 : Real.exp (30 : ℝ) = (Real.exp 1) ^ (30 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      have h20 : (20 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (3 : ℕ) := by norm_num
      have h30 : ((2718 / 1000 : ℝ) ^ (3 : ℕ)) ^ (10 : ℕ) = (2718 / 1000 : ℝ) ^ (30 : ℕ) := by rw [← pow_mul]
      calc (10 : ℝ) ^ (13 : ℕ) ≤ (20 : ℝ) ^ (10 : ℕ) := by norm_num
        _ ≤ ((2718 / 1000 : ℝ) ^ (3 : ℕ)) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h20 10
        _ = (2718 / 1000 : ℝ) ^ (30 : ℕ) := h30
        _ ≤ (Real.exp 1) ^ (30 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 30
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_exp] at h
  rw [Real.log_pow] at h13 ⊢
  push_cast at h13 ⊢
  linarith

private structure LargeN25000Facts (N : ℕ) : Prop where
  hN_gt1 : (1 : ℝ) < (N : ℝ)
  hlogN_ge : (57500 : ℝ) ≤ Real.log (N : ℝ)
  hN_11_ge60 : (10 : ℝ) ^ (60 : ℕ) ≤ (N : ℝ) ^ (1 / 11 : ℝ)
  hN_004_ge100 : (10 : ℝ) ^ (100 : ℕ) ≤ (N : ℝ) ^ (4 / 1000 : ℝ)
  hN_13_ge133 : (10 : ℝ) ^ (133 : ℕ) ≤ (N : ℝ) ^ (1 / 3 : ℝ)
  hN_248_ge101 : (10 : ℝ) ^ (101 : ℕ) ≤ (N : ℝ) ^ (248 / 1000 : ℝ)
  hN_833_ge20 : (10 : ℝ) ^ (20 : ℕ) ≤ (N : ℝ) ^ (8 / 33 : ℝ)
  hN_23_ge100 : (100 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ)
  hN_13m_ge10 : (10 : ℝ) ^ (10 : ℕ) ≤ (N : ℝ) ^ (1 / 3 - 8 / 1000 : ℝ)
  hrat_500 : (Real.log (N : ℝ)) ^ 7 / (N : ℝ) ^ (2 / 1000 : ℝ) ≤ (57700 : ℝ) ^ 7 / (10 : ℝ) ^ (50 : ℕ)
  hrat_15 : (Real.log (N : ℝ)) ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ) ≤ (57700 : ℝ) ^ 7 / (10 : ℝ) ^ (50 : ℕ)
  hrat_11 : (Real.log (N : ℝ)) ^ 6 / (N : ℝ) ^ (1 / 11 : ℝ) ≤ (57700 : ℝ) ^ 6 / (10 : ℝ) ^ (50 : ℕ)
  hN10 : 10 ^ 10 ≤ N

private lemma large_N_25000_facts {N : ℕ} (hN : 10 ^ 25000 ≤ N) : LargeN25000Facts N := by
  have hNR : (10 : ℝ) ^ (25000 : ℕ) ≤ (N : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hN
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  have hNR_ge10 : (10 : ℝ) ≤ (10 : ℝ) ^ (25000 : ℕ) := by
    have h : (10 : ℝ) ^ (1 : ℕ) ≤ (10 : ℝ) ^ (25000 : ℕ) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 1 ≤ 25000)
    simpa only [pow_one] using h
  have hlogM_ge := log_ten_pow_25000_ge_57500
  have hlogM_le := log_ten_pow_25000_le_57700
  have hM_11 : (10 : ℝ) ^ (60 : ℕ) ≤ ((10 : ℝ) ^ (25000 : ℕ)) ^ (1 / 11 : ℝ) := pow_le_pow_rpow' (by norm_num) (by norm_num)
  have hM_004 : (10 : ℝ) ^ (100 : ℕ) ≤ ((10 : ℝ) ^ (25000 : ℕ)) ^ (4 / 1000 : ℝ) := pow_le_pow_rpow' (by norm_num) (by norm_num)
  have hM_13 : (10 : ℝ) ^ (133 : ℕ) ≤ ((10 : ℝ) ^ (25000 : ℕ)) ^ (1 / 3 : ℝ) := pow_le_pow_rpow' (by norm_num) (by norm_num)
  have hM_248 : (10 : ℝ) ^ (101 : ℕ) ≤ ((10 : ℝ) ^ (25000 : ℕ)) ^ (248 / 1000 : ℝ) := pow_le_pow_rpow' (by norm_num) (by norm_num)
  have hM_833 : (10 : ℝ) ^ (20 : ℕ) ≤ ((10 : ℝ) ^ (25000 : ℕ)) ^ (8 / 33 : ℝ) := pow_le_pow_rpow' (by norm_num) (by norm_num)
  have hM_23 : (10 : ℝ) ^ (2 : ℕ) ≤ ((10 : ℝ) ^ (25000 : ℕ)) ^ (2 / 3 : ℝ) := pow_le_pow_rpow' (by norm_num) (by norm_num)
  have hM_13m : (10 : ℝ) ^ (10 : ℕ) ≤ ((10 : ℝ) ^ (25000 : ℕ)) ^ (1 / 3 - 8 / 1000 : ℝ) := pow_le_pow_rpow' (by norm_num) (by norm_num)
  have hM_500 : (10 : ℝ) ^ (50 : ℕ) ≤ ((10 : ℝ) ^ (25000 : ℕ)) ^ (2 / 1000 : ℝ) := pow_le_pow_rpow' (by norm_num) (by norm_num)
  have hM_15 : (10 : ℝ) ^ (50 : ℕ) ≤ ((10 : ℝ) ^ (25000 : ℕ)) ^ (1 / 15 : ℝ) := pow_le_pow_rpow' (by norm_num) (by norm_num)
  have hM_11d : (10 : ℝ) ^ (50 : ℕ) ≤ ((10 : ℝ) ^ (25000 : ℕ)) ^ (1 / 11 : ℝ) := pow_le_pow_rpow' (by norm_num) (by norm_num)
  have hN10 : 10 ^ 10 ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hN
  clear hN
  generalize (10 : ℝ) ^ (25000 : ℕ) = M at hNR hNR_ge10 hlogM_ge hlogM_le hM_11 hM_004 hM_13 hM_248 hM_833 hM_23 hM_13m hM_500 hM_15 hM_11d
  have hM_pos : 0 < M := by linarith
  have hM_ge2 : 2 ≤ M := by linarith
  have hM_ge1 : 1 ≤ M := by linarith
  refine
    { hN_gt1 := by linarith
      hlogN_ge := hlogM_ge.trans (Real.log_le_log hM_pos hNR)
      hN_11_ge60 := hM_11.trans (Real.rpow_le_rpow hM_pos.le hNR (by norm_num))
      hN_004_ge100 := hM_004.trans (Real.rpow_le_rpow hM_pos.le hNR (by norm_num))
      hN_13_ge133 := hM_13.trans (Real.rpow_le_rpow hM_pos.le hNR (by norm_num))
      hN_248_ge101 := hM_248.trans (Real.rpow_le_rpow hM_pos.le hNR (by norm_num))
      hN_833_ge20 := hM_833.trans (Real.rpow_le_rpow hM_pos.le hNR (by norm_num))
      hN_23_ge100 := by
        have h1 : (10 : ℝ) ^ (2 : ℕ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
          hM_23.trans (Real.rpow_le_rpow hM_pos.le hNR (by norm_num))
        linarith [show (10 : ℝ) ^ (2 : ℕ) = 100 by norm_num]
      hN_13m_ge10 := hM_13m.trans (Real.rpow_le_rpow hM_pos.le hNR (by norm_num))
      hrat_500 := by
        have hanti := log_pow_div_rpow_anti (k := 7) (α := 2 / 1000) (X₀ := M)
          hM_ge2 hNR (by linarith)
        exact hanti.trans (div_le_div₀ (by positivity)
          (pow_le_pow_left₀ (Real.log_nonneg hM_ge1) hlogM_le 7) (by positivity) hM_500)
      hrat_15 := by
        have hanti := log_pow_div_rpow_anti (k := 7) (α := 1 / 15) (X₀ := M)
          hM_ge2 hNR (by linarith)
        exact hanti.trans (div_le_div₀ (by positivity)
          (pow_le_pow_left₀ (Real.log_nonneg hM_ge1) hlogM_le 7) (by positivity) hM_15)
      hrat_11 := by
        have hanti := log_pow_div_rpow_anti (k := 6) (α := 1 / 11) (X₀ := M)
          hM_ge2 hNR (by linarith)
        exact hanti.trans (div_le_div₀ (by positivity)
          (pow_le_pow_left₀ (Real.log_nonneg hM_ge1) hlogM_le 6) (by positivity) hM_11d)
      hN10 := hN10 }

set_option maxHeartbeats 800000 in
private lemma sum_bTriples_bochner_le_1e25000_of_facts (hGRH : CitedPremises.UpstreamGRHPremise)
    {N : ℕ} (hF : LargeN25000Facts N) :
    let z := Nat.ceil ((N : ℝ) ^ (1 / 11 : ℝ))
    let y := Nat.ceil ((N : ℝ) ^ (1 / 3 : ℝ))
    ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - t.1 * t.2.1 * t.2.2) ≤
      (5595 / 10000 : ℝ) * (N : ℝ) := by
  intro z y
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := hF.hN_gt1.le
  have hN1_nat : 1 ≤ N := le_trans (by norm_num) hF.hN10
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hlogN_ge : (57500 : ℝ) ≤ Real.log (N : ℝ) := hF.hlogN_ge
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hz_ge : (N : ℝ) ^ (1 / 11 : ℝ) ≤ (z : ℝ) := Nat.le_ceil _
  have hy_ge : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := Nat.le_ceil _
  have hN11_ge60 : (10 : ℝ) ^ (60 : ℕ) ≤ (N : ℝ) ^ (1 / 11 : ℝ) := hF.hN_11_ge60
  have hN13_ge133 : (10 : ℝ) ^ (133 : ℕ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := hF.hN_13_ge133
  clear hF
  -- Define 64 × 32 rational grid endpoints on [1/11, 1/3] × [1/3, (1 - u)/2]
  let ua_r : ℕ → ℝ := fun i => ((24 + i : ℕ) : ℝ) / 264
  let ub_r : ℕ → ℝ := fun i => ((25 + i : ℕ) : ℝ) / 264
  let va_r : ℕ → ℕ → ℝ := fun i j => ((5632 + (64 - i) * j : ℕ) : ℝ) / 16896
  let vb_r : ℕ → ℕ → ℝ := fun i j => ((5632 + (64 - i) * (j + 1) : ℕ) : ℝ) / 16896
  let P1_pan : ℕ → Finset ℕ := fun i =>
    (Finset.Ico (Nat.ceil ((N : ℝ) ^ (ua_r i))) (Nat.ceil ((N : ℝ) ^ (ub_r i)))).filter Nat.Prime
  let P2_pan : ℕ → ℕ → Finset ℕ := fun i j =>
    (Finset.Ico (Nat.ceil ((N : ℝ) ^ (va_r i j))) (Nat.ceil ((N : ℝ) ^ (vb_r i j)))).filter Nat.Prime
  let Pairs := ((Finset.Ico z y).filter Nat.Prime ×ˢ (Finset.Ico y N).filter Nat.Prime).filter
    (fun pq => pq.1 * pq.2 * pq.2 < N)
  have hfib_p12 :
      ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
          External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - t.1 * t.2.1 * t.2.2) ≤
        ∑ pq ∈ Pairs,
          ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
            External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) := by
    have hmap : ∀ t ∈ BuchstabSwitchingK2.bTriples N z y, (t.1, t.2.1) ∈ Pairs := by
      intro t ht
      have ht' := Finset.mem_filter.mp ht
      have hprod := Finset.mem_product.mp ht'.1
      have hprod2 := Finset.mem_product.mp hprod.2
      have hp23 : t.2.1 ≤ t.2.2 := ht'.2.1
      have hlt : t.1 * t.2.1 * t.2.2 < N := ht'.2.2.2.2.2.2.2.2
      have hlt2 : t.1 * t.2.1 * t.2.1 < N :=
        lt_of_le_of_lt (Nat.mul_le_mul_left (t.1 * t.2.1) hp23) hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hprod.1, ht'.2.2.1⟩, Finset.mem_filter.mpr ⟨hprod2.1, ht'.2.2.2.1⟩⟩, hlt2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_le_sum fun pq _ => ?_
    have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ => t.2.2)
        ((BuchstabSwitchingK2.bTriples N z y).filter (fun t => (t.1, t.2.1) = pq) : Set (ℕ × ℕ × ℕ)) := by
      intro a ha b hb heq
      dsimp only at heq
      have h12 : (a.1, a.2.1) = (b.1, b.2.1) := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      exact Prod.ext (Prod.mk.inj h12).1 (Prod.ext (Prod.mk.inj h12).2 heq)
    have himg_sub : ((BuchstabSwitchingK2.bTriples N z y).filter (fun t => (t.1, t.2.1) = pq)).image
        (fun t => t.2.2) ⊆ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N) := by
      intro p₃ hp₃
      rcases Finset.mem_image.mp hp₃ with ⟨t, ht, rfl⟩
      have ht' := Finset.mem_filter.mp ht
      have hbt := Finset.mem_filter.mp ht'.1
      have hp3_pr : t.2.2.Prime := hbt.2.2.2.2.1
      have hp3_lt : t.2.2 < N := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_product.mp hbt.1).2).2).2
      have hlt : t.1 * t.2.1 * t.2.2 < N := hbt.2.2.2.2.2.2.2.2
      rw [← (Prod.mk.inj ht'.2).1, ← (Prod.mk.inj ht'.2).2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp3_pr.two_le, hp3_lt⟩, hp3_pr, hlt⟩
    have hrew : ∑ t ∈ (BuchstabSwitchingK2.bTriples N z y).filter (fun t => (t.1, t.2.1) = pq),
          External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - t.1 * t.2.1 * t.2.2) =
        ∑ p₃ ∈ ((BuchstabSwitchingK2.bTriples N z y).filter (fun t => (t.1, t.2.1) = pq)).image (fun t => t.2.2),
          External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun t ht => ?_
      have he := (Finset.mem_filter.mp ht).2
      rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ =>
      External.smoothedPrimeWeight_nonneg SmoothExplicitFormula.bochnerKernel_admissible N _
  have hcov_Pairs : Pairs ⊆ (Finset.range 64).biUnion
      (fun i => (Finset.range 32).biUnion
        (fun j => (P1_pan i ×ˢ P2_pan i j).filter (fun pq => pq.1 * pq.2 * pq.2 < N))) := by
    intro pq hpq
    rcases Finset.mem_filter.mp hpq with ⟨hprod, hlt2⟩
    rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hp1_ico, hp1_pr⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hp2_ico, hp2_pr⟩
    have hp1_lo : (N : ℝ) ^ (ua_r 0) ≤ (pq.1 : ℝ) := by
      have h0 : ua_r 0 = 1 / 11 := by dsimp only [ua_r]; norm_num
      rw [h0]; exact hz_ge.trans (by exact_mod_cast (Finset.mem_Ico.mp hp1_ico).1)
    have hp1_hi : (pq.1 : ℝ) < (N : ℝ) ^ (ub_r 63) := by
      have h63 : ub_r 63 = 1 / 3 := by dsimp only [ub_r]; norm_num
      rw [h63]; exact Nat.lt_ceil.mp (Finset.mem_Ico.mp hp1_ico).2
    have hex_i : ∃ i ∈ Finset.range 64, (N : ℝ) ^ (ua_r i) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (N : ℝ) ^ (ub_r i) := by
      have hstep : ∀ k : ℕ, k ≤ 64 → (N : ℝ) ^ (ua_r 0) ≤ (pq.1 : ℝ) → (pq.1 : ℝ) < (N : ℝ) ^ (ua_r k) →
          ∃ i ∈ Finset.range k, (N : ℝ) ^ (ua_r i) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) < (N : ℝ) ^ (ub_r i) := by
        intro k
        induction k with
        | zero => intro _ h1 h2; linarith
        | succ m ih =>
          intro hm hlo hhi
          by_cases hlt : (pq.1 : ℝ) < (N : ℝ) ^ (ua_r m)
          · rcases ih (by lia) hlo hlt with ⟨i, hi, h1, h2⟩
            exact ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; lia), h1, h2⟩
          · push Not at hlt
            have heq : ub_r m = ua_r (m + 1) := by dsimp only [ua_r, ub_r]; push_cast; ring
            exact ⟨m, Finset.mem_range.mpr (by lia), hlt, heq ▸ hhi⟩
      have h64 : ua_r 64 = ub_r 63 := by norm_num [ua_r, ub_r]
      exact hstep 64 le_rfl hp1_lo (h64 ▸ hp1_hi)
    rcases hex_i with ⟨i, hi, hp1_ge_i, hp1_lt_i⟩
    have hp2_lo : (N : ℝ) ^ (va_r i 0) ≤ (pq.2 : ℝ) := by
      have h0 : va_r i 0 = 1 / 3 := by dsimp only [va_r]; norm_num
      rw [h0]; exact hy_ge.trans (by exact_mod_cast (Finset.mem_Ico.mp hp2_ico).1)
    have hp2_hi : (pq.2 : ℝ) < (N : ℝ) ^ (vb_r i 31) := by
      have hi64 : i < 64 := Finset.mem_range.mp hi
      have h31 : vb_r i 31 = (1 - ua_r i) / 2 := by
        dsimp only [vb_r, ua_r]
        have hsub : ((64 - i : ℕ) : ℝ) = 64 - (i : ℝ) := by rw [Nat.cast_sub hi64.le]; norm_num
        push_cast; rw [hsub]; ring
      rw [h31]
      have hsq : ((pq.2 : ℝ)) ^ 2 < (N : ℝ) ^ (1 - ua_r i) := by
        have hltR : ((pq.1 : ℝ) * ((pq.2 : ℝ) ^ 2)) < (N : ℝ) := by
          have : ((pq.1 * pq.2 * pq.2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hlt2
          rw [Nat.cast_mul, Nat.cast_mul] at this; linarith
        have hprod : (N : ℝ) ^ (ua_r i) * (pq.2 : ℝ) ^ 2 < (N : ℝ) :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp1_ge_i (sq_nonneg _)) hltR
        have hdiv : (pq.2 : ℝ) ^ 2 < (N : ℝ) / (N : ℝ) ^ (ua_r i) :=
          (lt_div_iff₀ (Real.rpow_pos_of_pos hN_pos _)).mpr (by linarith)
        have hpow : (N : ℝ) / (N : ℝ) ^ (ua_r i) = (N : ℝ) ^ (1 - ua_r i) := by
          rw [Real.rpow_sub hN_pos, Real.rpow_one]
        rwa [hpow] at hdiv
      have hsq_rhs : ((N : ℝ) ^ ((1 - ua_r i) / 2)) ^ (2 : ℕ) = (N : ℝ) ^ (1 - ua_r i) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (Real.rpow_nonneg hN_pos.le _) (hsq_rhs.symm ▸ hsq)
    have hex_j : ∃ j ∈ Finset.range 32, (N : ℝ) ^ (va_r i j) ≤ (pq.2 : ℝ) ∧ (pq.2 : ℝ) < (N : ℝ) ^ (vb_r i j) := by
      have hstep : ∀ k : ℕ, k ≤ 32 → (N : ℝ) ^ (va_r i 0) ≤ (pq.2 : ℝ) → (pq.2 : ℝ) < (N : ℝ) ^ (va_r i k) →
          ∃ j ∈ Finset.range k, (N : ℝ) ^ (va_r i j) ≤ (pq.2 : ℝ) ∧ (pq.2 : ℝ) < (N : ℝ) ^ (vb_r i j) := by
        intro k
        induction k with
        | zero => intro _ h1 h2; linarith
        | succ m ih =>
          intro hm hlo hhi
          by_cases hlt : (pq.2 : ℝ) < (N : ℝ) ^ (va_r i m)
          · rcases ih (by lia) hlo hlt with ⟨j, hj, h1, h2⟩
            exact ⟨j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; lia), h1, h2⟩
          · push Not at hlt
            have heq : vb_r i m = va_r i (m + 1) := rfl
            exact ⟨m, Finset.mem_range.mpr (by lia), hlt, heq ▸ hhi⟩
      have h32 : va_r i 32 = vb_r i 31 := rfl
      exact hstep 32 le_rfl hp2_lo (h32 ▸ hp2_hi)
    rcases hex_j with ⟨j, hj, hp2_ge_j, hp2_lt_j⟩
    refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hlt2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hp1_ge_i, Nat.lt_ceil.mpr hp1_lt_i⟩, hp1_pr⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hp2_ge_j, Nat.lt_ceil.mpr hp2_lt_j⟩, hp2_pr⟩
  have hlog50_lt4 : Real.log 50 < 4 := by
    have he := Real.exp_one_gt_d9
    have hpow : (50 : ℝ) < Real.exp 4 := by
      have h4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc (50 : ℝ) < (271 / 100 : ℝ) ^ (4 : ℕ) := by norm_num
        _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have h := Real.log_lt_log (by norm_num) hpow
    rwa [Real.log_exp] at h
  have hper_panel : ∀ i ∈ Finset.range 64, ∀ j ∈ Finset.range 32,
      ∑ pq ∈ (P1_pan i ×ˢ P2_pan i j).filter (fun pq => pq.1 * pq.2 * pq.2 < N),
          ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
            External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) ≤
        ((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ)) * ((bPanelTermCeil64 i j : ℝ) / 10 ^ 9) := by
    intro i hi j hj
    have hi64 : i < 64 := Finset.mem_range.mp hi
    have hj32 : j < 32 := Finset.mem_range.mp hj
    set ua_n : ℕ := 24 + i
    set ub_n : ℕ := 25 + i
    set va_n : ℕ := 5632 + (64 - i) * j
    set vb_n : ℕ := 5632 + (64 - i) * (j + 1)
    set m_n : ℕ := max (16896 - 64 * ub_n - vb_n) (8448 - 32 * ub_n)
    set d_n : ℕ := m_n - 2
    have hua_ge : 24 ≤ ua_n := by dsimp only [ua_n]; lia
    have hub_le : ub_n ≤ 88 := by dsimp only [ub_n]; lia
    have hva_ge : 5632 ≤ va_n := by dsimp only [va_n]; lia
    have h8448_ge : 5632 ≤ 8448 - 32 * ub_n := by lia
    have hm_ge : 5632 ≤ m_n := le_trans h8448_ge (le_max_right _ _)
    have hd_pos_nat : 0 < d_n := by dsimp only [d_n]; lia
    set denom : ℝ := (d_n : ℝ) / 16896
    have hdenom_pos : 0 < denom := div_pos (Nat.cast_pos.mpr hd_pos_nat) (by norm_num)
    have hdenom_eq : denom = max (1 - ub_r i - vb_r i j) ((1 - ub_r i) / 2) - 2 / 16896 := by
      have hm_eq : (m_n : ℝ) / 16896 = max (1 - ub_r i - vb_r i j) ((1 - ub_r i) / 2) := by
        have h1 : ((8448 - 32 * ub_n : ℕ) : ℝ) / 16896 = (1 - ub_r i) / 2 := by
          rw [Nat.cast_sub (by lia : 32 * ub_n ≤ 8448), Nat.cast_mul]
          have hub_eq : ub_r i = (ub_n : ℝ) / 264 := rfl
          rw [hub_eq]; push_cast; ring
        have h2 : max (1 - ub_r i - vb_r i j) ((1 - ub_r i) / 2) =
            max (((16896 - 64 * ub_n - vb_n : ℕ) : ℝ) / 16896) ((1 - ub_r i) / 2) := by
          by_cases hle : 64 * ub_n + vb_n ≤ 16896
          · congr 1
            rw [Nat.cast_sub (by lia : vb_n ≤ 16896 - 64 * ub_n), Nat.cast_sub (by lia : 64 * ub_n ≤ 16896),
              Nat.cast_mul]
            have hub_eq : ub_r i = (ub_n : ℝ) / 264 := rfl
            have hvb_eq : vb_r i j = (vb_n : ℝ) / 16896 := rfl
            rw [hub_eq, hvb_eq]; push_cast; ring
          · push Not at hle
            have hzero : 16896 - 64 * ub_n - vb_n = 0 := by lia
            rw [hzero, Nat.cast_zero, zero_div]
            have hneg : 1 - ub_r i - vb_r i j ≤ 0 := by
              have hltR : (16896 : ℝ) < ((64 * ub_n + vb_n : ℕ) : ℝ) := by exact_mod_cast hle
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hltR
              have hub_eq : ub_r i = (ub_n : ℝ) / 264 := rfl
              have hvb_eq : vb_r i j = (vb_n : ℝ) / 16896 := rfl
              rw [hub_eq, hvb_eq]; linarith
            have hpos2 : 0 ≤ (1 - ub_r i) / 2 := by
              have hub_eq : ub_r i = (ub_n : ℝ) / 264 := rfl
              have : (ub_n : ℝ) ≤ 88 := by exact_mod_cast hub_le
              rw [hub_eq]; linarith
            rw [max_eq_right (hneg.trans hpos2), max_eq_right hpos2]
        have hmax_div : max (((16896 - 64 * ub_n - vb_n : ℕ) : ℝ) / 16896)
              (((8448 - 32 * ub_n : ℕ) : ℝ) / 16896) = (m_n : ℝ) / 16896 := by
          dsimp only [m_n]
          rcases le_total (16896 - 64 * ub_n - vb_n) (8448 - 32 * ub_n) with h | h
          · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))]
          · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num))]
        rw [h2, ← h1, hmax_div]
      dsimp only [denom, d_n]
      rw [Nat.cast_sub (by lia : 2 ≤ m_n)]; push_cast; rw [sub_div, hm_eq]
    have hper_pq : ∀ pq ∈ (P1_pan i ×ˢ P2_pan i j).filter (fun pq => pq.1 * pq.2 * pq.2 < N),
        ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
            External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) ≤
          ((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ) / denom) * ((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ)) := by
      intro pq hpq
      rcases Finset.mem_filter.mp hpq with ⟨hprod, hlt2⟩
      rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
      have hp1_pr := (Finset.mem_filter.mp hp1).2
      have hp2_pr := (Finset.mem_filter.mp hp2).2
      have hp1_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1
      have hp2_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1
      have hp1_lt : (pq.1 : ℝ) < (N : ℝ) ^ (ub_r i) := Nat.lt_ceil.mp hp1_ico.2
      have hp2_lt : (pq.2 : ℝ) < (N : ℝ) ^ (vb_r i j) := Nat.lt_ceil.mp hp2_ico.2
      have hp2_ge : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (pq.2 : ℝ) := by
        have hle_v : (1 / 3 : ℝ) ≤ va_r i j := by
          have hva_eq : va_r i j = (va_n : ℝ) / 16896 := rfl
          have : (5632 : ℝ) ≤ (va_n : ℝ) := by exact_mod_cast hva_ge
          rw [hva_eq]; linarith
        exact (Real.rpow_le_rpow_of_exponent_le hN1 hle_v).trans
          ((Nat.le_ceil _).trans (by exact_mod_cast hp2_ico.1))
      set m : ℕ := pq.1 * pq.2
      have hm_pos : 1 ≤ m := Nat.mul_pos hp1_pr.pos hp2_pr.pos
      set X : ℝ := (N : ℝ) / (m : ℝ)
      have hX_gt_p2 : (pq.2 : ℝ) < X := by
        dsimp only [X, m]; rw [lt_div_iff₀ (by exact_mod_cast hm_pos), Nat.cast_mul]
        have hltR : ((pq.1 * pq.2 * pq.2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hlt2
        rw [Nat.cast_mul, Nat.cast_mul] at hltR; linarith
      have hX_ge133 : (10 : ℝ) ^ (133 : ℕ) ≤ X := hN13_ge133.trans (hp2_ge.trans hX_gt_p2.le)
      have hX_ge23 : (10 : ℝ) ^ (23 : ℕ) ≤ X := le_trans (by norm_num) hX_ge133
      have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge133
      have hp3 := sum_p3_bochner_le_of_grh hGRH (by lia) hm_pos hX_ge23
      have hX_err : X + 150000 * X ^ (3 / 4 : ℝ) ≤ (1 + 1 / 10 ^ 9 : ℝ) * X := by
        have h14 : (150000 * 10 ^ 9 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
          have hpow4 : (150000 * 10 ^ 9 : ℝ) ^ (4 : ℕ) ≤ X := le_trans (by norm_num) hX_ge133
          calc (150000 * 10 ^ 9 : ℝ) = ((150000 * 10 ^ 9 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_natCast (150000 * 10 ^ 9 : ℝ) 4, ← Real.rpow_mul (by positivity)]; norm_num
            _ ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow4 (by norm_num)
        have hprod : X ^ (1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) = X := by rw [← Real.rpow_add hX_pos]; norm_num
        have hmul := mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hX_pos.le (3 / 4 : ℝ))
        linarith
      have hlogX50_ge : denom * Real.log (N : ℝ) ≤ Real.log (X / 50) := by
        have hp1_pos : (0 : ℝ) < (pq.1 : ℝ) := by exact_mod_cast hp1_pr.pos
        have hp2_pos : (0 : ℝ) < (pq.2 : ℝ) := by exact_mod_cast hp2_pr.pos
        have hlogp1 : Real.log (pq.1 : ℝ) ≤ ub_r i * Real.log (N : ℝ) := by
          have h := Real.log_le_log hp1_pos hp1_lt.le; rwa [Real.log_rpow hN_pos] at h
        have hlogp2 : Real.log (pq.2 : ℝ) ≤ vb_r i j * Real.log (N : ℝ) := by
          have h := Real.log_le_log hp2_pos hp2_lt.le; rwa [Real.log_rpow hN_pos] at h
        have hlogX_eq : Real.log X = Real.log (N : ℝ) - Real.log (pq.1 : ℝ) - Real.log (pq.2 : ℝ) := by
          dsimp only [X, m]
          rw [Nat.cast_mul, Real.log_div hN_pos.ne' (mul_pos hp1_pos hp2_pos).ne',
            Real.log_mul hp1_pos.ne' hp2_pos.ne']; ring
        have hlogX_ge1 : (1 - ub_r i - vb_r i j) * Real.log (N : ℝ) ≤ Real.log X := by linarith
        have hlogX_ge2 : ((1 - ub_r i) / 2) * Real.log (N : ℝ) ≤ Real.log X := by
          have hlt_log : Real.log (pq.2 : ℝ) ≤ Real.log X := Real.log_le_log hp2_pos hX_gt_p2.le
          linarith
        have hlogX_max : max (1 - ub_r i - vb_r i j) ((1 - ub_r i) / 2) * Real.log (N : ℝ) ≤ Real.log X := by
          rcases le_total (1 - ub_r i - vb_r i j) ((1 - ub_r i) / 2) with h | h
          · rw [max_eq_right h]; exact hlogX_ge2
          · rw [max_eq_left h]; exact hlogX_ge1
        rw [Real.log_div hX_pos.ne' (by norm_num), hdenom_eq]
        have h4 : Real.log 50 ≤ (2 / 16896 : ℝ) * Real.log (N : ℝ) := by linarith
        linarith
      have hrat : Real.log (N : ℝ) / Real.log (X / 50) ≤ 1 / denom := by
        rw [div_le_div_iff₀ (lt_of_lt_of_le (mul_pos hdenom_pos hlogN_pos) hlogX50_ge) hdenom_pos]
        linarith
      refine hp3.trans ?_
      calc (Real.log (N : ℝ) / Real.log (X / 50)) * (X + 150000 * X ^ (3 / 4 : ℝ))
          ≤ (1 / denom) * ((1 + 1 / 10 ^ 9 : ℝ) * X) :=
            mul_le_mul hrat hX_err (by positivity) (by positivity)
        _ = ((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ) / denom) * ((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ)) := by
            dsimp only [X, m]; rw [Nat.cast_mul]; ring
    have hS1_pan : ∑ p₁ ∈ P1_pan i, (1 : ℝ) / (p₁ : ℝ) ≤
        ((ub_r i / ua_r i - ua_r i / ub_r i) / 2 + 1 / 10 ^ 9) := by
      have hua_pos : 0 < ua_r i := div_pos (by exact_mod_cast (by lia : 0 < ua_n)) (by norm_num)
      have hub_ge : ua_r i ≤ ub_r i :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by lia : ua_n ≤ ub_n)) (by norm_num)
      have ha_ge60 : (10 : ℝ) ^ (60 : ℕ) ≤ (N : ℝ) ^ (ua_r i) :=
        hN11_ge60.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by
          have hua_eq : ua_r i = (ua_n : ℝ) / 264 := rfl
          have : (24 : ℝ) ≤ (ua_n : ℝ) := by exact_mod_cast hua_ge
          rw [hua_eq]; linarith))
      have hgrh := sum_prime_inv_Ico_le_of_grh hGRH (le_trans (by norm_num) ha_ge60)
        (Real.rpow_le_rpow_of_exponent_le hN1 hub_ge)
      have hrat_eq : Real.log ((N : ℝ) ^ (ub_r i)) / Real.log ((N : ℝ) ^ (ua_r i)) = ub_r i / ua_r i := by
        rw [Real.log_rpow hN_pos, Real.log_rpow hN_pos]; field_simp [hlogN_pos.ne', hua_pos.ne']
      rw [hrat_eq] at hgrh
      have hlog_ub : Real.log (ub_r i / ua_r i) ≤ (ub_r i / ua_r i - ua_r i / ub_r i) / 2 := by
        have h1 := real_log_le_half_sub_inv ((one_le_div hua_pos).mpr hub_ge); rwa [one_div_div] at h1
      have herr_le : 500 / (((N : ℝ) ^ (ua_r i)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (ua_r i))) ≤ 1 / 10 ^ 9 := by
        have h14 : (10 : ℝ) ^ (15 : ℕ) ≤ ((N : ℝ) ^ (ua_r i)) ^ (1 / 4 : ℝ) :=
          (pow_le_pow_rpow' (by norm_num) (by norm_num)).trans
            (Real.rpow_le_rpow (by positivity) ha_ge60 (by norm_num))
        have hlg : (1 : ℝ) ≤ Real.log ((N : ℝ) ^ (ua_r i)) := by
          rw [Real.log_rpow hN_pos]
          have hua_ge_r : (1 / 11 : ℝ) ≤ ua_r i := by
            have hua_eq : ua_r i = (ua_n : ℝ) / 264 := rfl
            have : (24 : ℝ) ≤ (ua_n : ℝ) := by exact_mod_cast hua_ge
            rw [hua_eq]; linarith
          calc (1 : ℝ) ≤ (1 / 11 : ℝ) * 57500 := by norm_num
            _ ≤ ua_r i * Real.log (N : ℝ) := mul_le_mul hua_ge_r hlogN_ge (by norm_num) hua_pos.le
        have hprod : (10 : ℝ) ^ (15 : ℕ) ≤ ((N : ℝ) ^ (ua_r i)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (ua_r i)) := by
          calc (10 : ℝ) ^ (15 : ℕ) = (10 : ℝ) ^ (15 : ℕ) * 1 := by ring
            _ ≤ ((N : ℝ) ^ (ua_r i)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (ua_r i)) :=
                mul_le_mul h14 hlg zero_le_one (by positivity)
        rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hprod) (by norm_num)]
        linarith
      exact hgrh.trans (by linarith)
    have hS2_pan : ∑ p₂ ∈ P2_pan i j, (1 : ℝ) / (p₂ : ℝ) ≤
        ((vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 + 1 / 10 ^ 9) := by
      have hva_pos : 0 < va_r i j := div_pos (by exact_mod_cast (by lia : 0 < va_n)) (by norm_num)
      have hvb_ge : va_r i j ≤ vb_r i j :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by lia : va_n ≤ vb_n)) (by norm_num)
      have ha_ge60 : (10 : ℝ) ^ (60 : ℕ) ≤ (N : ℝ) ^ (va_r i j) :=
        (le_trans (by norm_num) hN13_ge133).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by
          have hva_eq : va_r i j = (va_n : ℝ) / 16896 := rfl
          have : (5632 : ℝ) ≤ (va_n : ℝ) := by exact_mod_cast hva_ge
          rw [hva_eq]; linarith))
      have hgrh := sum_prime_inv_Ico_le_of_grh hGRH (le_trans (by norm_num) ha_ge60)
        (Real.rpow_le_rpow_of_exponent_le hN1 hvb_ge)
      have hrat_eq : Real.log ((N : ℝ) ^ (vb_r i j)) / Real.log ((N : ℝ) ^ (va_r i j)) = vb_r i j / va_r i j := by
        rw [Real.log_rpow hN_pos, Real.log_rpow hN_pos]; field_simp [hlogN_pos.ne', hva_pos.ne']
      rw [hrat_eq] at hgrh
      have hlog_vb : Real.log (vb_r i j / va_r i j) ≤ (vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 := by
        have h1 := real_log_le_half_sub_inv ((one_le_div hva_pos).mpr hvb_ge); rwa [one_div_div] at h1
      have herr_le : 500 / (((N : ℝ) ^ (va_r i j)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (va_r i j))) ≤ 1 / 10 ^ 9 := by
        have h14 : (10 : ℝ) ^ (15 : ℕ) ≤ ((N : ℝ) ^ (va_r i j)) ^ (1 / 4 : ℝ) :=
          (pow_le_pow_rpow' (by norm_num) (by norm_num)).trans
            (Real.rpow_le_rpow (by positivity) ha_ge60 (by norm_num))
        have hlg : (1 : ℝ) ≤ Real.log ((N : ℝ) ^ (va_r i j)) := by
          rw [Real.log_rpow hN_pos]
          have hva_ge_r : (1 / 3 : ℝ) ≤ va_r i j := by
            have hva_eq : va_r i j = (va_n : ℝ) / 16896 := rfl
            have : (5632 : ℝ) ≤ (va_n : ℝ) := by exact_mod_cast hva_ge
            rw [hva_eq]; linarith
          calc (1 : ℝ) ≤ (1 / 3 : ℝ) * 57500 := by norm_num
            _ ≤ va_r i j * Real.log (N : ℝ) := mul_le_mul hva_ge_r hlogN_ge (by norm_num) hva_pos.le
        have hprod : (10 : ℝ) ^ (15 : ℕ) ≤ ((N : ℝ) ^ (va_r i j)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (va_r i j)) := by
          calc (10 : ℝ) ^ (15 : ℕ) = (10 : ℝ) ^ (15 : ℕ) * 1 := by ring
            _ ≤ ((N : ℝ) ^ (va_r i j)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (va_r i j)) :=
                mul_le_mul h14 hlg zero_le_one (by positivity)
        rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hprod) (by norm_num)]
        linarith
      exact hgrh.trans (by linarith)
    have hceil_bound :
        (((ub_r i / ua_r i - ua_r i / ub_r i) / 2 + 1 / 10 ^ 9) *
          ((vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 + 1 / 10 ^ 9)) / denom ≤
        (bPanelTermCeil64 i j : ℝ) / 10 ^ 9 := by
      set lu_num : ℕ := (ub_n * ub_n - ua_n * ua_n) * 1000000000 + 2 * ua_n * ub_n
      set lu_den : ℕ := 2 * ua_n * ub_n * 1000000000
      set lv_num : ℕ := (vb_n * vb_n - va_n * va_n) * 1000000000 + 2 * va_n * vb_n
      set lv_den : ℕ := 2 * va_n * vb_n * 1000000000
      set num : ℕ := lu_num * lv_num * 16896
      set den : ℕ := lu_den * lv_den * d_n
      have hlu_den_pos : 0 < lu_den := by dsimp only [lu_den, ua_n, ub_n]; positivity
      have hlv_den_pos : 0 < lv_den := by dsimp only [lv_den, va_n, vb_n]; positivity
      have hden_pos : 0 < den := Nat.mul_pos (Nat.mul_pos hlu_den_pos hlv_den_pos) hd_pos_nat
      have hlu_eq : (ub_r i / ua_r i - ua_r i / ub_r i) / 2 + 1 / 10 ^ 9 = (lu_num : ℝ) / (lu_den : ℝ) := by
        have hua_ne : (ua_n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
        have hub_ne : (ub_n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
        have hsq_le : ua_n * ua_n ≤ ub_n * ub_n := Nat.mul_le_mul (by lia) (by lia)
        have hua_eq : ua_r i = (ua_n : ℝ) / 264 := rfl
        have hub_eq : ub_r i = (ub_n : ℝ) / 264 := rfl
        have hlu_cast : (lu_num : ℝ) = ((ub_n : ℝ) * (ub_n : ℝ) - (ua_n : ℝ) * (ua_n : ℝ)) * 1000000000 +
            2 * (ua_n : ℝ) * (ub_n : ℝ) := by
          dsimp only [lu_num]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsq_le]; push_cast; ring
        have hden_cast : (lu_den : ℝ) = 2 * (ua_n : ℝ) * (ub_n : ℝ) * 1000000000 := by
          dsimp only [lu_den]; push_cast; ring
        rw [hua_eq, hub_eq, hlu_cast, hden_cast]; field_simp [hua_ne, hub_ne]; ring
      have hlv_eq : (vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 + 1 / 10 ^ 9 = (lv_num : ℝ) / (lv_den : ℝ) := by
        have hva_ne : (va_n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
        have hvb_ne : (vb_n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
        have hsq_le : va_n * va_n ≤ vb_n * vb_n := Nat.mul_le_mul (by lia) (by lia)
        have hva_eq : va_r i j = (va_n : ℝ) / 16896 := rfl
        have hvb_eq : vb_r i j = (vb_n : ℝ) / 16896 := rfl
        have hlv_cast : (lv_num : ℝ) = ((vb_n : ℝ) * (vb_n : ℝ) - (va_n : ℝ) * (va_n : ℝ)) * 1000000000 +
            2 * (va_n : ℝ) * (vb_n : ℝ) := by
          dsimp only [lv_num]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsq_le]; push_cast; ring
        have hden_cast : (lv_den : ℝ) = 2 * (va_n : ℝ) * (vb_n : ℝ) * 1000000000 := by
          dsimp only [lv_den]; push_cast; ring
        rw [hva_eq, hvb_eq, hlv_cast, hden_cast]; field_simp [hva_ne, hvb_ne]; ring
      have hfrac_eq : (((ub_r i / ua_r i - ua_r i / ub_r i) / 2 + 1 / 10 ^ 9) *
            ((vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 + 1 / 10 ^ 9)) / denom =
          (num : ℝ) / (den : ℝ) := by
        rw [hlu_eq, hlv_eq]
        dsimp only [denom, num, den]; push_cast
        field_simp [(Nat.cast_pos.mpr hlu_den_pos).ne', (Nat.cast_pos.mpr hlv_den_pos).ne',
          (Nat.cast_pos.mpr hd_pos_nat).ne']
      rw [hfrac_eq]
      have hceil_nat : num * 1000000000 ≤ bPanelTermCeil64 i j * den := by
        dsimp only [bPanelTermCeil64]
        exact nat_ceil_div_mul_ge' hden_pos
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hden_pos) (by norm_num)]
      have : ((num * 1000000000 : ℕ) : ℝ) ≤ ((bPanelTermCeil64 i j * den : ℕ) : ℝ) := by exact_mod_cast hceil_nat
      push_cast at this; linarith
    calc ∑ pq ∈ (P1_pan i ×ˢ P2_pan i j).filter (fun pq => pq.1 * pq.2 * pq.2 < N),
            ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
              External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃)
        ≤ ∑ pq ∈ (P1_pan i ×ˢ P2_pan i j).filter (fun pq => pq.1 * pq.2 * pq.2 < N),
            ((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ) / denom) * ((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ)) :=
          Finset.sum_le_sum hper_pq
      _ ≤ ∑ pq ∈ P1_pan i ×ˢ P2_pan i j,
            ((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ) / denom) * ((1 : ℝ) / (pq.1 : ℝ)) * ((1 : ℝ) / (pq.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = ((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ) / denom) *
            ((∑ p₁ ∈ P1_pan i, (1 : ℝ) / (p₁ : ℝ)) * (∑ p₂ ∈ P2_pan i j, (1 : ℝ) / (p₂ : ℝ))) := by
          rw [Finset.sum_product]
          have h1 : ∀ p₁ ∈ P1_pan i,
              ∑ p₂ ∈ P2_pan i j,
                ((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ) / denom) * ((1 : ℝ) / (p₁ : ℝ)) * ((1 : ℝ) / (p₂ : ℝ)) =
              (((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ) / denom) * ((1 : ℝ) / (p₁ : ℝ))) *
                (∑ p₂ ∈ P2_pan i j, (1 : ℝ) / (p₂ : ℝ)) := fun p₁ _ => (Finset.mul_sum _ _ _).symm
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ ((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ) / denom) *
            (((ub_r i / ua_r i - ua_r i / ub_r i) / 2 + 1 / 10 ^ 9) *
              ((vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 + 1 / 10 ^ 9)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hS1_pan hS2_pan (Finset.sum_nonneg fun _ _ => by positivity)
              ((Finset.sum_nonneg fun _ _ => by positivity).trans hS1_pan))
            (by positivity)
      _ = ((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ)) *
            ((((ub_r i / ua_r i - ua_r i / ub_r i) / 2 + 1 / 10 ^ 9) *
              ((vb_r i j / va_r i j - va_r i j / vb_r i j) / 2 + 1 / 10 ^ 9)) / denom) := by ring
      _ ≤ ((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ)) * ((bPanelTermCeil64 i j : ℝ) / 10 ^ 9) :=
          mul_le_mul_of_nonneg_left hceil_bound (by positivity)
  have hbiUnion_le : ∀ (s : Finset ℕ) (F : ℕ → Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ),
      (∀ x, 0 ≤ f x) → ∑ x ∈ s.biUnion F, f x ≤ ∑ i ∈ s, ∑ x ∈ F i, f x := by
    intro s F f hf
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hat]
      have hun : ∑ x ∈ F a ∪ t.biUnion F, f x ≤ (∑ x ∈ F a, f x) + ∑ x ∈ t.biUnion F, f x := by
        have h := Finset.sum_union_inter (s₁ := F a) (s₂ := t.biUnion F) (f := f)
        have hnn : 0 ≤ ∑ x ∈ F a ∩ t.biUnion F, f x := Finset.sum_nonneg fun x _ => hf x
        linarith
      exact hun.trans (add_le_add le_rfl ih)
  have hW_nn : ∀ pq : ℕ × ℕ,
      0 ≤ ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) :=
    fun _ => Finset.sum_nonneg fun _ _ =>
      External.smoothedPrimeWeight_nonneg SmoothExplicitFormula.bochnerKernel_admissible N _
  calc ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
          External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - t.1 * t.2.1 * t.2.2)
      ≤ ∑ pq ∈ Pairs,
          ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
            External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) := hfib_p12
    _ ≤ ∑ pq ∈ (Finset.range 64).biUnion
            (fun i => (Finset.range 32).biUnion
              (fun j => (P1_pan i ×ˢ P2_pan i j).filter (fun pq => pq.1 * pq.2 * pq.2 < N))),
          ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
            External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov_Pairs fun pq _ _ => hW_nn pq
    _ ≤ ∑ i ∈ Finset.range 64,
          ∑ pq ∈ (Finset.range 32).biUnion
              (fun j => (P1_pan i ×ˢ P2_pan i j).filter (fun pq => pq.1 * pq.2 * pq.2 < N)),
            ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
              External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) :=
        hbiUnion_le _ _ _ hW_nn
    _ ≤ ∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 32,
          ∑ pq ∈ (P1_pan i ×ˢ P2_pan i j).filter (fun pq => pq.1 * pq.2 * pq.2 < N),
            ∑ p₃ ∈ (Finset.Ico 2 N).filter (fun p => p.Prime ∧ pq.1 * pq.2 * p < N),
              External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - pq.1 * pq.2 * p₃) :=
        Finset.sum_le_sum fun _ _ => hbiUnion_le _ _ _ hW_nn
    _ ≤ ∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 32,
          ((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ)) * ((bPanelTermCeil64 i j : ℝ) / 10 ^ 9) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hper_panel i hi j hj
    _ = ((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ)) *
          ((∑ i ∈ Finset.range 64, ∑ j ∈ Finset.range 32, bPanelTermCeil64 i j : ℕ) : ℝ) / 10 ^ 9 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_div]
        push_cast; ring
    _ ≤ ((1 + 1 / 10 ^ 9 : ℝ) * (N : ℝ)) * (559435000 : ℝ) / 10 ^ 9 := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast bPanelTermCeil64_sum_le) (by positivity))
          (by norm_num)
    _ = ((1 + 1 / 10 ^ 9 : ℝ) * 559435000 / 10 ^ 9) * (N : ℝ) := by ring
    _ ≤ (5595 / 10000 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hN_pos.le

/-- Sharp main-term `bTriples` upper bound at `N ≥ 10 ^ 25000`, `z = ⌈N^(1/11)⌉`, `y = ⌈N^(1/3)⌉`:
`∑_{t ∈ bTriples N z y} W(N - p₁p₂p₃) ≤ (5595 / 10000) * N`, directly from GRH via the
`64 × 32` integer-scaled panel certificate `bPanelTermCeil64_sum_le`. -/
theorem sum_bTriples_bochner_le_1e25000 (hGRH : CitedPremises.UpstreamGRHPremise)
    {N : ℕ} (hN : 10 ^ 25000 ≤ N) :
    let z := Nat.ceil ((N : ℝ) ^ (1 / 11 : ℝ))
    let y := Nat.ceil ((N : ℝ) ^ (1 / 3 : ℝ))
    ∑ t ∈ BuchstabSwitchingK2.bTriples N z y,
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N (N - t.1 * t.2.1 * t.2.2) ≤
      (5595 / 10000 : ℝ) * (N : ℝ) :=
  sum_bTriples_bochner_le_1e25000_of_facts hGRH (large_N_25000_facts hN)

open Classical in
set_option maxHeartbeats 1200000 in
private lemma smoothedBSet_selberg_upper_tail_1e25000_raw (hGRH : CitedPremises.UpstreamGRHPremise)
    {N : ℕ} (hEven : Even N) (hF : LargeN25000Facts N) :
    let z := Nat.ceil ((N : ℝ) ^ (1 / 11 : ℝ))
    let y := Nat.ceil ((N : ℝ) ^ (1 / 3 : ℝ))
    let xi := Nat.floor ((N : ℝ) ^ (248 / 1000 : ℝ))
    (∑ b ∈ BuchstabSwitchingK2.sievedBSet N z y,
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N b) +
      (∑ p ∈ BuchstabSwitchingK2.smallPrimes N y,
        External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p) ≤
      ((5595 / 10000 : ℝ) * (N : ℝ)) / BuchstabSwitching.J_N N y (xi : ℝ) +
        (3 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) := by
  intro z y xi
  set R₀ : ℕ := Nat.floor ((N : ℝ) ^ (4 / 1000 : ℝ))
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := hF.hN_gt1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := hN_gt1.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hN_gt1
  set L : ℝ := Real.log (N : ℝ)
  have hlogN_ge : (57500 : ℝ) ≤ L := hF.hlogN_ge
  have hlogN_pos : 0 < L := by linarith
  have hN_11_ge60 : (10 : ℝ) ^ (60 : ℕ) ≤ (N : ℝ) ^ (1 / 11 : ℝ) := hF.hN_11_ge60
  have hN_004_ge100 : (10 : ℝ) ^ (100 : ℕ) ≤ (N : ℝ) ^ (4 / 1000 : ℝ) := hF.hN_004_ge100
  have hN_13_ge133 : (10 : ℝ) ^ (133 : ℕ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := hF.hN_13_ge133
  have hz_ge : (N : ℝ) ^ (1 / 11 : ℝ) ≤ (z : ℝ) := Nat.le_ceil _
  have hz_le : (z : ℝ) ≤ (101 / 100 : ℝ) * (N : ℝ) ^ (1 / 11 : ℝ) := by
    have hcl := Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le (1 / 11 : ℝ))
    have h100 : (100 : ℝ) ≤ (N : ℝ) ^ (1 / 11 : ℝ) := le_trans (by norm_num) hN_11_ge60
    dsimp only [z]; linarith
  have hz_ge20 : 10 ^ 20 ≤ z := by
    have h1 : ((10 ^ 20 : ℕ) : ℝ) ≤ (z : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact (le_trans (by norm_num) hN_11_ge60).trans hz_ge
    exact_mod_cast h1
  have hz_ge2 : 2 ≤ z := by lia
  have hy_ge : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := Nat.le_ceil _
  have hy_le : (y : ℝ) ≤ (101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hcl := Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le (1 / 3 : ℝ))
    have h100 : (100 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := le_trans (by norm_num) hN_13_ge133
    dsimp only [y]; linarith
  have hy_ge21 : 10 ^ 21 ≤ y := by
    have h1 : ((10 ^ 21 : ℕ) : ℝ) ≤ (y : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact (le_trans (by norm_num) hN_13_ge133).trans hy_ge
    exact_mod_cast h1
  have hzy : z ≤ y := by
    have hle : (N : ℝ) ^ (1 / 11 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact Nat.ceil_mono hle
  have hNy : N ≤ y ^ 3 := by
    have h1 : (N : ℝ) ≤ (y : ℝ) ^ (3 : ℕ) := by
      have hpow : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (N : ℝ) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hN_pos.le]; norm_num
      rw [← hpow]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hy_ge 3
    exact_mod_cast h1
  have hzyN : z * y * y ≤ N := by
    have h1 : ((z * y * y : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      have hprod : ((101 / 100 : ℝ) * (N : ℝ) ^ (1 / 11 : ℝ)) * ((101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) *
          ((101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) =
          (101 / 100 : ℝ) ^ 3 * (N : ℝ) ^ (25 / 33 : ℝ) := by
        have hp : (N : ℝ) ^ (1 / 11 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) =
            (N : ℝ) ^ (25 / 33 : ℝ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
        linarith
      have hgap : (101 / 100 : ℝ) ^ 3 ≤ (N : ℝ) ^ (8 / 33 : ℝ) := by
        have h10 := hF.hN_833_ge20
        linarith
      have hmul : (z : ℝ) * (y : ℝ) * (y : ℝ) ≤ (101 / 100 : ℝ) ^ 3 * (N : ℝ) ^ (25 / 33 : ℝ) := by
        have h12 := mul_le_mul hz_le hy_le (Nat.cast_nonneg y) (by positivity)
        have h123 := mul_le_mul h12 hy_le (Nat.cast_nonneg y) (by positivity)
        linarith
      have hfin : (101 / 100 : ℝ) ^ 3 * (N : ℝ) ^ (25 / 33 : ℝ) ≤ (N : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hN_pos.le (25 / 33 : ℝ))
        have hs : (N : ℝ) ^ (8 / 33 : ℝ) * (N : ℝ) ^ (25 / 33 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos]; norm_num
        linarith
      linarith
    exact_mod_cast h1
  have hy50 : (y : ℝ) ≤ (1 / 50 : ℝ) * (N : ℝ) := by
    have h23 : (100 : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := hF.hN_23_ge100
    have hprod : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]; norm_num
    have hmul : 100 * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_left h23 (Real.rpow_nonneg hN_pos.le (1 / 3 : ℝ))
      linarith [show (N : ℝ) ^ (1 / 3 : ℝ) * 100 = 100 * (N : ℝ) ^ (1 / 3 : ℝ) by ring]
    have hN13_nn : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hN_pos.le (1 / 3 : ℝ)
    calc (y : ℝ) ≤ (101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := hy_le
      _ ≤ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hN13_nn
      _ = (1 / 50 : ℝ) * (100 * (N : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ ≤ (1 / 50 : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hmul (by norm_num)
  have hxi_le : (xi : ℝ) ≤ (N : ℝ) ^ (248 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hxi_ge : (99 / 100 : ℝ) * (N : ℝ) ^ (248 / 1000 : ℝ) ≤ (xi : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (248 / 1000 : ℝ))
    have h100 : (100 : ℝ) ≤ (N : ℝ) ^ (248 / 1000 : ℝ) :=
      le_trans (by norm_num) hF.hN_248_ge101
    dsimp only [xi]; linarith
  have hxi_ge100 : (10 : ℝ) ^ (100 : ℕ) ≤ (xi : ℝ) := by
    have h2 : (10 : ℝ) ^ (100 : ℕ) ≤ (99 / 100 : ℝ) * (10 : ℝ) ^ (101 : ℕ) := by
      calc (10 : ℝ) ^ (100 : ℕ) = 1 * (10 : ℝ) ^ (100 : ℕ) := (one_mul _).symm
        _ ≤ ((99 / 100 : ℝ) * 10) * (10 : ℝ) ^ (100 : ℕ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (99 / 100 : ℝ) * (10 : ℝ) ^ (101 : ℕ) := by rw [pow_succ']; ring
    exact h2.trans ((mul_le_mul_of_nonneg_left hF.hN_248_ge101 (by norm_num)).trans hxi_ge)
  have hxi1 : 1 ≤ xi := by
    have h1 : (1 : ℝ) ≤ (xi : ℝ) := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans hxi_ge100
    exact_mod_cast h1
  have hR₀_le_rpow : (R₀ : ℝ) ≤ (N : ℝ) ^ (4 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hR₀_ge : (99 / 100 : ℝ) * (N : ℝ) ^ (4 / 1000 : ℝ) ≤ (R₀ : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (4 / 1000 : ℝ))
    have h100 : (100 : ℝ) ≤ (N : ℝ) ^ (4 / 1000 : ℝ) := le_trans (by norm_num) hN_004_ge100
    dsimp only [R₀]; linarith
  have hR₀_1 : 1 ≤ R₀ := by
    have h100 : (100 : ℝ) ≤ (N : ℝ) ^ (4 / 1000 : ℝ) := le_trans (by norm_num) hN_004_ge100
    have h1 : (1 : ℝ) ≤ (R₀ : ℝ) := by linarith
    exact_mod_cast h1
  have hR₀_sqrt : (R₀ : ℝ) ≤ Real.sqrt (((y - 1 : ℕ) : ℝ)) := by
    refine Real.le_sqrt (Nat.cast_nonneg R₀) (Nat.cast_nonneg _) |>.mpr ?_
    have hsq : (R₀ : ℝ) ^ 2 ≤ (N : ℝ) ^ (8 / 1000 : ℝ) := by
      calc (R₀ : ℝ) ^ 2 ≤ ((N : ℝ) ^ (4 / 1000 : ℝ)) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg R₀) hR₀_le_rpow 2
        _ = (N : ℝ) ^ (8 / 1000 : ℝ) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; norm_num
    have hgap : (N : ℝ) ^ (8 / 1000 : ℝ) + 1 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 3 - 8 / 1000 : ℝ) := le_trans (by norm_num) hF.hN_13m_ge10
      have hprod : (N : ℝ) ^ (8 / 1000 : ℝ) * (N : ℝ) ^ (1 / 3 - 8 / 1000 : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (8 / 1000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
      have hmul : 2 * (N : ℝ) ^ (8 / 1000 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
        have h := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN_pos.le (8 / 1000 : ℝ))
        linarith [show (N : ℝ) ^ (8 / 1000 : ℝ) * 2 = 2 * (N : ℝ) ^ (8 / 1000 : ℝ) by ring]
      linarith
    have hsub : ((y - 1 : ℕ) : ℝ) = (y : ℝ) - 1 := by rw [Nat.cast_sub (by lia : 1 ≤ y), Nat.cast_one]
    linarith
  -- Prime-reciprocal bound S1 = 135 / 100 on [z, y) directly from GRH
  have hS1 : ∑ p₁ ∈ (Finset.Ico z y).filter Nat.Prime, (1 : ℝ) / (p₁ : ℝ) ≤ 135 / 100 := by
    have hgrh := sum_prime_inv_Ico_le_of_grh hGRH (le_trans (by norm_num) hN_11_ge60)
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 11 : ℝ) ≤ 1 / 3))
    have hrat_eq : Real.log ((N : ℝ) ^ (1 / 3 : ℝ)) / Real.log ((N : ℝ) ^ (1 / 11 : ℝ)) = 11 / 3 := by
      have hlogN_ne : Real.log (N : ℝ) ≠ 0 := hlogN_pos.ne'
      rw [Real.log_rpow hN_pos, Real.log_rpow hN_pos]; field_simp [hlogN_ne]
    rw [hrat_eq] at hgrh
    have hlog_le : Real.log (11 / 3 : ℝ) ≤ 134 / 100 := by
      have he := Real.exp_one_gt_d9
      have hpow : (11 / 3 : ℝ) ^ (3 : ℕ) ≤ Real.exp (4 : ℝ) := by
        have h1 : Real.exp (4 : ℝ) = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        rw [h1]
        calc (11 / 3 : ℝ) ^ (3 : ℕ) ≤ (271 / 100 : ℝ) ^ (4 : ℕ) := by norm_num
          _ ≤ (Real.exp 1) ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      have h := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_exp] at h
      push_cast at h; linarith
    have herr_le : 500 / (((N : ℝ) ^ (1 / 11 : ℝ)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (1 / 11 : ℝ))) ≤ 1 / 100 := by
      have h14 : (10 : ℝ) ^ (15 : ℕ) ≤ ((N : ℝ) ^ (1 / 11 : ℝ)) ^ (1 / 4 : ℝ) :=
        (pow_le_pow_rpow' (by norm_num) (by norm_num)).trans
          (Real.rpow_le_rpow (by positivity) hN_11_ge60 (by norm_num))
      have hlg : (1 : ℝ) ≤ Real.log ((N : ℝ) ^ (1 / 11 : ℝ)) := by
        rw [Real.log_rpow hN_pos]; linarith
      have hprod : (10 : ℝ) ^ (15 : ℕ) ≤ ((N : ℝ) ^ (1 / 11 : ℝ)) ^ (1 / 4 : ℝ) *
          Real.log ((N : ℝ) ^ (1 / 11 : ℝ)) := by
        calc (10 : ℝ) ^ (15 : ℕ) = (10 : ℝ) ^ (15 : ℕ) * 1 := by ring
          _ ≤ ((N : ℝ) ^ (1 / 11 : ℝ)) ^ (1 / 4 : ℝ) * Real.log ((N : ℝ) ^ (1 / 11 : ℝ)) :=
              mul_le_mul h14 hlg zero_le_one (by positivity)
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hprod) (by norm_num)]
      linarith
    exact hgrh.trans (by linarith)
  -- Apply parametric theorem
  have hparam := smoothedBSet_selberg_upper_parametric hGRH hEven hF.hN10 hz_ge2 hy_ge21 hzy hNy hzyN
    hy50 hxi1 hR₀_1 hR₀_sqrt (by norm_num : (0 : ℝ) ≤ 135 / 100) hS1
    (sum_bTriples_bochner_le_1e25000_of_facts hGRH hF)
  -- Bound the remainder ≤ (3 / 10000) * (N / L)
  set DB : ℕ := xi ^ 2
  have hDB_le : (DB : ℝ) ≤ (N : ℝ) ^ (496 / 1000 : ℝ) := by
    dsimp only [DB]; push_cast
    calc (xi : ℝ) ^ (2 : ℕ) ≤ ((N : ℝ) ^ (248 / 1000 : ℝ)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg xi) hxi_le 2
      _ = (N : ℝ) ^ (496 / 1000 : ℝ) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; norm_num
  have hDB1 : (1 : ℝ) ≤ (DB : ℝ) := by exact_mod_cast Nat.one_le_pow 2 xi hxi1
  have hlogDB_le : Real.log (DB : ℝ) ≤ (496 / 1000 : ℝ) * L := by
    have h := Real.log_le_log (by linarith) hDB_le; rwa [Real.log_rpow hN_pos] at h
  have hlogDB_nn : 0 ≤ Real.log (DB : ℝ) := Real.log_nonneg hDB1
  have hlogR0_le : Real.log (R₀ : ℝ) ≤ (4 / 1000 : ℝ) * L := by
    have h := Real.log_le_log (by exact_mod_cast (by lia : 0 < R₀)) hR₀_le_rpow
    rwa [Real.log_rpow hN_pos] at h
  have hlogR0_nn : 0 ≤ Real.log (R₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hR₀_1)
  have hlogy_ge : (1 / 3 : ℝ) * L ≤ Real.log (y : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hy_ge; rwa [Real.log_rpow hN_pos] at h
  have hlogy_pos : 0 < Real.log (y : ℝ) := by linarith
  have hH_le : BuchstabSwitching.H_tilde ≤ 7 / 5 := H_tilde_le_seven_fifths
  have hH_nn : 0 ≤ BuchstabSwitching.H_tilde := BuchstabSwitching.H_tilde_nonneg
  have hrat_500 : L ^ 7 / (N : ℝ) ^ (2 / 1000 : ℝ) ≤ (57700 : ℝ) ^ 7 / (10 : ℝ) ^ (50 : ℕ) := hF.hrat_500
  have hrat_15 : L ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ) ≤ (57700 : ℝ) ^ 7 / (10 : ℝ) ^ (50 : ℕ) := hF.hrat_15
  have hrat_11 : L ^ 6 / (N : ℝ) ^ (1 / 11 : ℝ) ≤ (57700 : ℝ) ^ 6 / (10 : ℝ) ^ (50 : ℕ) := hF.hrat_11
  clear hF
  refine hparam.trans (add_le_add le_rfl ?_)
  clear hparam
  have hsplit3 : (1 / 10000 : ℝ) * ((N : ℝ) / L) + (1 / 10000 : ℝ) * ((N : ℝ) / L) +
      (1 / 10000 : ℝ) * ((N : ℝ) / L) = (3 / 10000 : ℝ) * ((N : ℝ) / L) := by ring
  rw [show (3 / 10000 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) = (3 / 10000 : ℝ) * ((N : ℝ) / L) from rfl, ← hsplit3]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · show
        2 * Real.sqrt ((47 / 10 : ℝ) * L * (N : ℝ) *
            (BuchstabSwitching.H_tilde ^ 9 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 9) ^ 9 / 362880) *
            ((1 / 2 : ℝ) *
              ((4200 * L + 18000) *
                (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) *
                ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
                (4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
                (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
                  6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) +
                  8 * (DB : ℝ)) +
              (47 / 10 : ℝ) * L *
                (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) +
                  Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) +
                  2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
                    (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ)))))) ≤
        (1 / 10000 : ℝ) * ((N : ℝ) / L)
    have hM_le : (47 / 10 : ℝ) * L * (N : ℝ) *
          (BuchstabSwitching.H_tilde ^ 9 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 9) ^ 9 / 362880) ≤
        ((47 / 10 : ℝ) * (7 / 5 : ℝ) ^ 9 * (25 / 100 : ℝ) ^ 9 / 362880) * (L ^ 10 * (N : ℝ)) := by
      have h9a : BuchstabSwitching.H_tilde ^ 9 ≤ (7 / 5 : ℝ) ^ 9 := pow_le_pow_left₀ hH_nn hH_le 9
      have h9b : ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 9) ^ 9 ≤ ((25 / 100 : ℝ) * L) ^ 9 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 9
      have h9 := mul_le_mul h9a h9b (by positivity) (by positivity)
      have hdiv := div_le_div_of_nonneg_right h9 (by norm_num : (0 : ℝ) ≤ 362880)
      have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (47 / 10 : ℝ) * L * (N : ℝ))
      refine hm.trans_eq ?_; ring
    have hU_le :
        (4200 * L + 18000) *
          (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) *
          ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
          (4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
          (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
            6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) +
            8 * (DB : ℝ)) ≤
        120000 * (L ^ 2 * (N : ℝ) ^ (996 / 1000 : ℝ)) := by
      have hf1 : 4200 * L + 18000 ≤ 4220 * L := by linarith
      have hf2 : BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1) ≤
          (7 / 5 : ℝ) * ((25 / 100 : ℝ) * L) :=
        mul_le_mul hH_le (by linarith) (by linarith) (by norm_num)
      have hf3 : (3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1 ≤ (365 / 1000 : ℝ) * L := by
        have hzyy_ge : (N : ℝ) ^ (25 / 33 : ℝ) ≤ ((z * y * y : ℕ) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_mul]
          have h1 := mul_le_mul hz_ge hy_ge (Real.rpow_nonneg hN_pos.le _) (Nat.cast_nonneg z)
          have h2 := mul_le_mul h1 hy_ge (Real.rpow_nonneg hN_pos.le _) (by positivity)
          have hp : (N : ℝ) ^ (1 / 11 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) =
              (N : ℝ) ^ (25 / 33 : ℝ) := by rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
          linarith
        have hdiv : (N : ℝ) / ((z * y * y : ℕ) : ℝ) ≤ (N : ℝ) ^ (8 / 33 : ℝ) := by
          have h1 := div_le_div_of_nonneg_left hN_pos.le (Real.rpow_pos_of_pos hN_pos _) hzyy_ge
          have hp : (N : ℝ) / (N : ℝ) ^ (25 / 33 : ℝ) = (N : ℝ) ^ (8 / 33 : ℝ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_sub hN_pos]; norm_num
          linarith
        have hlog : Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) ≤ (8 / 33 : ℝ) * L := by
          have h1 := Real.log_le_log
            (div_pos hN_pos (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (by lia : 0 < z) (by lia : 0 < y)) (by lia : 0 < y)))
            hdiv
          rwa [Real.log_rpow hN_pos] at h1
        linarith
      have hf4 : 4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ) ≤
          (4 * (117 / 100 : ℝ) * (1415 / 1000 : ℝ) * 3) * ((N : ℝ) ^ (1 / 2 : ℝ) / L) := by
        have hsq1 : Real.sqrt (135 / 100 : ℝ) ≤ 117 / 100 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hsq2 : Real.sqrt (2 * (N : ℝ)) ≤ (1415 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)]
          have h2 : Real.sqrt 2 ≤ 1415 / 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le _)
        have hnum : 4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) ≤
            (4 * (117 / 100 : ℝ) * (1415 / 1000 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          have h := mul_le_mul (mul_le_mul_of_nonneg_left hsq1 (by norm_num : (0 : ℝ) ≤ 4)) hsq2
            (Real.sqrt_nonneg _) (by positivity)
          linarith
        exact (div_le_div₀ (by positivity) hnum (by positivity) hlogy_ge).trans_eq (by ring)
      have hf5 : 2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
            6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) +
            8 * (DB : ℝ) ≤ 11 * (N : ℝ) ^ (496 / 1000 : ℝ) := by
        have ha : 2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) ≤ (29 / 10 : ℝ) * (N : ℝ) ^ (496 / 1000 : ℝ) := by
          have hsq2 : Real.sqrt (2 * (N : ℝ)) ≤ (1415 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (N : ℝ)]
            have h2 : Real.sqrt 2 ≤ 1415 / 1000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
            exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le _)
          have hdiv := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq2 (by norm_num : (0 : ℝ) ≤ 2))
            (by positivity) hR₀_ge
          have hpow : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (4 / 1000 : ℝ) = (N : ℝ) ^ (496 / 1000 : ℝ) := by
            rw [← Real.rpow_sub hN_pos]; norm_num
          have hrew : (2 * ((1415 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ))) / ((99 / 100 : ℝ) * (N : ℝ) ^ (4 / 1000 : ℝ)) =
              (2 * (1415 / 1000 : ℝ) / (99 / 100 : ℝ)) * (N : ℝ) ^ (496 / 1000 : ℝ) := by
            rw [← hpow]; ring
          rw [hrew] at hdiv
          exact hdiv.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hN_pos.le _))
        have hb : 6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) ≤
            (1 / 10 : ℝ) * (N : ℝ) ^ (496 / 1000 : ℝ) := by
          have hny : Real.sqrt ((N : ℝ) / (y : ℝ)) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            have h1 : (N : ℝ) / (y : ℝ) ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
              have := div_le_div_of_nonneg_left hN_pos.le (Real.rpow_pos_of_pos hN_pos _) hy_ge
              have hp : (N : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) := by
                conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
                rw [← Real.rpow_sub hN_pos]; norm_num
              linarith
            calc ((N : ℝ) / (y : ℝ)) ^ (1 / 2 : ℝ) ≤ ((N : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) h1 (by norm_num)
              _ = (N : ℝ) ^ (1 / 3 : ℝ) := by rw [← Real.rpow_mul hN_pos.le]; norm_num
          have hlog_fac : (3 / 2 : ℝ) * Real.log (DB : ℝ) + 1 ≤ L := by linarith
          have hL_le : 6 * L ≤ (1 / 10 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) := by
            have hL1 : L / (N : ℝ) ^ (1 / 15 : ℝ) ≤ L ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
              calc L = L * 1 := (mul_one L).symm
                _ ≤ L * L ^ 6 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hlogN_pos.le
                _ = L ^ 7 := by ring
            have hL2 := (div_le_iff₀ (Real.rpow_pos_of_pos hN_pos (1 / 15 : ℝ))).mp
              (hL1.trans (hrat_15.trans (by norm_num : (57700 : ℝ) ^ 7 / (10 : ℝ) ^ (50 : ℕ) ≤ 1 / 100)))
            linarith
          have hprod : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) ≤ (N : ℝ) ^ (496 / 1000 : ℝ) := by
            rw [← Real.rpow_add hN_pos]
            exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          calc 6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1)
              ≤ 6 * (N : ℝ) ^ (1 / 3 : ℝ) * L :=
                mul_le_mul (mul_le_mul_of_nonneg_left hny (by norm_num)) hlog_fac (by linarith) (by positivity)
            _ = (N : ℝ) ^ (1 / 3 : ℝ) * (6 * L) := by ring
            _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * ((1 / 10 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ)) :=
                mul_le_mul_of_nonneg_left hL_le (Real.rpow_nonneg hN_pos.le _)
            _ = (1 / 10 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ)) := by ring
            _ ≤ (1 / 10 : ℝ) * (N : ℝ) ^ (496 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hprod (by norm_num)
        linarith
      have hf3_nn : 0 ≤ (3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1 := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) / ((z * y * y : ℕ) : ℝ) :=
          (one_le_div (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (by lia : 0 < z) (by lia : 0 < y)) (by lia : 0 < y))).mpr
            (by exact_mod_cast hzyN)
        linarith [Real.log_nonneg h1]
      have hf5_nn : 0 ≤ 2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
          6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) + 8 * (DB : ℝ) :=
        add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))) (by positivity)
      have h12345 := mul_le_mul
        (mul_le_mul (mul_le_mul (mul_le_mul hf1 hf2 (mul_nonneg hH_nn (by linarith)) (by positivity)) hf3 hf3_nn (by positivity))
          hf4 (by positivity) (by positivity))
        hf5 hf5_nn (by positivity)
      have hpow996 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (496 / 1000 : ℝ) = (N : ℝ) ^ (996 / 1000 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have hrew : (4220 * L * ((7 / 5 : ℝ) * ((25 / 100 : ℝ) * L)) * ((365 / 1000 : ℝ) * L) *
            ((4 * (117 / 100 : ℝ) * (1415 / 1000 : ℝ) * 3) * ((N : ℝ) ^ (1 / 2 : ℝ) / L)) *
            (11 * (N : ℝ) ^ (496 / 1000 : ℝ))) =
          (4220 * (7 / 5 : ℝ) * (25 / 100 : ℝ) * (365 / 1000 : ℝ) *
            (4 * (117 / 100 : ℝ) * (1415 / 1000 : ℝ) * 3) * 11) * (L ^ 2 * (N : ℝ) ^ (996 / 1000 : ℝ)) := by
        rw [← hpow996]; field_simp [hlogN_pos.ne']
      rw [hrew] at h12345
      exact h12345.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have hD_le :
        (47 / 10 : ℝ) * L *
          (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) +
            Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) +
            2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
              (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ))) ≤
        1000 * (L ^ 2 * (N : ℝ) ^ (996 / 1000 : ℝ)) := by
      have hsqrtNz : Real.sqrt ((N : ℝ) / (z : ℝ)) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow (by positivity) (div_le_self hN_pos.le (by exact_mod_cast (by lia : 1 ≤ z))) (by norm_num)
      have h1 : (y : ℝ) * (Real.log (DB : ℝ) + 1) ≤ (N : ℝ) ^ (496 / 1000 : ℝ) := by
        have hlg : Real.log (DB : ℝ) + 1 ≤ L := by linarith
        have hL_le : (101 / 100 : ℝ) * L ≤ (N : ℝ) ^ (1 / 15 : ℝ) := by
          have hL1 : L / (N : ℝ) ^ (1 / 15 : ℝ) ≤ L ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
            calc L = L * 1 := (mul_one L).symm
              _ ≤ L * L ^ 6 := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) hlogN_pos.le
              _ = L ^ 7 := by ring
          have hL2 := (div_le_iff₀ (Real.rpow_pos_of_pos hN_pos (1 / 15 : ℝ))).mp
            (hL1.trans (hrat_15.trans (by norm_num : (57700 : ℝ) ^ 7 / (10 : ℝ) ^ (50 : ℕ) ≤ 1 / 10)))
          linarith
        have hprod : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) ≤ (N : ℝ) ^ (496 / 1000 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        calc (y : ℝ) * (Real.log (DB : ℝ) + 1) ≤ ((101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) * L :=
              mul_le_mul hy_le hlg (by linarith) (by positivity)
          _ = (N : ℝ) ^ (1 / 3 : ℝ) * ((101 / 100 : ℝ) * L) := by ring
          _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) :=
              mul_le_mul_of_nonneg_left hL_le (Real.rpow_nonneg hN_pos.le _)
          _ ≤ (N : ℝ) ^ (496 / 1000 : ℝ) := hprod
      have hpow996 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (496 / 1000 : ℝ) = (N : ℝ) ^ (996 / 1000 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have h2 : Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) ≤ (N : ℝ) ^ (996 / 1000 : ℝ) := by
        have h2z : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge2
        have hzm1 : (1 : ℝ) ≤ (z : ℝ) - 1 := by linarith
        calc Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1)
            ≤ Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) := div_le_self (by positivity) hzm1
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (496 / 1000 : ℝ) :=
              mul_le_mul hsqrtNz hDB_le (Nat.cast_nonneg DB) (by positivity)
          _ = (N : ℝ) ^ (996 / 1000 : ℝ) := hpow996
      have h3 : 2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
            (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ)) ≤
          10 * L * (N : ℝ) ^ (996 / 1000 : ℝ) := by
        have hsy : Real.sqrt (y : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 6 : ℝ) := by
          calc Real.sqrt (y : ℝ) ≤ Real.sqrt ((101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) := Real.sqrt_le_sqrt hy_le
            _ = Real.sqrt (101 / 100 : ℝ) * Real.sqrt ((N : ℝ) ^ (1 / 3 : ℝ)) := Real.sqrt_mul (by norm_num) _
            _ ≤ 2 * (N : ℝ) ^ (1 / 6 : ℝ) := by
                have hs1 : Real.sqrt (101 / 100 : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
                have hs2 : Real.sqrt ((N : ℝ) ^ (1 / 3 : ℝ)) = (N : ℝ) ^ (1 / 6 : ℝ) := by
                  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; norm_num
                rw [hs2]; exact mul_le_mul_of_nonneg_right hs1 (by positivity)
        have h1R0 : 1 + (R₀ : ℝ) ≤ 2 * (N : ℝ) ^ (4 / 1000 : ℝ) := by
          have : (1 : ℝ) ≤ (N : ℝ) ^ (4 / 1000 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
          linarith
        have hHfac : BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1) ≤ (1 / 2 : ℝ) * L := by
          have := mul_le_mul hH_le (show (1 / 2 : ℝ) * Real.log (DB : ℝ) + 1 ≤ (3 / 10 : ℝ) * L by linarith)
            (by linarith) (by norm_num)
          linarith
        have hpow_le : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (4 / 1000 : ℝ) ≤
            (N : ℝ) ^ (996 / 1000 : ℝ) := by
          rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        rw [Real.sqrt_eq_rpow]
        calc 2 * (N : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt (y : ℝ) *
              (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ))
            ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (2 * (N : ℝ) ^ (1 / 6 : ℝ)) *
              ((1 / 2 : ℝ) * L) * (2 * (N : ℝ) ^ (4 / 1000 : ℝ)) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsy (by positivity))
                hHfac (by positivity) (by positivity)) h1R0 (by positivity) (by positivity)
          _ = 4 * L * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ (4 / 1000 : ℝ)) := by ring
          _ ≤ 10 * L * (N : ℝ) ^ (996 / 1000 : ℝ) := by
              have hm := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 4 * L)
              have hnn : 0 ≤ L * (N : ℝ) ^ (996 / 1000 : ℝ) := by positivity
              linarith
      have hbr1 : Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) ≤
          2 * (N : ℝ) ^ (996 / 1000 : ℝ) := by
        calc Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ))
            ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (2 * (N : ℝ) ^ (496 / 1000 : ℝ)) :=
              mul_le_mul hsqrtNz (by linarith) (by positivity) (by positivity)
          _ = 2 * (N : ℝ) ^ (996 / 1000 : ℝ) := by rw [← hpow996]; ring
      have hbr_tot :
          Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) +
            Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) +
            2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
              (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ)) ≤
          13 * L * (N : ℝ) ^ (996 / 1000 : ℝ) := by
        have h1L : (N : ℝ) ^ (996 / 1000 : ℝ) ≤ L * (N : ℝ) ^ (996 / 1000 : ℝ) := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L by linarith)
            (Real.rpow_nonneg hN_pos.le (996 / 1000 : ℝ))
          linarith
        linarith
      have hm := mul_le_mul_of_nonneg_left hbr_tot (by positivity : 0 ≤ (47 / 10 : ℝ) * L)
      have hnn : 0 ≤ L ^ 2 * (N : ℝ) ^ (996 / 1000 : ℝ) := by positivity
      linarith
    have hH_tot :
        (1 / 2 : ℝ) *
          ((4200 * L + 18000) *
            (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) *
            ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
            (4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
            (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
              6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) +
              8 * (DB : ℝ)) +
          (47 / 10 : ℝ) * L *
            (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) +
              Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) +
              2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
                (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ)))) ≤
        60500 * (L ^ 2 * (N : ℝ) ^ (996 / 1000 : ℝ)) := by linarith
    set c_M : ℝ := (47 / 10 : ℝ) * (7 / 5 : ℝ) ^ 9 * (25 / 100 : ℝ) ^ 9 / 362880
    have hH_lhs_nn : 0 ≤ (1 / 2 : ℝ) *
          ((4200 * L + 18000) *
            (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) *
            ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
            (4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
            (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
              6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) +
              8 * (DB : ℝ)) +
          (47 / 10 : ℝ) * L *
            (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) +
              Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) +
              2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
                (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ)))) := by
      have hf3_nn : 0 ≤ (3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1 := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) / ((z * y * y : ℕ) : ℝ) :=
          (one_le_div (by exact_mod_cast Nat.mul_pos (Nat.mul_pos (by lia : 0 < z) (by lia : 0 < y)) (by lia : 0 < y))).mpr
            (by exact_mod_cast hzyN)
        linarith [Real.log_nonneg h1]
      have hzm1_nn : (0 : ℝ) ≤ (z : ℝ) - 1 := by
        have h2z : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge2
        linarith
      have hU_nn : 0 ≤ (4200 * L + 18000) *
            (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) *
            ((3 / 2 : ℝ) * Real.log ((N : ℝ) / ((z * y * y : ℕ) : ℝ)) + 1) *
            (4 * Real.sqrt (135 / 100 : ℝ) * Real.sqrt (2 * (N : ℝ)) / Real.log (y : ℝ)) *
            (2 * Real.sqrt (2 * (N : ℝ)) / (R₀ : ℝ) +
              6 * Real.sqrt ((N : ℝ) / (y : ℝ)) * ((3 / 2 : ℝ) * Real.log (DB : ℝ) + 1) +
              8 * (DB : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (mul_nonneg hH_nn (by linarith))) hf3_nn)
          (by positivity))
          (add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))) (by positivity))
      have hD_nn : 0 ≤ (47 / 10 : ℝ) * L *
            (Real.sqrt ((N : ℝ) / (z : ℝ)) * ((y : ℝ) * (Real.log (DB : ℝ) + 1) + (DB : ℝ)) +
              Real.sqrt ((N : ℝ) / (z : ℝ)) * (DB : ℝ) / ((z : ℝ) - 1) +
              2 * Real.sqrt (N : ℝ) * Real.sqrt (y : ℝ) *
                (BuchstabSwitching.H_tilde * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 1)) * (1 + (R₀ : ℝ))) :=
        mul_nonneg (by positivity)
          (add_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg (Nat.cast_nonneg y) (by linarith)) (Nat.cast_nonneg DB)))
            (div_nonneg (by positivity) hzm1_nn))
            (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hH_nn (by linarith))) (by linarith)))
      linarith
    have hprod_MH := mul_le_mul hM_le hH_tot hH_lhs_nn (by dsimp only [c_M]; positivity)
    have hpow_998 : (N : ℝ) * (N : ℝ) ^ (996 / 1000 : ℝ) = ((N : ℝ) ^ (998 / 1000 : ℝ)) ^ (2 : ℕ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos, ← Real.rpow_natCast ((N : ℝ) ^ (998 / 1000 : ℝ)) 2,
        ← Real.rpow_mul hN_pos.le]; norm_num
    have hprod_rew : c_M * (L ^ 10 * (N : ℝ)) * (60500 * (L ^ 2 * (N : ℝ) ^ (996 / 1000 : ℝ))) =
        (c_M * 60500) * (L ^ 6 * (N : ℝ) ^ (998 / 1000 : ℝ)) ^ 2 := by
      rw [mul_pow, ← hpow_998]; ring
    rw [hprod_rew] at hprod_MH
    have hsqrt_le : 2 * Real.sqrt ((c_M * 60500) * (L ^ 6 * (N : ℝ) ^ (998 / 1000 : ℝ)) ^ 2) ≤
        (1 / 50 : ℝ) * (L ^ 6 * (N : ℝ) ^ (998 / 1000 : ℝ)) := by
      rw [Real.sqrt_mul (by dsimp only [c_M]; positivity), Real.sqrt_sq (by positivity)]
      have hc : 2 * Real.sqrt (c_M * 60500) ≤ 1 / 50 := by
        have hsq : c_M * 60500 ≤ (1 / 100 : ℝ) ^ 2 := by dsimp only [c_M]; norm_num
        have := Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩
        linarith
      calc 2 * (Real.sqrt (c_M * 60500) * (L ^ 6 * (N : ℝ) ^ (998 / 1000 : ℝ)))
          = (2 * Real.sqrt (c_M * 60500)) * (L ^ 6 * (N : ℝ) ^ (998 / 1000 : ℝ)) := by ring
        _ ≤ (1 / 50 : ℝ) * (L ^ 6 * (N : ℝ) ^ (998 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
    have hN_split : L ^ 6 * (N : ℝ) ^ (998 / 1000 : ℝ) =
        (L ^ 7 / (N : ℝ) ^ (2 / 1000 : ℝ)) * ((N : ℝ) / L) := by
      have h1 : (N : ℝ) ^ (998 / 1000 : ℝ) * (N : ℝ) ^ (2 / 1000 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      field_simp [hlogN_pos.ne', (Real.rpow_pos_of_pos hN_pos (2 / 1000 : ℝ)).ne']
      linarith [show L ^ 6 * (N : ℝ) ^ (998 / 1000 : ℝ) * (N : ℝ) ^ (2 / 1000 : ℝ) * L =
        L ^ 7 * ((N : ℝ) ^ (998 / 1000 : ℝ) * (N : ℝ) ^ (2 / 1000 : ℝ)) by ring]
    calc _ ≤ 2 * Real.sqrt ((c_M * 60500) * (L ^ 6 * (N : ℝ) ^ (998 / 1000 : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_MH) (by norm_num)
      _ ≤ (1 / 50 : ℝ) * (L ^ 6 * (N : ℝ) ^ (998 / 1000 : ℝ)) := hsqrt_le
      _ = (1 / 50 : ℝ) * (L ^ 7 / (N : ℝ) ^ (2 / 1000 : ℝ)) * ((N : ℝ) / L) := by rw [hN_split]; ring
      _ ≤ (1 / 50 : ℝ) * ((57700 : ℝ) ^ 7 / (10 : ℝ) ^ (50 : ℕ)) * ((N : ℝ) / L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_500 (by norm_num)) (by positivity)
      _ ≤ (1 / 10000 : ℝ) * ((N : ℝ) / L) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · show
        3 * ((1 / 16 : ℝ) * (R₀ : ℝ) * (Real.log (R₀ : ℝ) + 6) ^ 2 *
            (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6) *
            ((Real.log (R₀ : ℝ) + 12) *
              (2 * 10 ^ 8 * ((N : ℝ) * (135 / 100 : ℝ) / Real.sqrt (y : ℝ)) +
                2 * 10 ^ 10 * (y : ℝ) ^ (5 / 2 : ℝ)))) ≤
        (1 / 10000 : ℝ) * ((N : ℝ) / L)
    have hf1 : (1 / 16 : ℝ) * (R₀ : ℝ) * (Real.log (R₀ : ℝ) + 6) ^ 2 ≤
        (1 / 16 : ℝ) * (N : ℝ) ^ (4 / 1000 : ℝ) * ((1 / 100 : ℝ) * L) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hR₀_le_rpow (by norm_num))
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) (by positivity)
    have hf2 : BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6 ≤
        (7 / 5 : ℝ) ^ 3 * ((25 / 100 : ℝ) * L) ^ 3 / 6 :=
      div_le_div_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ hH_nn hH_le 3) (pow_le_pow_left₀ (by linarith) (by linarith) 3)
          (by positivity) (by positivity)) (by norm_num)
    have hf3 : 2 * 10 ^ 8 * ((N : ℝ) * (135 / 100 : ℝ) / Real.sqrt (y : ℝ)) +
          2 * 10 ^ 10 * (y : ℝ) ^ (5 / 2 : ℝ) ≤ (21 / 10 : ℝ) * 10 ^ 10 * (N : ℝ) ^ (5 / 6 : ℝ) := by
      have hsy : (N : ℝ) ^ (1 / 6 : ℝ) ≤ Real.sqrt (y : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc (N : ℝ) ^ (1 / 6 : ℝ) = ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul hN_pos.le]; norm_num
          _ ≤ (y : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hy_ge (by norm_num)
      have hdiv : (N : ℝ) / Real.sqrt (y : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by
        have := div_le_div_of_nonneg_left hN_pos.le (Real.rpow_pos_of_pos hN_pos _) hsy
        have hp : (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) = (N : ℝ) ^ (5 / 6 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_sub hN_pos]; norm_num
        linarith
      have hy52 : (y : ℝ) ^ (5 / 2 : ℝ) ≤ (103 / 100 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) := by
        calc (y : ℝ) ^ (5 / 2 : ℝ) ≤ ((101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) ^ (5 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg y) hy_le (by norm_num)
          _ = (101 / 100 : ℝ) ^ (5 / 2 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (5 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ (103 / 100 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) := by
              have h52 : (101 / 100 : ℝ) ^ (5 / 2 : ℝ) ≤ 103 / 100 := by
                have h2 : ((101 / 100 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) ≤ (103 / 100 : ℝ) ^ (2 : ℕ) := by
                  have h5 : ((101 / 100 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) = (101 / 100 : ℝ) ^ (5 : ℕ) := by
                    rw [← Real.rpow_natCast ((101 / 100 : ℝ) ^ (5 / 2 : ℝ)) 2,
                      ← Real.rpow_mul (by norm_num),
                      show (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                  rw [h5]; norm_num
                exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num) h2
              have hp : ((N : ℝ) ^ (1 / 3 : ℝ)) ^ (5 / 2 : ℝ) = (N : ℝ) ^ (5 / 6 : ℝ) := by
                rw [← Real.rpow_mul hN_pos.le]; norm_num
              rw [hp]; exact mul_le_mul_of_nonneg_right h52 (by positivity)
      have ha : 2 * 10 ^ 8 * ((N : ℝ) * (135 / 100 : ℝ) / Real.sqrt (y : ℝ)) ≤
          2 * 10 ^ 8 * (135 / 100 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2 * 10 ^ 8 * (135 / 100 : ℝ))
        linarith [show 2 * 10 ^ 8 * ((N : ℝ) * (135 / 100 : ℝ) / Real.sqrt (y : ℝ)) =
          2 * 10 ^ 8 * (135 / 100 : ℝ) * ((N : ℝ) / Real.sqrt (y : ℝ)) by ring]
      have hN56_nn : (0 : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_nonneg hN_pos.le (5 / 6 : ℝ)
      linarith
    have hmul_all := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hf1 hf2 (by positivity) (by positivity))
        (mul_le_mul (show Real.log (R₀ : ℝ) + 12 ≤ (1 / 100 : ℝ) * L by linarith) hf3 (by positivity) (by positivity))
        (by positivity) (by positivity))
      (by norm_num : (0 : ℝ) ≤ 3)
    have hpow1415 : (N : ℝ) ^ (4 / 1000 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) ≤ (N : ℝ) ^ (14 / 15 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hN_split : L ^ 6 * (N : ℝ) ^ (14 / 15 : ℝ) = (L ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ)) * ((N : ℝ) / L) := by
      have h1 : (N : ℝ) ^ (14 / 15 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      field_simp [hlogN_pos.ne', (Real.rpow_pos_of_pos hN_pos (1 / 15 : ℝ)).ne']
      linarith [show L ^ 6 * (N : ℝ) ^ (14 / 15 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ) * L =
        L ^ 7 * ((N : ℝ) ^ (14 / 15 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ)) by ring]
    set c_L : ℝ := 3 * (1 / 16 : ℝ) * (1 / 100 : ℝ) ^ 2 * ((7 / 5 : ℝ) ^ 3 * (25 / 100 : ℝ) ^ 3 / 6) *
      (1 / 100 : ℝ) * ((21 / 10 : ℝ) * 10 ^ 10)
    have hrew : 3 * ((1 / 16 : ℝ) * (N : ℝ) ^ (4 / 1000 : ℝ) * ((1 / 100 : ℝ) * L) ^ 2 *
          ((7 / 5 : ℝ) ^ 3 * ((25 / 100 : ℝ) * L) ^ 3 / 6) *
          ((1 / 100 : ℝ) * L * ((21 / 10 : ℝ) * 10 ^ 10 * (N : ℝ) ^ (5 / 6 : ℝ)))) ≤
        c_L * (L ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ)) * ((N : ℝ) / L) := by
      have heq : 3 * ((1 / 16 : ℝ) * (N : ℝ) ^ (4 / 1000 : ℝ) * ((1 / 100 : ℝ) * L) ^ 2 *
          ((7 / 5 : ℝ) ^ 3 * ((25 / 100 : ℝ) * L) ^ 3 / 6) *
          ((1 / 100 : ℝ) * L * ((21 / 10 : ℝ) * 10 ^ 10 * (N : ℝ) ^ (5 / 6 : ℝ)))) =
        c_L * L ^ 6 * ((N : ℝ) ^ (4 / 1000 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ)) := by dsimp only [c_L]; ring
      rw [heq]
      calc c_L * L ^ 6 * ((N : ℝ) ^ (4 / 1000 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ))
          ≤ c_L * L ^ 6 * (N : ℝ) ^ (14 / 15 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow1415 (by dsimp only [c_L]; positivity)
        _ = c_L * (L ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ)) * ((N : ℝ) / L) := by
            rw [mul_assoc c_L, hN_split]; ring
    calc _ ≤ c_L * (L ^ 7 / (N : ℝ) ^ (1 / 15 : ℝ)) * ((N : ℝ) / L) := hmul_all.trans hrew
      _ ≤ c_L * ((57700 : ℝ) ^ 7 / (10 : ℝ) ^ (50 : ℕ)) * ((N : ℝ) / L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_15 (by dsimp only [c_L]; positivity))
            (by positivity)
      _ ≤ (1 / 10000 : ℝ) * ((N : ℝ) / L) :=
          mul_le_mul_of_nonneg_right (by dsimp only [c_L]; norm_num) (by positivity)
  · show
        3 * (3 * ((47 / 10 : ℝ) * L) *
              ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6) +
                (1 / 16 : ℝ) * (DB : ℝ) * (Real.log (DB : ℝ) + 6) ^ 2) / ((z : ℝ) - 1)) ≤
          (1 / 10000 : ℝ) * ((N : ℝ) / L)
    have hzm1 : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 11 : ℝ) ≤ (z : ℝ) - 1 := by
      have h100 : (100 : ℝ) ≤ (N : ℝ) ^ (1 / 11 : ℝ) := le_trans (by norm_num) hN_11_ge60
      linarith
    have hnum1 : BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6 ≤ L ^ 3 := by
      have h := div_le_div_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ hH_nn hH_le 3)
          (pow_le_pow_left₀ (by linarith) (show (1 / 2 : ℝ) * Real.log (DB : ℝ) + 3 ≤ L by linarith) 3)
          (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 6)
      have hle : (7 / 5 : ℝ) ^ 3 * L ^ 3 / 6 ≤ L ^ 3 := by
        have := mul_le_mul_of_nonneg_right (by norm_num : (7 / 5 : ℝ) ^ 3 / 6 ≤ 1) (pow_nonneg hlogN_pos.le 3)
        linarith
      exact h.trans hle
    have hnum2 : (1 / 16 : ℝ) * (DB : ℝ) * (Real.log (DB : ℝ) + 6) ^ 2 ≤ (N : ℝ) * L ^ 3 := by
      have hDB_N : (DB : ℝ) ≤ (N : ℝ) :=
        hDB_le.trans ((Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (496 / 1000 : ℝ) ≤ 1)).trans_eq (Real.rpow_one (N : ℝ)))
      have hL2 : (Real.log (DB : ℝ) + 6) ^ 2 ≤ L ^ 3 := by
        have h1 : Real.log (DB : ℝ) + 6 ≤ L := by linarith
        have h2 : (Real.log (DB : ℝ) + 6) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
        calc (Real.log (DB : ℝ) + 6) ^ 2 ≤ L ^ 2 := h2
          _ = L ^ 2 * 1 := (mul_one _).symm
          _ ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg L)
          _ = L ^ 3 := by ring
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_left hDB_N (by norm_num : (0 : ℝ) ≤ 1 / 16)) hL2
        (by positivity) (by positivity)
      linarith [show (0 : ℝ) ≤ (N : ℝ) * L ^ 3 by positivity]
    have hnum_tot : 3 * ((47 / 10 : ℝ) * L) *
          ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6) +
            (1 / 16 : ℝ) * (DB : ℝ) * (Real.log (DB : ℝ) + 6) ^ 2) ≤
        30 * L ^ 4 * (N : ℝ) := by
      have hbr : (N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6) +
            (1 / 16 : ℝ) * (DB : ℝ) * (Real.log (DB : ℝ) + 6) ^ 2 ≤ 2 * (N : ℝ) * L ^ 3 := by
        have := mul_le_mul_of_nonneg_left hnum1 hN_pos.le; linarith
      have hm := mul_le_mul_of_nonneg_left hbr (by positivity : 0 ≤ 3 * ((47 / 10 : ℝ) * L))
      linarith [show (0 : ℝ) ≤ L ^ 4 * (N : ℝ) by positivity]
    have hdiv := div_le_div₀ (by positivity) hnum_tot (by positivity) hzm1
    have hN_split : (30 * L ^ 4 * (N : ℝ)) / ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 11 : ℝ)) =
        (60 / L) * (L ^ 6 / (N : ℝ) ^ (1 / 11 : ℝ)) * ((N : ℝ) / L) := by
      field_simp [hlogN_pos.ne', (Real.rpow_pos_of_pos hN_pos (1 / 11 : ℝ)).ne']; ring
    rw [hN_split] at hdiv
    have h60L : 60 / L ≤ 1 := (div_le_one hlogN_pos).mpr (by linarith)
    calc 3 * (3 * ((47 / 10 : ℝ) * L) *
            ((N : ℝ) * (BuchstabSwitching.H_tilde ^ 3 * ((1 / 2 : ℝ) * Real.log (DB : ℝ) + 3) ^ 3 / 6) +
              (1 / 16 : ℝ) * (DB : ℝ) * (Real.log (DB : ℝ) + 6) ^ 2) / ((z : ℝ) - 1))
        ≤ 3 * ((60 / L) * (L ^ 6 / (N : ℝ) ^ (1 / 11 : ℝ)) * ((N : ℝ) / L)) :=
          mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ ≤ 3 * (1 * ((57700 : ℝ) ^ 6 / (10 : ℝ) ^ (50 : ℕ)) * ((N : ℝ) / L)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul h60L hrat_11 (by positivity) zero_le_one) (by positivity))
            (by norm_num)
      _ = (3 * ((57700 : ℝ) ^ 6 / (10 : ℝ) ^ (50 : ℕ))) * ((N : ℝ) / L) := by ring
      _ ≤ (1 / 10000 : ℝ) * ((N : ℝ) / L) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

open Classical in
/-- **Main Pure-GRH `B`-Side Closure Theorem (`N ≥ 10 ^ 25000`)**:
matches the exact `hB_side` hypothesis of `chen_above_1e25000_pure_grh_of_B_side`, proving
directly from `hGRH : CitedPremises.UpstreamGRHPremise` (ZERO external premises!) that
for all even `N ≥ 10 ^ 25000`, `z = ⌈N^(1/11)⌉`, `y = ⌈N^(1/3)⌉`, there exists `B_ub` with
`(∑ b ∈ sievedBSet N z y, W b) + (∑ p ∈ smallPrimes N y, W p) ≤ B_ub` and
`(1 / 2) * B_ub ≤ (185 / 1000) * N * VN N z`. -/
theorem smoothedBSet_selberg_upper_tail_1e25000 (hGRH : CitedPremises.UpstreamGRHPremise) :
    ∀ N : ℕ, Even N → 10 ^ 25000 ≤ N →
      let z := Nat.ceil ((N : ℝ) ^ ((1 / 11 : ℚ) : ℝ))
      let y := Nat.ceil ((N : ℝ) ^ ((1 / 3 : ℚ) : ℝ))
      ∃ B_ub : ℝ,
        (∑ b ∈ BuchstabSwitchingK2.sievedBSet N z y,
            External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N b) +
          (∑ p ∈ BuchstabSwitchingK2.smallPrimes N y,
            External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p) ≤ B_ub ∧
        (1 / 2 : ℝ) * B_ub ≤ (185 / 1000 : ℝ) * (N : ℝ) * BuchstabSwitching.External.VN N z := by
  intro N hEven hN
  have hF := large_N_25000_facts hN
  clear hN
  have hq11 : ((1 / 11 : ℚ) : ℝ) = (1 / 11 : ℝ) := by norm_num
  have hq13 : ((1 / 3 : ℚ) : ℝ) = (1 / 3 : ℝ) := by norm_num
  dsimp only
  rw [hq11, hq13]
  set z : ℕ := Nat.ceil ((N : ℝ) ^ (1 / 11 : ℝ))
  set y : ℕ := Nat.ceil ((N : ℝ) ^ (1 / 3 : ℝ))
  set xi : ℕ := Nat.floor ((N : ℝ) ^ (248 / 1000 : ℝ))
  set L : ℝ := Real.log (N : ℝ)
  have hrem_bound := smoothedBSet_selberg_upper_tail_1e25000_raw hGRH hEven hF
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := hF.hN_gt1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := hN_gt1.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hN_gt1
  have hN_pos_nat : 0 < N := lt_of_lt_of_le (by norm_num) hF.hN10
  have hlogN_ge : (57500 : ℝ) ≤ L := hF.hlogN_ge
  have hlogN_pos : 0 < L := by linarith
  have hN_11_ge60 : (10 : ℝ) ^ (60 : ℕ) ≤ (N : ℝ) ^ (1 / 11 : ℝ) := hF.hN_11_ge60
  have hN_13_ge133 : (10 : ℝ) ^ (133 : ℕ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := hF.hN_13_ge133
  have hz_ge : (N : ℝ) ^ (1 / 11 : ℝ) ≤ (z : ℝ) := Nat.le_ceil _
  have hz_le : (z : ℝ) ≤ (101 / 100 : ℝ) * (N : ℝ) ^ (1 / 11 : ℝ) := by
    have hcl := Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le (1 / 11 : ℝ))
    have h100 : (100 : ℝ) ≤ (N : ℝ) ^ (1 / 11 : ℝ) := le_trans (by norm_num) hN_11_ge60
    dsimp only [z]; linarith
  have hz_ge20 : 10 ^ 20 ≤ z := by
    have h1 : ((10 ^ 20 : ℕ) : ℝ) ≤ (z : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact (le_trans (by norm_num) hN_11_ge60).trans hz_ge
    exact_mod_cast h1
  have hy_ge : (N : ℝ) ^ (1 / 3 : ℝ) ≤ (y : ℝ) := Nat.le_ceil _
  have hy_le : (y : ℝ) ≤ (101 / 100 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hcl := Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le (1 / 3 : ℝ))
    have h100 : (100 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := le_trans (by norm_num) hN_13_ge133
    dsimp only [y]; linarith
  have hy_ge21 : 10 ^ 21 ≤ y := by
    have h1 : ((10 ^ 21 : ℕ) : ℝ) ≤ (y : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact (le_trans (by norm_num) hN_13_ge133).trans hy_ge
    exact_mod_cast h1
  have hzy : z ≤ y := by
    have hle : (N : ℝ) ^ (1 / 11 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    exact Nat.ceil_mono hle
  have hxi_le : (xi : ℝ) ≤ (N : ℝ) ^ (248 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hxi_ge : (99 / 100 : ℝ) * (N : ℝ) ^ (248 / 1000 : ℝ) ≤ (xi : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((N : ℝ) ^ (248 / 1000 : ℝ))
    have h100 : (100 : ℝ) ≤ (N : ℝ) ^ (248 / 1000 : ℝ) := le_trans (by norm_num) hF.hN_248_ge101
    dsimp only [xi]; linarith
  have hxi_ge100 : (10 : ℝ) ^ (100 : ℕ) ≤ (xi : ℝ) := by
    have h2 : (10 : ℝ) ^ (100 : ℕ) ≤ (99 / 100 : ℝ) * (10 : ℝ) ^ (101 : ℕ) := by
      calc (10 : ℝ) ^ (100 : ℕ) = 1 * (10 : ℝ) ^ (100 : ℕ) := (one_mul _).symm
        _ ≤ ((99 / 100 : ℝ) * 10) * (10 : ℝ) ^ (100 : ℕ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (99 / 100 : ℝ) * (10 : ℝ) ^ (101 : ℕ) := by rw [pow_succ']; ring
    exact h2.trans ((mul_le_mul_of_nonneg_left hF.hN_248_ge101 (by norm_num)).trans hxi_ge)
  have hxi1 : 1 ≤ xi := by
    have h1 : (1 : ℝ) ≤ (xi : ℝ) := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)).trans hxi_ge100
    exact_mod_cast h1
  have hxi_lt_y : xi < y := by
    have h1 : (xi : ℝ) < (y : ℝ) := by
      have hlt : (N : ℝ) ^ (248 / 1000 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hN_gt1 (by norm_num)
      linarith
    exact_mod_cast h1
  have hlogy_ge : (1 / 3 : ℝ) * L ≤ Real.log (y : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hy_ge; rwa [Real.log_rpow hN_pos] at h
  have hlogy_pos : 0 < Real.log (y : ℝ) := by linarith
  clear hF
  -- Now compare B_ub := ((5595 / 10000) * N) / J_N N y xi + (3 / 10000) * (N / L) against (370 / 1000) * N * VN N z
  refine ⟨((5595 / 10000 : ℝ) * (N : ℝ)) / BuchstabSwitching.J_N N y (xi : ℝ) +
      (3 / 10000 : ℝ) * ((N : ℝ) / L), hrem_bound, ?_⟩
  have hRH := CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine hGRH
  have hVN2_pos : 0 < BuchstabSwitching.External.VN 2 y :=
    BuchstabSwitching.External.VN_pos_of_even y (by decide)
  have hVN2_le1 : BuchstabSwitching.External.VN 2 y ≤ 1 := by
    unfold BuchstabSwitching.External.VN
    refine finset_prod_le_one_real (fun p hp => ?_) (fun p hp => ?_)
    · have hp_pr := (Finset.mem_filter.mp hp).2.1
      have hp_nd := (Finset.mem_filter.mp hp).2.2
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have hp2 : p ≠ 2 := fun h => hp_nd (by rw [h])
        exact_mod_cast lt_of_le_of_ne hp_pr.two_le hp2.symm
      have : (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · have hp_pr := (Finset.mem_filter.mp hp).2.1
      have hp1 : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      linarith
  have hVNy_pos : 0 < BuchstabSwitching.External.VN N y :=
    BuchstabSwitching.External.VN_pos_of_even y hEven
  have hVNz_pos : 0 < BuchstabSwitching.External.VN N z :=
    BuchstabSwitching.External.VN_pos_of_even z hEven
  -- Lower bound VN N y * J_N N y xi ≥ 4141 / 10000
  have hVNy_JNy : (4141 / 10000 : ℝ) ≤ BuchstabSwitching.External.VN N y * BuchstabSwitching.J_N N y (xi : ℝ) := by
    have hcouple := VN_mul_JN_ge_of_VN_two_lb hEven hxi1 hxi_lt_y hVN2_pos.le le_rfl
    have hlogxi_ge : (248 / 1000 : ℝ) * L - 1 ≤ Real.log (xi : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hxi_ge
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN_pos _).ne', Real.log_rpow hN_pos] at h1
      have h99 : -1 ≤ Real.log (99 / 100 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)
        rw [show (99 / 100 : ℝ) = (100 / 99 : ℝ)⁻¹ by norm_num, Real.log_inv]
        linarith
      linarith
    have hlogy_le : Real.log (y : ℝ) ≤ (1 / 3 : ℝ) * L + 1 := by
      have h1 := Real.log_le_log (by exact_mod_cast (by lia : 0 < y)) hy_le
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN_pos _).ne', Real.log_rpow hN_pos] at h1
      have h101 : Real.log (101 / 100 : ℝ) ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
      linarith
    have hratio_xi_y : (3718 / 10000 : ℝ) ≤
        ((1 / 2 : ℝ) * Real.log (xi : ℝ) + BuchstabSwitching.alpha0) / Real.log (y : ℝ) := by
      rw [le_div_iff₀ hlogy_pos]
      have ha0 := BuchstabSwitching.alpha0_pos
      linarith
    have hVN2_H0 := VN_two_mul_H0_mul_log_ge hRH (le_trans (by norm_num) hy_ge21)
    have hmain_part : (1114 / 1000 : ℝ) * (3718 / 10000 : ℝ) ≤
        BuchstabSwitching.External.VN 2 y *
          (BuchstabSwitching.H_0 * ((1 / 2 : ℝ) * Real.log (xi : ℝ) + BuchstabSwitching.alpha0)) := by
      have heq : BuchstabSwitching.External.VN 2 y *
            (BuchstabSwitching.H_0 * ((1 / 2 : ℝ) * Real.log (xi : ℝ) + BuchstabSwitching.alpha0)) =
          (BuchstabSwitching.External.VN 2 y * BuchstabSwitching.H_0 * Real.log (y : ℝ)) *
            (((1 / 2 : ℝ) * Real.log (xi : ℝ) + BuchstabSwitching.alpha0) / Real.log (y : ℝ)) := by
        field_simp [hlogy_pos.ne']
      rw [heq]
      exact mul_le_mul hVN2_H0 hratio_xi_y (by norm_num) (by positivity)
    have herr_part : BuchstabSwitching.External.VN 2 y *
        (BuchstabSwitching.C_J * (xi : ℝ) ^ (-(1 / 4 : ℝ))) ≤ 1 / 10 ^ 6 := by
      have hxi14 : (10 : ℝ) ^ (25 : ℕ) ≤ (xi : ℝ) ^ (1 / 4 : ℝ) :=
        (pow_le_pow_rpow' (by norm_num) (by norm_num)).trans
          (Real.rpow_le_rpow (by positivity) hxi_ge100 (by norm_num))
      have hxi_neg : (xi : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((10 : ℝ) ^ (25 : ℕ))⁻¹ := by
        rw [Real.rpow_neg (Nat.cast_nonneg xi)]
        exact inv_anti₀ (by positivity) hxi14
      calc BuchstabSwitching.External.VN 2 y * (BuchstabSwitching.C_J * (xi : ℝ) ^ (-(1 / 4 : ℝ)))
          ≤ 1 * ((10 : ℝ) ^ (14 : ℕ) * ((10 : ℝ) ^ (25 : ℕ))⁻¹) :=
            mul_le_mul hVN2_le1
              (mul_le_mul C_J_le_ten_pow_fourteen hxi_neg (Real.rpow_nonneg (Nat.cast_nonneg xi) _) (by positivity))
              (mul_nonneg BuchstabSwitching.C_J_nonneg (Real.rpow_nonneg (Nat.cast_nonneg xi) _))
              zero_le_one
        _ ≤ 1 / 10 ^ 6 := by norm_num
    have hsplit : BuchstabSwitching.External.VN 2 y *
          (BuchstabSwitching.H_0 * ((1 / 2 : ℝ) * Real.log (xi : ℝ) + BuchstabSwitching.alpha0) -
            BuchstabSwitching.C_J * (xi : ℝ) ^ (-(1 / 4 : ℝ))) =
        BuchstabSwitching.External.VN 2 y *
          (BuchstabSwitching.H_0 * ((1 / 2 : ℝ) * Real.log (xi : ℝ) + BuchstabSwitching.alpha0)) -
        BuchstabSwitching.External.VN 2 y * (BuchstabSwitching.C_J * (xi : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
    rw [hsplit] at hcouple
    linarith
  -- Lower bound VN N z / VN N y ≥ 3665 / 1000
  have hVN_ratio : (3665 / 1000 : ℝ) ≤ BuchstabSwitching.External.VN N z / BuchstabSwitching.External.VN N y := by
    have hrat := VN_ratio_lb_of_large hRH hEven (by lia) hz_ge20 hzy
    have hlogz_le : Real.log (z : ℝ) ≤ (1 / 11 : ℝ) * L + 1 := by
      have h1 := Real.log_le_log (by exact_mod_cast (by lia : 0 < z)) hz_le
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN_pos _).ne', Real.log_rpow hN_pos] at h1
      have h101 : Real.log (101 / 100 : ℝ) ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
      linarith
    have hlogz_ge : (1 / 11 : ℝ) * L ≤ Real.log (z : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hz_ge
      rwa [Real.log_rpow hN_pos] at h
    have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
    have hlog_ratio : (36655 / 10000 : ℝ) ≤ Real.log (y : ℝ) / Real.log (z : ℝ) := by
      rw [le_div_iff₀ hlogz_pos]; linarith
    have hexp_ge : (1 - 1 / 10 ^ 6 : ℝ) ≤
        Real.exp (-451 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ)) -
          (Real.log (N : ℝ) / Real.log (z : ℝ)) / ((z : ℝ) - 2)) := by
      have h1 : (1 - 1 / 10 ^ 6 : ℝ) ≤ Real.exp (-(1 / 10 ^ 6 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 10 ^ 6 : ℝ))]
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hz14 : (10 : ℝ) ^ (15 : ℕ) ≤ (z : ℝ) ^ (1 / 4 : ℝ) :=
        (pow_le_pow_rpow' (by norm_num) (by norm_num)).trans
          (Real.rpow_le_rpow (by positivity) (hN_11_ge60.trans hz_ge) (by norm_num))
      have ha : 451 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ)) ≤ 1 / (2 * 10 ^ 6) := by
        have hprod : (10 : ℝ) ^ (15 : ℕ) ≤ (z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ) := by
          calc (10 : ℝ) ^ (15 : ℕ) = (10 : ℝ) ^ (15 : ℕ) * 1 := by ring
            _ ≤ (z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ) := mul_le_mul hz14 (by linarith) zero_le_one (by positivity)
        rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hprod) (by norm_num)]
        linarith
      have hb : (Real.log (N : ℝ) / Real.log (z : ℝ)) / ((z : ℝ) - 2) ≤ 1 / (2 * 10 ^ 6) := by
        have hlr : Real.log (N : ℝ) / Real.log (z : ℝ) ≤ 11 := by
          rw [div_le_iff₀ hlogz_pos]; linarith
        have hzm2 : (10 : ℝ) ^ (15 : ℕ) ≤ (z : ℝ) - 2 := by
          have : (10 : ℝ) ^ (60 : ℕ) ≤ (z : ℝ) := hN_11_ge60.trans hz_ge
          linarith [show (10 : ℝ) ^ (15 : ℕ) + 2 ≤ (10 : ℝ) ^ (60 : ℕ) by norm_num]
        have hdiv := div_le_div₀ (by positivity) hlr (by positivity) hzm2
        exact hdiv.trans (by norm_num)
      have hneg : -451 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ)) =
          -(451 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ))) := by ring
      linarith
    calc (3665 / 1000 : ℝ) ≤ (1 - 1 / 10 ^ 6 : ℝ) * (36655 / 10000 : ℝ) := by norm_num
      _ ≤ Real.exp (-451 / ((z : ℝ) ^ (1 / 4 : ℝ) * Real.log (z : ℝ)) -
            (Real.log (N : ℝ) / Real.log (z : ℝ)) / ((z : ℝ) - 2)) *
          (Real.log (y : ℝ) / Real.log (z : ℝ)) :=
          mul_le_mul hexp_ge hlog_ratio (by positivity) (Real.exp_pos _).le
      _ ≤ BuchstabSwitching.External.VN N z / BuchstabSwitching.External.VN N y := hrat
  -- Combine: VN N z * J_N N y xi ≥ (3665 / 1000) * (4141 / 10000)
  have hVNz_JNy : (3665 / 1000 : ℝ) * (4141 / 10000 : ℝ) ≤
      BuchstabSwitching.External.VN N z * BuchstabSwitching.J_N N y (xi : ℝ) := by
    have hmul := mul_le_mul hVN_ratio hVNy_JNy (by norm_num) (div_nonneg hVNz_pos.le hVNy_pos.le)
    have heq : (BuchstabSwitching.External.VN N z / BuchstabSwitching.External.VN N y) *
          (BuchstabSwitching.External.VN N y * BuchstabSwitching.J_N N y (xi : ℝ)) =
        BuchstabSwitching.External.VN N z * BuchstabSwitching.J_N N y (xi : ℝ) := by
      field_simp [hVNy_pos.ne']
    rwa [heq] at hmul
  have hJN_pos : 0 < BuchstabSwitching.J_N N y (xi : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hVNz_JNy) hVNz_pos.le
  have hmain_vs_VNz : ((5595 / 10000 : ℝ) * (N : ℝ)) / BuchstabSwitching.J_N N y (xi : ℝ) ≤
      ((5595 / 10000 : ℝ) / ((3665 / 1000 : ℝ) * (4141 / 10000 : ℝ))) *
        ((N : ℝ) * BuchstabSwitching.External.VN N z) := by
    have hinv : (1 : ℝ) / BuchstabSwitching.J_N N y (xi : ℝ) ≤
        BuchstabSwitching.External.VN N z / ((3665 / 1000 : ℝ) * (4141 / 10000 : ℝ)) := by
      rw [div_le_div_iff₀ hJN_pos (by norm_num)]; linarith
    calc ((5595 / 10000 : ℝ) * (N : ℝ)) / BuchstabSwitching.J_N N y (xi : ℝ)
        = ((5595 / 10000 : ℝ) * (N : ℝ)) * (1 / BuchstabSwitching.J_N N y (xi : ℝ)) := by ring
      _ ≤ ((5595 / 10000 : ℝ) * (N : ℝ)) *
            (BuchstabSwitching.External.VN N z / ((3665 / 1000 : ℝ) * (4141 / 10000 : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ((5595 / 10000 : ℝ) / ((3665 / 1000 : ℝ) * (4141 / 10000 : ℝ))) *
            ((N : ℝ) * BuchstabSwitching.External.VN N z) := by ring
  -- Remainder vs N * VN N z via VN_even_mul_log_ge_of_grh
  have hrem_vs_VNz : (3 / 10000 : ℝ) * ((N : ℝ) / L) ≤
      (1 / 10000 : ℝ) * ((N : ℝ) * BuchstabSwitching.External.VN N z) := by
    have hVNz_log := VN_even_mul_log_ge_of_grh hGRH hEven (by lia : 2000 ≤ z)
    have hlogz_le : Real.log (z : ℝ) ≤ (1 / 10 : ℝ) * L := by
      have h1 := Real.log_le_log (by exact_mod_cast (by lia : 0 < z)) hz_le
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hN_pos _).ne', Real.log_rpow hN_pos] at h1
      have h101 : Real.log (101 / 100 : ℝ) ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100)]
      linarith
    have hVNz_L : (72 / 10 : ℝ) ≤ BuchstabSwitching.External.VN N z * L := by
      have hm := mul_le_mul_of_nonneg_left hlogz_le hVNz_pos.le
      linarith
    have hinvL : (1 : ℝ) / L ≤ (10 / 72 : ℝ) * BuchstabSwitching.External.VN N z := by
      rw [div_le_iff₀ hlogN_pos]; linarith
    calc (3 / 10000 : ℝ) * ((N : ℝ) / L)
        = (3 / 10000 : ℝ) * (N : ℝ) * (1 / L) := by ring
      _ ≤ (3 / 10000 : ℝ) * (N : ℝ) * ((10 / 72 : ℝ) * BuchstabSwitching.External.VN N z) :=
          mul_le_mul_of_nonneg_left hinvL (by positivity)
      _ = (3 / 10000 * (10 / 72) : ℝ) * ((N : ℝ) * BuchstabSwitching.External.VN N z) := by ring
      _ ≤ (1 / 10000 : ℝ) * ((N : ℝ) * BuchstabSwitching.External.VN N z) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hNVNz_nn : 0 ≤ (N : ℝ) * BuchstabSwitching.External.VN N z := mul_nonneg hN_pos.le hVNz_pos.le
  calc (1 / 2 : ℝ) * (((5595 / 10000 : ℝ) * (N : ℝ)) / BuchstabSwitching.J_N N y (xi : ℝ) +
          (3 / 10000 : ℝ) * ((N : ℝ) / L))
      ≤ (1 / 2 : ℝ) * ((((5595 / 10000 : ℝ) / ((3665 / 1000 : ℝ) * (4141 / 10000 : ℝ))) + 1 / 10000) *
          ((N : ℝ) * BuchstabSwitching.External.VN N z)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        linarith
    _ = ((1 / 2 : ℝ) * ((5595 / 10000 : ℝ) / ((3665 / 1000 : ℝ) * (4141 / 10000 : ℝ)) + 1 / 10000)) *
          ((N : ℝ) * BuchstabSwitching.External.VN N z) := by ring
    _ ≤ (185 / 1000 : ℝ) * ((N : ℝ) * BuchstabSwitching.External.VN N z) :=
        mul_le_mul_of_nonneg_right (by norm_num) hNVNz_nn
    _ = (185 / 1000 : ℝ) * (N : ℝ) * BuchstabSwitching.External.VN N z := by ring

end

end BuchstabSwitchingK2.TailPureGRH
