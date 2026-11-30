import Mathlib
import Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven

open Finset
open scoped BigOperators

namespace Conjectures.Cuts.Taskd8aa7de09777743b1021eec1_aux

/-- The window set of the statement: primes just below the half point. -/
private def S (m : ℕ) : Finset ℕ :=
  {p ∈ Finset.range (m + 1) | Nat.Prime p ∧ p ≤ m - p ∧ p.dist (m - p) ^ (3 : ℕ) ≤ m ^ (2 : ℕ)}

private lemma mem_S_of_window {m p : ℕ} (hp : Nat.Prime p) (h2 : 2 * p ≤ m)
    (h3 : (m - 2 * p) ^ 3 ≤ m ^ 2) : p ∈ S m := by
  simp only [S, mem_filter, mem_range, Nat.lt_succ_iff]
  refine ⟨by omega, hp, by omega, ?_⟩
  have hd : p.dist (m - p) = m - 2 * p := by unfold Nat.dist; omega
  rw [hd]; exact h3

private lemma digitSum_injective (b : ℕ) (hb : 2 ≤ b) :
    ∀ (k : ℕ) (f g : Fin k → ℕ), (∀ i, f i < b) → (∀ i, g i < b) →
      (∑ i : Fin k, f i * b ^ (i : ℕ)) = (∑ i : Fin k, g i * b ^ (i : ℕ)) → f = g
  | 0, f, g, _, _, _ => by funext i; exact Fin.elim0 i
  | k + 1, f, g, hf, hg, heq => by
    have hsplit : ∀ u : Fin (k + 1) → ℕ,
        (∑ i : Fin (k + 1), u i * b ^ (i : ℕ)) =
          u 0 + b * ∑ i : Fin k, u i.succ * b ^ (i : ℕ) := by
      intro u
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      have hmul : (∑ i : Fin k, u i.succ * (b ^ (i : ℕ) * b)) =
          b * ∑ i : Fin k, u i.succ * b ^ (i : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hmul]
    rw [hsplit f, hsplit g] at heq
    have h0 : f 0 = g 0 := by
      have hmod := congrArg (fun n => n % b) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmod
      rwa [Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at hmod
    have htail : (∑ i : Fin k, f i.succ * b ^ (i : ℕ)) =
        ∑ i : Fin k, g i.succ * b ^ (i : ℕ) := by
      have hstep : b * (∑ i : Fin k, f i.succ * b ^ (i : ℕ)) =
          b * (∑ i : Fin k, g i.succ * b ^ (i : ℕ)) := by
        have h := heq
        rw [h0] at h
        exact Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_left (by omega) hstep
    have ih := digitSum_injective b hb k (fun i => f i.succ) (fun i => g i.succ)
      (fun i => hf i.succ) (fun i => hg i.succ) htail
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact h0
    · exact congrFun ih j

private lemma rpow_third_of_ge (x : ℝ) (hx : 64 ≤ x) : 4 ≤ x ^ (1 / 3 : ℝ) := by
  have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 64) hx (by norm_num : (0 : ℝ) ≤ (1 / 3 : ℝ))
  have h64 : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
    rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
  linarith

/-- A natural number whose real cast is at least twice the square root of the target has a
square exceeding the target. -/
private lemma nat_sq_gt_of_sqrt (m N : ℕ) (x : ℝ) (hx : x = (m : ℝ)) (hx1 : 1 ≤ x)
    (hN : 2 * Real.sqrt x ≤ (N : ℝ)) : N ^ 2 > m := by
  have h2 : Real.sqrt x + 1 ≤ (N : ℝ) := by
    have hs1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1
    linarith
  have h3 : (Real.sqrt x + 1) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : x < (Real.sqrt x + 1) ^ 2 := by
    have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    have hpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hexp : (Real.sqrt x + 1) ^ 2 = Real.sqrt x ^ 2 + 2 * Real.sqrt x + 1 := by ring
    linarith
  have h5 : (m : ℝ) < (N : ℝ) ^ 2 := by
    calc (m : ℝ) = x := hx.symm
      _ < (Real.sqrt x + 1) ^ 2 := h4
      _ ≤ (N : ℝ) ^ 2 := h3
  have hcastN : ((m : ℕ) : ℝ) < ((N ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact h5
  exact Nat.cast_lt.mp hcastN

/-- For large targets the window just below the half point holds more than the square root
of the target many primes, so the squared cardinality exceeds the target. -/
private lemma eventually_card_sq_gt : ∀ᶠ m : ℕ in Filter.atTop, (S m).card ^ 2 > m := by
  obtain ⟨P, hP⟩ := TH8000Zeta.principal_window_mass
  obtain ⟨C0, hC0⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hP' : ∀ X : ℝ, max P 0 ≤ X → ∀ h : ℕ, (h : ℝ) ≤ X → X ^ (2 / 3 : ℝ) ≤ 2 * (h : ℝ) →
      (h : ℝ) / 2 ≤ ∑ n ∈ Ioc ⌊X⌋₊ (⌊X⌋₊ + h), ArithmeticFunction.vonMangoldt n :=
    fun X hX h hh hsc => hP X ((le_max_left _ _).trans hX) h hh hsc
  have hC : ∀ z : ℝ, Chebyshev.psi z - Chebyshev.theta z ≤ max C0 0 * Real.sqrt z := by
    intro z
    exact (hC0 z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg z))
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, 16 * max C0 0 + 8 ≤ x ^ (1 / 6 : ℝ) := by
    have ht1 : Filter.Tendsto (fun x : ℝ => x ^ (1 / 6 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    exact ht1.eventually_ge_atTop _
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ (1 / 6 : ℝ) / 32 := by
    have h := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 6)).bound
      (show (0 : ℝ) < 1 / 32 by norm_num)
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have habs : |Real.log x| ≤ (1 / 32) * |x ^ (1 / 6 : ℝ)| := by
      simpa [Real.norm_eq_abs] using hx
    rw [abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at habs
    linarith
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, 8 * (max P 0 + 8) ≤ x := Filter.eventually_ge_atTop _
  have toNat : ∀ {p : ℝ → Prop}, (∀ᶠ x : ℝ in Filter.atTop, p x) → ∀ᶠ m : ℕ in Filter.atTop, p (m : ℝ) := by
    intro p hp
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hp
    filter_upwards [Filter.eventually_ge_atTop ⌈N⌉₊] with m hm
    exact hN (m : ℝ) ((Nat.le_ceil N).trans (by exact_mod_cast hm))
  filter_upwards [toNat h1, toNat h2, toNat h3] with m ht hlog hx
  set x : ℝ := (m : ℝ)
  have hP0 : 0 ≤ max P 0 := le_max_right _ _
  have hx64 : 64 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hx13 : 4 ≤ x ^ (1 / 3 : ℝ) := rpow_third_of_ge x hx64
  have hx23 : x ^ (2 / 3 : ℝ) = (x ^ (1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; congr 1; norm_num
  have hx23ge : 16 ≤ x ^ (2 / 3 : ℝ) := by rw [hx23]; nlinarith
  have hprod23 : x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) = x := by
    rw [← Real.rpow_add hxpos, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have h23le : x ^ (2 / 3 : ℝ) ≤ x / 4 := by
    have hmul : x ^ (2 / 3 : ℝ) * 4 ≤ x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hx13 (Real.rpow_nonneg hxpos.le _)
    linarith [hprod23]
  have h126 : x ^ (1 / 2 : ℝ) * x ^ (1 / 6 : ℝ) = x ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hxpos]; congr 1; norm_num
  have hxp3 : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ 2 := by
    have hstep : (x ^ (2 / 3 : ℝ)) ^ 3 = x ^ ((2 / 3 : ℝ) * ((3 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    rw [hstep, show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 2 by norm_num, Real.rpow_ofNat]
  set B : ℕ := m / 2
  set h : ℕ := ⌊x ^ (2 / 3 : ℝ) / 2⌋₊
  have hh_le : (h : ℝ) ≤ x ^ (2 / 3 : ℝ) / 2 := Nat.floor_le (by positivity)
  have hh_ge : x ^ (2 / 3 : ℝ) / 2 - 1 ≤ (h : ℝ) := by
    have hfl := Nat.lt_floor_add_one (x ^ (2 / 3 : ℝ) / 2)
    linarith
  have hB2 : 2 * B ≤ m := by omega
  have hB2' : m ≤ 2 * B + 1 := by omega
  have hB_le : (B : ℝ) ≤ x / 2 := by
    have hstep : (2 : ℝ) * (B : ℝ) ≤ x := by
      calc (2 : ℝ) * (B : ℝ) = ((2 * B : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((m : ℕ) : ℝ) := by exact_mod_cast hB2
        _ = x := rfl
    linarith
  have hB_ge : x - 1 ≤ 2 * (B : ℝ) := by
    have hstep : x ≤ 2 * (B : ℝ) + 1 := by
      calc x = ((m : ℕ) : ℝ) := rfl
        _ ≤ ((2 * B + 1 : ℕ) : ℝ) := by exact_mod_cast hB2'
        _ = 2 * (B : ℝ) + 1 := by push_cast; ring
    linarith
  have hre : 2 * (h : ℝ) ≤ (B : ℝ) := by linarith
  have h2hB : 2 * h ≤ B := by exact_mod_cast hre
  have hBsub : (B - h) + h = B := by omega
  have hX : ((B - h : ℕ) : ℝ) = (B : ℝ) - (h : ℝ) := Nat.cast_sub (by omega)
  have hXP : max P 0 ≤ ((B - h : ℕ) : ℝ) := by
    rw [hX]; linarith
  have hhX : (h : ℝ) ≤ ((B - h : ℕ) : ℝ) := by
    rw [hX]
    have hstep : (h : ℝ) + (h : ℝ) ≤ (B : ℝ) := by linarith
    linarith
  have hXpow : ((B - h : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤ 2 * (h : ℝ) := by
    have hXle : ((B - h : ℕ) : ℝ) ≤ x / 2 := by rw [hX]; linarith
    have hX0 : (0 : ℝ) ≤ ((B - h : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2h0 : (0 : ℝ) ≤ 2 * (h : ℝ) := by positivity
    have hXsq : ((B - h : ℕ) : ℝ) ^ 2 ≤ (x / 2) ^ 2 :=
      pow_le_pow_left₀ hX0 hXle 2
    have hstep : x ^ (2 / 3 : ℝ) - 2 ≤ 2 * (h : ℝ) := by linarith
    have h2h3 : (x ^ (2 / 3 : ℝ) - 2) ^ 3 ≤ (2 * (h : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hstep 3
    have hlow : (7 / 8 : ℝ) * x ^ (2 / 3 : ℝ) ≤ x ^ (2 / 3 : ℝ) - 2 := by linarith
    have hlow3 : ((7 / 8 : ℝ) * x ^ (2 / 3 : ℝ)) ^ 3 ≤ (x ^ (2 / 3 : ℝ) - 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hlow 3
    have hexp : ((7 / 8 : ℝ) * x ^ (2 / 3 : ℝ)) ^ 3 = (343 / 512 : ℝ) * x ^ 2 := by
      rw [show ((7 / 8 : ℝ) * x ^ (2 / 3 : ℝ)) ^ 3 = (343 / 512 : ℝ) * (x ^ (2 / 3 : ℝ)) ^ 3 by ring]
      rw [hxp3]
    have hmid : (x / 2) ^ 2 ≤ (2 * (h : ℝ)) ^ 3 := by
      have hnn : 0 ≤ x ^ 2 := sq_nonneg x
      have hq : (x / 2) ^ 2 ≤ (343 / 512 : ℝ) * x ^ 2 := by nlinarith
      linarith
    have hcube : ((B - h : ℕ) : ℝ) ^ 2 ≤ (2 * (h : ℝ)) ^ 3 := hXsq.trans hmid
    have hroot := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hL : (((B - h : ℕ) : ℝ) ^ 2) ^ (1 / 3 : ℝ) = ((B - h : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0,
        show ((2 : ℕ) : ℝ) * (1 / 3) = 2 / 3 by norm_num]
    have hR : ((2 * (h : ℝ)) ^ 3) ^ (1 / 3 : ℝ) = 2 * (h : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2h0,
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
    linarith
  have hsumΛ : (h : ℝ) / 2 ≤ ∑ n ∈ Ioc (B - h) B, (ArithmeticFunction.vonMangoldt n : ℝ) := by
    have hwin := hP' ((B - h : ℕ) : ℝ) hXP h hhX hXpow
    rw [Nat.floor_natCast, hBsub] at hwin
    exact hwin
  have hpsi : Chebyshev.psi (B : ℝ) - Chebyshev.psi ((B - h : ℕ) : ℝ) =
      ∑ n ∈ Ioc (B - h) B, (ArithmeticFunction.vonMangoldt n : ℝ) := by
    have hh := GoldbachPrimeBridge.psi_nat_add_sub (B - h) h
    rw [← Nat.cast_add, hBsub] at hh
    exact hh
  have htheta : Chebyshev.theta (B : ℝ) - Chebyshev.theta ((B - h : ℕ) : ℝ) =
      ∑ p ∈ Ioc (B - h) B, GoldbachDyadicBridge.primeLog p := by
    have hh := GoldbachDyadicBridge.theta_nat_add_sub (B - h) h
    rw [← Nat.cast_add, hBsub] at hh
    exact hh
  have hθψ : Chebyshev.psi (B : ℝ) - Chebyshev.psi ((B - h : ℕ) : ℝ) ≤
      (Chebyshev.theta (B : ℝ) - Chebyshev.theta ((B - h : ℕ) : ℝ)) +
        max C0 0 * Real.sqrt (B : ℝ) := by
    have ha := hC (B : ℝ)
    have hb := Chebyshev.theta_le_psi ((B - h : ℕ) : ℝ)
    linarith
  set W : Finset ℕ := (Ioc (B - h) B).filter Nat.Prime
  have hsumlog : (∑ p ∈ Ioc (B - h) B, GoldbachDyadicBridge.primeLog p) ≤
      (W.card : ℝ) * Real.log (B : ℝ) := by
    have hsplit : (∑ p ∈ Ioc (B - h) B, GoldbachDyadicBridge.primeLog p) =
        ∑ p ∈ W, Real.log (p : ℝ) := by
      dsimp only [W]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [GoldbachDyadicBridge.primeLog]
    rw [hsplit]
    calc (∑ p ∈ W, Real.log (p : ℝ)) ≤ ∑ p ∈ W, Real.log (B : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpm := Finset.mem_filter.mp hp
          have hpB : p ≤ B := (Finset.mem_Ioc.mp hpm.1).2
          have hppos : 0 < (p : ℝ) := by exact_mod_cast hpm.2.pos
          exact Real.log_le_log hppos (by exact_mod_cast hpB)
      _ = (W.card : ℝ) * Real.log (B : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmain : (h : ℝ) / 2 ≤ (W.card : ℝ) * Real.log (B : ℝ) + max C0 0 * Real.sqrt (B : ℝ) := by
    linarith
  have hCsqrt : max C0 0 * Real.sqrt (B : ℝ) ≤ (h : ℝ) / 4 := by
    have hsq : Real.sqrt (B : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (by linarith)
    have hC16 : max C0 0 ≤ x ^ (1 / 6 : ℝ) / 16 := by linarith
    have hmul : max C0 0 * Real.sqrt (B : ℝ) ≤ (x ^ (1 / 6 : ℝ) / 16) * x ^ (1 / 2 : ℝ) :=
      mul_le_mul hC16 hsq (Real.sqrt_nonneg _) (by positivity)
    have h126' : x ^ (1 / 6 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (2 / 3 : ℝ) := by
      rw [mul_comm]; exact h126
    have hexp : (x ^ (1 / 6 : ℝ) / 16) * x ^ (1 / 2 : ℝ) = x ^ (2 / 3 : ℝ) / 16 := by
      rw [div_mul_eq_mul_div, h126']
    linarith
  have hNlog : (h : ℝ) / 4 ≤ (W.card : ℝ) * Real.log (B : ℝ) := by linarith
  have hm64 : 64 ≤ m := by
    have hxm : (64 : ℝ) ≤ (m : ℝ) := hx64
    exact_mod_cast hxm
  have hBpos : 0 < B := by omega
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hlogBle : Real.log (B : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hBpos) (by linarith)
  have hlow4 : 2 * Real.sqrt x * Real.log x ≤ (h : ℝ) / 4 := by
    have ha : 2 * Real.sqrt x * Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) * (x ^ (1 / 6 : ℝ) / 32) := by
      rw [Real.sqrt_eq_rpow]
      have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ))
      linarith
    have hb : 2 * x ^ (1 / 2 : ℝ) * (x ^ (1 / 6 : ℝ) / 32) = x ^ (2 / 3 : ℝ) / 16 := by
      rw [show 2 * x ^ (1 / 2 : ℝ) * (x ^ (1 / 6 : ℝ) / 32) =
        (x ^ (1 / 2 : ℝ) * x ^ (1 / 6 : ℝ)) / 16 by ring, h126]
    linarith
  have hN : 2 * Real.sqrt x ≤ (W.card : ℝ) := by
    have hchain : 2 * Real.sqrt x * Real.log (B : ℝ) ≤ (W.card : ℝ) * Real.log (B : ℝ) := by
      calc 2 * Real.sqrt x * Real.log (B : ℝ) ≤ 2 * Real.sqrt x * Real.log x :=
            mul_le_mul_of_nonneg_left hlogBle (by positivity)
        _ ≤ (h : ℝ) / 4 := hlow4
        _ ≤ (W.card : ℝ) * Real.log (B : ℝ) := hNlog
    by_contra hlt
    have hlt' : (W.card : ℝ) < 2 * Real.sqrt x := by linarith
    have hmul := mul_lt_mul_of_pos_right hlt' hlogB
    linarith
  have hWsub : W ⊆ S m := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hIoc := Finset.mem_Ioc.mp hp'.1
    refine mem_S_of_window hp'.2 ?_ ?_
    · omega
    · have hle : m - 2 * p ≤ 2 * h := by omega
      have h3 : (m - 2 * p) ^ 3 ≤ (2 * h) ^ 3 := pow_le_pow_left₀ (by omega) hle 3
      have h2h : 2 * (h : ℝ) ≤ x ^ (2 / 3 : ℝ) := by linarith
      have hp3 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (h : ℝ)) h2h 3
      have hcast : ((2 * h : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) ^ 2 := by
        have hcast2 : ((2 * h : ℕ) : ℝ) = 2 * (h : ℝ) := by push_cast; ring
        rw [hcast2]
        linarith [hxp3]
      have hcast' : (((2 * h) ^ 3 : ℕ) : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by
        have ha : (((2 * h) ^ 3 : ℕ) : ℝ) = ((2 * h : ℕ) : ℝ) ^ 3 := by push_cast; ring
        have hb : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
        rw [ha, hb]
        exact hcast
      have hnat : (2 * h) ^ 3 ≤ m ^ 2 := Nat.cast_le.mp hcast'
      exact h3.trans hnat
  have hcardS : W.card ≤ (S m).card := Finset.card_le_card hWsub
  have h1 : (W.card : ℝ) ≤ ((S m).card : ℝ) := by exact_mod_cast hcardS
  have hfinal : (S m).card ^ 2 > m :=
    nat_sq_gt_of_sqrt m (S m).card x rfl (by linarith) (le_trans hN h1)
  exact hfinal

/-- The good targets form a bounded set. -/
private lemma exists_bound : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (S m).card ^ 2 > m := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp eventually_card_sq_gt
  exact ⟨M, hM⟩

end Conjectures.Cuts.Taskd8aa7de09777743b1021eec1_aux

theorem Conjectures.Cuts.Taskd8aa7de09777743b1021eec1 :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range (x1 + (1 : ℕ)) | Nat.Prime x2 ∧ x2 ≤ x1 - x2 ∧ x2.dist (x1 - x2) ^ (3 : ℕ) ≤ x1 ^ (2 : ℕ)}; ∀ (x2 : ℕ),   (2 : ℕ) ≤ x2 →     ∃ (x4 : ℝ) (x5 : ℝ),       (0 : ℝ) < x4 ∧         x4 < (1 : ℝ) ∧           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               ∀ x7 ⊆ Finset.range x2,                 (2 : ℕ) ≤ x7.card →                   have x10 : Finset (Fin x6 → ℕ) := Fintype.piFinset fun (x10 : Fin x6) => x7;                   have x11 : (Fin x6 → ℕ) → ℕ := fun (x11 : Fin x6 → ℕ) => ∑ x12 : Fin x6, x11 x12 * x2 ^ (↑x12 : ℕ);                   (↑{x12 ∈ x10 |                             have x13 : ℕ := x11 x12;                             Even x13 ∧ (x1 x13).card ^ (2 : ℕ) ≤ x13}.card :                       ℝ) ≤                     x5 * ((1 : ℝ) + (↑x7.card : ℝ) ^ x6) ^ ((1 : ℝ) - x4) := by
  obtain ⟨M, hM⟩ := Conjectures.Cuts.Taskd8aa7de09777743b1021eec1_aux.exists_bound
  intro x1 x2 hx2
  refine ⟨(1 : ℝ) / 2, max (M : ℝ) (1 : ℝ), by norm_num, by norm_num, by positivity, ?_⟩
  intro x6 x7 hx7 hcard
  let dsum : (Fin x6 → ℕ) → ℕ := fun f => ∑ i : Fin x6, f i * x2 ^ (i : ℕ)
  let G : Finset (Fin x6 → ℕ) := {f ∈ Fintype.piFinset fun (_ : Fin x6) => x7 |
      Even (dsum f) ∧ (Conjectures.Cuts.Taskd8aa7de09777743b1021eec1_aux.S (dsum f)).card ^ 2 ≤ dsum f}
  change (↑G.card : ℝ) ≤ max (M : ℝ) 1 * ((1 : ℝ) + (↑x7.card : ℝ) ^ x6) ^ ((1 : ℝ) - 1 / 2)
  have hdig : ∀ f ∈ G, ∀ i, f i < x2 := by
    intro f hf i
    have hmem := (mem_filter.mp hf).1
    have hpi := Fintype.mem_piFinset.mp hmem i
    exact mem_range.mp (hx7 hpi)
  have hinj : Set.InjOn dsum (G : Set _) := by
    intro f hf g hg heq
    exact Conjectures.Cuts.Taskd8aa7de09777743b1021eec1_aux.digitSum_injective
      x2 hx2 x6 f g (hdig f hf) (hdig g hg) heq
  have himg : G.image dsum ⊆ range M := by
    intro n hn
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hn
    have hgood := (mem_filter.mp hf).2
    rw [mem_range]
    by_contra hge
    have hlt := hM _ (Nat.le_of_not_lt hge)
    omega
  have hcardG : G.card ≤ M := by
    calc G.card = (G.image dsum).card := (card_image_of_injOn hinj).symm
      _ ≤ (range M).card := card_le_card himg
      _ = M := card_range M
  have hbase : (1 : ℝ) ≤ 1 + (x7.card : ℝ) ^ x6 := by
    have : (0 : ℝ) ≤ (x7.card : ℝ) ^ x6 := by positivity
    linarith
  have hrpow : (1 : ℝ) ≤ ((1 : ℝ) + (x7.card : ℝ) ^ x6) ^ ((1 : ℝ) - 1 / 2) :=
    Real.one_le_rpow hbase (by norm_num)
  have hG : (G.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcardG
  calc (G.card : ℝ) ≤ (M : ℝ) := hG
    _ ≤ max (M : ℝ) 1 := le_max_left _ _
    _ ≤ max (M : ℝ) 1 * ((1 : ℝ) + (x7.card : ℝ) ^ x6) ^ ((1 : ℝ) - 1 / 2) := by
        have hstep : max (M : ℝ) 1 * 1 ≤
            max (M : ℝ) 1 * ((1 : ℝ) + (x7.card : ℝ) ^ x6) ^ ((1 : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
        linarith
