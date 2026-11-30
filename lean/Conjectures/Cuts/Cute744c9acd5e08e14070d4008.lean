import Mathlib
import Conjectures.Cuts.Cuta039a9d54df9c2b52696b8ff
import Conjectures.Cuts.Task6e09701433da33e11e22a7e1
import Conjectures.Cuts.Taskd839aaae20bfc2f1e7917bc3
import Conjectures.Cuts.Cutdb6fa8420db887450f80ce84
import Conjectures.Cuts.Taskded946405bdec83cbfcbb288
import Conjectures.Cuts.Cut44a74217475296db1f9b7946
import Conjectures.Cuts.Taskb2a022dd5198560ba6cb4be9
import Conjectures.Goldbach.RhSchoenfeldPsi

/-!
Cut for L-goldbach-cut-6ceeae9c4cdc2d772ab2396b (parent: L-goldbach-linnik-twelve-weighted-lower-grh).
Follows the reduction roadmap in GitHub Discussion 6389 by XueRongHua123:
1. Composes the already-verified chain Cuta039 -> Cutdb6f -> Cut44a7 with
   Task6e09, Taskd839, Taskded9, Taskb2a0.
2. Closes the initial-segment discrepancy leaf H unconditionally under Dirichlet GRH
   using Conjectures.Goldbach.RhSchoenfeldPsi and DirichletCharacter.LFunction_modOne_eq.
3. Splits the sole remaining centered quadratic correlation leaf I along the
   exact L = 139 / 140 boundary separating the 69 finite certificate slabs
   (L in [71, 139]) from the Collatz-Wielandt asymptotic tail (L >= 140).
-/

-- child 1 zh: 在狄利克雷 GRH 下，对满足指数上限 L <= 139 的高区偶数（69 个有限证书分块），选取允许次数使中心化二次相关项严格大于 -19N/100。
-- child 1 en: Under Dirichlet GRH, for every high-range even target with L <= 139 (the finite certificate slabs), choose a permitted degree whose centered quadratic correlation exceeds -19N/100.
-- child 2 zh: 在狄利克雷 GRH 下，对满足指数上限 L >= 140 的高区偶数（Collatz-Wielandt 渐近尾段），选取允许次数使中心化二次相关项严格大于 -19N/100。
-- child 2 en: Under Dirichlet GRH, for every high-range even target with L >= 140 (the Collatz-Wielandt asymptotic tail), choose a permitted degree whose centered quadratic correlation exceeds -19N/100.

theorem Conjectures.Cuts.Cute744c9acd5e08e14070d4008
    (hSlab : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
    let L := Nat.log 2 (101 * N / 800)
    L ≤ 139 →
    let wf := fun m : ℕ => if m = 1 ∨ m = L then (1 / 3 : ℝ)
      else if m = 2 ∨ m + 1 = L then 2 / 3 else 1
    let w := fun n : ℕ => Real.sin (Real.pi * n / N) ^ 2
    let E := fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
    let S := fun (u : ℕ → ℝ) (t : ℝ) => ∑ n ∈ Finset.Icc 1 N, ((u n * w n : ℝ) : ℂ) * E (n * t)
    let G := fun t : ℝ => ∑ m : Fin L, ((wf (m.val + 1) / ↑(L - 2) : ℝ) : ℂ) * E (((2 : ℕ) ^ (m.val + 1) : ℕ) * t)
    let K := fun (d : ℕ) (t : ℝ) => E (-(N * t)) * (G t ^ (12 - d) * ((G t - 1 / 5) / (4 / 5)) ^ d)
    let A := S (fun n => ArithmeticFunction.vonMangoldt n)
    let B := S (fun _ => 1)
    ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ -(19 * (N : ℝ)) / 100 < ∫ t : ℝ in 0..1, ((A t - B t) ^ 2 * K d t).re)
    (hTail : (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
    let L := Nat.log 2 (101 * N / 800)
    140 ≤ L →
    let wf := fun m : ℕ => if m = 1 ∨ m = L then (1 / 3 : ℝ)
      else if m = 2 ∨ m + 1 = L then 2 / 3 else 1
    let w := fun n : ℕ => Real.sin (Real.pi * n / N) ^ 2
    let E := fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
    let S := fun (u : ℕ → ℝ) (t : ℝ) => ∑ n ∈ Finset.Icc 1 N, ((u n * w n : ℝ) : ℂ) * E (n * t)
    let G := fun t : ℝ => ∑ m : Fin L, ((wf (m.val + 1) / ↑(L - 2) : ℝ) : ℂ) * E (((2 : ℕ) ^ (m.val + 1) : ℕ) * t)
    let K := fun (d : ℕ) (t : ℝ) => E (-(N * t)) * (G t ^ (12 - d) * ((G t - 1 / 5) / (4 / 5)) ^ d)
    let A := S (fun n => ArithmeticFunction.vonMangoldt n)
    let B := S (fun _ => 1)
    ∃ d : ℕ, 7 ≤ d ∧ d ≤ 10 ∧ -(19 * (N : ℝ)) / 100 < ∫ t : ℝ in 0..1, ((A t - B t) ^ 2 * K d t).re) :
    ((∀ (x1 : ℕ) [x2 : NeZero x1] (x3 : DirichletCharacter ℂ x1) (x4 : ℂ), (1 / 2 : ℝ) < x4.re → x3 ≠ (1 : DirichletCharacter ℂ x1) ∨ x4 ≠ (1 : ℂ) → DirichletCharacter.LFunction x3 x4 ≠ (0 : ℂ)) →   ∀ (x2 : ℕ),     ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x2 →       Even x2 →         ∃ (x5 : ℕ),           (7 : ℕ) ≤ x5 ∧             x5 ≤ (10 : ℕ) ∧               have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x2 / (800 : ℕ));               have x7 : ℝ := ↑(x6 - (2 : ℕ));               have x8 : ℕ → ℝ := fun (x8 : ℕ) => if x8 = (1 : ℕ) ∨ x8 = x6 then (1 / 3 : ℝ) else if x8 = (2 : ℕ) ∨ x8 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);               have x9 : ℕ → ℝ := fun (x9 : ℕ) => ArithmeticFunction.vonMangoldt x9;               have x10 : ℕ → ℝ := fun (x10 : ℕ) => Real.sin (Real.pi * ↑x10 / ↑x2) ^ (2 : ℕ);               have x11 : ℕ → ℝ := fun (x11 : ℕ) => ∑ x12 ∈ Finset.Ico (1 : ℕ) x11, x9 x12 * x9 (x11 - x12) * x10 x12 * x10 (x11 - x12);               have x12 : ℕ → ℝ := fun (x12 : ℕ) => ↑(x5.choose x12) * (-1 / 5 : ℝ) ^ x12 / (4 / 5 : ℝ) ^ x5;               have x13 : ℝ := ∑ x13 ∈ Finset.range (x5 + (1 : ℕ)), x12 x13 * ∑ x14 : Fin ((12 : ℕ) - x13) → Fin x6, (∏ x15 : Fin ((12 : ℕ) - x13), x8 (↑(x14 x15) + (1 : ℕ)) / x7) * if ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ)) < x2 then x11 (x2 - ∑ x15 : Fin ((12 : ℕ) - x13), (2 : ℕ) ^ (↑(x14 x15) + (1 : ℕ))) else (0 : ℝ);               ↑x2 / (500 : ℝ) < x13) := by
  have initial_discrepancy_of_grh :
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      ∀ N : ℕ, (2 ^ 13 - 2) * 2 ^ 61 + 4 * 10 ^ 18 < N → Even N →
      ∀ m : ℕ, m ≤ N →
      |(∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n) - (m : ℝ)| ≤ (N : ℝ) / 100000 := by
    intro hGRH N hN _ m hm
    have hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
      intro s hs hne
      have h1 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s ≠ 0 :=
        hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hne)
      rwa [DirichletCharacter.LFunction_modOne_eq] at h1
    have hN_big : (10 ^ 22 : ℝ) ≤ (N : ℝ) := by
      have hNat : 10 ^ 22 ≤ N := by omega
      exact_mod_cast hNat
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    by_cases hm73 : m ≤ 73
    · have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
      have hsum_le : (∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n) ≤ 5329 := by
        have hterm : ∀ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n ≤ (73 : ℝ) := by
          intro n hn
          have hn_le : (n : ℝ) ≤ 73 := by
            have : n ≤ 73 := le_trans (Finset.mem_Icc.mp hn).2 hm73
            exact_mod_cast this
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have : 0 < n := (Finset.mem_Icc.mp hn).1
            exact_mod_cast this
          calc ArithmeticFunction.vonMangoldt n
              ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
            _ ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
            _ ≤ 73 := by linarith
        calc ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n
            ≤ ∑ _n ∈ Finset.Icc 1 m, (73 : ℝ) := Finset.sum_le_sum hterm
          _ = ((Finset.Icc 1 m).card : ℝ) * 73 := by simp
          _ ≤ 73 * 73 := by
              have hcard : (Finset.Icc 1 m).card ≤ 73 := by simp; omega
              have hcardR : ((Finset.Icc 1 m).card : ℝ) ≤ 73 := by exact_mod_cast hcard
              linarith
          _ = 5329 := by norm_num
      have hmR : (m : ℝ) ≤ 73 := by exact_mod_cast hm73
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [abs_le]
      constructor <;> linarith
    · have hm74 : 74 ≤ m := by omega
      have hmR_ge : (73.2 : ℝ) ≤ (m : ℝ) := by
        have : (74 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm74
        linarith
      have hpsi := Conjectures.Goldbach.RhSchoenfeldPsi hRH (m : ℝ) hmR_ge
      rw [Nat.floor_natCast] at hpsi
      have hm_le_N : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm
      have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by linarith
      have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge_one
      have hlog_le : Real.log (m : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hm_le_N
      have hsqrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hm_le_N
      have hnum_le : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 ≤
          Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have hsq : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
          nlinarith [hlog_nonneg, hlog_le]
        exact mul_le_mul hsqrt_le hsq (sq_nonneg _) (Real.sqrt_nonneg _)
      have hpi : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
      have hdiv_le : Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi) ≤
          Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        calc Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (8 * Real.pi)
            ≤ Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / 1 := by
              exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi
          _ = Real.sqrt (m : ℝ) * (Real.log (m : ℝ)) ^ 2 := div_one _
          _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := hnum_le
      let u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (N : ℝ))))
      have hu_pos : 0 < u := by
        dsimp only [u]
        exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)))
      have hu2 : u ^ 2 = Real.sqrt (Real.sqrt (Real.sqrt (N : ℝ))) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      have hu4 : u ^ 4 = Real.sqrt (Real.sqrt (N : ℝ)) := by
        calc u ^ 4 = (u ^ 2) ^ 2 := by ring
          _ = (Real.sqrt (Real.sqrt (Real.sqrt (N : ℝ)))) ^ 2 := by rw [hu2]
          _ = Real.sqrt (Real.sqrt (N : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hu8 : u ^ 8 = Real.sqrt (N : ℝ) := by
        calc u ^ 8 = (u ^ 4) ^ 2 := by ring
          _ = (Real.sqrt (Real.sqrt (N : ℝ))) ^ 2 := by rw [hu4]
          _ = Real.sqrt (N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have hu16 : u ^ 16 = (N : ℝ) := by
        calc u ^ 16 = (u ^ 8) ^ 2 := by ring
          _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [hu8]
          _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
      have hu_ge_20 : (20 : ℝ) ≤ u := by
        by_contra hlt
        push Not at hlt
        have hpow : u ^ 16 < (20 : ℝ) ^ 16 := pow_lt_pow_left₀ hlt hu_pos.le (by norm_num)
        rw [hu16] at hpow
        norm_num at hpow
        omega
      have hlogN : Real.log (N : ℝ) ≤ 16 * u := by
        rw [← hu16, Real.log_pow]
        have hlu : Real.log u ≤ u := le_trans (Real.log_le_sub_one_of_pos hu_pos) (by linarith)
        push_cast
        linarith
      have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
      have hlogN_sq : (Real.log (N : ℝ)) ^ 2 ≤ 256 * u ^ 2 := by
        have : (Real.log (N : ℝ)) ^ 2 ≤ (16 * u) ^ 2 := by nlinarith
        linarith
      have hu6 : (25600000 : ℝ) ≤ u ^ 6 := by
        have h20 : (20 : ℝ) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ (by norm_num) hu_ge_20 6
        norm_num at h20
        linarith
      have hmain : 100000 * (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (N : ℝ) := by
        rw [← hu8]
        have h1 : 100000 * (Real.log (N : ℝ)) ^ 2 ≤ 25600000 * u ^ 2 := by linarith
        have h2 : 25600000 * u ^ 2 ≤ u ^ 6 * u ^ 2 :=
          mul_le_mul_of_nonneg_right hu6 (sq_nonneg u)
        have h3 : u ^ 6 * u ^ 2 = u ^ 8 := by ring
        linarith
      have hfinal : Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) / 100000 := by
        have hmul : 100000 * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤
            Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by
          calc 100000 * (Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2)
              = Real.sqrt (N : ℝ) * (100000 * (Real.log (N : ℝ)) ^ 2) := by ring
            _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
                mul_le_mul_of_nonneg_left hmain (Real.sqrt_nonneg _)
        rw [Real.mul_self_sqrt hN_pos.le] at hmul
        linarith
      exact hpsi.trans (hdiv_le.trans hfinal)
  apply Conjectures.Cuts.Cuta039a9d54df9c2b52696b8ff
    Conjectures.Cuts.Task6e09701433da33e11e22a7e1
    Conjectures.Cuts.Taskd839aaae20bfc2f1e7917bc3
  apply Conjectures.Cuts.Cutdb6fa8420db887450f80ce84
    Conjectures.Cuts.Taskded946405bdec83cbfcbb288
  apply Conjectures.Cuts.Cut44a74217475296db1f9b7946
    Conjectures.Cuts.Taskb2a022dd5198560ba6cb4be9
    initial_discrepancy_of_grh
  intro hGRH N hN heven
  by_cases hL : Nat.log 2 (101 * N / 800) ≤ 139
  · exact hSlab hGRH N hN heven hL
  · exact hTail hGRH N hN heven (by omega)
