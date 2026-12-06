import GRHCharacterSum
import Goldbach.MajorArcGRHAux
import Goldbach.ExceptionalAuxArith
import Goldbach.SingleNPan

/-!
# Goldbach.SingleNPanGRH: Proposition A under GRH

Hypothesis `DirichletLZerosOnLine` only.  With the integer cutoff `K = ⌊N^{1/2+δ}⌋`
(`panCut δ N`) and the explicit GRH main term

  `M_K(N) = -∑_{d < N, (d, N) = 1} μ(d) log d · (N - d (K+1))₊ / φ(d)`   (`panMain`),

* `propA_decomposition`: there is one constant `C` with
  `|r(N) - (M_K(N) - 𝒯_K(N))| ≤ C N^{1-δ} log³ N` for all `δ ≥ 0`, `N ≥ 2`
  (each of the `≤ N^{1/2-δ}` moduli `d` costs `√N log² N` by `vonMangoldt_progression_bound`;
  nonreduced classes cost `log² N` by `vonMangoldt_noncoprime_le`);
* `propA_goldbach_of_W1`: for `0 < δ ≤ 1/2`, the one-sided bound
  `𝒯_K(N) ≤ M_K(N) - N^{1-δ} log⁴ N` for all large even `N` implies that every large even
  `N` is a sum of two primes;
* `propA_goldbach_of_W1_singular`: the same with the singular-series form
  `𝒯_K(N) ≤ 𝔖(N) N - N^{1-δ} log⁴ N` of (W1), for any function `𝔖` satisfying the one-sided
  main-term comparison `SingularMainApprox 𝔖 δ` (`M_K(N) ≥ 𝔖(N) N - C N^{1-δ} log³ N`).  For the
  true singular series this comparison is the Riesz-mean evaluation of
  `∑ μ(d) log d / φ(d)` under RH; it is not formalized here.
-/

namespace Goldbach.SingleN

open Finset

/-- The GRH main term `M_K(N) = -∑_{d < N, (d, N) = 1} μ(d) log d · (N - d (K+1))₊ / φ(d)`. -/
noncomputable def panMain (K N : ℕ) : ℝ :=
  -∑ d ∈ Icc 1 (N - 1), if N.Coprime d then
      (ArithmeticFunction.moebius d : ℝ) * Real.log d *
        (((N - d * (K + 1) : ℕ) : ℝ) / d.totient)
    else 0

/-- The cutoff `K = ⌊N^{1/2 + δ}⌋`. -/
noncomputable def panCut (δ : ℝ) (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (1 / 2 + δ)⌋₊

/-! ## Elementary bounds -/

theorem one_le_three_sqrt_log_sq (N : ℕ) (hN : 2 ≤ N) :
    1 ≤ 3 * Real.sqrt N * Real.log N ^ 2 := by
  have hl : (0.6931471803 : ℝ) < Real.log N :=
    lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hs : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
  have hl2 : (0.48 : ℝ) ≤ Real.log N ^ 2 := by nlinarith
  nlinarith

theorem log_two_mul_le (N d y : ℕ) (hN : 2 ≤ N) (hd : 1 ≤ d) (hdN : d ≤ N) (hy : 1 ≤ y)
    (hyN : y ≤ N) : Real.log (2 * d * y) ≤ 3 * Real.log N := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hyr : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hdNr : (d : ℝ) ≤ N := by exact_mod_cast hdN
  have hyNr : (y : ℝ) ≤ N := by exact_mod_cast hyN
  have hprod : (2 : ℝ) * d * y ≤ (N : ℝ) ^ 3 := by
    have h1 : (2 : ℝ) * d * y ≤ 2 * N * N := by
      have := mul_le_mul hdNr hyNr (by linarith) (by linarith)
      nlinarith
    have h2 : (N : ℝ) * N * 2 ≤ N * N * N := mul_le_mul_of_nonneg_left hNr (by positivity)
    have h3 : (N : ℝ) ^ 3 = N * N * N := by ring
    nlinarith
  calc Real.log (2 * d * y) ≤ Real.log ((N : ℝ) ^ 3) :=
        Real.log_le_log (by positivity) hprod
    _ = 3 * Real.log N := by rw [Real.log_pow]; norm_num

/-! ## One progression -/

/-- Under GRH, the prime sum over `n ≡ N (mod d)`, `n ≤ y`, has main term `y/φ(d)` in a
reduced class and `0` otherwise, with error `C √N log² N`, uniformly in `d, y ≤ N`. -/
theorem progression_estimate (hGRH : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d y : ℕ), 2 ≤ N → 1 ≤ d → d ≤ N → y ≤ N →
      |∑ n ∈ (Icc 1 y).filter (fun n => n ≡ N [MOD d]), ArithmeticFunction.vonMangoldt n -
        (if N.Coprime d then (y : ℝ) / d.totient else 0)| ≤
        C * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨K, hK, hprog⟩ := GoldbachBridge.GRHTransfer.vonMangoldt_progression_bound hGRH
  refine ⟨9 * K + 3, by positivity, ?_⟩
  intro N d y hN hd hdN hyN
  have : NeZero d := ⟨by omega⟩
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hsq : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hbase := one_le_three_sqrt_log_sq N hN
  have hsl : 0 ≤ Real.sqrt N * Real.log N ^ 2 := by positivity
  by_cases hcop : N.Coprime d
  · rw [if_pos hcop]
    by_cases hy : 2 ≤ y
    · have h := hprog d N hcop (y : ℝ) (by exact_mod_cast hy)
      rw [Nat.floor_natCast] at h
      have hsy : Real.sqrt y ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hyN)
      have hl := log_two_mul_le N d y hN hd hdN (by omega) hyN
      have hl0 : 0 ≤ Real.log (2 * d * y) := by
        apply Real.log_nonneg
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
        nlinarith
      have hl2 : Real.log (2 * d * y) ^ 2 ≤ 9 * Real.log N ^ 2 := by nlinarith
      calc _ ≤ K * Real.sqrt y * Real.log (2 * d * y) ^ 2 := h
        _ ≤ K * Real.sqrt N * (9 * Real.log N ^ 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsy hK.le) hl2 (sq_nonneg _)
          positivity
        _ ≤ (9 * K + 3) * Real.sqrt N * Real.log N ^ 2 := by nlinarith
    · have hsum : ∑ n ∈ (Icc 1 y).filter (fun n => n ≡ N [MOD d]),
          ArithmeticFunction.vonMangoldt n = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        have : n = 1 := by omega
        rw [this, ArithmeticFunction.vonMangoldt_apply_one]
      rw [hsum, zero_sub, abs_neg]
      have hφ : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hy1 : (y : ℝ) ≤ 1 := by exact_mod_cast (by omega : y ≤ 1)
      rw [abs_of_nonneg (by positivity)]
      calc (y : ℝ) / d.totient ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        _ ≤ 3 * Real.sqrt N * Real.log N ^ 2 := hbase
        _ ≤ (9 * K + 3) * Real.sqrt N * Real.log N ^ 2 := by nlinarith
  · rw [if_neg hcop, sub_zero]
    have hsub : (Icc 1 y).filter (fun n => n ≡ N [MOD d]) ⊆
        (Icc 1 y).filter (fun n => ¬ n.Coprime d) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, fun hc => hcop ?_⟩
      have hg := Nat.ModEq.gcd_eq hn.2
      unfold Nat.Coprime at hc ⊢
      rw [← hg]; exact hc
    have hnonneg : 0 ≤ ∑ n ∈ (Icc 1 y).filter (fun n => n ≡ N [MOD d]),
        ArithmeticFunction.vonMangoldt n :=
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    rw [abs_of_nonneg hnonneg]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun n => ArithmeticFunction.vonMangoldt n) hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have h2 := vonMangoldt_noncoprime_le d y (by omega)
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hld : Real.log d ≤ Real.log N :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hdN)
    have hld0 : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    have hny : (Nat.log 2 y : ℝ) ≤ 2 * Real.log N := by
      rcases Nat.eq_zero_or_pos y with hy0 | hy0
      · rw [hy0, Nat.log_zero_right, Nat.cast_zero]; linarith
      · have h3 := natLog_two_mul_log_two_le y hy0
        have hly : Real.log y ≤ Real.log N :=
          Real.log_le_log (by exact_mod_cast hy0) (by exact_mod_cast hyN)
        have h0 : (0 : ℝ) ≤ Nat.log 2 y := Nat.cast_nonneg _
        nlinarith
    have hs1 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
    calc _ ≤ ∑ n ∈ (Icc 1 y).filter (fun n => ¬ n.Coprime d), ArithmeticFunction.vonMangoldt n := h1
      _ ≤ (Nat.log 2 y : ℝ) * Real.log d := h2
      _ ≤ (2 * Real.log N) * Real.log N := mul_le_mul hny hld hld0 (by linarith)
      _ ≤ 2 * Real.sqrt N * Real.log N ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hs1 (sq_nonneg (Real.log N))]
      _ ≤ (9 * K + 3) * Real.sqrt N * Real.log N ^ 2 := by nlinarith

/-! ## The long sum -/

/-- `|S₁^K(N) - M_K(N)| ≤ C · ⌊(N-1)/(K+1)⌋ · √N · log³ N`, uniformly in `K` and `N ≥ 2`. -/
theorem panS_estimate (hGRH : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K N : ℕ), 2 ≤ N →
      |panS K N - panMain K N| ≤
        C * (((N - 1) / (K + 1) : ℕ) : ℝ) * Real.sqrt N * Real.log N ^ 3 := by
  obtain ⟨C, hC, hest⟩ := progression_estimate hGRH
  refine ⟨C, hC, ?_⟩
  intro K N hN
  set D := (N - 1) / (K + 1) with hD
  set P : ℕ → ℝ := fun d => ∑ n ∈ (Icc 1 (N - d * (K + 1))).filter (fun n => n ≡ N [MOD d]),
    ArithmeticFunction.vonMangoldt n with hP
  set m : ℕ → ℝ := fun d => if N.Coprime d then (((N - d * (K + 1) : ℕ) : ℝ) / d.totient)
    else 0 with hm
  have hdiff : panS K N - panMain K N =
      -∑ d ∈ Icc 1 (N - 1), (ArithmeticFunction.moebius d : ℝ) * Real.log d * (P d - m d) := by
    rw [panS_eq_progression]
    unfold panMain
    rw [neg_sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [hP, hm]
    split_ifs <;> ring
  rw [hdiff, abs_neg]
  set B := Real.log N * (C * Real.sqrt N * Real.log N ^ 2) with hB
  have hterm : ∀ d ∈ Icc 1 (N - 1),
      |(ArithmeticFunction.moebius d : ℝ) * Real.log d * (P d - m d)| ≤ if d ≤ D then B else 0 := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    split_ifs with hdD
    · have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hld : Real.log d ≤ Real.log N :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast (by omega : d ≤ N))
      have hld0 : 0 ≤ Real.log d := Real.log_natCast_nonneg d
      have he := hest N d (N - d * (K + 1)) hN hd'.1 (by omega) (Nat.sub_le _ _)
      rw [abs_mul, abs_mul, abs_of_nonneg hld0]
      have hPm : |P d - m d| ≤ C * Real.sqrt N * Real.log N ^ 2 := he
      calc |(ArithmeticFunction.moebius d : ℝ)| * Real.log d * |P d - m d|
          ≤ 1 * Real.log N * (C * Real.sqrt N * Real.log N ^ 2) := by
            apply mul_le_mul (mul_le_mul hμ hld hld0 zero_le_one) hPm (abs_nonneg _)
            positivity
        _ = B := by rw [hB]; ring
    · have hlarge : N ≤ d * (K + 1) := by
        have : D < d := by omega
        rw [hD, Nat.div_lt_iff_lt_mul (by omega)] at this
        omega
      have hz : N - d * (K + 1) = 0 := by omega
      have hP0 : P d = 0 := by simp only [hP, hz]; simp
      have hm0 : m d = 0 := by simp only [hm, hz]; simp
      rw [hP0, hm0]
      simp
  have hB0 : 0 ≤ B := by rw [hB]; have := Real.log_natCast_nonneg N; positivity
  calc |∑ d ∈ Icc 1 (N - 1), (ArithmeticFunction.moebius d : ℝ) * Real.log d * (P d - m d)|
      ≤ ∑ d ∈ Icc 1 (N - 1), |(ArithmeticFunction.moebius d : ℝ) * Real.log d * (P d - m d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 (N - 1), (if d ≤ D then B else 0) := Finset.sum_le_sum hterm
    _ = (((Icc 1 (N - 1)).filter (fun d => d ≤ D)).card : ℝ) * B := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D : ℝ) * B := by
        apply mul_le_mul_of_nonneg_right _ hB0
        have hsub : (Icc 1 (N - 1)).filter (fun d => d ≤ D) ⊆ Icc 1 D := by
          intro d hd
          simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
          omega
        have hcard : ((Icc 1 (N - 1)).filter (fun d => d ≤ D)).card ≤ D :=
          le_trans (Finset.card_le_card hsub) (by simp)
        exact_mod_cast hcard
    _ = C * (D : ℝ) * Real.sqrt N * Real.log N ^ 3 := by rw [hB]; ring

/-! ## Proposition A -/

/-- `⌊(N - 1)/(K + 1)⌋ · √N ≤ N^{1-δ}` for `K = ⌊N^{1/2+δ}⌋`. -/
theorem panCut_count_le (δ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (((N - 1) / (panCut δ N + 1) : ℕ) : ℝ) * Real.sqrt N ≤ (N : ℝ) ^ (1 - δ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : (N : ℝ) ^ (1 / 2 + δ) < (panCut δ N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hKpos : (0 : ℝ) < (N : ℝ) ^ (1 / 2 + δ) := Real.rpow_pos_of_pos hNr _
  have h1 : (((N - 1) / (panCut δ N + 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((panCut δ N : ℝ) + 1) := by
    have e1 : (((N - 1) / (panCut δ N + 1) : ℕ) : ℝ) ≤
        ((N - 1 : ℕ) : ℝ) / ((panCut δ N + 1 : ℕ) : ℝ) := Nat.cast_div_le
    have e2 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have e3 : ((panCut δ N + 1 : ℕ) : ℝ) = (panCut δ N : ℝ) + 1 := by push_cast; ring
    rw [e3] at e1
    exact e1.trans (div_le_div_of_nonneg_right e2 (by positivity))
  have h2 : (N : ℝ) / ((panCut δ N : ℝ) + 1) ≤ (N : ℝ) ^ (1 / 2 - δ) := by
    calc (N : ℝ) / ((panCut δ N : ℝ) + 1) ≤ (N : ℝ) / (N : ℝ) ^ (1 / 2 + δ) :=
          div_le_div_of_nonneg_left hNr.le hKpos hK.le
      _ = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (1 / 2 + δ) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) - (1 / 2 + δ)) := (Real.rpow_sub hNr _ _).symm
      _ = (N : ℝ) ^ (1 / 2 - δ) := by congr 1; ring
  calc (((N - 1) / (panCut δ N + 1) : ℕ) : ℝ) * Real.sqrt N
      ≤ (N : ℝ) ^ (1 / 2 - δ) * Real.sqrt N :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.sqrt_nonneg _)
    _ = (N : ℝ) ^ (1 / 2 - δ) * (N : ℝ) ^ (1 / (2 : ℝ)) := by rw [Real.sqrt_eq_rpow]
    _ = (N : ℝ) ^ ((1 / 2 - δ) + 1 / (2 : ℝ)) := (Real.rpow_add hNr _ _).symm
    _ = (N : ℝ) ^ (1 - δ) := by congr 1; ring

/-- **Proposition A (exact GRH form).** One constant `C` such that for every real `δ` and every
`N ≥ 2`, with `K = ⌊N^{1/2+δ}⌋`:
`|r(N) - (M_K(N) - 𝒯_K(N))| ≤ C N^{1-δ} log³ N`. -/
theorem propA_decomposition (hGRH : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (N : ℕ), 2 ≤ N →
      |rN N - (panMain (panCut δ N) N - panT (panCut δ N) N)| ≤
        C * (N : ℝ) ^ (1 - δ) * Real.log N ^ 3 := by
  obtain ⟨C, hC, hS⟩ := panS_estimate hGRH
  refine ⟨C, hC, fun δ N hN => ?_⟩
  have h := hS (panCut δ N) N hN
  have hcnt := panCut_count_le δ N (by omega)
  rw [rN_eq_panS_sub_panT (panCut δ N) N,
    show panS (panCut δ N) N - panT (panCut δ N) N -
        (panMain (panCut δ N) N - panT (panCut δ N) N) =
      panS (panCut δ N) N - panMain (panCut δ N) N by ring]
  refine h.trans ?_
  have hl3 : 0 ≤ Real.log N ^ 3 := by have := Real.log_natCast_nonneg N; positivity
  calc C * (((N - 1) / (panCut δ N + 1) : ℕ) : ℝ) * Real.sqrt N * Real.log N ^ 3
      = C * ((((N - 1) / (panCut δ N + 1) : ℕ) : ℝ) * Real.sqrt N) * Real.log N ^ 3 := by ring
    _ ≤ C * (N : ℝ) ^ (1 - δ) * Real.log N ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ hl3
        exact mul_le_mul_of_nonneg_left hcnt hC.le

/-- The deduction behind Proposition A: a one-sided bound
`𝒯_K(N) ≤ M_K(N) - N^{1-δ} log⁴ N + C' N^{1-δ} log³ N` for all large even `N` (any fixed `C'`)
forces a prime pair for all large even `N`. -/
theorem propA_core (hGRH : DirichletLZerosOnLine) (δ : ℝ) (hδ : δ ≤ 1 / 2)
    (hW : ∃ (C' : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N → Even N →
      panT (panCut δ N) N ≤ panMain (panCut δ N) N - (N : ℝ) ^ (1 - δ) * Real.log N ^ 4 +
        C' * (N : ℝ) ^ (1 - δ) * Real.log N ^ 3) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  obtain ⟨C, hC, hA⟩ := propA_decomposition hGRH
  obtain ⟨C', N₀, hW⟩ := hW
  refine ⟨max N₀ (⌈Real.exp (C + |C'| + 4)⌉₊ + 2), fun N hN hEven => ?_⟩
  by_contra hno
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : ⌈Real.exp (C + |C'| + 4)⌉₊ + 2 ≤ N := le_trans (le_max_right _ _) hN
  have h2 : 2 ≤ N := by omega
  have hexp : Real.exp (C + |C'| + 4) ≤ N := by
    have e1 := Nat.le_ceil (Real.exp (C + |C'| + 4))
    have e2 : (⌈Real.exp (C + |C'| + 4)⌉₊ : ℝ) ≤ N := by
      exact_mod_cast (by omega : ⌈Real.exp (C + |C'| + 4)⌉₊ ≤ N)
    linarith
  have hL : C + |C'| + 4 ≤ Real.log N := by
    rw [← Real.log_exp (C + |C'| + 4)]
    exact Real.log_le_log (Real.exp_pos _) hexp
  have h1 := hA δ N h2
  have hW' := hW N hN0 hEven
  -- the prime-pair count of a failure is at most `4 √N log² N`
  have hup : rN N ≤ 4 * Real.sqrt N * Real.log N ^ 2 := by
    unfold rN
    apply Exc.pair_sum_le (by omega : 1 ≤ N) (Icc 1 (N - 1)) (fun m => N - m)
    · intro m hm; simp only [Finset.mem_Icc] at hm; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; omega
    · intro m₁ h₁ m₂ h₂ h
      simp only [Finset.coe_Icc, Set.mem_Icc] at h₁ h₂
      have h' : N - m₁ = N - m₂ := h
      omega
    · intro m hm hpq
      simp only [Finset.mem_Icc] at hm
      exact hno ⟨m, N - m, hpq.1, hpq.2, by omega⟩
  have hs1 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N))
  have hAs : Real.sqrt N ≤ (N : ℝ) ^ (1 - δ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
  set L := Real.log N with hLdef
  set A := (N : ℝ) ^ (1 - δ) with hAdef
  set s := Real.sqrt N with hsdef
  have hL4 : 4 ≤ L := by have := abs_nonneg C'; linarith
  have hA0 : 0 ≤ A := le_trans (by linarith) hAs
  have hL3 : 0 ≤ L ^ 3 := by positivity
  have hAL : 0 ≤ A * L ^ 3 := mul_nonneg hA0 hL3
  -- lower bound for `r(N)`
  have hab := (abs_le.mp h1).1
  have hC'abs : C' * A * L ^ 3 ≤ |C'| * A * L ^ 3 := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C') hAL
    linarith [show C' * A * L ^ 3 = C' * (A * L ^ 3) by ring,
      show |C'| * A * L ^ 3 = |C'| * (A * L ^ 3) by ring]
  have hlow : A * L ^ 3 * (L - (C + |C'|)) ≤ rN N := by
    have : A * L ^ 3 * (L - (C + |C'|)) = A * L ^ 4 - C * A * L ^ 3 - |C'| * A * L ^ 3 := by ring
    rw [this]
    linarith
  -- contradiction with the upper bound
  have e1 : s * L ^ 3 * 4 ≤ A * L ^ 3 * (L - (C + |C'|)) := by
    calc s * L ^ 3 * 4 ≤ A * L ^ 3 * 4 := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAs hL3) (by norm_num)
      _ ≤ A * L ^ 3 * (L - (C + |C'|)) := by
          apply mul_le_mul_of_nonneg_left (by linarith) hAL
  have hsL : 0 < s * L ^ 2 := by
    have : (0 : ℝ) < L := by linarith
    positivity
  have e2 : 4 * s * L ^ 2 < s * L ^ 3 * 4 := by
    have : s * L ^ 3 * 4 = 4 * (s * L ^ 2) * L := by ring
    rw [this]
    nlinarith
  linarith

/-- **Proposition A as an implication (explicit GRH main term).** For `δ ≤ 1/2`, if
`𝒯_K(N) ≤ M_K(N) - N^{1-δ} log⁴ N` for all large even `N` (`K = ⌊N^{1/2+δ}⌋`), then every large
even `N` is a sum of two primes. -/
theorem propA_goldbach_of_W1 (hGRH : DirichletLZerosOnLine) (δ : ℝ) (hδ : δ ≤ 1 / 2)
    (hW1 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      panT (panCut δ N) N ≤ panMain (panCut δ N) N - (N : ℝ) ^ (1 - δ) * Real.log N ^ 4) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  obtain ⟨N₀, hW⟩ := hW1
  refine propA_core hGRH δ hδ ⟨0, N₀, fun N hN hE => ?_⟩
  rw [zero_mul, zero_mul, add_zero]
  exact hW N hN hE

/-- The one-sided comparison `M_K(N) ≥ 𝔖(N) N - C N^{1-δ} log³ N` of the GRH main term with a
proposed singular series `𝔖`, for all large even `N`. -/
def SingularMainApprox (S : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∃ (C₁ : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N → Even N →
    S N * N - C₁ * (N : ℝ) ^ (1 - δ) * Real.log N ^ 3 ≤ panMain (panCut δ N) N

/-- **Proposition A, singular-series form.** For `δ ≤ 1/2` and any `𝔖` satisfying the
main-term comparison `SingularMainApprox 𝔖 δ`, the bound (W1)
`𝒯_K(N) ≤ 𝔖(N) N - N^{1-δ} log⁴ N` for all large even `N` implies eventual Goldbach. -/
theorem propA_goldbach_of_W1_singular (hGRH : DirichletLZerosOnLine) (δ : ℝ) (hδ : δ ≤ 1 / 2)
    (S : ℕ → ℝ) (hS : SingularMainApprox S δ)
    (hW1 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      panT (panCut δ N) N ≤ S N * N - (N : ℝ) ^ (1 - δ) * Real.log N ^ 4) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  obtain ⟨C₁, N₀, hS⟩ := hS
  obtain ⟨N₀', hW⟩ := hW1
  refine propA_core hGRH δ hδ ⟨C₁, max N₀ N₀', fun N hN hE => ?_⟩
  have h1 := hS N (le_trans (le_max_left _ _) hN) hE
  have h2 := hW N (le_trans (le_max_right _ _) hN) hE
  linarith

end Goldbach.SingleN
