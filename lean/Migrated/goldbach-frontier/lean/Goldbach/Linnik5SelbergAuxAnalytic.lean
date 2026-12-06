import Goldbach.Linnik5SelbergAuxBasic

/-!
# 5S · bookkeeping for the uniform pair bound (no GRH)

* `jtPairs_mul_log_le`: primes `p ≤ y` count at most `y`; every other counted `p` has
  `p + h > y ≥ z` and weight `Λ(p) = log p ≥ log y`, so `#·log y ≤ y log y + siftedPairs`.
* `params_of`: with `s = N^{1/4-δ}`, `w = N^δ`, `z = ⌊s⌋` and `y = N/w`: `z² ≤ N`, `z ≤ y`,
  `log y = (1-δ) log N`, `log z ≥ (1/4-2δ) log N`, and the error
  `y + K z² √N log² N / log y ≤ c N / log² N` once `log N ≥ 256(1+2K)/(c δ⁴)`, from
  `(sw)⁴ = N` and `w = e^{δ log N} ≥ (δ log N / 4)⁴`.
* `final_bound`: the real inequality giving the constant `8 + ε`.
-/

namespace Goldbach.Linnik5Sel

open Finset Linnik Linnik5
open scoped Classical

noncomputable section

lemma shiftFactor_ge_one (h : ℕ) : 1 ≤ shiftFactor h := by
  unfold shiftFactor
  refine le_trans (le_of_eq prod_const_one.symm) (prod_le_prod (fun _ _ => zero_le_one) ?_)
  intro p hp
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Small primes are counted trivially, the others carry the weight `log p ≥ log y`. -/
lemma jtPairs_mul_log_le (N h z : ℕ) {y : ℝ} (hy : 1 < y) (hzy : (z : ℝ) ≤ y) :
    (jtPairs N h : ℝ) * Real.log y ≤ y * Real.log y + siftedPairs N h z := by
  have hly : 0 < Real.log y := Real.log_pos hy
  unfold jtPairs
  set P := (Icc 1 N).filter (fun p => p.Prime ∧ (p + h).Prime ∧ p + h ≤ N) with hP
  have hsplit := card_filter_add_card_filter_not (s := P) (fun p : ℕ => (p : ℝ) ≤ y)
  have hsmall : ((P.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) ≤ y := by
    have hsub : P.filter (fun p : ℕ => (p : ℝ) ≤ y) ⊆ Icc 1 ⌊y⌋₊ := by
      intro p hp
      obtain ⟨hpP, hpy⟩ := mem_filter.mp hp
      have hp1 : 1 ≤ p := (mem_Icc.mp (mem_filter.mp hpP).1).1
      exact mem_Icc.mpr ⟨hp1, Nat.le_floor hpy⟩
    calc ((P.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) ≤ ((Icc 1 ⌊y⌋₊).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ = (⌊y⌋₊ : ℝ) := by simp
      _ ≤ y := Nat.floor_le (by linarith)
  have hlarge : ((P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) * Real.log y ≤
      siftedPairs N h z := by
    calc ((P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) * Real.log y
        = ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), Real.log y := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), ArithmeticFunction.vonMangoldt p := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hpP, hpy⟩ := mem_filter.mp hp
          have hpr : p.Prime := (mem_filter.mp hpP).2.1
          rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
          exact Real.log_le_log (by linarith) (le_of_lt (not_le.mp hpy))
      _ ≤ siftedPairs N h z := by
          unfold siftedPairs
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨hpP, hpy⟩ := mem_filter.mp hp
            obtain ⟨hpI, _, hph, hphN⟩ := mem_filter.mp hpP
            have hp1 := (mem_Icc.mp hpI).1
            have hzp : (z : ℝ) < p := lt_of_le_of_lt hzy (not_le.mp hpy)
            have hzp' : z < p := by exact_mod_cast hzp
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1, by omega⟩, hph, by omega⟩
          · intro k _ _
            exact ArithmeticFunction.vonMangoldt_nonneg
  have hcard : (P.card : ℝ) = ((P.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) +
      ((P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  rw [hcard, add_mul]
  have := mul_le_mul_of_nonneg_right hsmall hly.le
  linarith

lemma exp_ge_quartic {t : ℝ} (ht : 0 ≤ t) : (t / 4) ^ 4 ≤ Real.exp t := by
  have h1 : t / 4 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
  have h2 : Real.exp t = Real.exp (t / 4) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h2]
  exact pow_le_pow_left₀ (by positivity) h1 4

lemma rpow_split {x δ : ℝ} (hx : 0 < x) : (x ^ (1 / 4 - δ) * x ^ δ) ^ 4 = x := by
  rw [← Real.rpow_add hx, show (1 / 4 - δ + δ : ℝ) = 1 / 4 by ring, ← Real.rpow_natCast,
    ← Real.rpow_mul hx.le]
  norm_num

lemma rpow_ge_quartic {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 ≤ δ) :
    (δ * Real.log x / 4) ^ 4 ≤ x ^ δ := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_def_of_pos hx0]
  have := exp_ge_quartic (t := Real.log x * δ) (mul_nonneg (Real.log_nonneg hx) hδ)
  calc (δ * Real.log x / 4) ^ 4 = (Real.log x * δ / 4) ^ 4 := by ring
    _ ≤ _ := this

/-- The level `z = ⌊s⌋` and the threshold `y = N / w`, with `(s w)⁴ = N`. -/
lemma level_facts {s w : ℝ} {N T₀ : ℕ} (hs2 : 2 ≤ s) (hsT : (T₀ : ℝ) ≤ s)
    (hw1 : 1 ≤ w) (hsw4 : (s * w) ^ 4 = (N : ℝ)) :
    1 ≤ ⌊s⌋₊ ∧ T₀ ≤ ⌊s⌋₊ ∧ ⌊s⌋₊ ^ 2 ≤ N ∧ ((⌊s⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) / w ∧
      1 < (N : ℝ) / w := by
  have hs0 : 0 < s := by linarith
  have hw0 : 0 < w := by linarith
  have hsw1 : 1 ≤ s * w := by nlinarith
  have hz_le : ((⌊s⌋₊ : ℕ) : ℝ) ≤ s := Nat.floor_le hs0.le
  have hz1 : 1 ≤ ⌊s⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hzT : T₀ ≤ ⌊s⌋₊ := Nat.le_floor hsT
  have hz2 : ⌊s⌋₊ ^ 2 ≤ N := by
    have h1 : ((⌊s⌋₊ : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by
      calc ((⌊s⌋₊ : ℕ) : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le 2
        _ ≤ (s * w) ^ 2 := pow_le_pow_left₀ hs0.le (le_mul_of_one_le_right hs0.le hw1) 2
        _ ≤ (s * w) ^ 4 := pow_le_pow_right₀ hsw1 (by norm_num)
        _ = N := hsw4
    exact_mod_cast h1
  have hsy : s ≤ (N : ℝ) / w := by
    rw [le_div_iff₀ hw0]
    calc s * w ≤ (s * w) ^ 4 := le_self_pow₀ hsw1 (by norm_num)
      _ = N := hsw4
  exact ⟨hz1, hzT, hz2, hz_le.trans hsy, by linarith⟩

/-- `log z ≥ (1/4 - 2δ) L` from `z ≥ s/2` and `δ L ≥ 1 > log 2`. -/
lemma log_level {s L δ : ℝ} (hs2 : 2 ≤ s) (hlogs : Real.log s = (1 / 4 - δ) * L)
    (hδL : 1 ≤ δ * L) : (1 / 4 - 2 * δ) * L ≤ Real.log ((⌊s⌋₊ : ℕ) : ℝ) := by
  have hs0 : 0 < s := by linarith
  have hz_gt : s - 1 < ((⌊s⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one s
    linarith
  have hz_half : s / 2 ≤ ((⌊s⌋₊ : ℕ) : ℝ) := by linarith
  have h1 : Real.log (s / 2) ≤ Real.log ((⌊s⌋₊ : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) hz_half
  rw [Real.log_div hs0.ne' (by norm_num), hlogs] at h1
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have e : (1 / 4 - 2 * δ) * L = (1 / 4 - δ) * L - δ * L := by ring
  rw [e]
  linarith

/-- The error budget in terms of `s`, `w` with `(s w)⁴ = x` and `w ≥ (δ L / 4)⁴`. -/
lemma error_budget {x s w L K c δ : ℝ} {z : ℕ} (hx : 0 < x) (hw1 : 1 ≤ w)
    (hsw4 : (s * w) ^ 4 = x) (hL : 1 ≤ L) (hδ1 : δ ≤ 1 / 2) (hK : 0 < K) (hc : 0 < c)
    (hzs : (z : ℝ) ≤ s) (hw_ge : (δ * L / 4) ^ 4 ≤ w)
    (hL2 : 256 * (1 + 2 * K) ≤ L * (c * δ ^ 4)) :
    x / w + K * (z : ℝ) ^ 2 * Real.sqrt x * L ^ 2 / ((1 - δ) * L) ≤ c * x / L ^ 2 := by
  have hw0 : 0 < w := by linarith
  have hL0 : 0 < L := by linarith
  have hsqrt : Real.sqrt x = (s * w) ^ 2 := by
    have hx' : x = ((s * w) ^ 2) ^ 2 := by rw [← hsw4]; ring
    rw [hx']
    exact Real.sqrt_sq (by positivity)
  have hzz : (z : ℝ) ^ 2 * Real.sqrt x ≤ x / w := by
    rw [hsqrt]
    have h1 : (z : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hzs 2
    have h2 : s ^ 2 * (s * w) ^ 2 * w ^ 2 = x := by rw [← hsw4]; ring
    have h3 : s ^ 2 * (s * w) ^ 2 ≤ x / w := by
      rw [le_div_iff₀ hw0]
      have h4 : 0 ≤ s ^ 2 * (s * w) ^ 2 := by positivity
      have h5 : w ≤ w ^ 2 := le_self_pow₀ hw1 (by norm_num)
      calc s ^ 2 * (s * w) ^ 2 * w ≤ s ^ 2 * (s * w) ^ 2 * w ^ 2 :=
            mul_le_mul_of_nonneg_left h5 h4
        _ = x := h2
    calc (z : ℝ) ^ 2 * (s * w) ^ 2 ≤ s ^ 2 * (s * w) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ x / w := h3
  have hy : 0 < (1 - δ) * L := mul_pos (by linarith) hL0
  have herr1 : K * (z : ℝ) ^ 2 * Real.sqrt x * L ^ 2 / ((1 - δ) * L) ≤ 2 * K * L * (x / w) := by
    rw [div_le_iff₀ hy]
    have h1 : K * L ^ 2 * ((z : ℝ) ^ 2 * Real.sqrt x) ≤ K * L ^ 2 * (x / w) :=
      mul_le_mul_of_nonneg_left hzz (by positivity)
    have h2 : 0 ≤ K * L ^ 2 * (x / w) := by positivity
    have h3 : K * L ^ 2 * (x / w) ≤ 2 * K * L * (x / w) * ((1 - δ) * L) := by
      have e : 2 * K * L * (x / w) * ((1 - δ) * L) = K * L ^ 2 * (x / w) * (2 * (1 - δ)) := by
        ring
      rw [e]
      exact le_mul_of_one_le_right h2 (by linarith)
    calc K * (z : ℝ) ^ 2 * Real.sqrt x * L ^ 2 = K * L ^ 2 * ((z : ℝ) ^ 2 * Real.sqrt x) := by
          ring
      _ ≤ K * L ^ 2 * (x / w) := h1
      _ ≤ _ := h3
  have hpoly : (1 + 2 * K * L) * L ^ 2 ≤ c * w := by
    have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
    have h1 : (1 + 2 * K * L) * L ^ 2 ≤ (1 + 2 * K) * L ^ 3 := by
      have e1 : (1 + 2 * K * L) * L ^ 2 = L ^ 2 + 2 * K * L ^ 3 := by ring
      have e2 : (1 + 2 * K) * L ^ 3 = L ^ 3 + 2 * K * L ^ 3 := by ring
      rw [e1, e2]
      linarith
    have h2 : (1 + 2 * K) * L ^ 3 ≤ c * (δ * L / 4) ^ 4 := by
      have hL3 : 0 ≤ L ^ 3 := by positivity
      have h3 := mul_le_mul_of_nonneg_right hL2 hL3
      have h4 : c * (δ * L / 4) ^ 4 = (L * (c * δ ^ 4)) * L ^ 3 / 256 := by ring
      have h5 : (1 + 2 * K) * L ^ 3 * 256 = 256 * (1 + 2 * K) * L ^ 3 := by ring
      rw [h4, le_div_iff₀ (by norm_num), h5]
      exact h3
    calc _ ≤ (1 + 2 * K) * L ^ 3 := h1
      _ ≤ c * (δ * L / 4) ^ 4 := h2
      _ ≤ c * w := mul_le_mul_of_nonneg_left hw_ge hc.le
  have hfinal : x / w + 2 * K * L * (x / w) ≤ c * x / L ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (x / w + 2 * K * L * (x / w)) * L ^ 2 = (x / w) * ((1 + 2 * K * L) * L ^ 2) := by
      ring
    rw [h1]
    calc (x / w) * ((1 + 2 * K * L) * L ^ 2) ≤ (x / w) * (c * w) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = c * x * (w / w) := by ring
      _ = c * x := by rw [div_self hw0.ne', mul_one]
  linarith

/-- The level `z = ⌊N^{1/4-δ}⌋`, the threshold `y = N / N^δ`, and the error budget. -/
lemma params_of {δ K c : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hK : 0 < K) (hc : 0 < c)
    {N T₀ : ℕ} (hN : 2 ≤ N) (hs : max 2 (T₀ : ℝ) ≤ (N : ℝ) ^ (1 / 4 - δ))
    (hL1 : 1 / δ ≤ Real.log N) (hL2 : 256 * (1 + 2 * K) / (c * δ ^ 4) ≤ Real.log N) :
    1 ≤ ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ ∧ T₀ ≤ ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ ∧
    ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ ^ 2 ≤ N ∧
    ((⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) / (N : ℝ) ^ δ ∧
    1 < (N : ℝ) / (N : ℝ) ^ δ ∧
    Real.log ((N : ℝ) / (N : ℝ) ^ δ) = (1 - δ) * Real.log N ∧
    (1 / 4 - 2 * δ) * Real.log N ≤ Real.log (⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ : ℝ) ∧
    (N : ℝ) / (N : ℝ) ^ δ +
        K * ((⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ : ℕ) : ℝ) ^ 2 * Real.sqrt N * Real.log N ^ 2 /
          Real.log ((N : ℝ) / (N : ℝ) ^ δ) ≤ c * N / Real.log N ^ 2 := by
  have hx1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hs2 : 2 ≤ (N : ℝ) ^ (1 / 4 - δ) := (le_max_left _ _).trans hs
  have hsT : (T₀ : ℝ) ≤ (N : ℝ) ^ (1 / 4 - δ) := (le_max_right _ _).trans hs
  have hw1 : 1 ≤ (N : ℝ) ^ δ := Real.one_le_rpow hx1 hδ.le
  have hsw4 := rpow_split (δ := δ) hx0
  have hlogw : Real.log ((N : ℝ) ^ δ) = δ * Real.log N := Real.log_rpow hx0 δ
  have hlogs : Real.log ((N : ℝ) ^ (1 / 4 - δ)) = (1 / 4 - δ) * Real.log N :=
    Real.log_rpow hx0 _
  have hw_ge := rpow_ge_quartic hx1 hδ.le
  have h100 : 100 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hδL : 1 ≤ δ * Real.log N := by
    have := (div_le_iff₀ hδ).mp hL1
    linarith [mul_comm (Real.log N) δ]
  have hL2' : 256 * (1 + 2 * K) ≤ Real.log N * (c * δ ^ 4) :=
    (div_le_iff₀ (by positivity)).mp hL2
  obtain ⟨hz1, hzT, hz2, hzy, hy1⟩ := level_facts hs2 hsT hw1 hsw4
  have hly : Real.log ((N : ℝ) / (N : ℝ) ^ δ) = (1 - δ) * Real.log N := by
    rw [Real.log_div hx0.ne' (by positivity), hlogw]
    ring
  have hlz := log_level hs2 hlogs hδL
  have herr := error_budget (z := ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊) hx0 hw1 hsw4
    (by linarith) (by linarith) hK hc (Nat.floor_le (by positivity)) hw_ge hL2'
  refine ⟨hz1, hzT, hz2, hzy, hy1, hly, hlz, ?_⟩
  rw [hly]
  exact herr

/-- The constant: `J ≤ (4 + ε/2) A N / L²` with `A = 2 C₂ · shiftFactor h`. -/
lemma final_bound {J y ly sp Nr Hm A lz L E δ ε : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (hδε : δ ≤ ε / 1000)
    (hNr : 0 < Nr) (hL : 0 < L) (hA : 132 / 100 ≤ A) (hHm : 0 < Hm)
    (hcount : J * ly ≤ y * ly + sp) (hsp : sp ≤ Nr * (1 / Hm) + E)
    (hmass : (1 - δ) * lz ≤ A * Hm) (hlz : (1 / 4 - 2 * δ) * L ≤ lz) (hly : ly = (1 - δ) * L)
    (herr : y + E / ly ≤ 33 / 100 * ε * Nr / L ^ 2) :
    J ≤ (4 + ε / 2) * A * Nr / L ^ 2 := by
  have hA0 : 0 < A := by linarith
  have hly0 : 0 < ly := by rw [hly]; exact mul_pos (by linarith) hL
  have h1 : J ≤ y + sp / ly := by
    have h0 : J ≤ (y * ly + sp) / ly := (le_div_iff₀ hly0).mpr hcount
    rwa [add_div, mul_div_assoc, div_self hly0.ne', mul_one] at h0
  have h2 : sp / ly ≤ Nr * (1 / Hm) / ly + E / ly := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hsp hly0.le
  have hpure : 1 ≤ (4 + ε / 4) * ((1 - δ) ^ 2 * (1 / 4 - 2 * δ)) := by
    have e1 : (1 - 2 * δ) * (1 / 4 - 2 * δ) ≤ (1 - δ) ^ 2 * (1 / 4 - 2 * δ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have e2 : 1 / 4 - 5 / 2 * δ ≤ (1 - 2 * δ) * (1 / 4 - 2 * δ) := by nlinarith
    have e3 : ε * δ ≤ ε / 100 := by nlinarith
    have e4 : 1 ≤ (4 + ε / 4) * (1 / 4 - 5 / 2 * δ) := by nlinarith
    calc 1 ≤ (4 + ε / 4) * (1 / 4 - 5 / 2 * δ) := e4
      _ ≤ (4 + ε / 4) * ((1 - δ) ^ 2 * (1 / 4 - 2 * δ)) :=
          mul_le_mul_of_nonneg_left (e2.trans e1) (by linarith)
  have hkey : L ^ 2 ≤ (4 + ε / 4) * A * (Hm * ly) := by
    have hlz' : (1 - δ) * ((1 / 4 - 2 * δ) * L) ≤ A * Hm :=
      le_trans (mul_le_mul_of_nonneg_left hlz (by linarith)) hmass
    have h3 : (1 - δ) * ((1 / 4 - 2 * δ) * L) * ly ≤ A * Hm * ly :=
      mul_le_mul_of_nonneg_right hlz' hly0.le
    have h4 : ((1 - δ) ^ 2 * (1 / 4 - 2 * δ)) * L ^ 2 ≤ A * (Hm * ly) := by
      rw [hly] at h3 ⊢
      nlinarith [h3]
    calc L ^ 2 = 1 * L ^ 2 := (one_mul _).symm
      _ ≤ (4 + ε / 4) * ((1 - δ) ^ 2 * (1 / 4 - 2 * δ)) * L ^ 2 :=
          mul_le_mul_of_nonneg_right hpure (sq_nonneg L)
      _ = (4 + ε / 4) * (((1 - δ) ^ 2 * (1 / 4 - 2 * δ)) * L ^ 2) := by ring
      _ ≤ (4 + ε / 4) * (A * (Hm * ly)) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = (4 + ε / 4) * A * (Hm * ly) := by ring
  have h5 : Nr * (1 / Hm) / ly ≤ (4 + ε / 4) * A * Nr / L ^ 2 := by
    rw [div_le_div_iff₀ hly0 (by positivity)]
    have h6 : Nr * (1 / Hm) * L ^ 2 = Nr * L ^ 2 / Hm := by ring
    rw [h6, div_le_iff₀ hHm]
    have h7 := mul_le_mul_of_nonneg_left hkey hNr.le
    nlinarith [h7]
  have h8 : 33 / 100 * ε * Nr / L ^ 2 ≤ ε / 4 * A * Nr / L ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h9 : 33 / 100 * ε ≤ ε / 4 * A := by nlinarith
    exact mul_le_mul_of_nonneg_right h9 hNr.le
  have h10 : (4 + ε / 4) * A * Nr / L ^ 2 + ε / 4 * A * Nr / L ^ 2 =
      (4 + ε / 2) * A * Nr / L ^ 2 := by ring
  linarith

end

end Goldbach.Linnik5Sel
