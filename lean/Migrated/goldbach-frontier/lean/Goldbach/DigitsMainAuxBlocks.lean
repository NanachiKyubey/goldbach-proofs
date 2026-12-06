import Goldbach.DigitsDefs
import Goldbach.ModelMajor
import Goldbach.DigitsMainAuxSplit
import Goldbach.DigitsMainAuxTail

/-!
# Goldbach.DigitsMainAuxBlocks: dyadic blocks and the small moduli (module M7)

Namespace `Goldbach.DigitsMain`.

* `dyadic_sum_le`: summation of a function over a set of moduli `> 2^{i₀}` by dyadic blocks
  `(2^i, 2^{i+1}]`, `i₀ ≤ i < i₀ + n`, by induction on `n` (no logarithms).
* `fiber_le`: on a block, `1/φ(q) ≤ 2 / (2^{3/4})^i` (`totientLowerBound`) and the block is
  contained in the Farey range `Icc 1 2^{i+1}`.
* `block_sum_le`: `dg_large_sieve` with `R = 2^{i+1}`, `j = ⌈log_g 4^{i+1}⌉`, `M = Mbound g`.
* `block_total`: the cost of one block, `(g-1)^k · 10 θ 4^s (i+1) (4^s / 2^{3/4})^i`.
* `low_range_bound`: `dg_pointwise` for the moduli `q ≤ R₀`.
-/

namespace Goldbach

open Finset Filter
open scoped Classical
open Goldbach.Digits

namespace DigitsMain

noncomputable section

/-- Dyadic summation over the moduli `> 2^{i₀}`. -/
theorem dyadic_sum_le (f : ℕ → ℝ) (S : Finset ℕ) (i₀ : ℕ) (B : ℕ → ℝ)
    (hS : ∀ q ∈ S, 2 ^ i₀ < q)
    (hB : ∀ m : ℕ,
      ∑ q ∈ S, (if 2 ^ (i₀ + m) < q ∧ q ≤ 2 ^ (i₀ + m + 1) then f q else 0) ≤ B m)
    (n : ℕ) (hn : ∀ q ∈ S, q ≤ 2 ^ (i₀ + n)) :
    ∑ q ∈ S, f q ≤ ∑ m ∈ range n, B m := by
  have key : ∀ n : ℕ,
      ∑ q ∈ S, (if q ≤ 2 ^ (i₀ + n) then f q else 0) ≤ ∑ m ∈ range n, B m := by
    intro n
    induction n with
    | zero =>
      rw [Finset.sum_range_zero]
      refine le_of_eq (Finset.sum_eq_zero (fun q hq => ?_))
      have h1 := hS q hq
      rw [if_neg (by simpa using h1.not_ge)]
    | succ n ih =>
      show ∑ q ∈ S, (if q ≤ 2 ^ (i₀ + n + 1) then f q else 0) ≤ ∑ m ∈ range (n + 1), B m
      have hmono : 2 ^ (i₀ + n) ≤ 2 ^ (i₀ + n + 1) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
      have hpt : ∀ q : ℕ, (if q ≤ 2 ^ (i₀ + n + 1) then f q else 0) =
          (if q ≤ 2 ^ (i₀ + n) then f q else 0) +
          (if 2 ^ (i₀ + n) < q ∧ q ≤ 2 ^ (i₀ + n + 1) then f q else 0) := by
        intro q
        by_cases h1 : q ≤ 2 ^ (i₀ + n)
        · have h2 : q ≤ 2 ^ (i₀ + n + 1) := le_trans h1 hmono
          have h3 : ¬ (2 ^ (i₀ + n) < q ∧ q ≤ 2 ^ (i₀ + n + 1)) :=
            fun h => absurd h.1 (not_lt.2 h1)
          rw [if_pos h2, if_pos h1, if_neg h3, add_zero]
        · by_cases h4 : q ≤ 2 ^ (i₀ + n + 1)
          · rw [if_pos h4, if_neg h1, if_pos ⟨not_le.1 h1, h4⟩, zero_add]
          · rw [if_neg h4, if_neg h1, if_neg (fun h => h4 h.2), add_zero]
      rw [Finset.sum_congr rfl (fun q _ => hpt q), Finset.sum_add_distrib, Finset.sum_range_succ]
      exact add_le_add ih (hB n)
  calc ∑ q ∈ S, f q = ∑ q ∈ S, (if q ≤ 2 ^ (i₀ + n) then f q else 0) := by
        refine Finset.sum_congr rfl (fun q hq => ?_)
        rw [if_pos (hn q hq)]
    _ ≤ ∑ m ∈ range n, B m := key n

/-- One dyadic block of moduli: `1/φ(q) ≤ 2/(2^{3/4})^i` and the block lies in `Icc 1 2^{i+1}`. -/
theorem fiber_le (hT : TotientLowerBound) (g b k i : ℕ) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, 2 ^ i < q ∧ q ≤ 2 ^ (i + 1)) :
    ∑ q ∈ Q, Tq g b k q / (Nat.totient q : ℝ) ≤
      2 / ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ i * ∑ q ∈ Icc 1 (2 ^ (i + 1)), Tq g b k q := by
  have hr0 : (0 : ℝ) < ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ i := by positivity
  calc ∑ q ∈ Q, Tq g b k q / (Nat.totient q : ℝ)
      ≤ ∑ q ∈ Q, 2 / ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ i * Tq g b k q := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        obtain ⟨h1, h2⟩ := hQ q hq
        have hq1 : 1 ≤ q := by omega
        have hφ := hT q hq1
        have h3 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ i ≤ (q : ℝ) ^ (3 / 4 : ℝ) := by
          rw [Real.rpow_pow_comm (by norm_num)]
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          exact_mod_cast h1.le
        have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.2 hq1
        have h4 : 1 / (Nat.totient q : ℝ) ≤ 2 / ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ i := by
          rw [div_le_div_iff₀ hφpos hr0]
          linarith
        calc Tq g b k q / (Nat.totient q : ℝ) = Tq g b k q * (1 / (Nat.totient q : ℝ)) := by
              rw [mul_one_div]
          _ ≤ Tq g b k q * (2 / ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ i) :=
              mul_le_mul_of_nonneg_left h4 (Tq_nonneg _ _ _ _)
          _ = 2 / ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ i * Tq g b k q := mul_comm _ _
    _ = 2 / ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ i * ∑ q ∈ Q, Tq g b k q := by rw [Finset.mul_sum]
    _ ≤ 2 / ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ i * ∑ q ∈ Icc 1 (2 ^ (i + 1)), Tq g b k q := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨h1, h2⟩ := hQ q hq
          exact Finset.mem_Icc.2 ⟨by omega, h2⟩
        · intro q _ _
          exact Tq_nonneg _ _ _ _

/-- The large sieve on the Farey range `Icc 1 2^{i+1}`. -/
theorem block_sum_le (hls : dg_large_sieve) (hl : dg_local_l1) {g b k i : ℕ} (hg : 3 ≤ g)
    (hb : b < g) (hj : Nat.clog g (4 ^ (i + 1)) ≤ k) :
    ∑ q ∈ Icc 1 (2 ^ (i + 1)), Tq g b k q ≤
      (3 + 2 * (((i : ℝ) + 1) * Real.log 2)) * ((g : ℝ) - 1) ^ k *
        ((g : ℝ) * Mbound g / ((g : ℝ) - 1)) ^ Nat.clog g (4 ^ (i + 1)) := by
  set j := Nat.clog g (4 ^ (i + 1)) with hjdef
  have hg1 : 1 < g := by omega
  have hR : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
  have hRj : (2 ^ (i + 1)) ^ 2 ≤ g ^ j := by
    have : (2 ^ (i + 1)) ^ 2 = 4 ^ (i + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [this]
    exact Nat.le_pow_clog hg1 _
  have h := hls g b k j (2 ^ (i + 1)) (Mbound g) (by omega) hb hj hR hRj
    (fun t h0 h1 => hl g b hg hb t h0 h1)
  have h' : ∑ q ∈ Icc 1 (2 ^ (i + 1)), Tq g b k q ≤
      (3 + 2 * Real.log (((2 ^ (i + 1) : ℕ) : ℝ))) * ((g : ℝ) - 1) ^ (k - j) * (g : ℝ) ^ j *
        Mbound g ^ j := h
  have hlog : Real.log (((2 ^ (i + 1) : ℕ) : ℝ)) = ((i : ℝ) + 1) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hgm : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  have e : ((g : ℝ) - 1) ^ (k - j) * (g : ℝ) ^ j * Mbound g ^ j =
      ((g : ℝ) - 1) ^ k * ((g : ℝ) * Mbound g / ((g : ℝ) - 1)) ^ j := by
    have hk : ((g : ℝ) - 1) ^ k = ((g : ℝ) - 1) ^ (k - j) * ((g : ℝ) - 1) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [hk, div_pow, mul_pow]
    have : ((g : ℝ) - 1) ^ j ≠ 0 := pow_ne_zero _ hgm.ne'
    field_simp
  rw [hlog] at h'
  calc ∑ q ∈ Icc 1 (2 ^ (i + 1)), Tq g b k q
      ≤ (3 + 2 * (((i : ℝ) + 1) * Real.log 2)) * ((g : ℝ) - 1) ^ (k - j) * (g : ℝ) ^ j *
          Mbound g ^ j := h'
    _ = (3 + 2 * (((i : ℝ) + 1) * Real.log 2)) *
          (((g : ℝ) - 1) ^ (k - j) * (g : ℝ) ^ j * Mbound g ^ j) := by ring
    _ = (3 + 2 * (((i : ℝ) + 1) * Real.log 2)) * ((g : ℝ) - 1) ^ k *
          ((g : ℝ) * Mbound g / ((g : ℝ) - 1)) ^ j := by rw [e]; ring

/-- The cost of one dyadic block of moduli. -/
theorem block_total (hls : dg_large_sieve) (hl : dg_local_l1) (hT : TotientLowerBound)
    {g b k i : ℕ} (hg : 3 ≤ g) (hb : b < g) (hj : Nat.clog g (4 ^ (i + 1)) ≤ k)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 2 ^ i < q ∧ q ≤ 2 ^ (i + 1)) {θ s : ℝ}
    (hθ : θ = (g : ℝ) * Mbound g / ((g : ℝ) - 1)) (hs : (g : ℝ) ^ s = θ) (hs0 : 0 ≤ s) :
    ∑ q ∈ Q, Tq g b k q / (Nat.totient q : ℝ) ≤
      ((g : ℝ) - 1) ^ k *
        (10 * θ * (4 : ℝ) ^ s * ((i : ℝ) + 1) * ((4 : ℝ) ^ s / (2 : ℝ) ^ (3 / 4 : ℝ)) ^ i) := by
  have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast hg
  have hgm : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  have hM : 4 ≤ Mbound g := by
    unfold Mbound
    have : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by linarith)
    linarith
  have hθ0 : 0 < θ := by
    rw [hθ]
    have : 0 < (g : ℝ) * Mbound g := by positivity
    exact div_pos this hgm
  have h1 := fiber_le hT g b k i Q hQ
  have h2 := block_sum_le hls hl hg hb hj
  have h3 := theta_pow_le (g := g) (by omega) hθ0 hs0 hs i
  rw [← hθ] at h2
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hc : 3 + 2 * (((i : ℝ) + 1) * Real.log 2) ≤ 5 * ((i : ℝ) + 1) := by
    have hl0 : 0 ≤ ((i : ℝ) + 1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlog2 hl0]
  set r : ℝ := (2 : ℝ) ^ (3 / 4 : ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hri : 0 < r ^ i := by positivity
  have hw0 : 0 < (4 : ℝ) ^ s := by positivity
  have hk0 : 0 < ((g : ℝ) - 1) ^ k := by positivity
  have hS3 : 0 ≤ (3 + 2 * (((i : ℝ) + 1) * Real.log 2)) := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  calc ∑ q ∈ Q, Tq g b k q / (Nat.totient q : ℝ)
      ≤ 2 / r ^ i * ∑ q ∈ Icc 1 (2 ^ (i + 1)), Tq g b k q := h1
    _ ≤ 2 / r ^ i * ((3 + 2 * (((i : ℝ) + 1) * Real.log 2)) * ((g : ℝ) - 1) ^ k *
          θ ^ Nat.clog g (4 ^ (i + 1))) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 2 / r ^ i * ((5 * ((i : ℝ) + 1)) * ((g : ℝ) - 1) ^ k *
          (θ * ((4 : ℝ) ^ s) ^ (i + 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hA : (3 + 2 * (((i : ℝ) + 1) * Real.log 2)) * ((g : ℝ) - 1) ^ k ≤
            (5 * ((i : ℝ) + 1)) * ((g : ℝ) - 1) ^ k :=
          mul_le_mul_of_nonneg_right hc hk0.le
        have hB : θ ^ Nat.clog g (4 ^ (i + 1)) ≤ θ * ((4 : ℝ) ^ s) ^ (i + 1) := h3
        exact mul_le_mul hA hB (by positivity) (by positivity)
    _ = ((g : ℝ) - 1) ^ k *
          (10 * θ * (4 : ℝ) ^ s * ((i : ℝ) + 1) * ((4 : ℝ) ^ s / r) ^ i) := by
        rw [div_pow]
        field_simp
        ring

/-- The moduli `q ≤ R₀`: `dg_pointwise` gives `Tq/φ ≤ (g-1)^k (7/10)^{⌊k/(⌊log_g R₀⌋+2)⌋}`. -/
theorem low_range_bound (hp : dg_pointwise) {g b k Q0 R₀ : ℕ} (hg : 43 ≤ g) (hb : b < g) :
    ∑ q ∈ (badModuli g Q0).filter (fun q => q ≤ R₀), Tq g b k q / (Nat.totient q : ℝ) ≤
      (R₀ : ℝ) * (((g : ℝ) - 1) ^ k * (7 / 10 : ℝ) ^ (k / (Nat.log g R₀ + 2))) := by
  set Y : ℝ := ((g : ℝ) - 1) ^ k * (7 / 10 : ℝ) ^ (k / (Nat.log g R₀ + 2)) with hY
  have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
    linarith
  have hY0 : 0 ≤ Y := by positivity
  have hterm : ∀ q ∈ (badModuli g Q0).filter (fun q => q ≤ R₀),
      Tq g b k q / (Nat.totient q : ℝ) ≤ Y := by
    intro q hq
    rw [Finset.mem_filter, badModuli, Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨⟨hq1, hq2⟩, hsq, hdvd⟩, hqR⟩ := hq
    have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.2 hq1
    rw [div_le_iff₀ hφ]
    have hcard : (((range q).filter (fun h => Nat.Coprime h q)).card : ℝ) =
        (Nat.totient q : ℝ) := by
      rw [Nat.totient_eq_card_coprime]
      congr 2
      ext h
      simp [Nat.coprime_comm]
    have hbound : ∀ h ∈ (range q).filter (fun h => Nat.Coprime h q),
        ‖digitSum g b k ((h : ℝ) / q)‖ ≤ Y := by
      intro h hh
      have hcop := (Finset.mem_filter.1 hh).2
      refine (hp g b k q h hg hb hsq hdvd hcop).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
      apply Nat.div_le_div_left _ (by omega)
      have := Nat.log_mono_right (b := g) hqR
      omega
    calc Tq g b k q ≤ ((range q).filter (fun h => Nat.Coprime h q)).card • Y :=
          Finset.sum_le_card_nsmul _ _ _ hbound
      _ = Y * (Nat.totient q : ℝ) := by rw [nsmul_eq_mul, hcard, mul_comm]
  have hcard : (((badModuli g Q0).filter (fun q => q ≤ R₀)).card : ℝ) ≤ (R₀ : ℝ) := by
    have h1 : ((badModuli g Q0).filter (fun q => q ≤ R₀)) ⊆ Icc 1 R₀ := by
      intro q hq
      rw [Finset.mem_filter, badModuli, Finset.mem_filter, Finset.mem_Icc] at hq
      exact Finset.mem_Icc.2 ⟨hq.1.1.1, hq.2⟩
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc] at h2
    exact_mod_cast (by omega : _ ≤ R₀)
  calc ∑ q ∈ (badModuli g Q0).filter (fun q => q ≤ R₀), Tq g b k q / (Nat.totient q : ℝ)
      ≤ ((badModuli g Q0).filter (fun q => q ≤ R₀)).card • Y :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = (((badModuli g Q0).filter (fun q => q ≤ R₀)).card : ℝ) * Y := by rw [nsmul_eq_mul]
    _ ≤ (R₀ : ℝ) * Y := mul_le_mul_of_nonneg_right hcard hY0

end

end DigitsMain

end Goldbach
