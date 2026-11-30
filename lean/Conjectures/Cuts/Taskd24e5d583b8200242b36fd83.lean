import Mathlib

/-!
Cut `L-goldbach-cut-d24e5d583b8200242b36fd83` (route `exceptions`): the prime-power and
common-shift divisor budgets, multiplied by `log ^ 5`, are eventually below `x ^ (19 / 20)`.

Method.  Write `t = (x4 : ℝ)` and `y = (x6 : ℝ)`, so `t ≤ y ≤ 2 t` for `x6 ∈ Finset.Icc x4 (2 * x4)`.
For `t` large enough the three pieces of the bracket are bounded as

* `Nat.log 2 (x6 + 4) ≤ 4 log t` (from `2 ^ Nat.log 2 n ≤ n` and `log 2 > 1 / 2`),
* `(x6 + 2) / Nat.nthRoot 11 x4 + 1 ≤ 7 t ^ (10 / 11)` (from `x4 < (nthRoot 11 x4 + 1) ^ 11`,
  which gives `t ^ (1 / 11) / 2 ≤ nthRoot 11 x4` for `t ≥ 2 ^ 11`),
* `2 x1 √y log (2 + y) + 1 ≤ 8 x1 t ^ (1 / 2) log t + 1`.

Hence the left-hand side is at most
`28 t ^ (10 / 11) (log t) ^ 6 + 8 x1 t ^ (1 / 2) (log t) ^ 6 + (log t) ^ 5`,
and each of these three terms is eventually `≤ t ^ (19 / 20) / 4` by
`Real.isLittleO_log_rpow_rpow_atTop` (since `10 / 11 < 19 / 20`, `1 / 2 < 19 / 20` and
`0 < 19 / 20`), which is the only asymptotic input.  The sum is then `≤ (3 / 4) t ^ (19 / 20)`,
strictly below `t ^ (19 / 20)`.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Taskd24e5d583b8200242b36fd83_aux

open Filter Asymptotics

/-- `C * t ^ s * (log t) ^ k ≤ t ^ r / 4` for all large enough `t`, when `s < r`. -/
lemma eventually_rpow_mul_log_rpow (s k : ℝ) {r : ℝ} (hsr : s < r) {C : ℝ} (hC : 0 < C) :
    ∃ N : ℝ, ∀ t : ℝ, N ≤ t → C * t ^ s * Real.log t ^ k ≤ t ^ r / 4 := by
  have hδ : 0 < r - s := by linarith
  have hlo : (fun x : ℝ => Real.log x ^ k) =o[atTop] fun x : ℝ => x ^ (r - s) :=
    isLittleO_log_rpow_rpow_atTop k hδ
  have hb : ∀ᶠ t : ℝ in atTop, ‖Real.log t ^ k‖ ≤ (4 * C)⁻¹ * ‖t ^ (r - s)‖ :=
    hlo.bound (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
  refine ⟨max N 1, fun t ht => ?_⟩
  have htN : N ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : (1 : ℝ) ≤ t := le_trans (le_max_right _ _) ht
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have ht0 : 0 < t := by linarith
  have h1 : Real.log t ^ k ≤ (4 * C)⁻¹ * t ^ (r - s) := by
    have h := hN t htN
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 k),
      Real.norm_of_nonneg (Real.rpow_nonneg ht0.le (r - s))] at h
  have hts : 0 ≤ t ^ s := Real.rpow_nonneg ht0.le s
  calc C * t ^ s * Real.log t ^ k
      ≤ C * t ^ s * ((4 * C)⁻¹ * t ^ (r - s)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hC.le hts)
    _ = t ^ s * t ^ (r - s) / 4 := by field_simp
    _ = t ^ (s + (r - s)) / 4 := by rw [← Real.rpow_add ht0]
    _ = t ^ r / 4 := by ring_nf

/-- `Nat.log 2 n` is at most `2 log n` (real logarithm). -/
lemma nat_log_two_le (n : ℕ) (hn : n ≠ 0) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hpow : (2 : ℕ) ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have hpowR : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have hk0 : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have h1 : (Nat.log 2 n : ℝ) / 2 ≤ (Nat.log 2 n : ℝ) * Real.log 2 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have := mul_le_mul_of_nonneg_left hhalf hk0
    linarith
  linarith

/-- A lower bound for `Nat.nthRoot 11 n` in terms of the real eleventh root. -/
lemma nthRoot_eleven_ge (n : ℕ) (hn : (2 : ℝ) ^ (11 : ℕ) ≤ (n : ℝ)) :
    (n : ℝ) ^ (1 / 11 : ℝ) / 2 ≤ (Nat.nthRoot 11 n : ℝ) := by
  have hlt : n < (Nat.nthRoot 11 n + 1) ^ 11 := Nat.lt_pow_nthRoot_add_one (by norm_num) n
  have hltR : (n : ℝ) < ((Nat.nthRoot 11 n : ℝ) + 1) ^ (11 : ℕ) := by exact_mod_cast hlt
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hr1 : (0 : ℝ) < (Nat.nthRoot 11 n : ℝ) + 1 := by positivity
  have h1 : (n : ℝ) ^ (1 / 11 : ℝ) < (((Nat.nthRoot 11 n : ℝ) + 1) ^ (11 : ℕ)) ^ (1 / 11 : ℝ) :=
    Real.rpow_lt_rpow hn0 hltR (by norm_num)
  have h2 : (((Nat.nthRoot 11 n : ℝ) + 1) ^ (11 : ℕ)) ^ (1 / 11 : ℝ) =
      (Nat.nthRoot 11 n : ℝ) + 1 := by
    rw [← Real.rpow_natCast _ 11, ← Real.rpow_mul hr1.le]
    norm_num [Real.rpow_one]
  rw [h2] at h1
  have h3 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 11 : ℝ) := by
    have hmono := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ)) hn
      (by norm_num : (0 : ℝ) ≤ 1 / 11)
    have heq : ((2 : ℝ) ^ (11 : ℕ)) ^ (1 / 11 : ℝ) = 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) 11, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_one]
    rwa [heq] at hmono
  linarith

end Conjectures.Cuts.Taskd24e5d583b8200242b36fd83_aux

open Conjectures.Cuts.Taskd24e5d583b8200242b36fd83_aux

theorem Conjectures.Cuts.Taskd24e5d583b8200242b36fd83 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℕ), ∀ x4 ≥ x3, ∀ x6 ∈ Finset.Icc x4 ((2 : ℕ) * x4), Real.log ↑x4 ^ (5 : ℕ) * (↑(Nat.log (2 : ℕ) (x6 + (4 : ℕ)) * ((x6 + (2 : ℕ)) / Nat.nthRoot (11 : ℕ) x4 + (1 : ℕ))) + ((2 : ℝ) * x1 * √↑x6 * Real.log ((2 : ℝ) + ↑x6) + (1 : ℝ))) < ↑x4 ^ (19 / 20 : ℝ) := by
  intro x1 hx1
  obtain ⟨N1, hN1⟩ :=
    eventually_rpow_mul_log_rpow (10 / 11) ((6 : ℕ) : ℝ) (r := 19 / 20) (by norm_num)
      (C := 28) (by norm_num)
  obtain ⟨N2, hN2⟩ :=
    eventually_rpow_mul_log_rpow (1 / 2) ((6 : ℕ) : ℝ) (r := 19 / 20) (by norm_num)
      (C := 8 * x1) (by positivity)
  obtain ⟨N3, hN3⟩ :=
    eventually_rpow_mul_log_rpow 0 ((5 : ℕ) : ℝ) (r := 19 / 20) (by norm_num)
      (C := 1) (by norm_num)
  set M : ℝ := max (max N1 N2) (max N3 ((2 : ℝ) ^ (11 : ℕ)))
  refine ⟨⌈M⌉₊, ?_⟩
  intro x4 hx4 x6 hx6
  have hM : M ≤ (x4 : ℝ) := le_trans (Nat.le_ceil M) (by exact_mod_cast hx4)
  have hN1t : N1 ≤ (x4 : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM)
  have hN2t : N2 ≤ (x4 : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM)
  have hN3t : N3 ≤ (x4 : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM)
  have h2p11 : (2 : ℝ) ^ (11 : ℕ) ≤ (x4 : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM)
  have ht4 : (4 : ℝ) ≤ (x4 : ℝ) := by
    have : (2 : ℝ) ^ (11 : ℕ) = 2048 := by norm_num
    linarith
  have ht1 : (1 : ℝ) ≤ (x4 : ℝ) := by linarith
  have ht0 : (0 : ℝ) < (x4 : ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log (x4 : ℝ) := Real.log_nonneg ht1
  obtain ⟨hx6a, hx6b⟩ := Finset.mem_Icc.mp hx6
  have hy1 : (x4 : ℝ) ≤ (x6 : ℝ) := by exact_mod_cast hx6a
  have hy2 : (x6 : ℝ) ≤ 2 * (x4 : ℝ) := by
    have : (x6 : ℝ) ≤ ((2 : ℕ) * x4 : ℕ) := by exact_mod_cast hx6b
    push_cast at this
    linarith
  -- the logarithm of `x6 + 4`
  have hlogy4 : Real.log ((x6 : ℝ) + 4) ≤ Real.log (4 * (x4 : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog4t : Real.log (4 * (x4 : ℝ)) = Real.log 4 + Real.log (x4 : ℝ) :=
    Real.log_mul (by norm_num) ht0.ne'
  have hlog4 : Real.log 4 ≤ Real.log (x4 : ℝ) := Real.log_le_log (by norm_num) ht4
  -- `Nat.log 2 (x6 + 4) ≤ 4 log x4`
  have hk : (Nat.log 2 (x6 + 4) : ℝ) ≤ 4 * Real.log (x4 : ℝ) := by
    have h := nat_log_two_le (x6 + 4) (by omega)
    have hcast : ((x6 + 4 : ℕ) : ℝ) = (x6 : ℝ) + 4 := by push_cast; ring
    rw [hcast] at h
    linarith [hlogy4, hlog4t, hlog4]
  -- `t / t ^ (1 / 11) = t ^ (10 / 11)`
  have hq : (x4 : ℝ) / (x4 : ℝ) ^ (1 / 11 : ℝ) = (x4 : ℝ) ^ (10 / 11 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (x4 : ℝ)]
    rw [← Real.rpow_sub ht0]
    norm_num
  -- lower bound for the eleventh root
  set r : ℕ := Nat.nthRoot 11 x4
  have hr : (x4 : ℝ) ^ (1 / 11 : ℝ) / 2 ≤ (r : ℝ) := nthRoot_eleven_ge x4 h2p11
  have hrpos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr
  have hdiv : (((x6 + 2) / r : ℕ) : ℝ) ≤ 6 * (x4 : ℝ) ^ (10 / 11 : ℝ) := by
    have hcast : ((x6 + 2 : ℕ) : ℝ) ≤ 3 * (x4 : ℝ) := by
      push_cast
      linarith
    have h1 : (((x6 + 2) / r : ℕ) : ℝ) ≤ ((x6 + 2 : ℕ) : ℝ) / (r : ℝ) := Nat.cast_div_le
    have h2 : ((x6 + 2 : ℕ) : ℝ) / (r : ℝ) ≤ 3 * (x4 : ℝ) / (r : ℝ) :=
      div_le_div_of_nonneg_right hcast hrpos.le
    have h3 : 3 * (x4 : ℝ) / (r : ℝ) ≤ 3 * (x4 : ℝ) / ((x4 : ℝ) ^ (1 / 11 : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hr
    have h4 : 3 * (x4 : ℝ) / ((x4 : ℝ) ^ (1 / 11 : ℝ) / 2) =
        6 * ((x4 : ℝ) / (x4 : ℝ) ^ (1 / 11 : ℝ)) := by
      field_simp
      ring
    linarith [h1, h2, h3, h4, hq]
  have hA2 : ((((x6 + 2) / r + 1 : ℕ)) : ℝ) ≤ 7 * (x4 : ℝ) ^ (10 / 11 : ℝ) := by
    push_cast
    have h1 : (1 : ℝ) ≤ (x4 : ℝ) ^ (10 / 11 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
    linarith
  -- the prime-power / common-shift budget
  have hA : ((Nat.log 2 (x6 + 4) * ((x6 + 2) / r + 1) : ℕ) : ℝ) ≤
      28 * (x4 : ℝ) ^ (10 / 11 : ℝ) * Real.log (x4 : ℝ) := by
    have hcast : ((Nat.log 2 (x6 + 4) * ((x6 + 2) / r + 1) : ℕ) : ℝ) =
        (Nat.log 2 (x6 + 4) : ℝ) * ((((x6 + 2) / r + 1 : ℕ)) : ℝ) := by push_cast; ring
    rw [hcast]
    have hmul := mul_le_mul hk hA2 (Nat.cast_nonneg _)
      (by positivity : (0 : ℝ) ≤ 4 * Real.log (x4 : ℝ))
    linarith [hmul]
  -- the weighted second budget
  have hsqrt : Real.sqrt (x6 : ℝ) ≤ 2 * (x4 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq : ((x4 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (x4 : ℝ) := by
      rw [← Real.rpow_natCast ((x4 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ht0.le]
      norm_num [Real.rpow_one]
    have h2 : (2 * (x4 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 4 * (x4 : ℝ) := by
      rw [mul_pow, hsq]
      ring
    linarith
  have hlog2y : Real.log ((2 : ℝ) + (x6 : ℝ)) ≤ 2 * Real.log (x4 : ℝ) := by
    have hle : (2 : ℝ) + (x6 : ℝ) ≤ 4 * (x4 : ℝ) := by linarith
    have h := Real.log_le_log (by linarith) hle
    linarith [hlog4t, hlog4]
  have hB : (2 : ℝ) * x1 * Real.sqrt (x6 : ℝ) * Real.log ((2 : ℝ) + (x6 : ℝ)) + 1 ≤
      8 * x1 * (x4 : ℝ) ^ (1 / 2 : ℝ) * Real.log (x4 : ℝ) + 1 := by
    have h1 : Real.sqrt (x6 : ℝ) * Real.log ((2 : ℝ) + (x6 : ℝ)) ≤
        2 * (x4 : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (x4 : ℝ)) :=
      mul_le_mul hsqrt hlog2y (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + (x6 : ℝ)))
        (by positivity)
    have h2 : (2 : ℝ) * x1 * (Real.sqrt (x6 : ℝ) * Real.log ((2 : ℝ) + (x6 : ℝ))) ≤
        (2 : ℝ) * x1 * (2 * (x4 : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (x4 : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [h2]
  -- assemble
  have htot : Real.log (x4 : ℝ) ^ (5 : ℕ) *
      (((Nat.log 2 (x6 + 4) * ((x6 + 2) / r + 1) : ℕ) : ℝ) +
        ((2 : ℝ) * x1 * Real.sqrt (x6 : ℝ) * Real.log ((2 : ℝ) + (x6 : ℝ)) + 1)) ≤
      Real.log (x4 : ℝ) ^ (5 : ℕ) *
        (28 * (x4 : ℝ) ^ (10 / 11 : ℝ) * Real.log (x4 : ℝ) +
          (8 * x1 * (x4 : ℝ) ^ (1 / 2 : ℝ) * Real.log (x4 : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left (add_le_add hA hB) (pow_nonneg hlog0 5)
  have hexp : Real.log (x4 : ℝ) ^ (5 : ℕ) *
      (28 * (x4 : ℝ) ^ (10 / 11 : ℝ) * Real.log (x4 : ℝ) +
        (8 * x1 * (x4 : ℝ) ^ (1 / 2 : ℝ) * Real.log (x4 : ℝ) + 1)) =
      28 * (x4 : ℝ) ^ (10 / 11 : ℝ) * Real.log (x4 : ℝ) ^ (6 : ℕ) +
        8 * x1 * (x4 : ℝ) ^ (1 / 2 : ℝ) * Real.log (x4 : ℝ) ^ (6 : ℕ) +
        Real.log (x4 : ℝ) ^ (5 : ℕ) := by ring
  have hb1 : 28 * (x4 : ℝ) ^ (10 / 11 : ℝ) * Real.log (x4 : ℝ) ^ (6 : ℕ) ≤
      (x4 : ℝ) ^ (19 / 20 : ℝ) / 4 := by
    have h := hN1 (x4 : ℝ) hN1t
    rwa [Real.rpow_natCast] at h
  have hb2 : 8 * x1 * (x4 : ℝ) ^ (1 / 2 : ℝ) * Real.log (x4 : ℝ) ^ (6 : ℕ) ≤
      (x4 : ℝ) ^ (19 / 20 : ℝ) / 4 := by
    have h := hN2 (x4 : ℝ) hN2t
    rwa [Real.rpow_natCast] at h
  have hb3 : Real.log (x4 : ℝ) ^ (5 : ℕ) ≤ (x4 : ℝ) ^ (19 / 20 : ℝ) / 4 := by
    have h := hN3 (x4 : ℝ) hN3t
    rw [Real.rpow_natCast] at h
    simpa [Real.rpow_zero] using h
  have hpos : (0 : ℝ) < (x4 : ℝ) ^ (19 / 20 : ℝ) := Real.rpow_pos_of_pos ht0 _
  calc Real.log ↑x4 ^ (5 : ℕ) * (↑(Nat.log (2 : ℕ) (x6 + (4 : ℕ)) * ((x6 + (2 : ℕ)) / Nat.nthRoot (11 : ℕ) x4 + (1 : ℕ))) + ((2 : ℝ) * x1 * √↑x6 * Real.log ((2 : ℝ) + ↑x6) + (1 : ℝ)))
      = Real.log (x4 : ℝ) ^ (5 : ℕ) *
          (((Nat.log 2 (x6 + 4) * ((x6 + 2) / r + 1) : ℕ) : ℝ) +
            ((2 : ℝ) * x1 * Real.sqrt (x6 : ℝ) * Real.log ((2 : ℝ) + (x6 : ℝ)) + 1)) := rfl
    _ ≤ Real.log (x4 : ℝ) ^ (5 : ℕ) *
          (28 * (x4 : ℝ) ^ (10 / 11 : ℝ) * Real.log (x4 : ℝ) +
            (8 * x1 * (x4 : ℝ) ^ (1 / 2 : ℝ) * Real.log (x4 : ℝ) + 1)) := htot
    _ = 28 * (x4 : ℝ) ^ (10 / 11 : ℝ) * Real.log (x4 : ℝ) ^ (6 : ℕ) +
          8 * x1 * (x4 : ℝ) ^ (1 / 2 : ℝ) * Real.log (x4 : ℝ) ^ (6 : ℕ) +
          Real.log (x4 : ℝ) ^ (5 : ℕ) := hexp
    _ ≤ (x4 : ℝ) ^ (19 / 20 : ℝ) / 4 + (x4 : ℝ) ^ (19 / 20 : ℝ) / 4 +
          (x4 : ℝ) ^ (19 / 20 : ℝ) / 4 := add_le_add (add_le_add hb1 hb2) hb3
    _ < (x4 : ℝ) ^ (19 / 20 : ℝ) := by linarith
