import Goldbach.DigitsDefs

/-!
# Goldbach.DigitsAssemblyAux

Pure real-analysis helpers for module M8 (`Goldbach.DigitsAssembly`) of Theorem D_g. Nothing here
mentions digit sets; everything is Mathlib only (plus the import of the frozen
`Goldbach.DigitsDefs`, which is not used beyond providing Mathlib).

* `decay_aux`: for `0 < ρ < 1`, `C (k+1)^B ρ^k ≤ ε` for all large `k` (the geometric saving
  `ρ^k` beats the polynomial `(k+1)^B`, which is the `(log N)^B` of `dg_error` after
  `N < g^{k+1}`).
* `big_aux`: `c log N < N^{49/100}` for all large `N` (the logarithm of the prime-power bound
  `2 √N log N` loses against the size `N^{99/100}` of the set).
* `pow_lower`: from `g^{99/100} ≤ g - 1` and `N < g^{k+1}` we get
  `N^{99/100} ≤ (g-1)^k · g^{99/100}` (the size of `A` is at least `(N/g)^{99/100}`).
* `err_rel`: the relative form of the `dg_error` bound,
  `C N^{3/4} (log N)^B M^k ≤ (C g^{3/4} (log g)^B (k+1)^B ρ^k) (g-1)^k`, where `ρ = g^{3/4} M / (g-1)`.
-/

namespace Goldbach.DigitsAssembly

open Finset Filter

/-- For `0 < ρ < 1`: `C ((k+1)^B ρ^k) ≤ ε` eventually in `k`. -/
theorem decay_aux {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (B : ℕ) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, C * (((k : ℝ) + 1) ^ B * ρ ^ k) ≤ ε := by
  have hT0 : Tendsto (fun n : ℕ => (n : ℝ) ^ B * ρ ^ n) atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one B (by rwa [abs_of_pos h0])
  have hT : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ B * ρ ^ (k + 1)) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).2 hT0
  have hT2 := hT.const_mul (C * ρ⁻¹)
  rw [mul_zero] at hT2
  filter_upwards [hT2.eventually (gt_mem_nhds hε)] with k hk
  have hρ : ρ ≠ 0 := h0.ne'
  have heq : C * ρ⁻¹ * (((k + 1 : ℕ) : ℝ) ^ B * ρ ^ (k + 1)) =
      C * (((k : ℝ) + 1) ^ B * ρ ^ k) := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [heq] at hk
  exact hk.le

/-- `c log N < N^{49/100}` for all large `N` (`c ≥ 0`). -/
theorem big_aux {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ N : ℕ in atTop, c * Real.log N < (N : ℝ) ^ (49 / 100 : ℝ) := by
  have hT : Tendsto (fun N : ℕ => (N : ℝ) ^ (39 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually_gt_atTop (10 * c), eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog := Real.log_le_rpow_div hNpos.le (by norm_num : (0 : ℝ) < 1 / 10)
  have h1 : (0 : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have h2 : (N : ℝ) ^ (49 / 100 : ℝ) = (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (39 / 100 : ℝ) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  calc c * Real.log N ≤ c * ((N : ℝ) ^ (1 / 10 : ℝ) / (1 / 10)) :=
        mul_le_mul_of_nonneg_left hlog hc
    _ = 10 * c * (N : ℝ) ^ (1 / 10 : ℝ) := by ring
    _ < (N : ℝ) ^ (39 / 100 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) := mul_lt_mul_of_pos_right hN h1
    _ = (N : ℝ) ^ (49 / 100 : ℝ) := by rw [h2]; ring

/-- From `g^{99/100} ≤ g - 1` and `N < g^{k+1}`: `N^{99/100} ≤ (g-1)^k g^{99/100}`. -/
theorem pow_lower {g N k : ℕ} (hg : 0 < g) (h99 : (g : ℝ) ^ (99 / 100 : ℝ) ≤ (g : ℝ) - 1)
    (hN : N < g ^ (k + 1)) :
    (N : ℝ) ^ (99 / 100 : ℝ) ≤ ((g : ℝ) - 1) ^ k * (g : ℝ) ^ (99 / 100 : ℝ) := by
  have hg0 : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have hNle : (N : ℝ) ≤ (g : ℝ) ^ k * g := by
    have h : (N : ℝ) ≤ ((g ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hN.le
    rw [Nat.cast_pow, pow_succ] at h
    exact h
  have hgk : (0 : ℝ) ≤ (g : ℝ) ^ k := by positivity
  have hγ : (0 : ℝ) ≤ (g : ℝ) ^ (99 / 100 : ℝ) := Real.rpow_nonneg hg0.le _
  calc (N : ℝ) ^ (99 / 100 : ℝ) ≤ ((g : ℝ) ^ k * g) ^ (99 / 100 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hNle (by norm_num)
    _ = ((g : ℝ) ^ k) ^ (99 / 100 : ℝ) * (g : ℝ) ^ (99 / 100 : ℝ) := Real.mul_rpow hgk hg0.le
    _ = ((g : ℝ) ^ (99 / 100 : ℝ)) ^ k * (g : ℝ) ^ (99 / 100 : ℝ) := by
        rw [Real.rpow_pow_comm hg0.le]
    _ ≤ ((g : ℝ) - 1) ^ k * (g : ℝ) ^ (99 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ h99 k) hγ

/-- The relative form of the `dg_error` bound.  With `ρ = g^{3/4} M / (g-1)`, `M ≥ 0`, `g ≥ 2`,
`g^k ≤ N < g^{k+1}`:
`C N^{3/4} (log N)^B M^k ≤ (C g^{3/4} (log g)^B ((k+1)^B ρ^k)) (g-1)^k`. -/
theorem err_rel {g N k B : ℕ} {C M : ℝ} (hg : 2 ≤ g) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hN : N < g ^ (k + 1)) (hN1 : 1 ≤ N) :
    C * (N : ℝ) ^ (3 / 4 : ℝ) * Real.log N ^ B * M ^ k ≤
      (C * (g : ℝ) ^ (3 / 4 : ℝ) * Real.log g ^ B *
        (((k : ℝ) + 1) ^ B * ((((g : ℝ) ^ (3 / 4 : ℝ)) * M / ((g : ℝ) - 1)) ^ k))) *
        ((g : ℝ) - 1) ^ k := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hg1 : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set G : ℝ := (g : ℝ) ^ (3 / 4 : ℝ) with hG
  have hGpos : 0 < G := Real.rpow_pos_of_pos hg0 _
  have hNle : (N : ℝ) ≤ (g : ℝ) ^ (k + 1) := by exact_mod_cast hN.le
  -- `N^{3/4} ≤ G^{k+1}`
  have hN34 : (N : ℝ) ^ (3 / 4 : ℝ) ≤ G ^ (k + 1) := by
    calc (N : ℝ) ^ (3 / 4 : ℝ) ≤ ((g : ℝ) ^ (k + 1)) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow hNpos.le hNle (by norm_num)
      _ = G ^ (k + 1) := by rw [hG, Real.rpow_pow_comm hg0.le]
  -- `log N ≤ (k+1) log g`
  have hlog : Real.log N ≤ ((k : ℝ) + 1) * Real.log g := by
    have h := Real.log_le_log hNpos hNle
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hlog0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hlogB : Real.log N ^ B ≤ (((k : ℝ) + 1) ^ B) * Real.log g ^ B := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog0 hlog B
  -- the key identity `G^{k+1} M^k = G ρ^k (g-1)^k`
  set ρ : ℝ := G * M / ((g : ℝ) - 1) with hρ
  have hGM : (G * M) ^ k = ρ ^ k * ((g : ℝ) - 1) ^ k := by
    rw [← mul_pow, hρ, div_mul_cancel₀ _ hg1.ne']
  have hkey : G ^ (k + 1) * M ^ k = G * (ρ ^ k * ((g : ℝ) - 1) ^ k) := by
    rw [← hGM]
    ring
  have hMk : 0 ≤ M ^ k := pow_nonneg hM k
  have hGk : 0 ≤ G ^ (k + 1) := pow_nonneg hGpos.le _
  calc C * (N : ℝ) ^ (3 / 4 : ℝ) * Real.log N ^ B * M ^ k
      ≤ C * G ^ (k + 1) * ((((k : ℝ) + 1) ^ B) * Real.log g ^ B) * M ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ hMk
        refine mul_le_mul (mul_le_mul_of_nonneg_left hN34 hC) hlogB (by positivity) (by positivity)
    _ = C * (((k : ℝ) + 1) ^ B * Real.log g ^ B) * (G ^ (k + 1) * M ^ k) := by ring
    _ = (C * G * Real.log g ^ B * (((k : ℝ) + 1) ^ B * ρ ^ k)) * ((g : ℝ) - 1) ^ k := by
        rw [hkey]
        ring

end Goldbach.DigitsAssembly
