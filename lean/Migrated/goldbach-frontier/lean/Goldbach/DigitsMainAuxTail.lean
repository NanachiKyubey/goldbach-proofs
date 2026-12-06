import Goldbach.DigitsDefs

/-!
# Goldbach.DigitsMainAuxTail: the geometric tail and the choice of `R₀` (module M7)

Namespace `Goldbach.DigitsMain`.  Pure real analysis; Mathlib and `Goldbach.DigitsDefs` only.

* `exists_exponent`: from `θ² < g^{3/4}` and `θ ≥ 1` an exponent `s = log_g θ` with
  `g^s = θ`, `0 ≤ s`, `2 s < 3/4`.
* `rho_lt_one`: then `4^s < 2^{3/4}`, so `ρ = 4^s / 2^{3/4} < 1`.
* `theta_pow_le`: for `j = ⌈log_g 4^{i+1}⌉`, `θ^j ≤ θ · (4^s)^{i+1}`.
* `tail_small`: the tails of `∑ c (i+1) ρ^i` are small, uniformly in the length of the block.
* `exists_pow_small`: `R · (7/10)^m ≤ ε'` for all large `m`.
-/

namespace Goldbach

open Finset Filter
open scoped Classical
open Goldbach.Digits

namespace DigitsMain

noncomputable section

/-- Tails of the dyadic series: `∃ i₀, ∀ n, ∑_{m < n} c (i₀+m+1) ρ^{i₀+m} ≤ ε'`. -/
theorem tail_small {c ρ : ℝ} (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {ε' : ℝ} (hε : 0 < ε') :
    ∃ i₀ : ℕ, ∀ n : ℕ,
      ∑ m ∈ range n, c * (((i₀ + m : ℕ) : ℝ) + 1) * ρ ^ (i₀ + m) ≤ ε' := by
  set f : ℕ → ℝ := fun i => c * ((i : ℝ) + 1) * ρ ^ i with hf
  have hs1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])
  have hs0 : Summable (fun n : ℕ => ρ ^ n) := summable_geometric_of_lt_one hρ0 hρ1
  have hsum : Summable f := by
    refine ((hs1.add hs0).mul_left c).congr (fun n => ?_)
    simp only [hf]
    ring
  have htend := tendsto_sum_nat_add f
  obtain ⟨i₀, hi₀⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨i₀, fun n => ?_⟩
  have hsum' : Summable (fun k => f (k + i₀)) := (summable_nat_add_iff i₀).2 hsum
  have hnn : ∀ k, 0 ≤ f k := fun k => by simp only [hf]; positivity
  calc ∑ m ∈ range n, c * (((i₀ + m : ℕ) : ℝ) + 1) * ρ ^ (i₀ + m)
      = ∑ m ∈ range n, f (m + i₀) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        simp only [hf, Nat.add_comm i₀ m]
    _ ≤ ∑' k, f (k + i₀) := hsum'.sum_le_tsum _ (fun k _ => hnn _)
    _ ≤ ε' := hi₀.le

/-- The exponent `s = log_g θ`. -/
theorem exists_exponent {g : ℕ} (hg : 2 ≤ g) {θ : ℝ} (hθ1 : 1 ≤ θ)
    (hθ : θ ^ 2 < (g : ℝ) ^ (3 / 4 : ℝ)) :
    ∃ s : ℝ, 0 ≤ s ∧ (g : ℝ) ^ s = θ ∧ 2 * s < 3 / 4 := by
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hg1 : (1 : ℝ) < g := by linarith
  have hg0 : (0 : ℝ) ≤ g := by linarith
  have hs : (g : ℝ) ^ (Real.logb g θ) = θ := Real.rpow_logb (by linarith) hg1.ne' (by linarith)
  refine ⟨Real.logb g θ, Real.logb_nonneg hg1 hθ1, hs, ?_⟩
  have h2 : (g : ℝ) ^ (Real.logb g θ * 2) < (g : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.rpow_mul hg0, hs, Real.rpow_two]
    exact hθ
  have := (Real.rpow_lt_rpow_left_iff hg1).1 h2
  linarith

/-- `4^s < 2^{3/4}` when `2 s < 3/4`. -/
theorem rho_lt_one {s : ℝ} (hs : 2 * s < 3 / 4) : (4 : ℝ) ^ s < (2 : ℝ) ^ (3 / 4 : ℝ) := by
  have h4 : (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_two]
    norm_num
  rw [h4]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs

/-- `θ^j ≤ θ · (4^s)^{i+1}` for `j = ⌈log_g 4^{i+1}⌉`, where `g^s = θ`. -/
theorem theta_pow_le {g : ℕ} (hg : 2 ≤ g) {θ s : ℝ} (hθ0 : 0 < θ) (hs0 : 0 ≤ s)
    (hs : (g : ℝ) ^ s = θ) (i : ℕ) :
    θ ^ Nat.clog g (4 ^ (i + 1)) ≤ θ * ((4 : ℝ) ^ s) ^ (i + 1) := by
  have hg1 : 1 < g := hg
  have hx : 1 < 4 ^ (i + 1) := Nat.one_lt_pow (by omega) (by norm_num)
  have hj : 0 < Nat.clog g (4 ^ (i + 1)) := Nat.clog_pos hg1 hx
  have hlt := Nat.pow_pred_clog_lt_self hg1 hx
  obtain ⟨j', hj'⟩ : ∃ j', Nat.clog g (4 ^ (i + 1)) = j' + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hj).symm⟩
  rw [hj'] at hlt ⊢
  simp only [Nat.pred_succ] at hlt
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : θ ^ j' ≤ ((4 : ℝ) ^ s) ^ (i + 1) := by
    have e1 : ((g : ℝ) ^ s) ^ j' = ((g : ℝ) ^ j') ^ s := Real.rpow_pow_comm hg0 s j'
    have e2 : ((4 : ℝ) ^ s) ^ (i + 1) = ((4 : ℝ) ^ (i + 1)) ^ s :=
      Real.rpow_pow_comm (by norm_num) s (i + 1)
    rw [← hs, e1, e2]
    apply Real.rpow_le_rpow (by positivity) _ hs0
    have h3 : ((g ^ j' : ℕ) : ℝ) ≤ ((4 ^ (i + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
    simpa using h3
  calc θ ^ (j' + 1) = θ ^ j' * θ := pow_succ θ j'
    _ ≤ ((4 : ℝ) ^ s) ^ (i + 1) * θ := mul_le_mul_of_nonneg_right h1 hθ0.le
    _ = θ * ((4 : ℝ) ^ s) ^ (i + 1) := mul_comm _ _

/-- `R (7/10)^m ≤ ε'` for all large `m`. -/
theorem exists_pow_small (R : ℝ) {ε' : ℝ} (hε : 0 < ε') :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → R * (7 / 10 : ℝ) ^ m ≤ ε' := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 10)
    (by norm_num)).const_mul R
  rw [mul_zero] at h
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hε))
  exact ⟨m₀, fun m hm => (hm₀ m hm).le⟩

/-- `θ = g M(g)/(g-1) ≥ 1`. -/
theorem theta_ge_one {g : ℕ} (hg : 2 ≤ g) : 1 ≤ (g : ℝ) * Mbound g / ((g : ℝ) - 1) := by
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hM : 4 ≤ Mbound g := by
    unfold Mbound
    have : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by linarith)
    linarith
  rw [le_div_iff₀ (by linarith)]
  nlinarith

end

end DigitsMain

end Goldbach
