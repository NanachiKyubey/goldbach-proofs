import Goldbach.LinnikPairsAuxOverlap
import Goldbach.LinnikPairsAuxSelberg
import Goldbach.SemiprimePrimePrefix

/-! The zero-shift correlation, including both leading coefficients. -/

namespace Goldbach

open Filter Finset Linnik
open scoped Classical Topology

noncomputable section

namespace LinnikPairs

private def mangoldtSquare (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n ^ 2

private lemma theta_div_tendsto (H : DirichletLZerosOnLine) :
    Tendsto (fun u : ℝ => Chebyshev.theta u / u) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Semiprime.eventually_theta_error H (show 0 < ε / 2 by positivity),
    eventually_ge_atTop (1 : ℝ)] with u hu hu₁
  have hpos : 0 < u := zero_lt_one.trans_le hu₁
  rw [Real.dist_eq, ← div_self hpos.ne', ← sub_div, abs_div, abs_of_pos hpos]
  exact ((div_le_iff₀ hpos).2 hu).trans_lt (by linarith)

private lemma mangoldtSquare_upper {N : ℕ} (hN : 1 ≤ N) :
    mangoldtSquare N ≤
      Real.log N * (Chebyshev.theta N + 2 * Real.sqrt N * Real.log N) := by
  have hsum : ∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n = Chebyshev.psi N := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    congr 1
  calc
    _ ≤ ∑ n ∈ Icc 1 N, Real.log N * ArithmeticFunction.vonMangoldt n := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn₁, hnN⟩ := mem_Icc.mp hn
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (Nat.cast_pos.mpr hn₁) (Nat.cast_le.mpr hnN)))
        ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log N * Chebyshev.psi N := by rw [← mul_sum, hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by linarith only [Chebyshev.psi_sub_theta_le (x := (N : ℝ)) (by exact_mod_cast hN)])
      (Real.log_natCast_nonneg _)

private lemma mangoldtSquare_lower (N : ℕ) {c : ℝ} (hc : c ≤ 1) (hpos : 0 < c * N) :
    Real.log (c * N) * (Chebyshev.theta N - Chebyshev.theta (c * N)) ≤ mangoldtSquare N := by
  let S := (Ioc 0 N).filter Nat.Prime
  let T := (Ioc 0 ⌊c * (N : ℝ)⌋₊).filter Nat.Prime
  have hle : ⌊c * (N : ℝ)⌋₊ ≤ N := by
    calc
      _ ≤ ⌊(N : ℝ)⌋₊ := Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg _) hc)
      _ = _ := Nat.floor_natCast _
  have hsub : T ⊆ S := by
    intro n hn
    obtain ⟨hi, hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1, (mem_Ioc.mp hi).2.trans hle⟩, hp⟩
  have htheta : Chebyshev.theta N - Chebyshev.theta (c * N) =
      ∑ n ∈ S \ T, Real.log (n : ℝ) := by
    rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast]
    exact (sum_sdiff_eq_sub hsub).symm
  rw [htheta, mul_sum]
  calc
    _ ≤ ∑ n ∈ S \ T, ArithmeticFunction.vonMangoldt n ^ 2 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hnS, hnT⟩ := mem_sdiff.mp hn
      obtain ⟨hi, hp⟩ := mem_filter.mp hnS
      have hn_floor : ⌊c * (N : ℝ)⌋₊ < n := by
        by_contra! h
        exact hnT (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1, h⟩, hp⟩)
      have hn_gt : c * (N : ℝ) < n := (Nat.floor_lt (le_of_lt hpos)).mp hn_floor
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp, sq]
      exact mul_le_mul_of_nonneg_right (Real.log_le_log hpos hn_gt.le) (Real.log_natCast_nonneg _)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => sq_nonneg _)
      have hi := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hn).1).1
      exact mem_Icc.mpr ⟨hi.1, hi.2⟩

private lemma log_nat_atTop : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma log_div_sqrt_tendsto :
    Tendsto (fun N : ℕ => (Real.log N) / Real.sqrt N) atTop (𝓝 0) := by
  have h := isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1/2)
  have h' := h.tendsto_div_nhds_zero
  simpa only [Real.rpow_one, ← Real.sqrt_eq_rpow, Function.comp_def] using
    (h'.comp (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop))

private lemma mangoldtSquare_tendsto (H : DirichletLZerosOnLine) :
    Tendsto (fun N : ℕ => mangoldtSquare N / ((N : ℝ) * Real.log N)) atTop (𝓝 1) := by
  have hθ : Tendsto (fun N : ℕ => Chebyshev.theta N / (N : ℝ)) atTop (𝓝 1) :=
    (theta_div_tendsto H).comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun N : ℕ => Chebyshev.theta N / (N : ℝ) +
      2 * (Real.log N / Real.sqrt N)) atTop (𝓝 1) := by
    simpa using hθ.add (log_div_sqrt_tendsto.const_mul 2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := min (1 / 2 : ℝ) (ε / 2)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hcε : c < ε := (min_le_right _ _).trans_lt (by linarith)
  have hscale : Tendsto (fun N : ℕ => c * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have hscaledθ : Tendsto (fun N : ℕ => Chebyshev.theta (c * N) / (N : ℝ)) atTop (𝓝 c) := by
    refine (show Tendsto (fun N : ℕ => c * (Chebyshev.theta (c * N) / (c * N))) atTop (𝓝 c) by
      simpa only [mul_one, Function.comp_apply] using ((theta_div_tendsto H).comp hscale).const_mul c).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    change c * (Chebyshev.theta (c * N) / (c * N)) = _
    field_simp [hc.ne', hN₀]
  have hscaledlog : Tendsto (fun N : ℕ => Real.log (c * N) / Real.log N) atTop (𝓝 1) := by
    refine (show Tendsto (fun N : ℕ => Real.log c / Real.log N + 1) atTop (𝓝 1) by
      simpa using (log_nat_atTop.const_div_atTop (Real.log c)).add tendsto_const_nhds).congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_mul hc.ne' hN₀.ne', add_div, div_self (Real.log_pos (by exact_mod_cast hN)).ne']
  have hl : Tendsto (fun N : ℕ => Real.log (c * N) / Real.log N *
      (Chebyshev.theta N / (N : ℝ) - Chebyshev.theta (c * N) / (N : ℝ))) atTop
      (𝓝 (1 - c)) := by
    simpa using hscaledlog.mul (hθ.sub hscaledθ)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hu.eventually_lt_const (show 1 < 1 + ε by linarith),
    hl.eventually_const_lt (show 1 - ε < 1 - c by linarith)] with N hN heu hel
  have hnpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hcp : 0 < c * (N : ℝ) := mul_pos hc hnpos
  have hden : 0 < (N : ℝ) * Real.log N := mul_pos hnpos hnlog
  have hboundU := (div_le_div_iff_of_pos_right hden).2 (mangoldtSquare_upper (by omega : 1 ≤ N))
  have hboundL := (div_le_div_iff_of_pos_right hden).2
    (mangoldtSquare_lower N hc1 hcp)
  have heuEq : Real.log N * (Chebyshev.theta N + 2 * Real.sqrt N * Real.log N) /
        ((N : ℝ) * Real.log N) =
      Chebyshev.theta N / (N : ℝ) + 2 * (Real.log N / Real.sqrt N) := by
    have hs := Real.sq_sqrt hnpos.le
    have hsn := Real.sqrt_pos.2 hnpos
    field_simp
    linear_combination (2 * Real.log (N : ℝ)) * hs
  have helEq : Real.log (c * N) * (Chebyshev.theta N - Chebyshev.theta (c * N)) /
        ((N : ℝ) * Real.log N) =
      Real.log (c * N) / Real.log N *
        (Chebyshev.theta N / (N : ℝ) - Chebyshev.theta (c * N) / (N : ℝ)) := by
    field_simp
  rw [heuEq] at hboundU
  rw [helEq] at hboundL
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hel.trans_le hboundL], by linarith only [hboundU.trans_lt heu]⟩

private lemma cube_root_atTop : Tendsto (fun X : ℕ => x X ^ (1 / 3 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private lemma cutoff_log_ratio :
    Tendsto (fun X : ℕ => Real.log (Q₀ X) / Real.log (Y X)) atTop (𝓝 (1 / 3 : ℝ)) := by
  have hlim (c : ℝ) : Tendsto (fun X : ℕ => (1 / 3 : ℝ) + c / Real.log (Y X)) atTop
      (𝓝 (1 / 3 : ℝ)) := by
    simpa using tendsto_const_nhds.add (log_y_atTop.const_div_atTop c)
  have hevent : ∀ᶠ X : ℕ in atTop,
      0 < Real.log (Y X) ∧
        (1 / 3 : ℝ) * Real.log (Y X) - (1 / 3 : ℝ) * Real.log 2 - Real.log 2 ≤
          Real.log (Q₀ X) ∧
        Real.log (Q₀ X) ≤ (1 / 3 : ℝ) * Real.log (Y X) - (1 / 3 : ℝ) * Real.log 2 := by
    filter_upwards [cube_root_atTop.eventually_ge_atTop 2, eventually_ge_atTop (2 : ℕ)]
      with X hroot hX
    have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
    have hYlog : 0 < Real.log (Y X) := Real.log_pos (by rw [y_cast]; linarith [PowerSavingShell.one_le_x (by omega : 1 ≤ X)])
    have hfloor : x X ^ (1 / 3 : ℝ) < ↑(Q₀ X) + 1 := Nat.lt_floor_add_one _
    have hf : x X ^ (1 / 3 : ℝ) / 2 ≤ (Q₀ X : ℝ) := by linarith
    have hp : 0 < x X ^ (1 / 3 : ℝ) / 2 := by positivity
    have hlo := Real.log_le_log hp hf
    have hhi := Real.log_le_log (hp.trans_le hf) (PowerSavingShell.cutoff_le X)
    have hY : Real.log (Y X) = Real.log 2 + Real.log (x X) := by
      rw [y_cast, Real.log_mul (by norm_num) hx.ne']
    rw [Real.log_div (Real.rpow_pos_of_pos hx _).ne' (by norm_num), Real.log_rpow hx] at hlo
    rw [Real.log_rpow hx] at hhi
    exact ⟨hYlog, by linarith only [hY, hlo], by linarith only [hY, hhi]⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlim (-(1 / 3 : ℝ) * Real.log 2 - Real.log 2))
    (hlim (-(1 / 3 : ℝ) * Real.log 2)) ?_ ?_
  · filter_upwards [hevent] with X ⟨hlog, hlo, _⟩
    calc
      _ = ((1 / 3 : ℝ) * Real.log (Y X) - (1 / 3 : ℝ) * Real.log 2 - Real.log 2) /
          Real.log (Y X) := by field_simp; ring
      _ ≤ _ := (div_le_div_iff_of_pos_right hlog).2 hlo
  · filter_upwards [hevent] with X ⟨hlog, _, hhi⟩
    calc
      _ ≤ ((1 / 3 : ℝ) * Real.log (Y X) - (1 / 3 : ℝ) * Real.log 2) /
          Real.log (Y X) := (div_le_div_iff_of_pos_right hlog).2 hhi
      _ = _ := by field_simp; ring

end LinnikPairs

open LinnikPairs

theorem lk_diagonal_of (hcut : lk_cutoff) : lk_diagonal := by
  intro H
  let R : ℕ → ℝ := fun X => (subCount (f X) (f X) (Y X) 0).re
  have hv (X : ℕ) : (subCount vM vM (Y X) 0).re = mangoldtSquare (Y X) := by
    unfold subCount mangoldtSquare
    rw [Exc.re_sum_vM_conj _ (fun m => m + 0)]
    simp [sq]
  let err : ℕ → ℝ := fun X => R X - mangoldtSquare (Y X) + (Y X : ℝ) * selbergG (Q₀ X)
  have he : ∀ᶠ X : ℕ in atTop, |err X| ≤ (Y X : ℝ) := by
    filter_upwards [centered_to_model H zero_lt_one] with X hX
    have hb := hX 0 (Nat.zero_le _)
    rw [ModelCount.sing_zero, hv, Nat.cast_zero, sub_zero, one_mul] at hb
    exact hb
  have he₀ : Tendsto (fun X : ℕ => err X / ((Y X : ℝ) * Real.log (Y X))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (log_y_atTop.const_div_atTop 1)
    filter_upwards [he, y_atTop.eventually_ge_atTop 2] with X hErr hX
    have hY : 0 < (Y X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hl : 0 < Real.log (Y X) := Real.log_pos (by exact_mod_cast hX)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hY hl)]
    calc
      _ ≤ (Y X : ℝ) / ((Y X : ℝ) * Real.log (Y X)) :=
        (div_le_div_iff_of_pos_right (mul_pos hY hl)).2 hErr
      _ = _ := by field_simp
  have hG : Tendsto (fun X : ℕ => selbergG (Q₀ X) / Real.log (Y X)) atTop (𝓝 (1 / 3 : ℝ)) := by
    have hQ : Tendsto Q₀ atTop atTop := tendsto_nat_floor_atTop.comp cube_root_atTop
    refine (show Tendsto (fun X : ℕ =>
        (selbergG (Q₀ X) / Real.log (Q₀ X)) * (Real.log (Q₀ X) / Real.log (Y X))) atTop
        (𝓝 (1 / 3 : ℝ)) by
      simpa using (selbergG_div_log.comp hQ).mul cutoff_log_ratio).congr' ?_
    filter_upwards [hQ.eventually_ge_atTop 2] with X hX
    have hl := (Real.log_pos (by exact_mod_cast hX : (1 : ℝ) < Q₀ X)).ne'
    field_simp
  have hR : Tendsto (fun X : ℕ => R X / ((Y X : ℝ) * Real.log (Y X))) atTop
      (𝓝 (1 - 1 / 3 : ℝ)) := by
    refine (show Tendsto (fun X : ℕ => mangoldtSquare (Y X) / ((Y X : ℝ) * Real.log (Y X)) -
        selbergG (Q₀ X) / Real.log (Y X) + err X / ((Y X : ℝ) * Real.log (Y X))) atTop
        (𝓝 (1 - 1 / 3 : ℝ)) by
      simpa using (((mangoldtSquare_tendsto H).comp y_atTop).sub hG).add he₀).congr' ?_
    filter_upwards [y_atTop.eventually_ge_atTop 2] with X hX
    have hY : (Y X : ℝ) ≠ 0 := by exact_mod_cast (show Y X ≠ 0 by omega)
    dsimp [err]
    field_simp; ring
  refine (hR.mul (hcut.2.1.comp y_atTop)).congr' ?_
  filter_upwards [y_atTop.eventually_ge_atTop 2] with X hX
  have hlog := (Real.log_pos (by exact_mod_cast hX : (1 : ℝ) < Y X)).ne'
  dsimp [R]
  rw [div_mul_div_comm, mul_assoc, mul_comm (Real.log (Y X)), ← mul_assoc,
    mul_div_mul_right _ _ hlog]

end
end Goldbach
