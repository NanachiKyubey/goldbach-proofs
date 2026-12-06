import Goldbach.SemiprimeClasses
import Goldbach.SemiprimeMass
import Goldbach.SemiprimeArcs
import Goldbach.SieveRangeGapAuxDensity

/-! The mixed model approximation and the negative coefficient at interval failures. -/

namespace Goldbach.Semiprime

open Finset
open scoped Classical

noncomputable section

private lemma overlap {X n : ℕ} (hX : 1 ≤ X) (hn : n ∈ Icc X (Y X)) :
    srI X ⊆ (Icc 1 (Y X)).filter (fun j => j < n ∧ n - j ≤ Y X) := by
  intro j hj
  obtain ⟨hjlo, hjhi⟩ := mem_Ioc.mp (show j ∈ Ioc (X / 4) (X / 2) from hj)
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
  unfold Y at hhi ⊢
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩

private lemma addCount_on_srI {X n : ℕ} {γ : ℝ} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) (f : ℕ → ℂ) :
    addCount (spWeightC X γ) f (Y X) n = ∑ j ∈ srI X, spWeightC X γ j * f (n - j) := by
  unfold addCount
  symm
  exact sum_subset (overlap hX hn) fun j _ hj => by simp [spWeightC, spWeight, hj]

private lemma addCount_model_classes {X n : ℕ} {γ : ℝ} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) (R : ℕ) :
    addCount (spWeightC X γ) (model R) (Y X) n = ∑ d ∈ Icc 1 R,
      (modelWeight R d : ℂ) * classSum (spWeightC X γ) (X / 4) (X / 2) d n := by
  rw [addCount_on_srI hX hn]
  simp only [model, modelR, Complex.ofReal_sum, mul_sum]
  rw [sum_comm' (t' := Icc 1 R)
    (s' := fun d => (srI X).filter (fun j => j ≡ n [MOD d])) (h := by
      intro j d
      simp only [mem_filter]
      constructor
      · rintro ⟨hj, hd, hdiv⟩
        have hjn := (mem_filter.mp (overlap hX hn hj)).2.1.le
        exact ⟨⟨hj, (Nat.modEq_iff_dvd' hjn).mpr hdiv⟩, hd⟩
      · rintro ⟨⟨hj, hmod⟩, hd⟩
        exact ⟨hj, hd, hmod.dvd'⟩)]
  exact sum_congr rfl fun d _ => by rw [classSum, srI, ← sum_mul, mul_comm]

private lemma weighted_density_sum {R n : ℕ} (hR : 1 ≤ R) (hn : 1 ≤ n) :
    (∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) * dens d n) = (singularTrunc R n : ℂ) := by
  rw [← sr_model_density_of R n hR hn, Complex.ofReal_sum, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  simp [dens, mul_ite, div_eq_mul_inv]

private lemma model_error_of_classes {X n R : ℕ} {γ : ℝ} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) (hR : 1 ≤ R) {E : ℝ}
    (hclass : ∀ d ∈ Icc 1 R,
      ‖classSum (spWeightC X γ) (X / 4) (X / 2) d n - (spMass X γ : ℂ) * dens d n‖ ≤ E) :
    ‖addCount (spWeightC X γ) (model R) (Y X) n -
        ((spMass X γ * singularTrunc R n : ℝ) : ℂ)‖ ≤ weightTotal R * E := by
  have hmain : (spMass X γ : ℂ) * (singularTrunc R n : ℂ) =
      ∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) * ((spMass X γ : ℂ) * dens d n) := by
    rw [← weighted_density_sum hR (hX.trans (mem_Icc.mp hn).1), mul_sum]
    exact sum_congr rfl fun d _ => by ring
  rw [addCount_model_classes hX hn, Complex.ofReal_mul, hmain, ← sum_sub_distrib, weightTotal, sum_mul]
  apply (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hclass d hd) (abs_nonneg _)

private lemma centered_count_re {X n : ℕ} {p : SemiprimeParams} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) :
    (addCount (spWeightC X p.γ) (spf₀ X p) (Y X) n).re =
      (addCount (spWeightC X p.γ) vM (Y X) n).re -
        (addCount (spWeightC X p.γ) (model (spCutoff X p)) (Y X) n).re := by
  have hsplit : addCount (spWeightC X p.γ) (spf₀ X p) (Y X) n =
      addCount (spWeightC X p.γ) vM (Y X) n -
        addCount (spWeightC X p.γ) (model (spCutoff X p)) (Y X) n := by
    rw [addCount_on_srI hX hn, addCount_on_srI hX hn, addCount_on_srI hX hn, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hjn, htop⟩ := (mem_filter.mp (overlap hX hn hj)).2
    rw [spf₀, if_pos (mem_Icc.mpr ⟨by omega, htop⟩), mul_sub]
  simpa only [Complex.sub_re] using congrArg Complex.re hsplit

theorem model_coefficient (H : DirichletLZerosOnLine) (p : SemiprimeParams) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X ≥ X₁, ∀ n ∈ Icc X (Y X),
      |(addCount (spWeightC X p.γ) (model (spCutoff X p)) (Y X) n).re -
        spMass X p.γ * singularTrunc (spCutoff X p) n| ≤
          C * x X ^ ((1 + p.γ) / 2 + spNu p) * L X ^ 5 := by
  obtain ⟨C, hC, X₁, hX₁, hclass⟩ := class_means H p
  refine ⟨3 * C, by positivity, X₁, hX₁, ?_⟩
  intro X hX n hn
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL := zero_le_one.trans (SieveRangePieces.one_le_L (hX₁.trans hX))
  let R := spCutoff X p
  let E := C * x X ^ ((1 + p.γ) / 2) * L X ^ 3
  have hR : 1 ≤ R := cutoff_pos hX₀ p
  have hweight : weightTotal R ≤ x X ^ spNu p * (3 * L X ^ 2) :=
    (ps_model_weights_of R hR).2.trans (mul_le_mul (Nat.floor_le (Real.rpow_nonneg hx.le _))
      (cutoff_weight_le hX₀ p) (by unfold weightBound; positivity) (by positivity))
  have hnorm := model_error_of_classes hX₀ hn hR (E := E)
    (fun d hd => hclass X hX d n (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)
  calc
    _ ≤ ‖addCount (spWeightC X p.γ) (model R) (Y X) n -
        ((spMass X p.γ * singularTrunc R n : ℝ) : ℂ)‖ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm
        (addCount (spWeightC X p.γ) (model R) (Y X) n - ((spMass X p.γ * singularTrunc R n : ℝ) : ℂ))
    _ ≤ weightTotal R * E := hnorm
    _ ≤ (x X ^ spNu p * (3 * L X ^ 2)) * E := mul_le_mul_of_nonneg_right hweight (by dsimp [E]; positivity)
    _ = (3 * C) * (x X ^ ((1 + p.γ) / 2) * x X ^ spNu p) * L X ^ 5 := by dsimp only [E]; ring
    _ = _ := by rw [← Real.rpow_add hx]

private lemma prime_count_at_failure {X n : ℕ} {γ : ℝ} (hX : 3 ≤ X)
    (hZ : 16 * (semiprimeZ γ X : ℝ) ^ 2 ≤ x X) (hn : n ∈ Icc X (Y X))
    (hfail : ¬ semiprimeIntervalRepresented γ X n) :
    (addCount (spWeightC X γ) vM (Y X) n).re ≤ 4 * Real.sqrt (x X) * L X ^ 3 := by
  have hX₁ : 1 ≤ X := by omega
  rw [addCount_on_srI hX₁ hn]
  simp only [spWeightC, vM, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hYlog : Real.log (Y X : ℝ) ≤ L X := by rw [PowerSavingGap.cast_Y, L]; linarith
  have hnp : (∑ j ∈ srI X, Exc.npL (n - j)) ≤ ∑ k ∈ Ioc 0 (Y X), Exc.npL k := by
    have hinj : Set.InjOn (fun j => n - j) (srI X : Set ℕ) := by
      intro u hu v hv heq
      have hu' := (mem_filter.mp (overlap hX₁ hn (show u ∈ srI X from hu))).2.1
      have hv' := (mem_filter.mp (overlap hX₁ hn (show v ∈ srI X from hv))).2.1
      dsimp only at heq
      omega
    rw [← sum_image (f := Exc.npL) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => Exc.npL_nonneg k)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    obtain ⟨hjn, htop⟩ := (mem_filter.mp (overlap hX₁ hn hj)).2
    exact mem_Ioc.mpr ⟨by omega, htop⟩
  calc
    _ ≤ ∑ j ∈ srI X, L X ^ 2 * Exc.npL (n - j) := by
      refine sum_le_sum fun j hj => ?_
      by_cases h : spWeight X γ j = 0
      · rw [h, zero_mul]
        exact mul_nonneg (sq_nonneg _) (Exc.npL_nonneg _)
      · obtain ⟨s, hs, q, hq, he⟩ := weight_support h
        obtain ⟨hsp, hzlo, hzhi⟩ := mem_short.mp hs
        obtain ⟨hqp, hi⟩ := (mem_slice hsp.pos).mp hq
        have hjn := (mem_filter.mp (overlap hX₁ hn hj)).2.1
        have hp : ¬ (n - j).Prime := fun hp => hfail ⟨n - j, s, q, hp, hsp, hqp,
          by rw [he, Nat.sub_add_cancel hjn.le], hzlo, hzhi, hi⟩
        rw [← Exc.npL_of_not_prime hp]
        exact mul_le_mul_of_nonneg_right (weight_le hX hZ j) (Exc.npL_nonneg _)
    _ ≤ L X ^ 2 * (2 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hnp.trans (Exc.sum_npL_le (by unfold Y; omega))) (sq_nonneg _)
    _ ≤ L X ^ 2 * (2 * (2 * Real.sqrt (x X)) * L X) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (PowerSavingGap.sqrt_Y_le X) (by norm_num))
        hYlog (Real.log_natCast_nonneg _) (by positivity)
    _ = _ := by ring

/-- A missing prime representation on the product interval gives a negative centered coefficient. -/
theorem failure_gap (H : DirichletLZerosOnLine) (p : SemiprimeParams) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X ≥ X₁, ∀ n ∈ semiprimeIntervalFailures p.γ X,
      (addCount (spWeightC X p.γ) (spf₀ X p) (Y X) n).re ≤ -(x X / 10) := by
  obtain ⟨Xz, hXz, hZ⟩ := eventually_z_square p
  obtain ⟨Xm, _, hmass⟩ := mass_bounds H p
  obtain ⟨C, hC, Xc, _, hcoeff⟩ := model_coefficient H p
  obtain ⟨Xr, _, hcut⟩ := ps_log_budget_of 2 (spNu p) 0 (nu_pos p)
  obtain ⟨Xe, _, herror⟩ := ps_log_budget_of (80 * C) (1 / 4) 5 (by norm_num)
  obtain ⟨Xp, _, hproper⟩ := ps_log_budget_of 320 (1 / 2) 3 (by norm_num)
  let X₁ := max Xz (max Xm (max Xc (max Xr (max Xe Xp))))
  refine ⟨X₁, hXz.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  dsimp only [X₁] at hX
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL := zero_le_one.trans (SieveRangePieces.one_le_L (show 3 ≤ X by omega))
  obtain ⟨hnrange, heven, hfail⟩ := mem_filter.mp hn
  have hnI : n ∈ Icc X (Y X) := hnrange
  have hnX := (mem_Icc.mp hnrange).1
  have hR : 2 ≤ spCutoff X p := Nat.le_floor (by simpa using hcut X (by omega))
  have hseries := singularTrunc_ge_one hR heven (by omega : 0 < n)
  have hmass' := (hmass X (by omega)).1
  have hmain : x X / 8 ≤ spMass X p.γ * singularTrunc (spCutoff X p) n :=
    hmass'.trans (le_mul_of_one_le_right (by linarith only [hx, hmass']) hseries)
  have hmodelErr : C * x X ^ ((1 + p.γ) / 2 + spNu p) * L X ^ 5 ≤ x X / 80 := by
    have hν : (1 + p.γ) / 2 + spNu p ≤ 3 / 4 := by
      unfold spNu
      linarith only [min_le_right p.γ (1 - 2 * p.γ)]
    have hbudget : 80 * C * L X ^ 5 ≤ x X ^ (1 / 4 : ℝ) := by
      simpa only [abs_of_pos (show 0 < 80 * C by positivity)] using herror X (by omega)
    have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr hX₀
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 80)).mpr
    calc
      _ ≤ (80 * C * L X ^ 5) * x X ^ (3 / 4 : ℝ) := by
        have h := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx₁ hν)
          (show 0 ≤ 80 * C * L X ^ 5 by positivity)
        linarith only [h]
      _ ≤ x X ^ (1 / 4 : ℝ) * x X ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = x X := by rw [← Real.rpow_add hx]; norm_num
  have hprimeErr : 4 * Real.sqrt (x X) * L X ^ 3 ≤ x X / 80 := by
    have hb : (320 : ℝ) * L X ^ 3 ≤ x X ^ (1 / 2 : ℝ) := by simpa using hproper X (by omega)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 80)).mpr
    calc
      _ = Real.sqrt (x X) * (320 * L X ^ 3) := by ring
      _ ≤ Real.sqrt (x X) * x X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = x X := by rw [← Real.sqrt_eq_rpow, ← sq, Real.sq_sqrt hx.le]
  have hprime := (prime_count_at_failure (by omega) (hZ X (by omega)) hnI hfail).trans hprimeErr
  have herr := (abs_le.mp ((hcoeff X (by omega) n hnI).trans hmodelErr)).1
  rw [centered_count_re hX₀ hnI]
  linarith only [hprime, herr, hmain]

end

end Goldbach.Semiprime
