import Goldbach.SieveRange2GapShellAuxClasses
import Batteries.Tactic.OpenPrivate

/-! The physical minorant's mixed model coefficient and negative coefficient on failures. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace SieveRange2GapShell

open SieveRangeGap (log_X_le_L)

open private overlap weighted_density_sum from Goldbach.SieveRangeGap

private lemma addCount_on_srI {X n : ℕ} {t : ℝ} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) (f : ℕ → ℂ) :
    addCount (sr2WC X t) f (Y X) n = ∑ j ∈ srI X, sr2WC X t j * f (n - j) := by
  unfold addCount
  symm
  exact sum_subset (overlap hX hn) fun j _ hj => by simp [sr2WC, sr2W, hj]

private lemma addCount_model_classes {X n : ℕ} {t : ℝ} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) (R : ℕ) :
    addCount (sr2WC X t) (model R) (Y X) n = ∑ d ∈ Icc 1 R,
      (modelWeight R d : ℂ) * classSum (sr2WC X t) (X / 4) (X / 2) d n := by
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

private lemma model_error_of_classes {X n R : ℕ} {t : ℝ} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) (hR : 1 ≤ R) {E : ℝ}
    (hclass : ∀ d ∈ Icc 1 R,
      ‖classSum (sr2WC X t) (X / 4) (X / 2) d n - (sr2Mass X t : ℂ) * dens d n‖ ≤ E) :
    ‖addCount (sr2WC X t) (model R) (Y X) n -
        ((sr2Mass X t * singularTrunc R n : ℝ) : ℂ)‖ ≤ weightTotal R * E := by
  have hmain : (sr2Mass X t : ℂ) * (singularTrunc R n : ℂ) =
      ∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) * ((sr2Mass X t : ℂ) * dens d n) := by
    rw [← weighted_density_sum hR (hX.trans (mem_Icc.mp hn).1), mul_sum]
    exact sum_congr rfl fun d _ => by ring
  rw [addCount_model_classes hX hn, Complex.ofReal_mul, hmain, ← sum_sub_distrib, weightTotal, sum_mul]
  apply (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hclass d hd) (abs_nonneg _)

private lemma centered_count_re {X n : ℕ} {p : SRParams2} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) :
    (addCount (sr2WC X p.t) (srf₀ X p.primeSide) (Y X) n).re =
      (addCount (sr2WC X p.t) vM (Y X) n).re -
        (addCount (sr2WC X p.t) (model (srR₀ X p.primeSide)) (Y X) n).re := by
  have hsplit : addCount (sr2WC X p.t) (srf₀ X p.primeSide) (Y X) n =
      addCount (sr2WC X p.t) vM (Y X) n -
        addCount (sr2WC X p.t) (model (srR₀ X p.primeSide)) (Y X) n := by
    rw [addCount_on_srI hX hn, addCount_on_srI hX hn, addCount_on_srI hX hn, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hjn, htop⟩ := (mem_filter.mp (overlap hX hn hj)).2
    rw [srf₀, if_pos (mem_Icc.mpr ⟨by omega, htop⟩), mul_sub]
  simpa only [Complex.sub_re] using congrArg Complex.re hsplit

private lemma prime_count_at_failure {X n : ℕ} {t : ℝ} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) (hfail : ¬ ∃ j k : ℕ, j.Prime ∧ k.Prime ∧ j + k = n)
    (hprime : ∀ j ∈ srI X, j.Prime → sr2W X t j = Real.log (x X))
    (hnonprime : ∀ j : ℕ, ¬ j.Prime → sr2W X t j ≤ 0) :
    (addCount (sr2WC X t) vM (Y X) n).re ≤ 4 * Real.sqrt (x X) * L X ^ 2 := by
  rw [addCount_on_srI hX hn]
  simp only [sr2WC, vM, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hYlog : Real.log (Y X : ℝ) ≤ L X := by
    rw [PowerSavingGap.cast_Y, L]
    linarith
  have hnp : (∑ j ∈ srI X, Exc.npL (n - j)) ≤ ∑ k ∈ Ioc 0 (Y X), Exc.npL k := by
    have hinj : Set.InjOn (fun j => n - j) (srI X : Set ℕ) := by
      intro u hu v hv heq
      have hu' := (mem_filter.mp (overlap hX hn (show u ∈ srI X from hu))).2.1
      have hv' := (mem_filter.mp (overlap hX hn (show v ∈ srI X from hv))).2.1
      dsimp only at heq
      omega
    rw [← sum_image (f := Exc.npL) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => Exc.npL_nonneg k)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    obtain ⟨hjn, htop⟩ := (mem_filter.mp (overlap hX hn hj)).2
    exact mem_Ioc.mpr ⟨by omega, htop⟩
  calc
    _ ≤ ∑ j ∈ srI X, Real.log (x X) * Exc.npL (n - j) := by
      refine sum_le_sum fun j hj => ?_
      by_cases hp : j.Prime
      · have hjn := (mem_filter.mp (overlap hX hn hj)).2.1
        have hq : ¬ (n - j).Prime := fun hq => hfail ⟨j, n - j, hp, hq, Nat.add_sub_of_le hjn.le⟩
        rw [hprime j hj hp, Exc.npL_of_not_prime hq]
      · exact (mul_nonpos_of_nonpos_of_nonneg (hnonprime j hp)
          ArithmeticFunction.vonMangoldt_nonneg).trans (mul_nonneg hlog (Exc.npL_nonneg _))
    _ ≤ Real.log (x X) * (2 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hnp.trans (Exc.sum_npL_le (by unfold Y; omega))) hlog
    _ ≤ L X * (2 * (2 * Real.sqrt (x X)) * L X) := by
      refine mul_le_mul (log_X_le_L hX) ?_ (by positivity)
        (zero_le_one.trans (PowerSavingGap.one_le_L X))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (PowerSavingGap.sqrt_Y_le X) (by norm_num))
        hYlog (Real.log_natCast_nonneg _) (by positivity)
    _ = _ := by ring

end SieveRange2GapShell

open SieveRange2GapShell
open SieveRangeGap (nu_pos)

open private weight_budget one_le_cutoff from Goldbach.SieveRangeGap

/-- The mixed model coefficient is its class-density main term up to the accumulated class error. -/
theorem sr2_model_coefficient_of (hSigns : sr2_signs) : sr2_model_coefficient := by
  intro H p
  obtain ⟨Xc, hXc, hclass⟩ := sr2_classes_of hSigns H p
  obtain ⟨Xw, _, hweight⟩ := weight_budget p.primeSide
  refine ⟨max Xc Xw, hXc.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  let R := srR₀ X p.primeSide
  let E := x X ^ (1 - p.t / 2 + srEps p.primeSide)
  have hnorm := model_error_of_classes hX₀ hn (one_le_cutoff hX₀ p.primeSide) (t := p.t) (E := E)
    (fun d hd => hclass X (by omega) d n (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)
  calc
    _ ≤ ‖addCount (sr2WC X p.t) (model R) (Y X) n -
        ((sr2Mass X p.t * singularTrunc R n : ℝ) : ℂ)‖ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm
        (addCount (sr2WC X p.t) (model R) (Y X) n - ((sr2Mass X p.t * singularTrunc R n : ℝ) : ℂ))
    _ ≤ weightTotal R * E := hnorm
    _ ≤ x X ^ (srNu p.primeSide + srEps p.primeSide) * E := mul_le_mul_of_nonneg_right (hweight X (by omega)) (by
      dsimp [E]
      positivity)
    _ = _ := by
      dsimp only [E]
      rw [← Real.rpow_add hx]
      congr 1
      ring

/-- The signed mixed coefficient has the Buchstab gap on every sum failure. -/
theorem sr2_failure_gap_of (hSigns : sr2_signs) (hMean : sr2_mean) (hPositive : sr2_positive) :
    sr2_failure_gap := by
  intro H p
  let δ := p.t / 2 - srNu p.primeSide - 2 * srEps p.primeSide
  have hδ : 0 < δ := by
    dsimp only [δ]
    rw [nu_eq]
    linarith only [one_sixth_lt p.threshold_lt, eps_le p]
  have hB := buchstab_pos hPositive p
  obtain ⟨Xs, hXs, hsign⟩ := hSigns p.t (param_range p)
  obtain ⟨Xm, _, hmass⟩ := hMean H p.t (param_range p)
  obtain ⟨Xc, _, hcoeff⟩ := sr2_model_coefficient_of hSigns H p
  obtain ⟨Xr, _, hcut⟩ := ps_log_budget_of 2 (srNu p.primeSide) 0 (nu_pos p.primeSide)
  obtain ⟨Xe, _, herror⟩ := ps_log_budget_of (32 / sr2B p.t) δ 0 hδ
  obtain ⟨Xp, _, hproper⟩ := ps_log_budget_of (128 / sr2B p.t) (1 / 2) 2 (by norm_num)
  let X₁ := max Xs (max Xm (max Xc (max Xr (max Xe Xp))))
  refine ⟨X₁, hXs.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  dsimp only [X₁] at hX
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  obtain ⟨hnrange, heven, hfail⟩ := Exc.mem_sumFailures.mp hn
  have hnI : n ∈ Icc X (Y X) := mem_Icc.mpr hnrange
  have hR : 2 ≤ srR₀ X p.primeSide := Nat.le_floor (by simpa using hcut X (by omega))
  have hseries := singularTrunc_ge_one hR heven (by omega : 0 < n)
  have hmass' := hmass X (by omega)
  have hmain : sr2B p.t * x X / 8 ≤ sr2Mass X p.t * singularTrunc (srR₀ X p.primeSide) n :=
    hmass'.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ sr2B p.t * x X / 8).trans hmass') hseries)
  let u := 1 - p.t / 2 + srNu p.primeSide + 2 * srEps p.primeSide
  have hmodelErr : x X ^ u ≤ sr2B p.t * x X / 32 := by
    have hb : 32 / sr2B p.t ≤ x X ^ δ := by
      simpa [abs_of_pos (show 0 < 32 / sr2B p.t by positivity)] using herror X (by omega)
    calc
      _ = (sr2B p.t / 32) * ((32 / sr2B p.t) * x X ^ u) := by field_simp [hB.ne']
      _ ≤ (sr2B p.t / 32) * (x X ^ δ * x X ^ u) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add hx, show δ + u = 1 by dsimp [δ, u]; ring, Real.rpow_one]
        ring
  have hprimeErr : 4 * Real.sqrt (x X) * L X ^ 2 ≤ sr2B p.t * x X / 32 := by
    have hb : (128 / sr2B p.t) * L X ^ 2 ≤ x X ^ (1 / 2 : ℝ) := by
      simpa only [abs_of_pos (show 0 < 128 / sr2B p.t by positivity)] using hproper X (by omega)
    calc
      _ = (sr2B p.t / 32) * (Real.sqrt (x X) * ((128 / sr2B p.t) * L X ^ 2)) := by
        field_simp [hB.ne']
        ring
      _ ≤ (sr2B p.t / 32) * (Real.sqrt (x X) * x X ^ (1 / 2 : ℝ)) := by gcongr
      _ = _ := by rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hx.le]; ring
  have hprime := prime_count_at_failure (t := p.t) hX₀ hnI hfail
    (fun j => (hsign X (by omega) j).2.1) (fun j => (hsign X (by omega) j).2.2.1)
  have herr := (abs_le.mp (hcoeff X (by omega) n hnI)).1
  change -(x X ^ u) ≤ _ at herr
  rw [centered_count_re (p := p) hX₀ hnI]
  linarith only [hmain, hmodelErr, hprimeErr, hprime, herr]

end
end Goldbach
