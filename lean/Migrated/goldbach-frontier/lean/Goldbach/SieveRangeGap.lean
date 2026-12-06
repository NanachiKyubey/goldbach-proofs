import Goldbach.SieveRangeGapAuxClasses
import Goldbach.SieveRangeGapAuxDensity
import Goldbach.PowerSavingGapAuxWeights

/-! The mixed model coefficient and the negative coefficient at every sum failure. -/

namespace Goldbach

open Finset
open scoped Classical

namespace SieveRangeGap

private lemma overlap {X n : ℕ} (hX : 1 ≤ X) (hn : n ∈ Icc X (Y X)) :
    srI X ⊆ (Icc 1 (Y X)).filter (fun j => j < n ∧ n - j ≤ Y X) := by
  intro j hj
  obtain ⟨hjlo, hjhi⟩ := mem_Ioc.mp (show j ∈ Ioc (X / 4) (X / 2) from hj)
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
  unfold Y at hhi ⊢
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩

private lemma addCount_on_srI {X n : ℕ} {p : SRParams} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) (f : ℕ → ℂ) :
    addCount (srWC X p) f (Y X) n = ∑ j ∈ srI X, srWC X p j * f (n - j) := by
  unfold addCount
  symm
  exact sum_subset (overlap hX hn) fun j _ hj => by simp [srWC, srW, hj]

private lemma addCount_model_classes {X n : ℕ} {p : SRParams} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) (R : ℕ) :
    addCount (srWC X p) (model R) (Y X) n = ∑ d ∈ Icc 1 R,
      (modelWeight R d : ℂ) * classSum (srWC X p) (X / 4) (X / 2) d n := by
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

private lemma model_error_of_classes {X n R : ℕ} {p : SRParams} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) (hR : 1 ≤ R) {E : ℝ}
    (hclass : ∀ d ∈ Icc 1 R,
      ‖classSum (srWC X p) (X / 4) (X / 2) d n - (srMass X p : ℂ) * dens d n‖ ≤ E) :
    ‖addCount (srWC X p) (model R) (Y X) n -
        ((srMass X p * singularTrunc R n : ℝ) : ℂ)‖ ≤ weightTotal R * E := by
  have hmain : (srMass X p : ℂ) * (singularTrunc R n : ℂ) =
      ∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) * ((srMass X p : ℂ) * dens d n) := by
    rw [← weighted_density_sum hR (hX.trans (mem_Icc.mp hn).1), mul_sum]
    exact sum_congr rfl fun d _ => by ring
  rw [addCount_model_classes hX hn, Complex.ofReal_mul, hmain, ← sum_sub_distrib, weightTotal, sum_mul]
  apply (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hclass d hd) (abs_nonneg _)

private lemma one_le_cutoff {X : ℕ} (hX : 1 ≤ X) (p : SRParams) : 1 ≤ srR₀ X p :=
  (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow (Nat.one_le_cast.mpr hX) (nu_pos p).le)

private lemma weight_budget (p : SRParams) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X → weightTotal (srR₀ X p) ≤ x X ^ (srNu p + srEps p) := by
  obtain ⟨X₁, hX₁, hbudget⟩ := ps_log_budget_of 3 (srEps p) 2 (eps_pos p)
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  let R := srR₀ X p
  have hR : 1 ≤ R := one_le_cutoff hX₀ p
  have hlog : 1 + Real.log (R : ℝ) ≤ L X := by
    unfold L
    have hRX : (R : ℝ) ≤ x X := Nat.cast_le.mpr (cutoff_le_X hX₀ p)
    have hle : (R : ℝ) ≤ 2 * x X := hRX.trans (by linarith only [hx])
    exact add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr hR) hle)
  have hweight : weightBound R ≤ 3 * L X ^ 2 := by
    unfold weightBound
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog 2) (by norm_num)
  have hlogbudget : 3 * L X ^ 2 ≤ x X ^ srEps p := by simpa using hbudget X hX
  calc
    _ ≤ (R : ℝ) * weightBound R := (ps_model_weights_of R hR).2
    _ ≤ x X ^ srNu p * (3 * L X ^ 2) :=
      mul_le_mul (cutoff_cast_le X p) hweight (by unfold weightBound; positivity) (by positivity)
    _ ≤ x X ^ srNu p * x X ^ srEps p := mul_le_mul_of_nonneg_left hlogbudget (by positivity)
    _ = _ := (Real.rpow_add hx _ _).symm

private lemma centered_count_re {X n : ℕ} {p : SRParams} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) :
    (addCount (srWC X p) (srf₀ X p) (Y X) n).re =
      (addCount (srWC X p) vM (Y X) n).re -
        (addCount (srWC X p) (model (srR₀ X p)) (Y X) n).re := by
  have hsplit : addCount (srWC X p) (srf₀ X p) (Y X) n =
      addCount (srWC X p) vM (Y X) n -
        addCount (srWC X p) (model (srR₀ X p)) (Y X) n := by
    rw [addCount_on_srI hX hn, addCount_on_srI hX hn, addCount_on_srI hX hn, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hjn, htop⟩ := (mem_filter.mp (overlap hX hn hj)).2
    rw [srf₀, if_pos (mem_Icc.mpr ⟨by omega, htop⟩), mul_sub]
  simpa only [Complex.sub_re] using congrArg Complex.re hsplit

private lemma prime_count_at_failure {X n : ℕ} {p : SRParams} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) (hfail : ¬ ∃ j k : ℕ, j.Prime ∧ k.Prime ∧ j + k = n)
    (hprime : ∀ j ∈ srI X, j.Prime → srW X p j = Real.log (x X))
    (hnonprime : ∀ j : ℕ, ¬ j.Prime → srW X p j ≤ 0) :
    (addCount (srWC X p) vM (Y X) n).re ≤ 4 * Real.sqrt (x X) * L X ^ 2 := by
  rw [addCount_on_srI hX hn]
  simp only [srWC, vM, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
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

end SieveRangeGap

open SieveRangeGap

/-- The mixed model coefficient is its class-density main term up to the accumulated class error. -/
theorem sr_model_coefficient_of (hsigns : sr_signs) : sr_model_coefficient := by
  intro H p
  obtain ⟨Xc, hXc, hclass⟩ := sr_classes_of hsigns H p
  obtain ⟨Xw, _, hweight⟩ := weight_budget p
  refine ⟨max Xc Xw, hXc.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  let R := srR₀ X p
  let E := x X ^ (1 - p.t / 2 + srEps p)
  have hnorm := model_error_of_classes hX₀ hn (one_le_cutoff hX₀ p) (E := E)
    (fun d hd => hclass X (by omega) d n (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)
  calc
    _ ≤ ‖addCount (srWC X p) (model R) (Y X) n -
        ((srMass X p * singularTrunc R n : ℝ) : ℂ)‖ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm
        (addCount (srWC X p) (model R) (Y X) n - ((srMass X p * singularTrunc R n : ℝ) : ℂ))
    _ ≤ weightTotal R * E := hnorm
    _ ≤ x X ^ (srNu p + srEps p) * E := mul_le_mul_of_nonneg_right (hweight X (by omega)) (by
      dsimp [E]
      positivity)
    _ = _ := by
      dsimp only [E]
      rw [← Real.rpow_add hx]
      congr 1
      ring

/-- At each exceptional even integer, the signed mixed coefficient has the required negative gap. -/
theorem sr_failure_gap_of (hsigns : sr_signs) (hmean : sr_mean) : sr_failure_gap := by
  intro H p
  let δ := p.t / 2 - srNu p - 2 * srEps p
  have hδ : 0 < δ := by
    dsimp [δ, srNu, srEps, srLambda, srR]
    linarith only [p.quarter_lt, p.a_le_third]
  obtain ⟨Xs, hXs, hsign⟩ := hsigns p
  obtain ⟨Xm, _, hmass⟩ := hmean H p
  obtain ⟨Xc, _, hcoeff⟩ := sr_model_coefficient_of hsigns H p
  obtain ⟨Xr, _, hcut⟩ := ps_log_budget_of 2 (srNu p) 0 (nu_pos p)
  obtain ⟨Xe, _, herror⟩ := ps_log_budget_of 256 δ 0 hδ
  obtain ⟨Xp, _, hproper⟩ := ps_log_budget_of 1024 (1 / 2) 2 (by norm_num)
  let X₁ := max Xs (max Xm (max Xc (max Xr (max Xe Xp))))
  refine ⟨X₁, hXs.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  dsimp only [X₁] at hX
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  obtain ⟨hnrange, heven, hfail⟩ := Exc.mem_sumFailures.mp hn
  have hnI : n ∈ Icc X (Y X) := mem_Icc.mpr hnrange
  have hR : 2 ≤ srR₀ X p := Nat.le_floor (by simpa using hcut X (by omega))
  have hseries := singularTrunc_ge_one hR heven (by omega : 0 < n)
  have hmass' := hmass X (by omega)
  have hmain : x X / 64 ≤ srMass X p * singularTrunc (srR₀ X p) n :=
    hmass'.trans (le_mul_of_one_le_right (by linarith only [hx, hmass']) hseries)
  have hmodelErr : x X ^ (1 - p.t / 2 + srNu p + 2 * srEps p) ≤ x X / 256 := by
    have hb : (256 : ℝ) ≤ x X ^ δ := by simpa using herror X (by omega)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr
    calc
      _ ≤ x X ^ (1 - p.t / 2 + srNu p + 2 * srEps p) * x X ^ δ :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = x X := by
        rw [← Real.rpow_add hx, show 1 - p.t / 2 + srNu p + 2 * srEps p + δ = 1 by
          dsimp [δ]
          ring, Real.rpow_one]
  have hprimeErr : 4 * Real.sqrt (x X) * L X ^ 2 ≤ x X / 256 := by
    have hb : (1024 : ℝ) * L X ^ 2 ≤ x X ^ (1 / 2 : ℝ) := by simpa using hproper X (by omega)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr
    calc
      _ = Real.sqrt (x X) * (1024 * L X ^ 2) := by ring
      _ ≤ Real.sqrt (x X) * x X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = x X := by rw [← Real.sqrt_eq_rpow, ← sq, Real.sq_sqrt hx.le]
  have hprime := prime_count_at_failure (p := p) hX₀ hnI hfail
    (fun j => (hsign X (by omega) j).2.1) (fun j => (hsign X (by omega) j).2.2.1)
  have herr := (abs_le.mp (hcoeff X (by omega) n hnI)).1
  rw [centered_count_re hX₀ hnI]
  linarith only [hmain, hmodelErr, hprimeErr, hprime, herr]

end Goldbach
