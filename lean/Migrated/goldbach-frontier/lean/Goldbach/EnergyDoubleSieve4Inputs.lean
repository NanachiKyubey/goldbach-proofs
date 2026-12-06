import Goldbach.EnergyDoubleSieve4Usable
import Goldbach.EnergySeventhUsable
import Goldbach.DoubleSieveGap
import Goldbach.DoubleSieveWholeLow
import Batteries.Tactic.OpenPrivate

/-!
# The target-dependent inputs of the double sieve 4, for energy targets

Four DS4 interfaces mention `ds4Targets` (`|A| = ⌈x^a⌉`); their energy variants:

* `ed4_test_of`: the two-branch test (`ds4_mixed_test`) against every `A ⊆ dsTargetSet X`.
* `ed4_prime_low`: the low arcs of the prime factor (`ds_prime_whole_of`, second component) with
  the spectrum size `1/(η^(2k) M_k)` (`EnergySeventh.spectrum_size7`, `low_arc_mean_le7`).
* `ed4_R_low`: the low arcs of the overshoot factor. The proof of `DsA2.low_core` never uses the
  target set; it is copied with energy targets (`ed4_low_core`) and fed from `ds4_R_window`.
* `ed4_typeI_mass`: the Type I mass with `1/M_k` (`typeI_mass7` with `ds4_typeI_level`).
-/

namespace Goldbach

open Finset PowerSavingShell SieveRangeShell
open scoped Classical

namespace EnergyDS4

open EnergyK EnergySeventh DoubleSieveGap DsA1 DsA2

noncomputable section

/-- The two-branch test against every set of exceptions in the lower quarter: the proof of
`ds_mixed_test_of`, which uses only `A ⊆ dsTargetSet X`. -/
theorem ed4_test_of {τm τp : DSTable} {c : ℝ} (hGap : ds4Gap τm τp c) : ed4Test τm τp c := by
  intro H p
  obtain ⟨X₁, hX₁, hGapAt⟩ := hGap H p
  refine ⟨X₁, hX₁, ?_⟩
  intro X hX A hA
  have hSupp : ∀ n ∈ A, n ≤ Y X := by
    intro n hn
    have h2 := (mem_filter.mp (hA hn)).1
    exact (mem_Icc.mp (mem_Icc.mpr (Exc.mem_sumFailures.mp h2).1)).2
  let f₁ := dsWC (ds4W τm false) X
  let g₁ := srf₀ X p.primeSide
  let f₂ := ds4fR τm X p.primeSide
  let g₂ := dsWC (ds4W τp true) X
  let conjA (k : ℕ) := (starRingEnd ℂ) (gridFourier (Aℤ A) (P X) k)
  let t₁ (k : ℕ) := expSum f₁ (Y X) (α_k X k) * expSum g₁ (Y X) (α_k X k) * conjA k
  let t₂ (k : ℕ) := expSum f₂ (Y X) (α_k X k) * expSum g₂ (Y X) (α_k X k) * conjA k
  have h₁ : ∑ k ∈ grid (P X), t₁ k = (P X : ℂ) * ∑ n ∈ A, addCount f₁ g₁ (Y X) n :=
    test_inversion f₁ g₁ X A hSupp
  have h₂ : ∑ k ∈ grid (P X), t₂ k = (P X : ℂ) * ∑ n ∈ A, addCount f₂ g₂ (Y X) n :=
    test_inversion f₂ g₂ X A hSupp
  have hCoeff : (∑ n ∈ A, addCount f₁ g₁ (Y X) n).re - (∑ n ∈ A, addCount f₂ g₂ (Y X) n).re ≤
      m A * (-(c * x X)) := by
    rw [Complex.re_sum, Complex.re_sum, ← sum_sub_distrib]
    exact (sum_le_sum (fun n hn => hGapAt X hX n (hA hn))).trans_eq
      (by simp [m, nsmul_eq_mul])
  have hP0 : (0 : ℝ) < (P X : ℝ) := grid_pos X
  have hre₁ : (∑ k ∈ grid (P X), t₁ k).re =
      (P X : ℝ) * (∑ n ∈ A, addCount f₁ g₁ (Y X) n).re := by
    rw [h₁, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hre₂ : (∑ k ∈ grid (P X), t₂ k).re =
      (P X : ℝ) * (∑ n ∈ A, addCount f₂ g₂ (Y X) n).re := by
    rw [h₂, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hb₁ : ∀ k, -(t₁ k).re ≤
      dsMixed (ds4PrimeWhole X p) (ds4W τm false) X k * ‖gridFourier (Aℤ A) (P X) k‖ := by
    intro k
    have h := (neg_le_abs (t₁ k).re).trans (Complex.abs_re_le_norm (t₁ k))
    have e : ‖t₁ k‖ =
        dsMixed (ds4PrimeWhole X p) (ds4W τm false) X k * ‖gridFourier (Aℤ A) (P X) k‖ := by
      simp only [t₁, conjA, f₁, g₁, dsMixed, ds4PrimeWhole, dsWhat, srF₀, norm_mul,
        Complex.norm_conj]
      ring
    exact h.trans_eq e
  have hb₂ : ∀ k, (t₂ k).re ≤
      dsMixed (ds4RWhole τm X p) (ds4W τp true) X k * ‖gridFourier (Aℤ A) (P X) k‖ := by
    intro k
    have h := (le_abs_self (t₂ k).re).trans (Complex.abs_re_le_norm (t₂ k))
    have e : ‖t₂ k‖ =
        dsMixed (ds4RWhole τm X p) (ds4W τp true) X k * ‖gridFourier (Aℤ A) (P X) k‖ := by
      simp only [t₂, conjA, f₂, g₂, dsMixed, ds4RWhole, ds4FR, dsWhat, norm_mul,
        Complex.norm_conj]
    exact h.trans_eq e
  unfold srAvg
  rw [← add_div]
  apply (le_div_iff₀ hP0).mpr
  calc c * x X * m A * (P X : ℝ)
      ≤ -(∑ k ∈ grid (P X), t₁ k).re + (∑ k ∈ grid (P X), t₂ k).re := by
        rw [hre₁, hre₂]
        nlinarith only [mul_le_mul_of_nonneg_left hCoeff hP0.le]
    _ = ∑ k ∈ grid (P X), (-(t₁ k).re + (t₂ k).re) := by
        rw [Complex.re_sum, Complex.re_sum, sum_add_distrib, sum_neg_distrib]
    _ ≤ ∑ k ∈ grid (P X),
          (dsMixed (ds4PrimeWhole X p) (ds4W τm false) X k * ‖gridFourier (Aℤ A) (P X) k‖ +
            dsMixed (ds4RWhole τm X p) (ds4W τp true) X k * ‖gridFourier (Aℤ A) (P X) k‖) :=
        sum_le_sum fun k _ => add_le_add (hb₁ k) (hb₂ k)
    _ = _ := sum_add_distrib


/-- The low arcs of the prime factor against energy targets. -/
theorem ed4_prime_low (H : DirichletLZerosOnLine) (k : ℕ) : ed4Low ds4PrimeWhole k := by
  intro p
  obtain ⟨Xl, hXl, hLow⟩ := sr_low_arc_of H p.primeSide
  obtain ⟨Xb, -, hB⟩ := ps_log_budget_of 1 (1 / 200) (10 * k) (by norm_num)
  refine ⟨max Xl (max Xb k), hXl.trans (le_max_left _ _), fun X hX A hA => ?_⟩
  have hXl' : Xl ≤ X := (le_max_left _ _).trans hX
  have hXb' : Xb ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hkX : k ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hX3 : 3 ≤ X := hXl.trans hXl'
  have hX1 : 1 ≤ X := by omega
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX1)
  have hCard : x X ^ p.a ≤ effSize k A := targets_effSize hA
  have hCount := spectrum_size7 hX3 hkX hA.2.1 (targets_subset hA)
  have hexp : 2 * srEps p.primeSide + srNu p.primeSide / 2 + 1 / 100 ≤ p.a := by
    have h1 := eps_le p
    have h2 := p.gap
    have h3 : ds4Theta = 83 / 641 := rfl
    rw [nu_eq p]
    linarith
  have h := low_arc_mean_le7 hX3 hexp hCard hCount (hLow X hXl')
  refine h.trans ?_
  have hbud : L X ^ (10 * k) ≤ x X ^ (1 / 200 : ℝ) := by simpa using hB X hXb'
  have hx100 : 0 < x X ^ (1 / 100 : ℝ) := Real.rpow_pos_of_pos hx _
  rw [div_le_iff₀ hx100]
  calc x X * L X ^ (10 * k) ≤ x X * x X ^ (1 / 200 : ℝ) := mul_le_mul_of_nonneg_left hbud hx.le
    _ = x X ^ ((1 - 1 / 200 : ℝ) + 1 / 100) := by
        rw [show ((1 - 1 / 200 : ℝ) + 1 / 100) = 1 + 1 / 200 by norm_num,
          Real.rpow_add hx, Real.rpow_one]
    _ = x X ^ (1 - 1 / 200 : ℝ) * x X ^ (1 / 100 : ℝ) := Real.rpow_add hx _ _

/-- Abel summation against the profile: a bound for the prefix sums of
`unitDensity d - model R₀` at `α`, uniform in the prefix length, bounds `F_R(α) - St_d(α)`. -/
lemma profile_diff_le2 {τ : DSTable} {X : ℕ} (p : DS4Params) {Cρ : ℝ}
    (hρn : ∀ n : ℕ, 0 ≤ ds4Rho τ X n ∧ ds4Rho τ X n ≤ Cρ ∧ (ds4Rho τ X n ≠ 0 → X / 8 < n ∧ n ≤ X))
    (hρv : (∑ n ∈ Icc 1 (Y X), |ds4Rho τ X (n + 1) - ds4Rho τ X n|) ≤ Cρ)
    (hX : 1 ≤ X) (d : ℕ) (α : ℝ) {E : ℝ} (hE0 : 0 ≤ E)
    (hpre : ∀ N : ℕ, 1 ≤ N → N ≤ Y X →
      ‖expSum (unitDensity d) N α - expSum (model (srR₀ X p.primeSide)) N α‖ ≤ E) :
    ‖ds4RWhole τ X p α - ds4RStep τ X d α‖ ≤ 2 * Cρ * E := by
  set ρ : ℕ → ℂ := fun n => ((ds4Rho τ X n : ℝ) : ℂ) with hρdef
  set a : ℕ → ℂ := fun n => (unitDensity d n - model (srR₀ X p.primeSide) n) * e (n * α)
    with hadef
  -- the difference is a profile-weighted sum
  have hdiff : ds4RWhole τ X p α - ds4RStep τ X d α = ∑ n ∈ Icc 1 (Y X), ρ n * a n := by
    simp only [ds4RWhole, ds4RStep, ds4FR, ds4StepR, ds4StepRk, expSum, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    simp only [ds4fR, hn, if_true, hρdef, hadef, model]
    push_cast
    ring
  -- prefix sums
  have hA : ∀ n : ℕ, n ≤ Y X → ‖∑ j ∈ range n, a (j + 1)‖ ≤ E := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, sum_range_zero, norm_zero]; exact hE0
    · have e1 : ∑ j ∈ range n, a (j + 1) = expSum (unitDensity d) n α -
          expSum (model (srR₀ X p.primeSide)) n α := by
        rw [← sum_Icc_one_eq' a n]
        simp only [hadef, expSum, ← sum_sub_distrib, sub_mul]
      rw [e1]
      exact hpre n hpos hn
  have hρY : ρ (Y X) = 0 := by
    simp only [hρdef]
    by_contra h
    have h' : ds4Rho τ X (Y X) ≠ 0 := fun h0 => h (by rw [h0]; simp)
    have := ((hρn (Y X)).2.2 h').2
    unfold Y at this
    omega
  have hρ0 : ρ 0 = 0 := by
    simp only [hρdef]
    by_contra h
    have h' : ds4Rho τ X 0 ≠ 0 := fun h0 => h (by rw [h0]; simp)
    have := ((hρn 0).2.2 h').1
    omega
  have hvar : ∑ n ∈ range (Y X), ‖ρ (n + 1) - ρ n‖ ≤ 2 * Cρ := by
    have h1 : ∑ n ∈ range (Y X), ‖ρ (n + 1) - ρ n‖ ≤
        ‖ρ 1 - ρ 0‖ + ∑ n ∈ Icc 1 (Y X), ‖ρ (n + 1) - ρ n‖ := by
      have hY1 : 1 ≤ Y X := by unfold Y; omega
      rw [sum_Icc_one_eq' (fun n => ‖ρ (n + 1) - ρ n‖),
        show Y X = (Y X - 1) + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [zero_add]
      have : 0 ≤ ‖ρ (Y X - 1 + 1 + 1) - ρ (Y X - 1 + 1)‖ := norm_nonneg _
      linarith
    have h2 : ∑ n ∈ Icc 1 (Y X), ‖ρ (n + 1) - ρ n‖ =
        ∑ n ∈ Icc 1 (Y X), |ds4Rho τ X (n + 1) - ds4Rho τ X n| := by
      refine sum_congr rfl fun n _ => ?_
      simp only [hρdef]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h3 : ‖ρ 1 - ρ 0‖ ≤ Cρ := by
      rw [hρ0, sub_zero]
      simp only [hρdef, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (hρn 1).1]
      exact (hρn 1).2.1
    rw [h2] at h1
    linarith
  have hsum : ∑ n ∈ Icc 1 (Y X), ρ n * a n = -∑ n ∈ range (Y X),
      (ρ (n + 1) - ρ n) * (∑ j ∈ range n, a (j + 1)) := by
    rw [sum_Icc_one_eq' (fun n => ρ n * a n), abel_range ρ a, hρY, zero_mul, zero_sub]
  rw [hdiff, hsum, norm_neg]
  calc ‖∑ n ∈ range (Y X), (ρ (n + 1) - ρ n) * ∑ j ∈ range n, a (j + 1)‖ ≤
        ∑ n ∈ range (Y X), ‖ρ (n + 1) - ρ n‖ * E := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hA n (mem_range.mp hn).le) (norm_nonneg _)
    _ = (∑ n ∈ range (Y X), ‖ρ (n + 1) - ρ n‖) * E := by rw [sum_mul]
    _ ≤ (2 * Cρ) * E := mul_le_mul_of_nonneg_right hvar hE0

/-- PLAN Lemma W4 (the low arcs of the overshoot factor; `DsA2.low_core`) for energy targets: the
proof never uses the target set. -/
lemma ed4_low_core (hreg : ds4_rho_regular) {τ : DSTable} (hτ : ds4TableOK τ) (k : ℕ)
    (p : DS4Params) {C : ℝ} {K : ℕ} (hC : 0 < C)
    (hwin : sr2Eventually fun X => ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ srBmin X p.primeSide →
      gridMean (P X) (srWitness X (grid (P X)) d (srBmin X p.primeSide / x X))
          (ds4RStep τ X d) ≤
        C * x X * L X ^ K * (srBmin X p.primeSide / x X + x X ^ (-(1 / 8 : ℝ)))) :
    sr2Eventually fun X => ∀ A : Finset ℕ, ED4Targets X p k A →
      gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k)
        (ds4RWhole τ X p) ≤ x X ^ (1 - (1 / 200 : ℝ)) := by
  obtain ⟨Xw, hXw, hwinX⟩ := hwin
  obtain ⟨Cρ, hCρ, hρ⟩ := hreg
  obtain ⟨Xρ, hXρ, hρX⟩ := hρ τ hτ
  obtain ⟨Cm, hCm, hpre⟩ := prefix_arc_le
  obtain ⟨Xm, hXm, hpreX⟩ := hpre p.primeSide
  set D₀ : ℝ := 2 * Cρ * (7 + Cm) with hD₀
  obtain ⟨Xa, -, hBa⟩ := ps_log_budget_of (8 * C) (1 / 10) K (by norm_num)
  obtain ⟨Xb, -, hBb⟩ := ps_log_budget_of (4 * D₀ ^ 2) (1 / 2) 6 (by norm_num)
  refine ⟨max (max Xw Xρ) (max Xm (max Xa Xb)),
    hXw.trans ((le_max_left _ _).trans (le_max_left _ _)), fun X hX A _ => ?_⟩
  simp only [max_le_iff] at hX
  obtain ⟨⟨hxw, hxρ⟩, hxm, hxa, hxb⟩ := hX
  have hX3 : 3 ≤ X := hXw.trans hxw
  have hX1 : 1 ≤ X := by omega
  have hx1 : 1 ≤ x X := one_le_x hX1
  have hx : 0 < x X := zero_lt_one.trans_le hx1
  have hL1 : 1 ≤ L X := one_le_L hX1
  have hL0 : 0 ≤ L X := zero_le_one.trans hL1
  set Bm := srBmin X p.primeSide with hBmdef
  have hBm : Bm = x X ^ (1 / 60 : ℝ) := by
    rw [hBmdef, srBmin, nu_eq]
    norm_num
  have hBm0 : 0 < Bm := hBm ▸ Real.rpow_pos_of_pos hx _
  have hR₀ : (srR₀ X p.primeSide : ℝ) ≤ x X ^ (1 / 30 : ℝ) := by
    unfold srR₀
    rw [nu_eq]
    exact Nat.floor_le (Real.rpow_nonneg hx.le _)
  obtain ⟨hρn, hρv⟩ := hρX X hxρ
  set M := ⌊Bm⌋₊ with hMdef
  set w := Bm / x X with hwdef
  set low := (grid (P X)).filter fun k => ¬ Bm ≤ B_k X k with hlowdef
  set qk : ℕ → ℕ := fun k => (chosenArc X k).val.q with hqk
  set D : ℝ := D₀ * L X ^ 3 * x X ^ (1 / 20 : ℝ) with hD
  have hx20 : 0 ≤ x X ^ (1 / 20 : ℝ) := Real.rpow_nonneg hx.le _
  have hL3 : 1 ≤ L X ^ 3 := one_le_pow₀ hL1
  -- pointwise: the step of a low-arc point, its witness set, the comparison
  have hpoint : ∀ k ∈ low, qk k ∈ Icc 1 M ∧ k ∈ srWitness X (grid (P X)) (qk k) w ∧
      ‖ds4RWhole τ X p (α_k X k)‖ ^ 2 ≤
        2 * ‖ds4RStep τ X (qk k) (α_k X k)‖ ^ 2 + 2 * D ^ 2 := by
    intro k hk
    obtain ⟨hkg, hklow⟩ := mem_filter.mp hk
    obtain ⟨hq1, hqlt, htorus⟩ := low_arc_witness hX3 hklow
    have harc : Arc (Q X) (α_k X k) (chosenArc X k).val := (chosenArc X k).property hX3
    have hqM : qk k ≤ M := Nat.le_floor hqlt.le
    have hq60 : ((qk k : ℕ) : ℝ) ≤ x X ^ (1 / 60 : ℝ) := hBm ▸ hqlt.le
    have hqR : qk k ≤ srR₀ X p.primeSide := by
      unfold srR₀
      rw [nu_eq]
      exact Nat.le_floor (hq60.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
    have hq3 : ((qk k : ℕ) : ℝ) ^ 3 ≤ x X ^ (1 / 20 : ℝ) := by
      calc ((qk k : ℕ) : ℝ) ^ 3 ≤ (x X ^ (1 / 60 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hq60 3
        _ = x X ^ (1 / 20 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
            norm_num
    have hE : ∀ N : ℕ, 1 ≤ N → N ≤ Y X →
        ‖expSum (unitDensity (qk k)) N (α_k X k) -
            expSum (model (srR₀ X p.primeSide)) N (α_k X k)‖ ≤
          (7 + Cm) * L X ^ 3 * x X ^ (1 / 20 : ℝ) := by
      intro N hN _
      refine (hpreX X hxm _ _ harc hqR N hN).trans ?_
      have h30 : x X ^ (1 / 30 : ℝ) ≤ x X ^ (1 / 20 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have ha : 7 * ((qk k : ℕ) : ℝ) ^ 3 ≤ 7 * (L X ^ 3 * x X ^ (1 / 20 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hq3.trans (le_mul_of_one_le_left hx20 hL3)) (by norm_num)
      have hb : Cm * L X ^ 3 * (srR₀ X p.primeSide : ℝ) ≤ Cm * L X ^ 3 * x X ^ (1 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_left (hR₀.trans h30) (by positivity)
      linarith only [ha, hb]
    have hdiff := profile_diff_le2 p hρn hρv hX1 (qk k) (α_k X k)
      (by positivity : 0 ≤ (7 + Cm) * L X ^ 3 * x X ^ (1 / 20 : ℝ)) hE
    have hD' : ‖ds4RWhole τ X p (α_k X k) - ds4RStep τ X (qk k) (α_k X k)‖ ≤ D := by
      refine hdiff.trans_eq ?_
      rw [hD, hD₀]
      ring
    have htri : ‖ds4RWhole τ X p (α_k X k)‖ ≤ ‖ds4RStep τ X (qk k) (α_k X k)‖ + D := by
      calc ‖ds4RWhole τ X p (α_k X k)‖
          = ‖ds4RStep τ X (qk k) (α_k X k) +
              (ds4RWhole τ X p (α_k X k) - ds4RStep τ X (qk k) (α_k X k))‖ := by
            rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right hD' _)
    refine ⟨mem_Icc.mpr ⟨hq1, hqM⟩, mem_filter.mpr ⟨hkg, htorus⟩, ?_⟩
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hsq, sq_nonneg (‖ds4RStep τ X (qk k) (α_k X k)‖ - D)]
  -- summation over the low arcs
  have hsum : ∑ k ∈ low, ‖ds4RWhole τ X p (α_k X k)‖ ^ 2 ≤
      2 * ∑ q ∈ Icc 1 M, ∑ k ∈ srWitness X (grid (P X)) q w,
          ‖ds4RStep τ X q (α_k X k)‖ ^ 2 + (low.card : ℝ) * (2 * D ^ 2) := by
    calc ∑ k ∈ low, ‖ds4RWhole τ X p (α_k X k)‖ ^ 2
        ≤ ∑ k ∈ low, (2 * ‖ds4RStep τ X (qk k) (α_k X k)‖ ^ 2 + 2 * D ^ 2) :=
          sum_le_sum fun k hk => (hpoint k hk).2.2
      _ = 2 * ∑ k ∈ low, ‖ds4RStep τ X (qk k) (α_k X k)‖ ^ 2 + (low.card : ℝ) * (2 * D ^ 2) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          have hcover := sum_le_sum_cover low (Icc 1 M) (fun q => srWitness X (grid (P X)) q w) qk
            (fun q k => ‖ds4RStep τ X q (α_k X k)‖ ^ 2) (fun _ _ => sq_nonneg _)
            (fun k hk => ⟨(hpoint k hk).1, (hpoint k hk).2.1⟩)
          linarith only [hcover]
  have hP : 0 < (P X : ℝ) := by unfold P; positivity
  have hcard : (low.card : ℝ) ≤ (P X : ℝ) := by
    have h := card_le_card (filter_subset (fun k => ¬ Bm ≤ B_k X k) (grid (P X)))
    rw [grid, card_range] at h
    exact_mod_cast h
  have hwinq : ∀ q ∈ Icc 1 M,
      (∑ k ∈ srWitness X (grid (P X)) q w, ‖ds4RStep τ X q (α_k X k)‖ ^ 2) / (P X : ℝ) ≤
        C * x X * L X ^ K * (w + x X ^ (-(1 / 8 : ℝ))) := by
    intro q hq
    obtain ⟨hq1, hqM⟩ := mem_Icc.mp hq
    have hqB : (q : ℝ) ≤ Bm := (Nat.cast_le.mpr hqM).trans (Nat.floor_le hBm0.le)
    exact hwinX X hxw q hq1 hqB
  have hmean : gridMean (P X) low (ds4RWhole τ X p) ≤
      2 * ((M : ℝ) * (C * x X * L X ^ K * (w + x X ^ (-(1 / 8 : ℝ))))) + 2 * D ^ 2 := by
    have h1 : gridMean (P X) low (ds4RWhole τ X p) =
        (∑ k ∈ low, ‖ds4RWhole τ X p (α_k X k)‖ ^ 2) / (P X : ℝ) := rfl
    rw [h1]
    calc (∑ k ∈ low, ‖ds4RWhole τ X p (α_k X k)‖ ^ 2) / (P X : ℝ)
        ≤ (2 * ∑ q ∈ Icc 1 M, ∑ k ∈ srWitness X (grid (P X)) q w,
            ‖ds4RStep τ X q (α_k X k)‖ ^ 2 + (low.card : ℝ) * (2 * D ^ 2)) / (P X : ℝ) :=
          div_le_div_of_nonneg_right hsum hP.le
      _ = 2 * ∑ q ∈ Icc 1 M, (∑ k ∈ srWitness X (grid (P X)) q w,
            ‖ds4RStep τ X q (α_k X k)‖ ^ 2) / (P X : ℝ) +
            (low.card : ℝ) / (P X : ℝ) * (2 * D ^ 2) := by
          rw [add_div, mul_div_assoc, sum_div]
          ring
      _ ≤ 2 * ∑ _q ∈ Icc 1 M, C * x X * L X ^ K * (w + x X ^ (-(1 / 8 : ℝ))) +
            1 * (2 * D ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum hwinq) (by norm_num))
            (mul_le_mul_of_nonneg_right ((div_le_one hP).mpr hcard) (by positivity))
      _ = _ := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, one_mul]
  have hBa' : 8 * C * L X ^ K ≤ x X ^ (1 / 10 : ℝ) := by
    have h := hBa X hxa
    rwa [abs_of_pos (by positivity : (0 : ℝ) < 8 * C)] at h
  have hBb' : 4 * D₀ ^ 2 * L X ^ 6 ≤ x X ^ (1 / 2 : ℝ) := by
    have h := hBb X hxb
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * D₀ ^ 2)] at h
  have hsub : ((srSpec X A).filter fun k => ¬ Bm ≤ B_k X k) ⊆ low :=
    filter_subset_filter _ (by unfold srSpec; exact filter_subset _ _)
  calc gridMean (P X) ((srSpec X A).filter fun k => ¬ Bm ≤ B_k X k) (ds4RWhole τ X p)
      ≤ gridMean (P X) low (ds4RWhole τ X p) := Rows.gridMean_mono (P X) hsub _
    _ ≤ _ := hmean
    _ ≤ _ := low_numeric hx1 hL0 hC hBm (Nat.floor_le hBm0.le) hBa' hBb'

/-- For `X ≥ 4`: `0 < B_min`, the width `B_min / x` is at most `1/2`, and a step `d ≤ B_min` is
at most `X` with `max (B_min/x) (d/x) = B_min/x`. -/
lemma bmin_facts (p : DS4Params) {X : ℕ} (hX : 4 ≤ X) :
    0 ≤ srBmin X p.primeSide / x X ∧ srBmin X p.primeSide / x X ≤ 1 / 2 ∧
      ∀ d : ℕ, (d : ℝ) ≤ srBmin X p.primeSide → d ≤ X ∧
        max (srBmin X p.primeSide / x X) ((d : ℝ) / x X) = srBmin X p.primeSide / x X := by
  have hX1 : 1 ≤ X := by omega
  have hx1 : 1 ≤ x X := one_le_x hX1
  have hx : 0 < x X := zero_lt_one.trans_le hx1
  set Bm := srBmin X p.primeSide with hBmdef
  have hBm : Bm = x X ^ (1 / 60 : ℝ) := by
    rw [hBmdef, srBmin, nu_eq]
    norm_num
  have hBm0 : 0 < Bm := hBm ▸ Real.rpow_pos_of_pos hx _
  -- `B_min ≤ √x ≤ x/2` for `x ≥ 4`
  have hBsqrt : Bm ≤ Real.sqrt (x X) := by
    rw [hBm, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hx4 : (4 : ℝ) ≤ x X := by
    change (4 : ℝ) ≤ (X : ℝ)
    exact_mod_cast hX
  have hsqrt : Real.sqrt (x X) ≤ x X / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith only [hx4]
  refine ⟨div_nonneg hBm0.le hx.le, ?_, fun d hdB => ⟨?_, ?_⟩⟩
  · rw [div_le_iff₀ hx]
    linarith only [hBsqrt, hsqrt]
  · have h : (d : ℝ) ≤ x X := hdB.trans (hBsqrt.trans (hsqrt.trans (half_le_self hx.le)))
    have h' : (d : ℝ) ≤ (X : ℝ) := h
    exact_mod_cast h'
  · exact max_eq_left (div_le_div_of_nonneg_right hdB hx.le)

/-- The low arcs of the overshoot factor against energy targets, from `ds4_R_window`
(`ds_R_low_of_window`). -/
theorem ed4_R_low (hW : ds4_R_window) (hreg : ds4_rho_regular) (H : DirichletLZerosOnLine)
    (τ : DSTable) (hτ : ds4TableOK τ) (k : ℕ) : ed4Low (ds4RWhole τ) k := by
  intro p
  obtain ⟨C, K, hC, hwin⟩ := hW H τ hτ
  refine ed4_low_core hreg (K := K) hτ k p hC ⟨4, by norm_num, fun X hX d hd hdB => ?_⟩
  obtain ⟨hw0, hw2, hsteps⟩ := bmin_facts p hX
  obtain ⟨hdX, hmax⟩ := hsteps d hdB
  have h := hwin X d (by omega) hd hdX (srBmin X p.primeSide / x X) (grid (P X))
    (ds4RStep τ X d) hw0 hw2 (subset_refl _)
    (fun k _ => by linarith only [norm_nonneg (ds4RStep τ X d (α_k X k))])
  rwa [hmax] at h

open private upper_subset_grid average_squared from Goldbach.SieveRangePieces

/-- `ds_typeI_mass_of` with the spectrum size `1/(η^(2k) M_k)` and the level energy of the
`2k`-th moment; the Type I level bound does not involve the targets. -/
theorem ed4_typeI_mass (hLevel : ds4_typeI_level) (τ : DSTable) (hτ : ds4TableOK τ) (plus : Bool)
    (k : ℕ) (hk : 1 ≤ k) : ed4TypeMass (ds4TypeI τ plus) k := by
  intro p₃
  let p := p₃.primeSide
  have heps := SieveRangePieces.eps_pos p
  obtain ⟨Xt, _, ht⟩ := hLevel τ hτ plus p₃
  obtain ⟨Xe, _, he⟩ := level_energy7 (srEps p) heps k hk
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of 2 (srEps p) (10 * k) heps
  refine ⟨max Xt (max Xe Xl), by omega, ?_⟩
  intro X hX A hA hAY
  have hX3 : 3 ≤ X := by omega
  obtain ⟨hkX, heX⟩ := he X (by omega)
  have hx := SieveRangePieces.one_lt_x hX3
  have hx0 := zero_lt_one.trans hx
  let U := srUpper X A (srBmin X p)
  let S := x X ^ (ds4Level + srR p)
  let E := x X ^ srEps p
  let R := x X ^ (ds4Theta + 2 * srR p) / effSize k A
  let T := 1 / srBmin X p + 1 / effSize k A
  have hM := effSize_pos (k := k) hA
  have hB1 := SieveRangePieces.bmin_ge_one hX3 p
  have hB0 := zero_lt_one.trans_le hB1
  have hL0 := zero_lt_one.trans_le (SieveRangePieces.one_le_L hX3)
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hηk : 0 < srEta X ^ (2 * k) := pow_pos hη _
  have hRT : 0 ≤ R + T := by
    dsimp only [R, T]
    positivity
  have hcard : (U.card : ℝ) / P X ≤ 1 / (srEta X ^ (2 * k) * effSize k A) := by
    apply le_trans _ (spectrum_size7 hX3 hkX hA hAY)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (card_filter_le _ _)
  have hsquare : S ^ 2 = x X ^ (1 + (ds4Theta + 2 * srR p)) := by
    dsimp only [S]
    rw [← Real.rpow_mul_natCast hx0.le]
    congr 1
    norm_num [ds4Level, ds4Theta]
    ring
  have hconstant : S ^ 2 * ((U.card : ℝ) / P X) ≤
      (x X ^ (1 + srEps p) / srEta X ^ (2 * k)) * R := by
    calc
      _ ≤ S ^ 2 * (1 / (srEta X ^ (2 * k) * effSize k A)) :=
        mul_le_mul_of_nonneg_left hcard (sq_nonneg _)
      _ = (x X / srEta X ^ (2 * k)) * R := by
        rw [hsquare, Real.rpow_add hx0, Real.rpow_one]
        dsimp only [R]
        field_simp
      _ ≤ _ := by
        have hp : x X ≤ x X ^ (1 + srEps p) := by
          calc
            _ = x X ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith only [heps])
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp hηk.le)
          (by dsimp only [R]; positivity)
  have hsmall : 2 / srEta X ^ (2 * k) ≤ E := by
    calc
      _ = 2 * L X ^ (10 * k) := div_eta_pow X k 2
      _ ≤ _ := by simpa using hl X (by omega)
  have hpow : E ^ 2 * x X ^ (1 + srEps p) = x X ^ (1 + 3 * srEps p) := by
    dsimp only [E]
    rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
    congr 1
    norm_num
    ring
  have hfinal : (2 / srEta X ^ (2 * k)) * x X ^ (1 + 3 * srEps p) ≤
      x X ^ (1 + 4 * srEps p) := by
    calc
      _ ≤ E * x X ^ (1 + 3 * srEps p) :=
        mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hx0.le _)
      _ = _ := by
        dsimp only [E]
        rw [← Real.rpow_add hx0]
        congr 1
        ring
  calc
    _ ≤ 2 * E ^ 2 * (S ^ 2 * ((U.card : ℝ) / P X) +
        srAvg X U (fun l => (x X / B_k X l) ^ 2)) := by
      apply average_squared U (ds4TypeI τ plus X p₃) E S
      intro l hl
      exact ht X (by omega) l (upper_subset_grid X A _ hl) (mem_filter.mp hl).2
    _ ≤ 2 * E ^ 2 * ((x X ^ (1 + srEps p) / srEta X ^ (2 * k)) * R +
        (x X ^ (1 + srEps p) / srEta X ^ (2 * k)) * T) :=
      mul_le_mul_of_nonneg_left (add_le_add hconstant (heX A hA hAY _ hB1)) (by positivity)
    _ = ((2 / srEta X ^ (2 * k)) * x X ^ (1 + 3 * srEps p)) * (R + T) := by
      rw [← hpow]
      ring
    _ ≤ x X ^ (1 + 4 * srEps p) * (R + T) := mul_le_mul_of_nonneg_right hfinal hRT
    _ = _ := by dsimp only [R, T]; ring


end
end EnergyDS4
end Goldbach
