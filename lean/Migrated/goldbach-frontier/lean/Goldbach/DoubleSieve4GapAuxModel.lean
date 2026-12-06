import Goldbach.DoubleSieve4Defs
import Goldbach.SieveRange4GapAuxModel
import Batteries.Tactic.OpenPrivate

/-! # Double sieve 4, module G2: pointwise comparison and the two model coefficients

Parametrized copy of `DoubleSieveGapAuxModel` (exponent `83/641` in place of `2/15`).

* `ds4_pointwise_of`: at an exception of the lower quarter,
  `(W⁻ * Λ)(n) - (R * W⁺)(n) ≤ 8000 √x L^3` (Lemma P3; `R = R₂ + R₅ ≤ 2000 log x` by
  `ds4_R_basic`, so the constant doubles from `4000` to `8000`).
* `ds4_model_minus_of`: the stage-4 model coefficient on `(X/4, X/2]` (copy of
  `sr4_model_coefficient_of`; margin `θ/2 - ν - 2ε = 83/1282 - 1/30 - 2ε > 0`).
* `ds4_model_plus_of`: the overshoot model against the majorant, by Abel summation of the class sums
  of `W⁺` against the profile `ρ = ρ₂ + ρ₅` (step b).

Generic tools: Abel summation, the reflection `j ↦ n - j` onto the majorant support `(X/2, X]`. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace DoubleSieve4Gap

open SieveRangeGap (log_X_le_L)

lemma nu_eq (p : DS4Params) : srNu p.primeSide = 1 / 30 :=
  SieveRange2GapShell.nu_eq p.layoutProxy

lemma eps_le (p : DS4Params) : srEps p.primeSide ≤ 1 / 60000 :=
  SieveRange2GapShell.eps_le p.layoutProxy

lemma theta_eq : ds4Theta = 83 / 641 := rfl

lemma dsIv_false (X : ℕ) : dsIv false X = srI X := by simp [dsIv, dsLo, dsHi, srI]

lemma dsIv_true (X : ℕ) : dsIv true X = Ioc (X / 2) X := by simp [dsIv, dsLo, dsHi]

lemma target_mem {X n : ℕ} (hn : n ∈ dsTargetSet X) :
    (X ≤ n ∧ n ≤ 2 * X) ∧ Even n ∧ (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∧
      X < n ∧ n ≤ X + X / 4 := by
  obtain ⟨h1, h2⟩ := mem_filter.mp hn
  obtain ⟨a, b, c⟩ := Exc.mem_sumFailures.mp h1
  exact ⟨a, b, c, h2⟩

/-! ## Abel summation -/

lemma abel_identity {R : Type*} [CommRing R] (a f : ℕ → R) (lo : ℕ) :
    ∀ d : ℕ, ∑ k ∈ Ioc lo (lo + d), a k * f k =
      (∑ k ∈ Ioc lo (lo + d), a k) * f (lo + d) -
        ∑ k ∈ Ico lo (lo + d), (∑ i ∈ Ioc lo k, a i) * (f (k + 1) - f k)
  | 0 => by simp
  | d + 1 => by
    rw [show lo + (d + 1) = (lo + d) + 1 by ring, sum_Ioc_succ_top (by omega),
      sum_Ioc_succ_top (by omega), sum_Ico_succ_top (by omega), abel_identity a f lo d]
    ring

lemma abel_bound (a : ℕ → ℂ) (f : ℕ → ℝ) {lo hi : ℕ} (hlh : lo ≤ hi) {B : ℝ}
    (hB : ∀ y, lo ≤ y → y ≤ hi → ‖∑ k ∈ Ioc lo y, a k‖ ≤ B) :
    ‖∑ k ∈ Ioc lo hi, a k * (f k : ℂ)‖ ≤
      B * (|f hi| + ∑ k ∈ Ico lo hi, |f (k + 1) - f k|) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlh
  rw [abel_identity a (fun k => (f k : ℂ)) lo d]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add, mul_sum]
  refine add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB _ (by omega) le_rfl) (abs_nonneg _)
  · obtain ⟨h1, h2⟩ := mem_Ico.mp hk
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB k h1 h2.le) (abs_nonneg _)

lemma abel_bound_real (a f : ℕ → ℝ) {lo hi : ℕ} (hlh : lo ≤ hi) {B : ℝ}
    (hB : ∀ y, lo ≤ y → y ≤ hi → |∑ k ∈ Ioc lo y, a k| ≤ B) :
    |∑ k ∈ Ioc lo hi, a k * f k| ≤ B * (|f hi| + ∑ k ∈ Ico lo hi, |f (k + 1) - f k|) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlh
  rw [abel_identity a f lo d]
  refine (abs_sub _ _).trans ?_
  rw [mul_add, mul_sum]
  refine add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB _ (by omega) le_rfl) (abs_nonneg _)
  · obtain ⟨h1, h2⟩ := mem_Ico.mp hk
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB k h1 h2.le) (abs_nonneg _)

/-! ## Reflection onto the majorant support -/

lemma sum_shift_plus {M : Type*} [AddCommMonoid M] {X n : ℕ} (hn : X ≤ n) (T : Finset ℕ)
    (h : ℕ → M) (hT : ∀ k ∈ Ioc (X / 2) X, n - k ∈ T)
    (hz : ∀ j ∈ T, n - j ∉ Ioc (X / 2) X → h j = 0) :
    ∑ j ∈ T, h j = ∑ k ∈ Ioc (X / 2) X, h (n - k) := by
  have hinj : Set.InjOn (fun k => n - k) (Ioc (X / 2) X : Set ℕ) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, mem_Ioc] at hu hv
    simp only at huv
    omega
  rw [← sum_image (f := h) hinj]
  symm
  refine sum_subset (fun j hj => ?_) (fun j hjT hjI => hz j hjT ?_)
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    exact hT k hk
  · intro hmem
    apply hjI
    refine mem_image.mpr ⟨n - j, hmem, ?_⟩
    have := mem_Ioc.mp hmem
    omega

lemma addCount_plus {W : DSWeight} {X n : ℕ} (hn1 : X < n) (hn2 : n ≤ 2 * X)
    (hsupp : ∀ k, k ∉ dsIv true X → W X k = 0) (F : ℕ → ℂ) :
    addCount F (dsWC W X) (Y X) n = ∑ k ∈ Ioc (X / 2) X, F (n - k) * (W X k : ℂ) := by
  unfold addCount
  refine (sum_shift_plus (X := X) (n := n) hn1.le _ _ ?_ ?_).trans (sum_congr rfl fun k hk => ?_)
  · intro k hk
    have := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by unfold Y; omega⟩, by omega,
      by unfold Y; omega⟩
  · intro j _ hj
    simp only [dsWC]
    rw [hsupp _ (by rwa [dsIv_true])]
    simp
  · have := mem_Ioc.mp hk
    simp only [dsWC]
    rw [show n - (n - k) = k by omega]

lemma sum_plus_real {W : DSWeight} {X n : ℕ} (hn1 : X < n) (hn2 : n ≤ 2 * X)
    (hsupp : ∀ k, k ∉ dsIv true X → W X k = 0) (F : ℕ → ℝ) :
    ∑ j ∈ Icc 1 (Y X), F j * W X (n - j) = ∑ k ∈ Ioc (X / 2) X, F (n - k) * W X k := by
  refine (sum_shift_plus (X := X) (n := n) hn1.le _ _ ?_ ?_).trans (sum_congr rfl fun k hk => ?_)
  · intro k hk
    have := mem_Ioc.mp hk
    exact mem_Icc.mpr ⟨by omega, by unfold Y; omega⟩
  · intro j _ hj
    rw [hsupp _ (by rwa [dsIv_true])]
    simp
  · have := mem_Ioc.mp hk
    rw [show n - (n - k) = k by omega]

/-- The variation of `k ↦ ρ(n - k)` on `[X/2, X)` is part of the total variation of `ρ`. -/
lemma variation_shift (ρ : ℕ → ℝ) {X n : ℕ} (hn1 : X < n) (hn2 : n ≤ 2 * X) :
    ∑ k ∈ Ico (X / 2) X, |ρ (n - (k + 1)) - ρ (n - k)| ≤
      ∑ j ∈ Icc 1 (Y X), |ρ (j + 1) - ρ j| := by
  have hinj : Set.InjOn (fun k => n - (k + 1)) (Ico (X / 2) X : Set ℕ) := by
    intro u hu v hv huv
    rw [Finset.mem_coe, mem_Ico] at hu hv
    simp only at huv
    omega
  have hre : ∑ k ∈ Ico (X / 2) X, |ρ (n - (k + 1)) - ρ (n - k)| =
      ∑ j ∈ (Ico (X / 2) X).image (fun k => n - (k + 1)), |ρ (j + 1) - ρ j| := by
    rw [sum_image hinj]
    refine sum_congr rfl fun k hk => ?_
    have := mem_Ico.mp hk
    rw [show n - (k + 1) + 1 = n - k by omega, abs_sub_comm]
  rw [hre]
  refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => abs_nonneg _)
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
  have := mem_Ico.mp hk
  exact mem_Icc.mpr ⟨by omega, by unfold Y; omega⟩

/-- Abel summation of a sequence with uniformly small prefix sums on `(X/2, X]` against the
reflected profile `k ↦ ρ(n - k)`. -/
lemma abel_profile (a : ℕ → ℂ) (ρ : ℕ → ℝ) {X n : ℕ} (hn1 : X < n) (hn2 : n ≤ 2 * X)
    {B C : ℝ} (hB : ∀ y, X / 2 ≤ y → y ≤ X → ‖∑ k ∈ Ioc (X / 2) y, a k‖ ≤ B)
    (hρ : ∀ j, |ρ j| ≤ C) (hvar : ∑ j ∈ Icc 1 (Y X), |ρ (j + 1) - ρ j| ≤ C) :
    ‖∑ k ∈ Ioc (X / 2) X, a k * (ρ (n - k) : ℂ)‖ ≤ B * (2 * C) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (X / 2) le_rfl (Nat.div_le_self _ _))
  refine (abel_bound a (fun k => ρ (n - k)) (Nat.div_le_self _ _) hB).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hB0
  have := variation_shift ρ hn1 hn2
  linarith [hρ (n - X)]

lemma abel_profile_real (a : ℕ → ℝ) (ρ : ℕ → ℝ) {X n : ℕ} (hn1 : X < n) (hn2 : n ≤ 2 * X)
    {B C : ℝ} (hB : ∀ y, X / 2 ≤ y → y ≤ X → |∑ k ∈ Ioc (X / 2) y, a k| ≤ B)
    (hρ : ∀ j, |ρ j| ≤ C) (hvar : ∑ j ∈ Icc 1 (Y X), |ρ (j + 1) - ρ j| ≤ C) :
    |∑ k ∈ Ioc (X / 2) X, a k * ρ (n - k)| ≤ B * (2 * C) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (X / 2) le_rfl (Nat.div_le_self _ _))
  refine (abel_bound_real a (fun k => ρ (n - k)) (Nat.div_le_self _ _) hB).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hB0
  have := variation_shift ρ hn1 hn2
  linarith [hρ (n - X)]

end DoubleSieve4Gap

open DoubleSieve4Gap
open SieveRangeGap (log_X_le_L)

/-! ## Lemma P3: the pointwise comparison -/

theorem ds4_pointwise_of : ds4_pointwise := by
  intro τm τp hSm hSp hRb hτm
  obtain ⟨Xm, hXm, hm⟩ := hSm
  obtain ⟨Xp, _, hp⟩ := hSp
  obtain ⟨Xr, _, hr⟩ := hRb τm hτm
  refine ⟨8000, by norm_num, max Xm (max Xp Xr), hXm.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hX₀ : 1 ≤ X := by omega
  obtain ⟨⟨hnX, hn2X⟩, -, hfail, hnlo, hnhi⟩ := target_mem hn
  have hmX := hm X (by omega)
  have hpX := hp X (by omega)
  have hrX := hr X (by omega)
  set ℓ := Real.log (x X) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_natCast_nonneg X
  let S := (Icc 1 (Y X)).filter (fun j => j < n ∧ n - j ≤ Y X)
  have hterm : ∀ j ∈ S, ds4W τm false X j * ArithmeticFunction.vonMangoldt (n - j) -
      ds4R τm X j * ds4W τp true X (n - j) ≤ 2000 * ℓ * Exc.npL (n - j) := by
    intro j hj
    have hR0 : 0 ≤ ds4R τm X j := add_nonneg (hrX j).1 (hrX j).2.1
    have hR1 : ds4R τm X j ≤ 2000 * ℓ := (hrX j).2.2.1
    have hWp0 := (hpX (n - j)).2.1
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt (n - j) :=
      ArithmeticFunction.vonMangoldt_nonneg
    have hnp0 := Exc.npL_nonneg (n - j)
    by_cases hjI : j ∈ dsIv false X
    · have hjI' := mem_Ioc.mp (show j ∈ Ioc (X / 4) (X / 2) by rwa [dsIv_false] at hjI)
      have hk : n - j ∈ dsIv true X := by
        rw [dsIv_true]
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      by_cases hjp : j.Prime
      · have hq : ¬ (n - j).Prime := fun hq =>
          hfail ⟨j, n - j, hjp, hq, Nat.add_sub_of_le (by omega)⟩
        rw [(hmX j).2.2.1 hjI hjp, ← Exc.npL_of_not_prime hq]
        nlinarith [mul_nonneg hR0 hWp0, mul_nonneg hℓ0 hnp0]
      · have hWR := (hmX j).2.2.2.1 hjp
        have hΛ : ArithmeticFunction.vonMangoldt (n - j) ≤
            ds4W τp true X (n - j) + Exc.npL (n - j) := by
          by_cases hq : (n - j).Prime
          · have hnp : Exc.npL (n - j) = 0 := by simp [Exc.npL, hq]
            rw [hnp, add_zero, (hpX (n - j)).2.2.2.1 hk hq,
              ArithmeticFunction.vonMangoldt_apply_prime hq]
            have hk' := mem_Ioc.mp (show n - j ∈ Ioc (X / 2) X by rwa [dsIv_true] at hk)
            exact Real.log_le_log (by exact_mod_cast (show 0 < n - j by omega))
              (by unfold x; exact_mod_cast hk'.2)
          · rw [← Exc.npL_of_not_prime hq]
            linarith
        have h1 : ds4W τm false X j * ArithmeticFunction.vonMangoldt (n - j) ≤
            ds4R τm X j * ArithmeticFunction.vonMangoldt (n - j) :=
          mul_le_mul_of_nonneg_right hWR hΛ0
        have h2 : ds4R τm X j * ArithmeticFunction.vonMangoldt (n - j) ≤
            ds4R τm X j * (ds4W τp true X (n - j) + Exc.npL (n - j)) :=
          mul_le_mul_of_nonneg_left hΛ hR0
        have h3 : ds4R τm X j * Exc.npL (n - j) ≤ 2000 * ℓ * Exc.npL (n - j) :=
          mul_le_mul_of_nonneg_right hR1 hnp0
        nlinarith
    · rw [(hmX j).1 hjI, zero_mul, zero_sub]
      nlinarith [mul_nonneg hR0 hWp0, mul_nonneg hℓ0 hnp0]
  have hnp : (∑ j ∈ S, Exc.npL (n - j)) ≤ ∑ k ∈ Ioc 0 (Y X), Exc.npL k := by
    have hinj : Set.InjOn (fun j => n - j) (S : Set ℕ) := by
      intro u hu v hv heq
      have hu' := (mem_filter.mp (show u ∈ S from hu)).2.1
      have hv' := (mem_filter.mp (show v ∈ S from hv)).2.1
      dsimp only at heq
      omega
    rw [← sum_image (f := Exc.npL) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => Exc.npL_nonneg k)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    obtain ⟨hjn, htop⟩ := (mem_filter.mp hj).2
    exact mem_Ioc.mpr ⟨by omega, htop⟩
  have hYlog : Real.log (Y X : ℝ) ≤ L X := by
    rw [PowerSavingGap.cast_Y, L]
    linarith
  have hL1 := PowerSavingGap.one_le_L X
  have hsq : 0 ≤ Real.sqrt (x X) := Real.sqrt_nonneg _
  have hsum : (addCount (dsWC (ds4W τm false) X) vM (Y X) n).re -
      (addCount (fun j => ((ds4R τm X j : ℝ) : ℂ)) (dsWC (ds4W τp true) X) (Y X) n).re =
      ∑ j ∈ S, (ds4W τm false X j * ArithmeticFunction.vonMangoldt (n - j) -
        ds4R τm X j * ds4W τp true X (n - j)) := by
    unfold addCount
    rw [Complex.re_sum, Complex.re_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [dsWC, vM, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hsum]
  calc
    _ ≤ ∑ j ∈ S, 2000 * ℓ * Exc.npL (n - j) := sum_le_sum hterm
    _ = 2000 * ℓ * ∑ j ∈ S, Exc.npL (n - j) := by rw [mul_sum]
    _ ≤ 2000 * ℓ * (2 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ)) :=
      mul_le_mul_of_nonneg_left (hnp.trans (Exc.sum_npL_le (by unfold Y; omega)))
        (by positivity)
    _ ≤ 2000 * L X * (2 * (2 * Real.sqrt (x X)) * L X) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (log_X_le_L hX₀) (by norm_num)) ?_
        (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (PowerSavingGap.sqrt_Y_le X) (by norm_num))
        hYlog (Real.log_natCast_nonneg _) (by positivity)
    _ = 8000 * Real.sqrt (x X) * L X ^ 2 := by ring
    _ ≤ 8000 * Real.sqrt (x X) * L X ^ 3 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [sq_nonneg (L X)]

/-! ## Model coefficient of the minorant -/

open private weighted_density_sum weight_budget one_le_cutoff from Goldbach.SieveRangeGap

theorem ds4_model_minus_of (hClasses : ds4_classes) : ds4_model_minus := by
  intro H τ hτ hSigns p
  obtain ⟨Xs, hXs, hsign⟩ := hSigns
  obtain ⟨Xc, _, hclass⟩ := hClasses H τ hτ false p
  obtain ⟨Xw, _, hweight⟩ := weight_budget p.primeSide
  refine ⟨max Xs (max Xc Xw), hXs.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hsupp : ∀ j, j ∉ srI X → ds4W τ false X j = 0 := fun j hj =>
    (hsign X (by omega) j).1 (by rwa [dsIv_false])
  let R := srR₀ X p.primeSide
  let E := x X ^ (1 - ds4Theta / 2 + srEps p.primeSide)
  have hnorm := SieveRange4Gap.model_error_of_classes (W := ds4W τ false) hX₀ hn hsupp
    (one_le_cutoff hX₀ p.primeSide) (E := E) (fun d hd => by
      have := hclass X (by omega) d n (X / 4) (X / 2) (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
        (by simp [dsLo]) (by omega) (by simp [dsHi])
      exact this)
  calc
    _ ≤ ‖addCount (dsWC (ds4W τ false) X) (model R) (Y X) n -
        ((dsMassIv (ds4W τ false) X (X / 4) (X / 2) * singularTrunc R n : ℝ) : ℂ)‖ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm
        (addCount (dsWC (ds4W τ false) X) (model R) (Y X) n -
          ((dsMassIv (ds4W τ false) X (X / 4) (X / 2) * singularTrunc R n : ℝ) : ℂ))
    _ ≤ weightTotal R * E := hnorm
    _ ≤ x X ^ (srNu p.primeSide + srEps p.primeSide) * E :=
      mul_le_mul_of_nonneg_right (hweight X (by omega)) (by
        dsimp [E]
        positivity)
    _ = _ := by
      dsimp only [E]
      rw [← Real.rpow_add hx]
      congr 1
      ring

/-! ## Model coefficient of the overshoot against the majorant -/

theorem ds4_model_plus_of (hClasses : ds4_classes) (hRho : ds4_rho_regular) : ds4_model_plus := by
  intro H τm τp hτm hτp hSigns p
  obtain ⟨C, hC, hRhoAt⟩ := hRho
  obtain ⟨Xρ, hXρ, hρ⟩ := hRhoAt τm hτm
  obtain ⟨Xs, _, hsign⟩ := hSigns
  obtain ⟨Xc, _, hclass⟩ := hClasses H τp hτp true p
  obtain ⟨Xw, _, hweight⟩ := weight_budget p.primeSide
  obtain ⟨Xb, _, hbudget⟩ := ps_log_budget_of (2 * C) (srEps p.primeSide) 0
    (SieveRangeShell.eps_pos p.primeSide)
  refine ⟨max Xρ (max Xs (max Xc (max Xw Xb))), hXρ.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  obtain ⟨⟨hnX, hn2X⟩, -, -, hnlo, hnhi⟩ := target_mem hn
  have hn1 : 1 ≤ n := by omega
  let W : ℕ → ℝ := ds4W τp true X
  let ρ : ℕ → ℝ := ds4Rho τm X
  let R := srR₀ X p.primeSide
  let E := x X ^ (1 - ds4Theta / 2 + srEps p.primeSide)
  have hsupp : ∀ k, k ∉ dsIv true X → ds4W τp true X k = 0 := fun k hk =>
    (hsign X (by omega) k).1 hk
  obtain ⟨hρpt, hvar⟩ := hρ X (by omega)
  have hρabs : ∀ j, |ρ j| ≤ C := fun j =>
    abs_le.mpr ⟨by linarith [(hρpt j).1], (hρpt j).2.1⟩
  have hR : 1 ≤ R := one_le_cutoff hX₀ p.primeSide
  -- the class error of one modulus
  let inner (d : ℕ) : ℂ := ∑ k ∈ Ioc (X / 2) X,
    ((if k ≡ n [MOD d] then (W k : ℂ) else 0) - (W k : ℂ) * dens d n) * (ρ (n - k) : ℂ)
  have hinner : ∀ d ∈ Icc 1 R, ‖inner d‖ ≤ E * (2 * C) := by
    intro d hd
    refine abel_profile _ ρ hnlo hn2X (fun y hy1 hy2 => ?_) hρabs hvar
    have hcl := hclass X (by omega) d n (X / 2) y (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
      (by simp [dsLo]) hy1 (by simpa [dsHi] using hy2)
    have heq : ∑ k ∈ Ioc (X / 2) y,
        ((if k ≡ n [MOD d] then (W k : ℂ) else 0) - (W k : ℂ) * dens d n) =
        classSum (dsWC (ds4W τp true) X) (X / 2) y d n -
          (dsMassIv (ds4W τp true) X (X / 2) y : ℂ) * dens d n := by
      simp only [classSum, dsWC, dsMassIv, Complex.ofReal_sum, sum_sub_distrib, sum_filter,
        sum_mul, W]
    rw [heq]
    exact hcl
  -- expansion of the left side over the moduli
  have hE1 : addCount (fun j => ((ds4Rho τm X j * modelR R j : ℝ) : ℂ))
      (dsWC (ds4W τp true) X) (Y X) n = ∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) *
        ∑ k ∈ Ioc (X / 2) X, (if k ≡ n [MOD d] then (W k : ℂ) else 0) * (ρ (n - k) : ℂ) := by
    rw [addCount_plus hnlo hn2X hsupp]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by have := mem_Ioc.mp hk; omega
    simp only [modelR, Complex.ofReal_mul, Complex.ofReal_sum, sum_filter, mul_sum, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    by_cases hdk : d ∣ n - k
    · have hmod : k ≡ n [MOD d] := (Nat.modEq_iff_dvd' hkn).mpr hdk
      simp only [hdk, hmod, if_true, W, ρ]
      ring
    · have hmod : ¬ k ≡ n [MOD d] := fun h => hdk ((Nat.modEq_iff_dvd' hkn).mp h)
      simp only [hdk, hmod, if_false, W, ρ]
      simp
  have hJ : ∑ j ∈ Icc 1 (Y X), ds4Rho τm X j * ds4W τp true X (n - j) =
      ∑ k ∈ Ioc (X / 2) X, ρ (n - k) * W k :=
    sum_plus_real hnlo hn2X hsupp (ds4Rho τm X)
  have hE2 : ((singularTrunc R n * ∑ j ∈ Icc 1 (Y X), ds4Rho τm X j * ds4W τp true X (n - j) :
      ℝ) : ℂ) = ∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) *
        ∑ k ∈ Ioc (X / 2) X, ((W k : ℂ) * dens d n) * (ρ (n - k) : ℂ) := by
    rw [hJ, Complex.ofReal_mul, ← weighted_density_sum hR hn1, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [Complex.ofReal_sum, mul_assoc, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have hdiff : addCount (fun j => ((ds4Rho τm X j * modelR R j : ℝ) : ℂ))
      (dsWC (ds4W τp true) X) (Y X) n -
      ((singularTrunc R n * ∑ j ∈ Icc 1 (Y X), ds4Rho τm X j * ds4W τp true X (n - j) :
        ℝ) : ℂ) = ∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) * inner d := by
    rw [hE1, hE2, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    ring
  have hnormd : ‖∑ d ∈ Icc 1 R, (modelWeight R d : ℂ) * inner d‖ ≤
      weightTotal R * (E * (2 * C)) := by
    rw [weightTotal, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hinner d hd) (abs_nonneg _)
  have h2C : 2 * C ≤ x X ^ srEps p.primeSide := by
    have := hbudget X (by omega)
    simpa [abs_of_pos (show 0 < 2 * C by positivity)] using this
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  calc
    _ ≤ ‖addCount (fun j => ((ds4Rho τm X j * modelR R j : ℝ) : ℂ))
          (dsWC (ds4W τp true) X) (Y X) n -
        ((singularTrunc R n * ∑ j ∈ Icc 1 (Y X), ds4Rho τm X j * ds4W τp true X (n - j) :
          ℝ) : ℂ)‖ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm
        (addCount (fun j => ((ds4Rho τm X j * modelR R j : ℝ) : ℂ))
          (dsWC (ds4W τp true) X) (Y X) n -
        ((singularTrunc R n * ∑ j ∈ Icc 1 (Y X), ds4Rho τm X j * ds4W τp true X (n - j) :
          ℝ) : ℂ))
    _ ≤ weightTotal R * (E * (2 * C)) := by rw [hdiff]; exact hnormd
    _ ≤ x X ^ (srNu p.primeSide + srEps p.primeSide) * (E * x X ^ srEps p.primeSide) :=
      mul_le_mul (hweight X (by omega)) (mul_le_mul_of_nonneg_left h2C hE0)
        (by positivity) (by positivity)
    _ = _ := by
      dsimp only [E]
      rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      ring

end
end Goldbach
