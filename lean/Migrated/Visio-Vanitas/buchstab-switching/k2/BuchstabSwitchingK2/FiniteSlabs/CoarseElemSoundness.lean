import BuchstabSwitchingK2.FiniteSlabs.CoarseTypes
import BuchstabSwitchingK2.FiniteSlabs.GridInterval

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Elementary Function & Prime-Grid Soundness (`CoarseElemSoundness.lean`)

Proves from first principles (ZERO sorry, ZERO Mathlib-heavy analytic imports):
- `logRatI_mem`, `logRatI_mem_of_le`, `expNegI_mem`, `expSciHiRat_mem`,
- `floorExpLe8_eq`, `isPrimeTrial_iff_prime`, `checkOddPrimes2980_sound`,
- `sciIterMul_mem`, `checkGridBinsRange_get`, `checkGridMass4Range_get`, `smallPrimesInBin_spec`,
- auxiliary positivity/threshold lemmas used by `CoarseBinSoundness`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators

/-! ## 1. Certified `S18` Helpers and Alternating / Artanh Analytical Bounds -/

lemma coarse_S18_pos : (0 : ℤ) < S18 := by decide
lemma coarse_S18_real_pos : (0 : ℝ) < (S18 : ℝ) := by exact_mod_cast coarse_S18_pos
lemma coarse_S18_eq_pow : (S18 : ℝ) = (10 : ℝ) ^ (18 : ℤ) := by
  unfold S18; norm_num

private lemma log2I_mem_local : GridI.Mem (Real.log 2) log2I := by
  unfold GridI.Mem log2I SCALE
  dsimp only
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : Real.exp ((6931471805 : ℤ) / (10000000000 : ℤ) : ℝ) ≤
        (109050773266 / 100000000000 : ℝ) ^ 8 := by
      apply exp_upper_of_dyadic 8 12 (by decide) (by decide)
      · rw [abs_of_nonneg (by norm_num)]; norm_num
      · rw [abs_of_nonneg (by norm_num)]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num
    exact h1.trans (by norm_num)
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have h2 : (1090507732668 / 1000000000000 : ℝ) ^ 8 ≤
        Real.exp ((6931471806 : ℤ) / (10000000000 : ℤ) : ℝ) := by
      apply exp_lower_of_dyadic 8 12 (by decide) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    exact le_trans (by norm_num) h2

/-- Alternating Taylor enclosure for `exp (-y)` at any `y ≥ 0` and any `n : ℕ`:
    `0 ≤ (-1)^n * (Real.exp (-y) - ∑ m ∈ Finset.range n, (-y)^m / m!)`. -/
theorem exp_neg_alt_taylor_sign (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (-1 : ℝ) ^ n * (Real.exp (-y) - ∑ m ∈ Finset.range n, (-y) ^ m / (m.factorial : ℝ)) := by
  induction n generalizing y with
  | zero =>
    simp [(Real.exp_pos (-y)).le]
  | succ k ih =>
    let f : ℝ → ℝ := fun t =>
      (-1 : ℝ) ^ (k + 1) * (Real.exp (-t) - ∑ m ∈ Finset.range (k + 1), (-t) ^ m / (m.factorial : ℝ))
    have hf0 : f 0 = 0 := by
      dsimp only [f]
      rw [neg_zero, Real.exp_zero, Finset.sum_range_succ']
      simp
    have hderiv : ∀ t : ℝ, HasDerivAt f
        ((-1 : ℝ) ^ k * (Real.exp (-t) - ∑ m ∈ Finset.range k, (-t) ^ m / (m.factorial : ℝ))) t := by
      intro t
      have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
        have hc := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        simpa only [Function.comp_def, mul_neg, mul_one] using hc
      have hsum : HasDerivAt (fun u : ℝ => ∑ m ∈ Finset.range (k + 1), (-u) ^ m / (m.factorial : ℝ))
          (-∑ m ∈ Finset.range k, (-t) ^ m / (m.factorial : ℝ)) t := by
        have hstep : HasDerivAt (fun u : ℝ => ∑ m ∈ Finset.range (k + 1), (-u) ^ m / (m.factorial : ℝ))
            (∑ m ∈ Finset.range (k + 1),
              if m = 0 then (0 : ℝ) else -((-t) ^ (m - 1) / ((m - 1).factorial : ℝ))) t := by
          apply HasDerivAt.fun_sum
          intro m _
          cases m with
          | zero =>
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
            exact hasDerivAt_const t (1 : ℝ)
          | succ j =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hp : HasDerivAt (fun u : ℝ => (-u) ^ (j + 1))
                (((j + 1 : ℕ) : ℝ) * (-t) ^ j * (-1)) t :=
              (hasDerivAt_pow (j + 1) (-t)).comp t (hasDerivAt_neg t)
            have hd := hp.div_const ((j + 1).factorial : ℝ)
            convert hd using 1
            rw [Nat.factorial_succ, Nat.cast_mul]
            have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
            field_simp [hj1, hfac]
        have hsum_eq :
            (∑ m ∈ Finset.range (k + 1),
              if m = 0 then (0 : ℝ) else -((-t) ^ (m - 1) / ((m - 1).factorial : ℝ))) =
            -∑ m ∈ Finset.range k, (-t) ^ m / (m.factorial : ℝ) := by
          rw [Finset.sum_range_succ']
          simp [Finset.sum_neg_distrib]
        rwa [hsum_eq] at hstep
      have hsub := (h1.sub hsum).const_mul ((-1 : ℝ) ^ (k + 1))
      convert hsub using 1
      rw [pow_succ]
      ring
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      · exact (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      · intro t ht
        rw [(hderiv t).deriv]
        exact ih (le_of_lt (by simpa [interior_Ici] using ht))
    have hge : f 0 ≤ f y := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    rwa [hf0] at hge

/-- Exact integral enclosure for `Real.log ((1 + u) / (1 - u))` on `0 ≤ u < 1` at order `N`:
    `2 * ∑_{m < N} u^{2m+1} / (2m+1) ≤ log((1+u)/(1-u)) ≤ 2 * ∑_{m < N} u^{2m+1} / (2m+1) + 2 * u^{2N+1} / ((2N+1) * (1 - u^2))`. -/
theorem log_one_add_div_one_sub_bounds (N : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (2 * ∑ m ∈ Finset.range N, u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) ≤
      Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      (2 * ∑ m ∈ Finset.range N, u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) +
        2 * u ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - u ^ 2)) := by
  have h1u : 0 < 1 - u := by linarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  let g : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) - 2 * ∑ m ∈ Finset.range N, t ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g (2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have hpt : 0 < 1 + t := by linarith
    have hmt : 0 < 1 - t := by linarith
    have hlog1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      have h : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      simpa using h.log hpt.ne'
    have hlog2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 / (1 - t))) t := by
      have h : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h' := h.log hmt.ne'
      convert h' using 1; ring
    have hlogq : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
      have heq : (fun x : ℝ => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds t]
          (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) := by
        filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < t by linarith) (show t < 1 by linarith)] with x hx
        exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])
      have hd := (hlog1.sub hlog2).congr_of_eventuallyEq heq
      convert hd using 1
      have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp [hpt.ne', hmt.ne', h1t2]; ring
    have hpoly : HasDerivAt
        (fun x : ℝ => 2 * ∑ m ∈ Finset.range N, x ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ))
        (2 * ∑ m ∈ Finset.range N, t ^ (2 * m)) t := by
      have h1 : HasDerivAt
          (fun x : ℝ => ∑ m ∈ Finset.range N, x ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ))
          (∑ m ∈ Finset.range N, t ^ (2 * m)) t := by
        apply HasDerivAt.fun_sum
        intro m _
        have hp := (hasDerivAt_pow (2 * m + 1) t).div_const ((2 * m + 1 : ℕ) : ℝ)
        simp only [Nat.add_sub_cancel] at hp
        convert hp using 1
        have hnz : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hnz]
      exact h1.const_mul 2
    have hgeom : (1 - t ^ 2) * (∑ m ∈ Finset.range N, t ^ (2 * m)) = 1 - t ^ (2 * N) := by
      have h := geom_sum_mul (t ^ 2) N
      have hpow : ∀ m, (t ^ 2) ^ m = t ^ (2 * m) := fun m => by rw [← pow_mul]
      simp_rw [hpow] at h
      linarith
    have hsub := hlogq.sub hpoly
    convert hsub using 1
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1t2]
    linarith
  -- Lower bound: `g' ≥ 0` on `[0, u]` ⇒ `g 0 ≤ g u`
  constructor
  · have hmono : MonotoneOn g (Set.Icc 0 u) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hg_deriv t (interior_subset ht)).hasDerivWithinAt
      · intro t ht
        have htm := interior_subset ht
        have ht1 : t < 1 := lt_of_le_of_lt htm.2 hu1
        have hden : 0 < 1 - t ^ 2 := by nlinarith [htm.1]
        exact div_nonneg (mul_nonneg zero_le_two (pow_nonneg htm.1 _)) hden.le
    have hle : g 0 ≤ g u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    rw [hg0] at hle
    dsimp only [g] at hle
    linarith
  · -- Upper bound: `h(t) = 2 * t^{2N+1} / ((2N+1) * (1 - u^2)) - g(t)` has `h'(t) ≥ 0` on `[0, u]`!
    let h : ℝ → ℝ := fun t => 2 * t ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - u ^ 2)) - g t
    have hh0 : h 0 = 0 := by simp [h, hg0]
    have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt h (2 * t ^ (2 * N) / (1 - u ^ 2) - 2 * t ^ (2 * N) / (1 - t ^ 2)) t := by
      intro t ht
      have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - u ^ 2)))
          (2 * t ^ (2 * N) / (1 - u ^ 2)) t := by
        have hp := ((hasDerivAt_pow (2 * N + 1) t).const_mul 2).div_const (((2 * N + 1 : ℕ) : ℝ) * (1 - u ^ 2))
        simp only [Nat.add_sub_cancel] at hp
        convert hp using 1
        have hnz : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hnz, h1u2.ne']
      exact h1.sub (hg_deriv t ht)
    have hmono : MonotoneOn h (Set.Icc 0 u) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      · exact fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hh_deriv t (interior_subset ht)).hasDerivWithinAt
      · intro t ht
        have htm := interior_subset ht
        have hsq : t ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ htm.1 htm.2 2
        have h1t2 : 0 < 1 - t ^ 2 := by linarith
        have hdiv : 2 * t ^ (2 * N) / (1 - t ^ 2) ≤ 2 * t ^ (2 * N) / (1 - u ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg zero_le_two (pow_nonneg htm.1 _)) h1u2 (by linarith)
        linarith
    have hle : h 0 ≤ h u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    rw [hh0] at hle
    dsimp only [h, g] at hle
    linarith

/-! ## 2. Soundness of `logRatI`, `expNegI`, and `expSciHiRat` -/

private lemma logReduce2_spec (fuel num den k2 : ℕ) :
    let res := logReduce2 fuel num den k2
    res.1 = den * 2 ^ (res.2 - k2) ∧ k2 ≤ res.2 := by
  induction fuel generalizing den k2 with
  | zero => simp [logReduce2]
  | succ f ih =>
    unfold logReduce2
    split_ifs with h
    · have ⟨h1, h2⟩ := ih (2 * den) (k2 + 1)
      refine ⟨?_, by omega⟩
      rw [h1]
      have hsub : (logReduce2 f num (2 * den) (k2 + 1)).2 - k2 =
          ((logReduce2 f num (2 * den) (k2 + 1)).2 - (k2 + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · simp

lemma ceilDiv_le_of_le_mul {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ c * b) :
    ceilDiv a b ≤ c := by
  lift a to ℕ using ha
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = ((n + 1 : ℕ) : ℤ) := ⟨(b - 1).toNat, by omega⟩
  have hcd : ceilDiv (a : ℤ) ((n + 1 : ℕ) : ℤ) = (((a + n) / (n + 1) : ℕ) : ℤ) := rfl
  rw [hcd]
  have hc_nn : 0 ≤ c := by nlinarith
  lift c to ℕ using hc_nn
  have hmul : a ≤ c * (n + 1) := by exact_mod_cast hab
  have hlt : a + n < (n + 1) * (c + 1) := by nlinarith
  exact_mod_cast Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hlt)

lemma mulNonneg_ediv_mem {x y : ℝ} {aLo aHi bLo bHi : ℤ}
    (ha0 : 0 ≤ aLo) (hb0 : 0 ≤ bLo)
    (hx : GridI.Mem x ⟨aLo, aHi⟩) (hy : GridI.Mem y ⟨bLo, bHi⟩) :
    GridI.Mem (x * y) ⟨(aLo * bLo) / SCALE, ceilDiv (aHi * bHi) SCALE⟩ := by
  have hS := SCALE_real_pos
  unfold GridI.Mem at hx hy ⊢; dsimp only at hx hy ⊢
  have haR : (0 : ℝ) ≤ (aLo : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast ha0) hS.le
  have hbR : (0 : ℝ) ≤ (bLo : ℝ) / (SCALE : ℝ) := div_nonneg (by exact_mod_cast hb0) hS.le
  have hx0 : 0 ≤ x := haR.trans hx.1
  have hy0 : 0 ≤ y := hbR.trans hy.1
  constructor
  · have h1 := div_le_div_of_nonneg_right (ediv_real_le (aLo * bLo) SCALE_pos) hS.le
    have h2 : ((aLo * bLo : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) =
        ((aLo : ℝ) / (SCALE : ℝ)) * ((bLo : ℝ) / (SCALE : ℝ)) := by push_cast; ring
    exact h1.trans (h2.le.trans (mul_le_mul hx.1 hy.1 hbR hx0))
  · have h1 := div_le_div_of_nonneg_right (le_ceilDiv_real (aHi * bHi) SCALE_pos) hS.le
    have h2 : ((aHi * bHi : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) =
        ((aHi : ℝ) / (SCALE : ℝ)) * ((bHi : ℝ) / (SCALE : ℝ)) := by push_cast; ring
    exact (mul_le_mul hx.2 hy.2 hy0 (hx0.trans hx.2)).trans (h2.symm.le.trans h1)

private lemma logArtanhLoop_spec (rem m : ℕ) (u : ℝ) (_hu0 : 0 ≤ u)
    (u2Lo u2Hi curLo curHi sumLo sumHi : ℤ)
    (hu2 : GridI.Mem (u ^ 2) ⟨u2Lo, u2Hi⟩) (hu20 : 0 ≤ u2Lo)
    (hcur : GridI.Mem (2 * u ^ (2 * m - 1)) ⟨curLo, curHi⟩) (hcur0 : 0 ≤ curLo)
    (hm1 : 1 ≤ m)
    (hsum : GridI.Mem (2 * ∑ k ∈ Finset.range m, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) ⟨sumLo, sumHi⟩) :
    GridI.Mem (2 * ∑ k ∈ Finset.range (m + rem), u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
      ⟨(logArtanhLoop rem m u2Lo u2Hi curLo curHi sumLo sumHi).1,
       (logArtanhLoop rem m u2Lo u2Hi curLo curHi sumLo sumHi).2⟩ := by
  induction rem generalizing m curLo curHi sumLo sumHi with
  | zero => simpa [logArtanhLoop] using hsum
  | succ r ih =>
    unfold logArtanhLoop
    dsimp only
    have hS := SCALE_real_pos
    have hnext_mul : GridI.Mem (2 * u ^ (2 * (m + 1) - 1))
        ⟨(curLo * u2Lo) / SCALE, ceilDiv (curHi * u2Hi) SCALE⟩ := by
      have hm_eq : 2 * u ^ (2 * (m + 1) - 1) = (2 * u ^ (2 * m - 1)) * u ^ 2 := by
        have he : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
        rw [he, pow_add]; ring
      rw [hm_eq]
      exact mulNonneg_ediv_mem hcur0 hu20 hcur hu2
    have hnext0 : 0 ≤ (curLo * u2Lo) / SCALE := Int.ediv_nonneg (mul_nonneg hcur0 hu20) SCALE_nonneg
    have hodd_pos : (0 : ℤ) < ((2 * m + 1 : ℕ) : ℤ) := by positivity
    have hoddR_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have hterm : GridI.Mem (2 * u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ))
        ⟨((curLo * u2Lo) / SCALE) / ((2 * m + 1 : ℕ) : ℤ),
         ceilDiv (ceilDiv (curHi * u2Hi) SCALE) ((2 * m + 1 : ℕ) : ℤ)⟩ := by
      have hidx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hidx] at hnext_mul
      unfold GridI.Mem at hnext_mul ⊢
      dsimp only at hnext_mul ⊢
      constructor
      · have h1 := ediv_real_le ((curLo * u2Lo) / SCALE) hodd_pos
        have h2 : (((curLo * u2Lo) / SCALE : ℤ) : ℝ) / (((2 * m + 1 : ℕ) : ℤ) : ℝ) / (SCALE : ℝ) ≤
            (2 * u ^ (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℝ) := by
          rw [div_right_comm]
          exact div_le_div_of_nonneg_right hnext_mul.1 (by exact_mod_cast hoddR_pos.le)
        have h3 : ((((curLo * u2Lo) / SCALE / ((2 * m + 1 : ℕ) : ℤ) : ℤ) : ℝ)) / (SCALE : ℝ) ≤
            (((curLo * u2Lo) / SCALE : ℤ) : ℝ) / (((2 * m + 1 : ℕ) : ℤ) : ℝ) / (SCALE : ℝ) :=
          div_le_div_of_nonneg_right h1 hS.le
        exact h3.trans h2
      · have h1 := le_ceilDiv_real (ceilDiv (curHi * u2Hi) SCALE) hodd_pos
        have h2 : (2 * u ^ (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℝ) ≤
            ((ceilDiv (curHi * u2Hi) SCALE : ℤ) : ℝ) / (SCALE : ℝ) / ((2 * m + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnext_mul.2 hoddR_pos.le
        rw [div_right_comm] at h2
        have h3 : ((ceilDiv (curHi * u2Hi) SCALE : ℤ) : ℝ) / (((2 * m + 1 : ℕ) : ℤ) : ℝ) / (SCALE : ℝ) ≤
            ((ceilDiv (ceilDiv (curHi * u2Hi) SCALE) ((2 * m + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) :=
          div_le_div_of_nonneg_right h1 hS.le
        exact h2.trans (by simpa using h3)
    have hsum_next : GridI.Mem (2 * ∑ k ∈ Finset.range (m + 1), u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
        ⟨sumLo + ((curLo * u2Lo) / SCALE) / ((2 * m + 1 : ℕ) : ℤ),
         sumHi + ceilDiv (ceilDiv (curHi * u2Hi) SCALE) ((2 * m + 1 : ℕ) : ℤ)⟩ := by
      have heq : 2 * ∑ k ∈ Finset.range (m + 1), u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) =
          (2 * ∑ k ∈ Finset.range m, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) +
            2 * u ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ, mul_add, mul_div_assoc]
      rw [heq]
      unfold GridI.Mem at hsum hterm ⊢; dsimp only at hsum hterm ⊢
      constructor
      · rw [Int.cast_add, add_div]; exact add_le_add hsum.1 hterm.1
      · rw [Int.cast_add, add_div]; exact add_le_add hsum.2 hterm.2
    have hstep := ih (m + 1) _ _ _ _ hnext_mul hnext0 (by omega) hsum_next
    have heq2 : m + 1 + r = m + (r + 1) := by omega
    rwa [heq2] at hstep

private lemma powU2Hi_spec (k : ℕ) (x u2 : ℝ) (hx0 : 0 ≤ x) (hu20 : 0 ≤ u2) (u2Hi curHi : ℤ)
    (hu2 : u2 ≤ (u2Hi : ℝ) / (SCALE : ℝ))
    (hcur : x ≤ (curHi : ℝ) / (SCALE : ℝ)) :
    x * u2 ^ k ≤ (logRatI.powU2Hi u2Hi k curHi : ℝ) / (SCALE : ℝ) := by
  induction k generalizing x curHi with
  | zero => simpa [logRatI.powU2Hi] using hcur
  | succ m ih =>
    unfold logRatI.powU2Hi
    have hS := SCALE_real_pos
    have hcur0 : 0 ≤ (curHi : ℝ) / (SCALE : ℝ) := hx0.trans hcur
    have hmul : x * u2 ≤ ((ceilDiv (curHi * u2Hi) SCALE : ℤ) : ℝ) / (SCALE : ℝ) := by
      have h1 := mul_le_mul hcur hu2 hu20 hcur0
      have h2 := le_ceilDiv_real (curHi * u2Hi) SCALE_pos
      have h3 : ((curHi : ℝ) / (SCALE : ℝ)) * ((u2Hi : ℝ) / (SCALE : ℝ)) =
          ((curHi * u2Hi : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) := by push_cast; ring
      rw [h3] at h1
      exact h1.trans (div_le_div_of_nonneg_right h2 hS.le)
    have hstep := ih (x * u2) (mul_nonneg hx0 hu20) (ceilDiv (curHi * u2Hi) SCALE) hmul
    simpa [pow_succ', mul_assoc] using hstep

/-- Outward soundness of `CoarseTypes.logRatI`:
    whenever `0 < den ≤ num` and `logReduce2 20 num den 0` lands in `[den1, 2 * den1]`,
    `GridI.Mem (Real.log (num / den)) (logRatI num den)`. -/
theorem logRatI_mem {num den : ℕ} (hden : 0 < den) (hle : den ≤ num)
    (hrange : let (den1, _) := logReduce2 20 num den 0; den1 ≤ num ∧ num ≤ 2 * den1) :
    GridI.Mem (Real.log ((num : ℝ) / (den : ℝ))) (logRatI num den) := by
  unfold logRatI
  have hden0 : (den == 0) = false := by simp [Nat.ne_of_gt hden]
  have hble : Nat.ble den num = true := Nat.ble_eq.mpr hle
  simp only [hden0, hble, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  by_cases hnd0 : num == den
  · simp only [hnd0, ↓reduceIte]
    have hnd : num = den := beq_iff_eq.mp hnd0
    subst hnd; rw [div_self hdenR.ne', Real.log_one]
    unfold GridI.Mem; simp
  · simp only [hnd0, Bool.false_eq_true, ↓reduceIte]
    by_cases hsmall : Nat.ble (100 * (num - den)) (num + den) = true
    · simp only [hsmall, ↓reduceIte]
      have hS := SCALE_real_pos
      have h100 : 100 * (num - den) ≤ num + den := Nat.ble_eq.mp hsmall
      set uNum : ℤ := ((num - den : ℕ) : ℤ)
      set uDen : ℤ := ((num + den : ℕ) : ℤ)
      have huDen_pos : (0 : ℤ) < uDen := by dsimp [uDen]; omega
      have huDenR : (0 : ℝ) < (uDen : ℝ) := by exact_mod_cast huDen_pos
      have huNum_nn : (0 : ℤ) ≤ uNum := Int.natCast_nonneg _
      set u : ℝ := (uNum : ℝ) / (uDen : ℝ)
      have hu0 : 0 ≤ u := div_nonneg (by exact_mod_cast huNum_nn) huDenR.le
      have hu1 : u < 1 := by
        dsimp only [u]; rw [div_lt_one huDenR]
        dsimp only [uNum, uDen]
        have h1 : (num - den : ℕ) < num + den := by omega
        exact_mod_cast h1
      have hratio : ((num : ℝ) / (den : ℝ)) = (1 + u) / (1 - u) := by
        dsimp only [u, uNum, uDen]
        have hsub : ((num - den : ℕ) : ℝ) = (num : ℝ) - (den : ℝ) := Nat.cast_sub hle
        have hadd : ((num + den : ℕ) : ℝ) = (num : ℝ) + (den : ℝ) := Nat.cast_add num den
        have hu1' : (1 : ℝ) - (((num - den : ℕ) : ℤ) : ℝ) / (((num + den : ℕ) : ℤ) : ℝ) ≠ 0 := by
          have : 0 < 1 - u := by linarith
          simpa [u, uNum, uDen] using this.ne'
        field_simp [hdenR.ne', huDenR.ne', hu1']
        push_cast; rw [hsub]; ring
      have hcur_mem : GridI.Mem (2 * u)
          ⟨(2 * uNum * SCALE) / uDen, ceilDiv (2 * uNum * SCALE) uDen⟩ := by
        unfold GridI.Mem; dsimp only
        have hq : ((2 * uNum * SCALE : ℤ) : ℝ) / (uDen : ℝ) / (SCALE : ℝ) = 2 * u := by
          dsimp [u]; push_cast; field_simp [hS.ne', huDenR.ne']
        exact ⟨(div_le_div_of_nonneg_right (ediv_real_le _ huDen_pos) hS.le).trans_eq hq,
          hq.symm.le.trans (div_le_div_of_nonneg_right (le_ceilDiv_real _ huDen_pos) hS.le)⟩
      have hcur0 : 0 ≤ (2 * uNum * SCALE) / uDen :=
        Int.ediv_nonneg (mul_nonneg (mul_nonneg (by decide) huNum_nn) SCALE_nonneg) huDen_pos.le
      have huDen2_pos : (0 : ℤ) < uDen * uDen := mul_pos huDen_pos huDen_pos
      have hu2_mem : GridI.Mem (u ^ 2)
          ⟨(uNum * uNum * SCALE) / (uDen * uDen), ceilDiv (uNum * uNum * SCALE) (uDen * uDen)⟩ := by
        unfold GridI.Mem; dsimp only
        have hq : ((uNum * uNum * SCALE : ℤ) : ℝ) / ((uDen * uDen : ℤ) : ℝ) / (SCALE : ℝ) = u ^ 2 := by
          dsimp [u]; push_cast; field_simp [hS.ne', huDenR.ne']
        exact ⟨(div_le_div_of_nonneg_right (ediv_real_le _ huDen2_pos) hS.le).trans_eq hq,
          hq.symm.le.trans (div_le_div_of_nonneg_right (le_ceilDiv_real _ huDen2_pos) hS.le)⟩
      have hu20 : 0 ≤ (uNum * uNum * SCALE) / (uDen * uDen) :=
        Int.ediv_nonneg (mul_nonneg (mul_nonneg huNum_nn huNum_nn) SCALE_nonneg) huDen2_pos.le
      have hc1_mem : GridI.Mem (2 * u ^ 3)
          ⟨((2 * uNum * SCALE) / uDen * ((uNum * uNum * SCALE) / (uDen * uDen))) / SCALE,
           ceilDiv (ceilDiv (2 * uNum * SCALE) uDen * ceilDiv (uNum * uNum * SCALE) (uDen * uDen)) SCALE⟩ := by
        have h3 : 2 * u ^ 3 = (2 * u) * u ^ 2 := by ring
        rw [h3]; exact mulNonneg_ediv_mem hcur0 hu20 hcur_mem hu2_mem
      set u2Hi := ceilDiv (uNum * uNum * SCALE) (uDen * uDen)
      set c1Hi := ceilDiv (ceilDiv (2 * uNum * SCALE) uDen * u2Hi) SCALE
      have hu2Hi_lt : u2Hi < SCALE := by
        have hnum_le : 10000 * (uNum * uNum) ≤ uDen * uDen := by
          have h1 : 100 * uNum ≤ uDen := by dsimp [uNum, uDen]; exact_mod_cast h100
          nlinarith [huNum_nn]
        have hlt : uNum * uNum * SCALE < (SCALE - 1) * (uDen * uDen) := by
          have hS10 : SCALE < 10000 * (SCALE - 1) := by decide
          nlinarith [hnum_le, huDen2_pos]
        have hceil : u2Hi ≤ SCALE - 1 :=
          ceilDiv_le_of_le_mul (mul_nonneg (mul_nonneg huNum_nn huNum_nn) SCALE_nonneg)
            huDen2_pos (by omega)
        omega
      have h1mu2_pos : (0 : ℤ) < SCALE - u2Hi := by omega
      have h1mu2R : (0 : ℝ) < ((SCALE - u2Hi : ℤ) : ℝ) := by exact_mod_cast h1mu2_pos
      have hden_tail_pos : (0 : ℤ) < 5 * (SCALE - u2Hi) := by omega
      have htail_le : 2 * u ^ 5 / (5 * (1 - u ^ 2)) ≤
          ((ceilDiv (c1Hi * u2Hi) (5 * (SCALE - u2Hi)) : ℤ) : ℝ) / (SCALE : ℝ) := by
        have hsub_le : ((SCALE - u2Hi : ℤ) : ℝ) / (SCALE : ℝ) ≤ 1 - u ^ 2 := by
          push_cast; rw [sub_div, div_self hS.ne']; linarith [hu2_mem.2]
        have hnum_le : 2 * u ^ 5 ≤ ((c1Hi * u2Hi : ℤ) : ℝ) / ((SCALE : ℝ) * (SCALE : ℝ)) := by
          have h1 := mul_le_mul hc1_mem.2 hu2_mem.2 (sq_nonneg u) (le_trans (by positivity) hc1_mem.2)
          have h5 : 2 * u ^ 3 * u ^ 2 = 2 * u ^ 5 := by ring
          rw [h5, div_mul_div_comm] at h1
          exact_mod_cast h1
        have hdiv1 : 2 * u ^ 5 / (5 * (1 - u ^ 2)) ≤
            (((c1Hi * u2Hi : ℤ) : ℝ) / ((SCALE : ℝ) * (SCALE : ℝ))) /
              (5 * (((SCALE - u2Hi : ℤ) : ℝ) / (SCALE : ℝ))) :=
          div_le_div₀ (le_trans (by positivity) hnum_le) hnum_le (mul_pos (by norm_num) (div_pos h1mu2R hS))
            (mul_le_mul_of_nonneg_left hsub_le (by norm_num))
        have hdiv_eq :
            (((c1Hi * u2Hi : ℤ) : ℝ) / ((SCALE : ℝ) * (SCALE : ℝ))) /
              (5 * (((SCALE - u2Hi : ℤ) : ℝ) / (SCALE : ℝ))) =
            (((c1Hi * u2Hi : ℤ) : ℝ) / ((5 * (SCALE - u2Hi) : ℤ) : ℝ)) / (SCALE : ℝ) := by
          push_cast
          have hnz : ((SCALE : ℝ) - (u2Hi : ℝ)) ≠ 0 := by exact_mod_cast h1mu2_pos.ne'
          field_simp [hS.ne', hnz]
        rw [hdiv_eq] at hdiv1
        exact hdiv1.trans (div_le_div_of_nonneg_right (le_ceilDiv_real _ hden_tail_pos) hS.le)
      have hart := log_one_add_div_one_sub_bounds 2 hu0 hu1
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hart
      norm_num at hart
      rw [hratio]
      unfold GridI.Mem at hcur_mem hc1_mem ⊢
      dsimp only at hcur_mem hc1_mem ⊢
      constructor
      · have h3lo := ediv_real_le (((2 * uNum * SCALE) / uDen * ((uNum * uNum * SCALE) / (uDen * uDen))) / SCALE) (by decide : (0 : ℤ) < 3)
        have h3step : (((((2 * uNum * SCALE) / uDen * ((uNum * uNum * SCALE) / (uDen * uDen))) / SCALE / 3 : ℤ) : ℝ)) / (SCALE : ℝ) ≤
            (2 * u ^ 3) / 3 := by
          have h1 := div_le_div_of_nonneg_right h3lo hS.le
          rw [div_right_comm] at h1
          exact h1.trans (by simpa using div_le_div_of_nonneg_right hc1_mem.1 (by norm_num : (0 : ℝ) ≤ 3))
        have hsplit : (((2 * uNum * SCALE / uDen + (2 * uNum * SCALE / uDen * (uNum * uNum * SCALE / (uDen * uDen))) / SCALE / 3 : ℤ) : ℝ)) / (SCALE : ℝ) =
            ((2 * uNum * SCALE / uDen : ℤ) : ℝ) / (SCALE : ℝ) +
            ((((2 * uNum * SCALE / uDen * (uNum * uNum * SCALE / (uDen * uDen))) / SCALE / 3 : ℤ) : ℝ)) / (SCALE : ℝ) := by
          push_cast; ring
        rw [hsplit]; linarith [hcur_mem.1, h3step, hart.1]
      · have h3hi := le_ceilDiv_real c1Hi (by decide : (0 : ℤ) < 3)
        have h3step : (2 * u ^ 3) / 3 ≤ ((ceilDiv c1Hi 3 : ℤ) : ℝ) / (SCALE : ℝ) := by
          have h1 := div_le_div_of_nonneg_right hc1_mem.2 (by norm_num : (0 : ℝ) ≤ 3)
          rw [div_right_comm] at h1
          exact h1.trans (by simpa using div_le_div_of_nonneg_right h3hi hS.le)
        have hsplit : ((ceilDiv (2 * uNum * SCALE) uDen + ceilDiv c1Hi 3 + ceilDiv (c1Hi * u2Hi) (5 * (SCALE - u2Hi)) : ℤ) : ℝ) / (SCALE : ℝ) =
            ((ceilDiv (2 * uNum * SCALE) uDen : ℤ) : ℝ) / (SCALE : ℝ) +
            ((ceilDiv c1Hi 3 : ℤ) : ℝ) / (SCALE : ℝ) +
            ((ceilDiv (c1Hi * u2Hi) (5 * (SCALE - u2Hi)) : ℤ) : ℝ) / (SCALE : ℝ) := by
          push_cast; ring
        rw [hsplit]; linarith [hcur_mem.2, h3step, htail_le, hart.2]
    · simp only [hsmall, Bool.false_eq_true, ↓reduceIte]
      have hspec := logReduce2_spec 20 num den 0
      dsimp only at hspec hrange
      rcases hspec with ⟨hden1_eq, _⟩
      set den1 := (logReduce2 20 num den 0).1
      set k2 := (logReduce2 20 num den 0).2
      have hb1 : Nat.ble den1 num = true := Nat.ble_eq.mpr hrange.1
      have hb2 : Nat.ble num (2 * den1) = true := Nat.ble_eq.mpr hrange.2
      simp only [hb1, hb2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hden1_pos : 0 < den1 := by
        rw [hden1_eq]; exact Nat.mul_pos hden (pow_pos (by decide) _)
      have hden1R : (0 : ℝ) < (den1 : ℝ) := by exact_mod_cast hden1_pos
      have hnumR : (0 : ℝ) < (num : ℝ) := lt_of_lt_of_le hden1R (by exact_mod_cast hrange.1)
      have hlog_split : Real.log ((num : ℝ) / (den : ℝ)) =
          (k2 : ℝ) * Real.log 2 + Real.log ((num : ℝ) / (den1 : ℝ)) := by
        have hq : (num : ℝ) / (den : ℝ) = (2 : ℝ) ^ k2 * ((num : ℝ) / (den1 : ℝ)) := by
          have h1 : (den1 : ℝ) = (den : ℝ) * (2 : ℝ) ^ k2 := by
            simpa [Nat.sub_zero] using (show (den1 : ℝ) = ((den * 2 ^ (k2 - 0) : ℕ) : ℝ) by exact_mod_cast hden1_eq)
          rw [h1]; field_simp [hdenR.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k2).ne']
        rw [hq, Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) k2).ne' (div_pos hnumR hden1R).ne',
          Real.log_pow]
      have hlog2 := log2I_mem_local
      have hk2_mem : GridI.Mem ((k2 : ℝ) * Real.log 2) ⟨(k2 : ℤ) * log2I.lo, (k2 : ℤ) * log2I.hi⟩ := by
        unfold GridI.Mem at hlog2 ⊢
        dsimp only at hlog2 ⊢
        have hk2_nn : (0 : ℝ) ≤ (k2 : ℝ) := Nat.cast_nonneg k2
        constructor
        · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlog2.1 hk2_nn
        · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hlog2.2 hk2_nn
      by_cases heq : num == den1
      · simp only [heq, ↓reduceIte]
        have hnd : num = den1 := beq_iff_eq.mp heq
        rw [hlog_split, hnd, div_self hden1R.ne', Real.log_one, add_zero]
        exact hk2_mem
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hS := SCALE_real_pos
        set uNum : ℤ := ((num - den1 : ℕ) : ℤ)
        set uDen : ℤ := ((num + den1 : ℕ) : ℤ)
        have huDen_pos : (0 : ℤ) < uDen := by dsimp [uDen]; omega
        have huDenR : (0 : ℝ) < (uDen : ℝ) := by exact_mod_cast huDen_pos
        have huNum_nn : (0 : ℤ) ≤ uNum := Int.natCast_nonneg _
        set u : ℝ := (uNum : ℝ) / (uDen : ℝ)
        have hu0 : 0 ≤ u := div_nonneg (by exact_mod_cast huNum_nn) huDenR.le
        have hu_le_third : u ≤ 1 / 3 := by
          dsimp only [u, uNum, uDen]
          rw [div_le_iff₀ huDenR]
          have hsub : ((num - den1 : ℕ) : ℝ) = (num : ℝ) - (den1 : ℝ) := Nat.cast_sub hrange.1
          have hadd : ((num + den1 : ℕ) : ℝ) = (num : ℝ) + (den1 : ℝ) := Nat.cast_add num den1
          have h2d : (num : ℝ) ≤ 2 * (den1 : ℝ) := by exact_mod_cast hrange.2
          dsimp only [uDen]; push_cast; rw [hsub]; linarith
        have hu1 : u < 1 := by linarith
        have hratio : ((num : ℝ) / (den1 : ℝ)) = (1 + u) / (1 - u) := by
          dsimp only [u, uNum, uDen]
          have hsub : ((num - den1 : ℕ) : ℝ) = (num : ℝ) - (den1 : ℝ) := Nat.cast_sub hrange.1
          have hadd : ((num + den1 : ℕ) : ℝ) = (num : ℝ) + (den1 : ℝ) := Nat.cast_add num den1
          have hu1' : (1 : ℝ) - (((num - den1 : ℕ) : ℤ) : ℝ) / (((num + den1 : ℕ) : ℤ) : ℝ) ≠ 0 := by
            have : 0 < 1 - u := by linarith
            simpa [u, uNum, uDen] using this.ne'
          rw [div_eq_div_iff hden1R.ne' hu1']
          have huDen_ne : ((((num + den1 : ℕ) : ℤ) : ℝ)) ≠ 0 := huDenR.ne'
          field_simp [huDen_ne]
          push_cast; rw [hsub]; ring
        have hcur_mem : GridI.Mem (2 * u)
            ⟨(2 * uNum * SCALE) / uDen, ceilDiv (2 * uNum * SCALE) uDen⟩ := by
          unfold GridI.Mem; dsimp only
          have hq : ((2 * uNum * SCALE : ℤ) : ℝ) / (uDen : ℝ) / (SCALE : ℝ) = 2 * u := by
            dsimp [u]; push_cast; field_simp [hS.ne', huDenR.ne']
          exact ⟨(div_le_div_of_nonneg_right (ediv_real_le _ huDen_pos) hS.le).trans_eq hq,
            hq.symm.le.trans (div_le_div_of_nonneg_right (le_ceilDiv_real _ huDen_pos) hS.le)⟩
        have hcur0 : 0 ≤ (2 * uNum * SCALE) / uDen :=
          Int.ediv_nonneg (mul_nonneg (mul_nonneg (by decide) huNum_nn) SCALE_nonneg) huDen_pos.le
        have huDen2_pos : (0 : ℤ) < uDen * uDen := mul_pos huDen_pos huDen_pos
        have hu2_mem : GridI.Mem (u ^ 2)
            ⟨(uNum * uNum * SCALE) / (uDen * uDen), ceilDiv (uNum * uNum * SCALE) (uDen * uDen)⟩ := by
          unfold GridI.Mem; dsimp only
          have hq : ((uNum * uNum * SCALE : ℤ) : ℝ) / ((uDen * uDen : ℤ) : ℝ) / (SCALE : ℝ) = u ^ 2 := by
            dsimp [u]; push_cast; field_simp [hS.ne', huDenR.ne']
          exact ⟨(div_le_div_of_nonneg_right (ediv_real_le _ huDen2_pos) hS.le).trans_eq hq,
            hq.symm.le.trans (div_le_div_of_nonneg_right (le_ceilDiv_real _ huDen2_pos) hS.le)⟩
        have hu20 : 0 ≤ (uNum * uNum * SCALE) / (uDen * uDen) :=
          Int.ediv_nonneg (mul_nonneg (mul_nonneg huNum_nn huNum_nn) SCALE_nonneg) huDen2_pos.le
        have hsum1 : GridI.Mem (2 * ∑ k ∈ Finset.range 1, u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
            ⟨(2 * uNum * SCALE) / uDen, ceilDiv (2 * uNum * SCALE) uDen⟩ := by
          simpa using hcur_mem
        have hloop := logArtanhLoop_spec 11 1 u hu0 _ _ _ _ _ _ hu2_mem hu20
          (by simpa using hcur_mem) hcur0 le_rfl hsum1
        have hart := log_one_add_div_one_sub_bounds 12 hu0 hu1
        set u2Hi := ceilDiv (uNum * uNum * SCALE) (uDen * uDen)
        set curHi := ceilDiv (2 * uNum * SCALE) uDen
        set curHi11 := logRatI.powU2Hi u2Hi 11 curHi
        have hu2Hi_lt : u2Hi < SCALE := by
          have hnum_le : 9 * (uNum * uNum) ≤ uDen * uDen := by
            have h1 : 3 * uNum ≤ uDen := by
              dsimp [uNum, uDen]
              have : 3 * (num - den1) ≤ num + den1 := by omega
              exact_mod_cast this
            nlinarith [huNum_nn]
          have hlt : uNum * uNum * SCALE ≤ (SCALE - 1) * (uDen * uDen) := by
            have : SCALE < 9 * (SCALE - 1) := by decide
            nlinarith [hnum_le, huDen2_pos]
          have hceil_le : u2Hi ≤ SCALE - 1 :=
            ceilDiv_le_of_le_mul (mul_nonneg (mul_nonneg huNum_nn huNum_nn) SCALE_nonneg)
              huDen2_pos hlt
          omega
        have hden_tail_pos : (0 : ℤ) < 25 * (SCALE - u2Hi) := by omega
        have h1mu2_le : 0 < (SCALE - u2Hi : ℤ) := by omega
        have h1mu2R : (0 : ℝ) < ((SCALE - u2Hi : ℤ) : ℝ) := by exact_mod_cast h1mu2_le
        have hpow11 : 2 * u ^ 23 ≤ (curHi11 : ℝ) / (SCALE : ℝ) := by
          have hp := powU2Hi_spec 11 (2 * u) (u ^ 2) (by positivity) (sq_nonneg u) u2Hi curHi hu2_mem.2 hcur_mem.2
          have h23 : 2 * u * (u ^ 2) ^ 11 = 2 * u ^ 23 := by ring
          rwa [h23] at hp
        have htail_le : 2 * u ^ 25 / (25 * (1 - u ^ 2)) ≤
            ((ceilDiv (curHi11 * u2Hi) (25 * (SCALE - u2Hi)) : ℤ) : ℝ) / (SCALE : ℝ) := by
          have hsub_le : ((SCALE - u2Hi : ℤ) : ℝ) / (SCALE : ℝ) ≤ 1 - u ^ 2 := by
            push_cast; rw [sub_div, div_self hS.ne']; linarith [hu2_mem.2]
          have hnum_le : 2 * u ^ 25 ≤ ((curHi11 * u2Hi : ℤ) : ℝ) / ((SCALE : ℝ) * (SCALE : ℝ)) := by
            have h1 := mul_le_mul hpow11 hu2_mem.2 (sq_nonneg u) (le_trans (by positivity) hpow11)
            have h25 : 2 * u ^ 23 * u ^ 2 = 2 * u ^ 25 := by ring
            rw [h25, div_mul_div_comm] at h1
            exact_mod_cast h1
          have hdiv1 : 2 * u ^ 25 / (25 * (1 - u ^ 2)) ≤
              (((curHi11 * u2Hi : ℤ) : ℝ) / ((SCALE : ℝ) * (SCALE : ℝ))) /
                (25 * (((SCALE - u2Hi : ℤ) : ℝ) / (SCALE : ℝ))) :=
            div_le_div₀ (le_trans (by positivity) hnum_le) hnum_le (mul_pos (by norm_num) (div_pos h1mu2R hS))
              (mul_le_mul_of_nonneg_left hsub_le (by norm_num))
          have hdiv_eq :
              (((curHi11 * u2Hi : ℤ) : ℝ) / ((SCALE : ℝ) * (SCALE : ℝ))) /
                (25 * (((SCALE - u2Hi : ℤ) : ℝ) / (SCALE : ℝ))) =
              (((curHi11 * u2Hi : ℤ) : ℝ) / ((25 * (SCALE - u2Hi) : ℤ) : ℝ)) / (SCALE : ℝ) := by
            push_cast
            have hnz : ((SCALE : ℝ) - (u2Hi : ℝ)) ≠ 0 := by exact_mod_cast h1mu2_le.ne'
            field_simp [hS.ne', hnz]
          rw [hdiv_eq] at hdiv1
          exact hdiv1.trans (div_le_div_of_nonneg_right (le_ceilDiv_real _ hden_tail_pos) hS.le)
        rw [hlog_split, hratio]
        unfold GridI.Mem at hk2_mem hloop ⊢
        dsimp only at hk2_mem hloop ⊢
        constructor
        · rw [Int.cast_add, add_div]
          linarith [hk2_mem.1, hloop.1, hart.1]
        · conv_rhs => rw [Int.cast_add, Int.cast_add, add_div, add_div]
          have h25_cast : (((2 * 12 + 1 : ℕ) : ℝ)) = 25 := by norm_num
          rw [h25_cast] at hart
          linarith [hk2_mem.2, hloop.2, hart.2, htail_le]

/-! ## 2b. Soundness of `expNegI` and `expSciHiRat` -/

private lemma expNegAltLoop_spec (rem m : ℕ) (numZ d32 : ℤ) (y : ℝ)
    (hnum : 0 ≤ numZ) (hd32 : 0 < d32) (hy_eq : y = (numZ : ℝ) / (d32 : ℝ))
    (tLo tHi accLo accHi : ℤ) (htLo0 : 0 ≤ tLo) (hm1 : 1 ≤ m) (hrem_le : m + rem = 14)
    (ht : (tLo : ℝ) / (S18 : ℝ) ≤ y ^ (m - 1) / ((m - 1).factorial : ℝ) ∧
          y ^ (m - 1) / ((m - 1).factorial : ℝ) ≤ (tHi : ℝ) / (S18 : ℝ))
    (haccLo : (accLo : ℝ) / (S18 : ℝ) ≤ ∑ k ∈ Finset.range m, (-y) ^ k / (k.factorial : ℝ))
    (haccHi : ∑ k ∈ Finset.range (min m 13), (-y) ^ k / (k.factorial : ℝ) ≤ (accHi : ℝ) / (S18 : ℝ)) :
    let res := expNegAltLoop rem m numZ d32 tLo tHi accLo accHi
    (res.1 : ℝ) / (S18 : ℝ) ≤ ∑ k ∈ Finset.range 14, (-y) ^ k / (k.factorial : ℝ) ∧
    ∑ k ∈ Finset.range 13, (-y) ^ k / (k.factorial : ℝ) ≤ (res.2 : ℝ) / (S18 : ℝ) := by
  induction rem generalizing m tLo tHi accLo accHi with
  | zero =>
    have hm14 : m = 14 := by omega
    subst hm14
    simpa [expNegAltLoop] using And.intro haccLo haccHi
  | succ r ih =>
    unfold expNegAltLoop
    dsimp only
    have hS18 := coarse_S18_real_pos
    have hmd_pos : (0 : ℤ) < (m : ℤ) * d32 := mul_pos (by exact_mod_cast (by omega : 0 < m)) hd32
    have hmdR : (0 : ℝ) < ((m : ℤ) * d32 : ℤ) := by exact_mod_cast hmd_pos
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hd32R : (0 : ℝ) < (d32 : ℝ) := by exact_mod_cast hd32
    have hy0 : 0 ≤ y := by rw [hy_eq]; exact div_nonneg (by exact_mod_cast hnum) hd32R.le
    have hrec_term : y ^ m / (m.factorial : ℝ) =
        (y ^ (m - 1) / ((m - 1).factorial : ℝ)) * ((numZ : ℝ) / ((m : ℝ) * (d32 : ℝ))) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      rw [hy_eq, ← hm_eq]
      have hfac : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hmR.ne', hd32R.ne', hfac]
    have hnt : (((tLo * numZ) / ((m : ℤ) * d32) : ℤ) : ℝ) / (S18 : ℝ) ≤ y ^ m / (m.factorial : ℝ) ∧
        y ^ m / (m.factorial : ℝ) ≤ ((ceilDiv (tHi * numZ) ((m : ℤ) * d32) : ℤ) : ℝ) / (S18 : ℝ) := by
      rw [hrec_term]
      constructor
      · have h1 := ediv_real_le (tLo * numZ) hmd_pos
        have hnumR : (0 : ℝ) ≤ (numZ : ℝ) := by exact_mod_cast hnum
        have h2 := mul_le_mul_of_nonneg_right ht.1 (div_nonneg hnumR (mul_nonneg hmR.le hd32R.le))
        have h3 : ((tLo * numZ : ℤ) : ℝ) / (((m : ℤ) * d32 : ℤ) : ℝ) / (S18 : ℝ) =
            ((tLo : ℝ) / (S18 : ℝ)) * ((numZ : ℝ) / ((m : ℝ) * (d32 : ℝ))) := by push_cast; ring
        exact (div_le_div_of_nonneg_right h1 hS18.le).trans (h3.le.trans h2)
      · have h1 := le_ceilDiv_real (tHi * numZ) hmd_pos
        have hnumR : (0 : ℝ) ≤ (numZ : ℝ) := by exact_mod_cast hnum
        have h2 := mul_le_mul_of_nonneg_right ht.2 (div_nonneg hnumR (mul_nonneg hmR.le hd32R.le))
        have h3 : ((tHi * numZ : ℤ) : ℝ) / (((m : ℤ) * d32 : ℤ) : ℝ) / (S18 : ℝ) =
            ((tHi : ℝ) / (S18 : ℝ)) * ((numZ : ℝ) / ((m : ℝ) * (d32 : ℝ))) := by push_cast; ring
        exact h2.trans (h3.symm.le.trans (div_le_div_of_nonneg_right h1 hS18.le))
    have hntLo0 : 0 ≤ (tLo * numZ) / ((m : ℤ) * d32) :=
      Int.ediv_nonneg (mul_nonneg htLo0 hnum) hmd_pos.le
    by_cases hodd : (m % 2 == 1) = true
    · simp only [hodd, ↓reduceIte]
      have hm_odd : Odd m := Nat.odd_iff.mpr (by simpa using hodd)
      have hsign : (-y) ^ m / (m.factorial : ℝ) = -(y ^ m / (m.factorial : ℝ)) := by
        rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow hm_odd]; ring
      have hlo_next : ((accLo - ceilDiv (tHi * numZ) ((m : ℤ) * d32) : ℤ) : ℝ) / (S18 : ℝ) ≤
          ∑ k ∈ Finset.range (m + 1), (-y) ^ k / (k.factorial : ℝ) := by
        rw [Finset.sum_range_succ, hsign]
        push_cast; rw [sub_div]; linarith [haccLo, hnt.2]
      have hhi_next : ∑ k ∈ Finset.range (min (m + 1) 13), (-y) ^ k / (k.factorial : ℝ) ≤
          ((if Nat.ble m 12 = true then accHi - (tLo * numZ) / ((m : ℤ) * d32) else accHi : ℤ) : ℝ) / (S18 : ℝ) := by
        by_cases h12 : Nat.ble m 12 = true
        · simp only [h12, ↓reduceIte]
          have hm12 : m ≤ 12 := Nat.ble_eq.mp h12
          have hmin1 : min (m + 1) 13 = m + 1 := by omega
          have hmin2 : min m 13 = m := by omega
          rw [hmin1, Finset.sum_range_succ, hsign]
          rw [hmin2] at haccHi
          push_cast; rw [sub_div]; linarith [haccHi, hnt.1]
        · have h12f : Nat.ble m 12 = false := Bool.eq_false_iff.mpr h12
          simp only [h12f, Bool.false_eq_true, ↓reduceIte]
          have hm13 : 13 ≤ m := by
            have : ¬ m ≤ 12 := fun h => h12 (Nat.ble_eq.mpr h)
            omega
          have hmin1 : min (m + 1) 13 = 13 := by omega
          have hmin2 : min m 13 = 13 := by omega
          rw [hmin1]; rwa [hmin2] at haccHi
      exact ih (m + 1) _ _ _ _ hntLo0 (by omega) (by omega) (by simpa using hnt) hlo_next hhi_next
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
      have hm_even : Even m := Nat.even_iff.mpr (by
        have h01 : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
        rcases h01 with h0 | h1
        · exact h0
        · exfalso; exact hodd (by simp [h1]))
      have hsign : (-y) ^ m / (m.factorial : ℝ) = y ^ m / (m.factorial : ℝ) := by
        rw [neg_eq_neg_one_mul, mul_pow, Even.neg_one_pow hm_even]; ring
      have hlo_next : ((accLo + (tLo * numZ) / ((m : ℤ) * d32) : ℤ) : ℝ) / (S18 : ℝ) ≤
          ∑ k ∈ Finset.range (m + 1), (-y) ^ k / (k.factorial : ℝ) := by
        rw [Finset.sum_range_succ, hsign]
        push_cast; rw [add_div]; linarith [haccLo, hnt.1]
      have hhi_next : ∑ k ∈ Finset.range (min (m + 1) 13), (-y) ^ k / (k.factorial : ℝ) ≤
          ((if Nat.ble m 12 = true then accHi + ceilDiv (tHi * numZ) ((m : ℤ) * d32) else accHi : ℤ) : ℝ) / (S18 : ℝ) := by
        by_cases h12 : Nat.ble m 12 = true
        · simp only [h12, ↓reduceIte]
          have hm12 : m ≤ 12 := Nat.ble_eq.mp h12
          have hmin1 : min (m + 1) 13 = m + 1 := by omega
          have hmin2 : min m 13 = m := by omega
          rw [hmin1, Finset.sum_range_succ, hsign]
          rw [hmin2] at haccHi
          push_cast; rw [add_div]; linarith [haccHi, hnt.2]
        · have h12f : Nat.ble m 12 = false := Bool.eq_false_iff.mpr h12
          simp only [h12f, Bool.false_eq_true, ↓reduceIte]
          have hm13 : 13 ≤ m := by
            have : ¬ m ≤ 12 := fun h => h12 (Nat.ble_eq.mpr h)
            omega
          have hmin1 : min (m + 1) 13 = 13 := by omega
          have hmin2 : min m 13 = 13 := by omega
          rw [hmin1]; rwa [hmin2] at haccHi
      exact ih (m + 1) _ _ _ _ hntLo0 (by omega) (by omega) (by simpa using hnt) hlo_next hhi_next

private lemma sqGridINonneg_spec (k : ℕ) (x : ℝ) (iv : GridI)
    (hiv0 : 0 ≤ iv.lo) (hx : GridI.Mem x iv) :
    GridI.Mem (x ^ (2 ^ k)) (sqGridINonneg k iv) := by
  induction k generalizing x iv with
  | zero => simpa [sqGridINonneg] using hx
  | succ m ih =>
    unfold sqGridINonneg
    have hmul := GridI.mulNonneg_mem hiv0 hiv0 hx hx
    have hmul0 : 0 ≤ (iv.mulNonneg iv).lo := by
      unfold GridI.mulNonneg; dsimp only
      exact Int.ediv_nonneg (mul_nonneg hiv0 hiv0) SCALE_nonneg
    have hstep := ih (x * x) (iv.mulNonneg iv) hmul0 hmul
    have hpow : (x * x) ^ (2 ^ m) = x ^ (2 ^ (m + 1)) := by
      rw [← sq, ← pow_mul, mul_comm, pow_succ]
    rwa [hpow] at hstep

/-- Outward soundness of `CoarseTypes.expNegI`:
    `GridI.Mem (Real.exp (-((num : ℝ) / (den : ℝ)))) (expNegI num den)` for all `den > 0`. -/
theorem expNegI_mem {num den : ℕ} (hden : 0 < den) :
    GridI.Mem (Real.exp (-((num : ℝ) / (den : ℝ)))) (expNegI num den) := by
  unfold expNegI
  have hden0 : (den == 0) = false := by simp [Nat.ne_of_gt hden]
  by_cases hnum0 : num = 0
  · subst hnum0
    simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero]
    unfold GridI.Mem; dsimp only; rw [div_self SCALE_real_ne_zero]; exact ⟨le_rfl, le_rfl⟩
  · have hn0 : (num == 0) = false := by simp [hnum0]
    simp only [hden0, hn0, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    by_cases hbig : Nat.ble (25 * den) num = true
    · simp only [hbig, ↓reduceIte]
      have h25 : 25 * den ≤ num := Nat.ble_eq.mp hbig
      have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
      have hge25 : (25 : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
        rw [le_div_iff₀ hdenR]; exact_mod_cast h25
      have hexp25 : (SCALE : ℝ) ≤ Real.exp 25 := by
        have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h1 : (27 / 10 : ℝ) ^ 25 ≤ (Real.exp 1) ^ 25 := pow_le_pow_left₀ (by norm_num) he1 25
        rw [← Real.exp_nat_mul] at h1
        have hnum_le : (SCALE : ℝ) ≤ (27 / 10 : ℝ) ^ 25 := by unfold SCALE; norm_num
        exact hnum_le.trans (by simpa using h1)
      unfold GridI.Mem; dsimp only
      constructor
      · simp only [Int.cast_zero, zero_div]; exact (Real.exp_pos _).le
      · rw [Real.exp_neg]
        have hle : Real.exp 25 ≤ Real.exp ((num : ℝ) / (den : ℝ)) := Real.exp_le_exp.mpr hge25
        have h1 : (Real.exp ((num : ℝ) / (den : ℝ)))⁻¹ ≤ (SCALE : ℝ)⁻¹ :=
          inv_anti₀ SCALE_real_pos (hexp25.trans hle)
        simpa [one_div] using h1
    · simp only [hbig, Bool.false_eq_true, ↓reduceIte]
      have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
      have hS := SCALE_real_pos
      have hS18 := coarse_S18_real_pos
      have hS18_split : (S18 : ℝ) = (100000000 : ℝ) * (SCALE : ℝ) := by unfold S18 SCALE; norm_num
      by_cases hsm : Nat.ble (100 * num) den = true
      · simp only [hsm, ↓reduceIte]
        set n : ℤ := (num : ℤ)
        set d : ℤ := (den : ℤ)
        have hd_pos : 0 < d := by dsimp [d]; exact_mod_cast hden
        have hn_nn : 0 ≤ n := Int.natCast_nonneg num
        set y : ℝ := (num : ℝ) / (den : ℝ)
        have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg num) hdenR.le
        have hstep : ∀ (k : ℕ) (aLo aHi : ℤ) (v : ℝ), 0 < k →
            (aLo : ℝ) / (S18 : ℝ) ≤ v → v ≤ (aHi : ℝ) / (S18 : ℝ) →
            (((aLo * n) / ((k : ℤ) * d) : ℤ) : ℝ) / (S18 : ℝ) ≤ v * (y / (k : ℝ)) ∧
            v * (y / (k : ℝ)) ≤ ((ceilDiv (aHi * n) ((k : ℤ) * d) : ℤ) : ℝ) / (S18 : ℝ) := by
          intro k aLo aHi v hk hlo hhi
          have hkd : (0 : ℤ) < (k : ℤ) * d := mul_pos (by exact_mod_cast hk) hd_pos
          have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have hyk_nn : 0 ≤ y / (k : ℝ) := div_nonneg hy0 hkR.le
          constructor
          · have h1 := div_le_div_of_nonneg_right (ediv_real_le (aLo * n) hkd) hS18.le
            have h2 : ((aLo * n : ℤ) : ℝ) / (((k : ℤ) * d : ℤ) : ℝ) / (S18 : ℝ) =
                ((aLo : ℝ) / (S18 : ℝ)) * (y / (k : ℝ)) := by dsimp [y, n, d]; push_cast; ring
            exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_right hlo hyk_nn))
          · have h1 := div_le_div_of_nonneg_right (le_ceilDiv_real (aHi * n) hkd) hS18.le
            have h2 : ((aHi * n : ℤ) : ℝ) / (((k : ℤ) * d : ℤ) : ℝ) / (S18 : ℝ) =
                ((aHi : ℝ) / (S18 : ℝ)) * (y / (k : ℝ)) := by dsimp [y, n, d]; push_cast; ring
            exact (mul_le_mul_of_nonneg_right hhi hyk_nn).trans (h2.symm.le.trans h1)
        have h1 := hstep 1 S18 S18 1 (by decide) (by rw [div_self hS18.ne']) (by rw [div_self hS18.ne'])
        simp only [one_mul, Nat.cast_one, div_one] at h1
        have h2 := hstep 2 _ _ y (by decide) h1.1 h1.2
        have h3 := hstep 3 _ _ (y * (y / 2)) (by decide) h2.1 h2.2
        have h4 := hstep 4 _ _ (y * (y / 2) * (y / 3)) (by decide) h3.1 h3.2
        have h5 := hstep 5 _ _ (y * (y / 2) * (y / 3) * (y / 4)) (by decide) h4.1 h4.2
        have hlo_t : 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 ≤ Real.exp (-y) := by
          have h := exp_neg_alt_taylor_sign 6 hy0
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
          norm_num at h; linarith
        have hhi_t : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 := by
          have h := exp_neg_alt_taylor_sign 5 hy0
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
          norm_num at h; linarith
        set t1Lo := (S18 * n) / d
        set t1Hi := ceilDiv (S18 * n) d
        set t2Lo := (t1Lo * n) / (2 * d)
        set t2Hi := ceilDiv (t1Hi * n) (2 * d)
        set t3Lo := (t2Lo * n) / (3 * d)
        set t3Hi := ceilDiv (t2Hi * n) (3 * d)
        set t4Lo := (t3Lo * n) / (4 * d)
        set t4Hi := ceilDiv (t3Hi * n) (4 * d)
        set t5Hi := ceilDiv (t4Hi * n) (5 * d)
        set accLo := S18 - t1Hi + t2Lo - t3Hi + t4Lo - t5Hi
        set accHi := S18 - t1Lo + t2Hi - t3Lo + t4Hi
        have haccLo_le : (accLo : ℝ) / (S18 : ℝ) ≤ Real.exp (-y) := by
          have hcast : (accLo : ℝ) / (S18 : ℝ) =
              1 - (t1Hi : ℝ) / (S18 : ℝ) + (t2Lo : ℝ) / (S18 : ℝ) - (t3Hi : ℝ) / (S18 : ℝ) +
              (t4Lo : ℝ) / (S18 : ℝ) - (t5Hi : ℝ) / (S18 : ℝ) := by
            dsimp [accLo]; push_cast; field_simp [hS18.ne']
          rw [hcast]
          have eq2 : y * (y / 2) = y ^ 2 / 2 := by ring
          have eq3 : y * (y / 2) * (y / 3) = y ^ 3 / 6 := by ring
          have eq4 : y * (y / 2) * (y / 3) * (y / 4) = y ^ 4 / 24 := by ring
          have eq5 : y * (y / 2) * (y / 3) * (y / 4) * (y / 5) = y ^ 5 / 120 := by ring
          linarith [h1.2, h2.1, h3.2, h4.1, h5.2, hlo_t]
        have haccHi_ge : Real.exp (-y) ≤ (accHi : ℝ) / (S18 : ℝ) := by
          have hcast : (accHi : ℝ) / (S18 : ℝ) =
              1 - (t1Lo : ℝ) / (S18 : ℝ) + (t2Hi : ℝ) / (S18 : ℝ) - (t3Lo : ℝ) / (S18 : ℝ) +
              (t4Hi : ℝ) / (S18 : ℝ) := by
            dsimp [accHi]; push_cast; field_simp [hS18.ne']
          rw [hcast]
          have eq2 : y * (y / 2) = y ^ 2 / 2 := by ring
          have eq3 : y * (y / 2) * (y / 3) = y ^ 3 / 6 := by ring
          have eq4 : y * (y / 2) * (y / 3) * (y / 4) = y ^ 4 / 24 := by ring
          linarith [h1.1, h2.2, h3.1, h4.2, hhi_t]
        unfold GridI.Mem; dsimp only
        constructor
        · split_ifs with hneg
          · simp only [Int.cast_zero, zero_div]; exact (Real.exp_pos _).le
          · have he := div_le_div_of_nonneg_right (ediv_real_le accLo (by decide : (0 : ℤ) < 100000000)) hS.le
            have h3 : (accLo : ℝ) / ((100000000 : ℤ) : ℝ) / (SCALE : ℝ) = (accLo : ℝ) / (S18 : ℝ) := by
              rw [div_div, hS18_split]; norm_num
            exact he.trans (h3.le.trans haccLo_le)
        · have he := div_le_div_of_nonneg_right (le_ceilDiv_real accHi (by decide : (0 : ℤ) < 100000000)) hS.le
          have h3 : (accHi : ℝ) / ((100000000 : ℤ) : ℝ) / (SCALE : ℝ) = (accHi : ℝ) / (S18 : ℝ) := by
            rw [div_div, hS18_split]; norm_num
          exact haccHi_ge.trans (h3.symm.le.trans he)
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte]
        set y : ℝ := (num : ℝ) / ((32 * den : ℕ) : ℝ)
        have hy0 : 0 ≤ y := by dsimp [y]; positivity
        have halt := expNegAltLoop_spec 13 1 (num : ℤ) ((32 * den : ℕ) : ℤ) y
          (Int.natCast_nonneg num) (by positivity) (by dsimp [y]; push_cast; rfl)
          S18 S18 S18 S18 coarse_S18_pos.le le_rfl rfl
          (by simp [div_self coarse_S18_real_pos.ne'])
          (by simp [div_self coarse_S18_real_pos.ne'])
          (by simp [div_self coarse_S18_real_pos.ne'])
        have hlo_t : ∑ k ∈ Finset.range 14, (-y) ^ k / (k.factorial : ℝ) ≤ Real.exp (-y) := by
          have h := exp_neg_alt_taylor_sign 14 hy0
          norm_num at h; linarith
        have hhi_t : Real.exp (-y) ≤ ∑ k ∈ Finset.range 13, (-y) ^ k / (k.factorial : ℝ) := by
          have h := exp_neg_alt_taylor_sign 13 hy0
          norm_num at h; linarith
        set accLo := (expNegAltLoop 13 1 (num : ℤ) ((32 * den : ℕ) : ℤ) S18 S18 S18 S18).1
        set accHi := (expNegAltLoop 13 1 (num : ℤ) ((32 * den : ℕ) : ℤ) S18 S18 S18 S18).2
        have hiv : GridI.Mem (Real.exp (-y))
            ⟨if bltInt (accLo / 100000000) 0 = true then 0 else accLo / 100000000,
             ceilDiv accHi 100000000⟩ := by
          unfold GridI.Mem; dsimp only
          constructor
          · split_ifs with hneg
            · simp only [Int.cast_zero, zero_div]; exact (Real.exp_pos _).le
            · have h1 := ediv_real_le accLo (by decide : (0 : ℤ) < 100000000)
              have h2 := div_le_div_of_nonneg_right h1 hS.le
              have h3 : (accLo : ℝ) / ((100000000 : ℤ) : ℝ) / (SCALE : ℝ) = (accLo : ℝ) / (S18 : ℝ) := by
                rw [div_div, hS18_split]; norm_num
              exact h2.trans (h3.le.trans (halt.1.trans hlo_t))
          · have h1 := le_ceilDiv_real accHi (by decide : (0 : ℤ) < 100000000)
            have h2 := div_le_div_of_nonneg_right h1 hS.le
            have h3 : (accHi : ℝ) / ((100000000 : ℤ) : ℝ) / (SCALE : ℝ) = (accHi : ℝ) / (S18 : ℝ) := by
              rw [div_div, hS18_split]; norm_num
            exact (hhi_t.trans halt.2).trans (h3.symm.le.trans h2)
        have hiv0 : 0 ≤ (if bltInt (accLo / 100000000) 0 = true then (0 : ℤ) else accLo / 100000000) := by
          split_ifs with hneg
          · exact le_rfl
          · simp only [bltInt_eq, decide_eq_true_eq, not_lt] at hneg; exact hneg
        have hsq := sqGridINonneg_spec 5 (Real.exp (-y)) _ hiv0 hiv
        have hexp_eq : (Real.exp (-y)) ^ (2 ^ 5) = Real.exp (-((num : ℝ) / (den : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          dsimp [y]
          push_cast; field_simp [hdenR.ne']
        rwa [hexp_eq] at hsq

private lemma expPosTaylor18_spec (rem m : ℕ) (num d16 : ℤ) (y : ℝ)
    (hnum : 0 ≤ num) (hd16 : 0 < d16) (hy_eq : y = (num : ℝ) / (d16 : ℝ))
    (term acc : ℤ) (hm1 : 1 ≤ m)
    (ht : y ^ (m - 1) / ((m - 1).factorial : ℝ) ≤ (term : ℝ) / (S18 : ℝ))
    (hacc : ∑ k ∈ Finset.range m, y ^ k / (k.factorial : ℝ) ≤ (acc : ℝ) / (S18 : ℝ)) :
    let res := expPosTaylor18 rem m num d16 term acc
    y ^ (m + rem - 1) / ((m + rem - 1).factorial : ℝ) ≤ (res.1 : ℝ) / (S18 : ℝ) ∧
    ∑ k ∈ Finset.range (m + rem), y ^ k / (k.factorial : ℝ) ≤ (res.2 : ℝ) / (S18 : ℝ) := by
  induction rem generalizing m term acc with
  | zero => simpa [expPosTaylor18] using And.intro ht hacc
  | succ r ih =>
    unfold expPosTaylor18; dsimp only
    have hS18 := coarse_S18_real_pos
    have hmd_pos : (0 : ℤ) < (m : ℤ) * d16 := mul_pos (by exact_mod_cast (by omega : 0 < m)) hd16
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hd16R : (0 : ℝ) < (d16 : ℝ) := by exact_mod_cast hd16
    have hrec : y ^ m / (m.factorial : ℝ) =
        (y ^ (m - 1) / ((m - 1).factorial : ℝ)) * ((num : ℝ) / ((m : ℝ) * (d16 : ℝ))) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      rw [hy_eq, ← hm_eq]
      have hfac : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hmR.ne', hd16R.ne', hfac]
    have hnt : y ^ m / (m.factorial : ℝ) ≤
        ((ceilDiv (term * num) ((m : ℤ) * d16) : ℤ) : ℝ) / (S18 : ℝ) := by
      rw [hrec]
      have h1 := le_ceilDiv_real (term * num) hmd_pos
      have hnumR : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
      have h2 := mul_le_mul_of_nonneg_right ht (div_nonneg hnumR (mul_nonneg hmR.le hd16R.le))
      have h3 : ((term * num : ℤ) : ℝ) / (((m : ℤ) * d16 : ℤ) : ℝ) / (S18 : ℝ) =
          ((term : ℝ) / (S18 : ℝ)) * ((num : ℝ) / ((m : ℝ) * (d16 : ℝ))) := by push_cast; ring
      exact h2.trans (h3.symm.le.trans (div_le_div_of_nonneg_right h1 hS18.le))
    have hacc_next : ∑ k ∈ Finset.range (m + 1), y ^ k / (k.factorial : ℝ) ≤
        ((acc + ceilDiv (term * num) ((m : ℤ) * d16) : ℤ) : ℝ) / (S18 : ℝ) := by
      rw [Finset.sum_range_succ]; push_cast; rw [add_div]; exact add_le_add hacc hnt
    have hstep := ih (m + 1) _ _ (by omega) (by simpa using hnt) hacc_next
    have heq : m + 1 + r = m + (r + 1) := by omega
    rwa [heq] at hstep

private lemma expNegDenomTaylor18_spec (rem m : ℕ) (pos d16 : ℤ) (y : ℝ)
    (hpos : 0 ≤ pos) (hd16 : 0 < d16) (hy_eq : y = (pos : ℝ) / (d16 : ℝ))
    (term acc : ℤ) (hm1 : 1 ≤ m)
    (ht : (term : ℝ) / (S18 : ℝ) ≤ y ^ (m - 1) / ((m - 1).factorial : ℝ))
    (hacc : (acc : ℝ) / (S18 : ℝ) ≤ ∑ k ∈ Finset.range m, y ^ k / (k.factorial : ℝ)) :
    ((expNegDenomTaylor18 rem m pos d16 term acc : ℤ) : ℝ) / (S18 : ℝ) ≤
      ∑ k ∈ Finset.range (m + rem), y ^ k / (k.factorial : ℝ) := by
  induction rem generalizing m term acc with
  | zero => simpa [expNegDenomTaylor18] using hacc
  | succ r ih =>
    unfold expNegDenomTaylor18; dsimp only
    have hS18 := coarse_S18_real_pos
    have hmd_pos : (0 : ℤ) < (m : ℤ) * d16 := mul_pos (by exact_mod_cast (by omega : 0 < m)) hd16
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hd16R : (0 : ℝ) < (d16 : ℝ) := by exact_mod_cast hd16
    have hrec : y ^ m / (m.factorial : ℝ) =
        (y ^ (m - 1) / ((m - 1).factorial : ℝ)) * ((pos : ℝ) / ((m : ℝ) * (d16 : ℝ))) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      rw [hy_eq, ← hm_eq]
      have hfac : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hmR.ne', hd16R.ne', hfac]
    have hnt : (((term * pos) / ((m : ℤ) * d16) : ℤ) : ℝ) / (S18 : ℝ) ≤
        y ^ m / (m.factorial : ℝ) := by
      rw [hrec]
      have h1 := ediv_real_le (term * pos) hmd_pos
      have hposR : (0 : ℝ) ≤ (pos : ℝ) := by exact_mod_cast hpos
      have h2 := mul_le_mul_of_nonneg_right ht (div_nonneg hposR (mul_nonneg hmR.le hd16R.le))
      have h3 : ((term * pos : ℤ) : ℝ) / (((m : ℤ) * d16 : ℤ) : ℝ) / (S18 : ℝ) =
          ((term : ℝ) / (S18 : ℝ)) * ((pos : ℝ) / ((m : ℝ) * (d16 : ℝ))) := by push_cast; ring
      exact (div_le_div_of_nonneg_right h1 hS18.le).trans (h3.le.trans h2)
    have hacc_next : ((acc + (term * pos) / ((m : ℤ) * d16) : ℤ) : ℝ) / (S18 : ℝ) ≤
        ∑ k ∈ Finset.range (m + 1), y ^ k / (k.factorial : ℝ) := by
      rw [Finset.sum_range_succ]; push_cast; rw [add_div]; exact add_le_add hacc hnt
    have hstep := ih (m + 1) _ _ (by omega) (by simpa using hnt) hacc_next
    have heq : m + 1 + r = m + (r + 1) := by omega
    rwa [heq] at hstep

private lemma expNegDenomTaylor18_pos (rem m : ℕ) (pos d16 : ℤ)
    (hpos : 0 ≤ pos) (hd16 : 0 < d16) (term acc : ℤ) (hm1 : 1 ≤ m) (ht0 : 0 ≤ term) (hacc0 : 0 < acc) :
    0 < expNegDenomTaylor18 rem m pos d16 term acc := by
  induction rem generalizing m term acc with
  | zero => simpa [expNegDenomTaylor18] using hacc0
  | succ r ih =>
    unfold expNegDenomTaylor18; dsimp only
    have hmd_pos : (0 : ℤ) < (m : ℤ) * d16 := mul_pos (by exact_mod_cast (by omega : 0 < m)) hd16
    have hnt0 : 0 ≤ (term * pos) / ((m : ℤ) * d16) := Int.ediv_nonneg (mul_nonneg ht0 hpos) hmd_pos.le
    exact ih (m + 1) _ _ (by omega) hnt0 (by omega)

private lemma normUp18_eq (fuel : ℕ) (m e : ℤ) :
    ((normUp18 fuel m e).1 : ℝ) * (10 : ℝ) ^ (normUp18 fuel m e).2 = (m : ℝ) * (10 : ℝ) ^ e := by
  induction fuel generalizing m e with
  | zero => rfl
  | succ f ih =>
    unfold normUp18
    split_ifs with h
    · rw [ih]
      have h10 : (10 : ℝ) ≠ 0 := by norm_num
      rw [zpow_sub_one₀ h10]
      push_cast; field_simp [h10]
    · rfl

private lemma sqSci18Loop_spec (k : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (m e : ℤ)
    (hx : x ≤ (m : ℝ) * (10 : ℝ) ^ e) :
    x ^ (2 ^ k) ≤ ((sqSci18Loop k m e).1 : ℝ) * (10 : ℝ) ^ (sqSci18Loop k m e).2 := by
  induction k generalizing x m e with
  | zero => simpa [sqSci18Loop] using hx
  | succ j ih =>
    unfold sqSci18Loop; dsimp only
    have h10 : (0 : ℝ) < 10 := by norm_num
    have hS18 := coarse_S18_real_pos
    have hm_nn : 0 ≤ (m : ℝ) * (10 : ℝ) ^ e := hx0.trans hx
    have hsq1 : x * x ≤ ((ceilDiv (m * m) S18 : ℤ) : ℝ) * (10 : ℝ) ^ (2 * e + 18) := by
      have h1 := mul_le_mul hx hx hx0 hm_nn
      have h2 := le_ceilDiv_real (m * m) coarse_S18_pos
      have hpow : (10 : ℝ) ^ (2 * e + 18) = (10 : ℝ) ^ e * (10 : ℝ) ^ e * (S18 : ℝ) := by
        rw [zpow_add₀ h10.ne', two_mul, zpow_add₀ h10.ne', coarse_S18_eq_pow]
      rw [hpow]
      have h3 : ((m : ℝ) * (10 : ℝ) ^ e) * ((m : ℝ) * (10 : ℝ) ^ e) =
          (((m * m : ℤ) : ℝ) / (S18 : ℝ)) * ((10 : ℝ) ^ e * (10 : ℝ) ^ e * (S18 : ℝ)) := by
        push_cast; field_simp [hS18.ne']
      rw [h3] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hstep_le : ∀ (m1 e1 : ℤ), x * x ≤ (m1 : ℝ) * (10 : ℝ) ^ e1 →
        x * x ≤ ((if bleInt (10 * S18) m1 = true then ceilDiv m1 10 else m1 : ℤ) : ℝ) *
          (10 : ℝ) ^ (if bleInt (10 * S18) m1 = true then e1 + 1 else e1) := by
      intro m1 e1 h1
      split_ifs with hbig
      · have hcd := le_ceilDiv_real m1 (by decide : (0 : ℤ) < 10)
        rw [zpow_add_one₀ h10.ne']
        have hmul := mul_le_mul_of_nonneg_right hcd (mul_nonneg (zpow_nonneg h10.le e1) h10.le)
        have hcancel : ((m1 : ℝ) / ((10 : ℤ) : ℝ)) * ((10 : ℝ) ^ e1 * 10) = (m1 : ℝ) * (10 : ℝ) ^ e1 := by
          push_cast; field_simp [h10.ne']
        exact h1.trans (hcancel.symm.le.trans hmul)
      · exact h1
    split_ifs with hbig
    · have h2 := hstep_le (ceilDiv (m * m) S18) (2 * e + 18) hsq1
      simp only [hbig, ↓reduceIte] at h2
      have hrec := ih (x * x) (mul_nonneg hx0 hx0) _ _ h2
      have hpow : (x * x) ^ (2 ^ j) = x ^ (2 ^ (j + 1)) := by
        rw [← sq, ← pow_mul, mul_comm, pow_succ]
      rwa [hpow] at hrec
    · have hrec := ih (x * x) (mul_nonneg hx0 hx0) _ _ hsq1
      have hpow : (x * x) ^ (2 ^ j) = x ^ (2 ^ (j + 1)) := by
        rw [← sq, ← pow_mul, mul_comm, pow_succ]
      rwa [hpow] at hrec

/-- Outward soundness of `CoarseTypes.expSciHiRat`:
    for all `den > 0` and `|num| ≤ 65536 * den`, `SciHi.MemUpper (Real.exp (num / den)) (expSciHiRat num den)`. -/
theorem expSciHiRat_mem {num : ℤ} {den : ℕ} (hden : 0 < den)
    (habs : |num| ≤ ((65536 * den : ℕ) : ℤ)) :
    SciHi.MemUpper (Real.exp ((num : ℝ) / (den : ℝ))) (expSciHiRat num den) := by
  unfold expSciHiRat
  have hden0 : (den == 0) = false := by simp [Nat.ne_of_gt hden]
  simp only [hden0, Bool.false_eq_true, ↓reduceIte]
  by_cases hnum0 : num = 0
  · subst hnum0
    simp only [beq_self_eq_true, ↓reduceIte, Int.cast_zero, zero_div, Real.exp_zero]
    unfold SciHi.MemUpper SciHi.val; dsimp only
    rw [SCALE_eq_pow]; norm_num
  · have hn0 : (num == 0) = false := by simp [hnum0]
    simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    set d16 : ℤ := ((65536 * den : ℕ) : ℤ)
    have hd16_pos : (0 : ℤ) < d16 := by dsimp [d16]; positivity
    have hd16R : (0 : ℝ) < (d16 : ℝ) := by exact_mod_cast hd16_pos
    have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
    have hS18 := coarse_S18_real_pos
    have h10 : (0 : ℝ) < 10 := by norm_num
    set y : ℝ := (num : ℝ) / (d16 : ℝ)
    have hinit : Real.exp y ≤
        ((if bltInt 0 num = true then
            let p := expPosTaylor18 11 1 num d16 S18 S18
            (p.2 + ceilDiv (p.1 * num * 13) (12 * d16 * 12), (-18 : ℤ))
          else
            (ceilDiv (S18 * S18) (expNegDenomTaylor18 12 1 (-num) d16 S18 S18), (-18 : ℤ))).1 : ℝ) *
        (10 : ℝ) ^ (if bltInt 0 num = true then
            let p := expPosTaylor18 11 1 num d16 S18 S18
            (p.2 + ceilDiv (p.1 * num * 13) (12 * d16 * 12), (-18 : ℤ))
          else
            (ceilDiv (S18 * S18) (expNegDenomTaylor18 12 1 (-num) d16 S18 S18), (-18 : ℤ))).2 := by
      split_ifs with hpos
      · have hnum_pos : 0 < num := by simpa [bltInt_eq] using hpos
        have hy0 : 0 ≤ y := div_nonneg (by exact_mod_cast hnum_pos.le) hd16R.le
        have hy1 : |y| ≤ 1 := by
          rw [abs_of_nonneg hy0]; dsimp [y]
          rw [div_le_one hd16R]
          have hle : num ≤ d16 := by
            have := le_of_abs_le habs; exact this
          exact_mod_cast hle
        have hbd := (abs_le.mp (Real.exp_bound hy1 (n := 12) (by decide))).2
        rw [abs_of_nonneg hy0] at hbd
        have htay := expPosTaylor18_spec 11 1 num d16 y hnum_pos.le hd16_pos rfl S18 S18 le_rfl
          (by simp [div_self hS18.ne']) (by simp [div_self hS18.ne'])
        set t11 := (expPosTaylor18 11 1 num d16 S18 S18).1
        set acc11 := (expPosTaylor18 11 1 num d16 S18 S18).2
        have hrem_le : y ^ 12 * ((13 : ℝ) / ((Nat.factorial 12 : ℝ) * 12)) ≤
            ((ceilDiv (t11 * num * 13) (12 * d16 * 12) : ℤ) : ℝ) / (S18 : ℝ) := by
          have hden_rem : (0 : ℤ) < 12 * d16 * 12 := by positivity
          have h1 := le_ceilDiv_real (t11 * num * 13) hden_rem
          have h2 : y ^ 12 * ((13 : ℝ) / ((Nat.factorial 12 : ℝ) * 12)) =
              (y ^ 11 / (Nat.factorial 11 : ℝ)) * (((num : ℝ) * 13) / (12 * (d16 : ℝ) * 12)) := by
            have hf12 : (Nat.factorial 12 : ℝ) = 12 * (Nat.factorial 11 : ℝ) := by
              rw [Nat.factorial_succ]; push_cast; ring
            rw [hf12]; dsimp [y]
            have hf11 : (Nat.factorial 11 : ℝ) ≠ 0 := by positivity
            field_simp [hd16R.ne', hf11]
          rw [h2]
          have hnumR : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum_pos.le
          have h3 := mul_le_mul_of_nonneg_right htay.1
            (div_nonneg (mul_nonneg hnumR (by norm_num : (0 : ℝ) ≤ 13))
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hd16R.le) (by norm_num : (0 : ℝ) ≤ 12)))
          have h4 : ((t11 : ℝ) / (S18 : ℝ)) * (((num : ℝ) * 13) / (12 * (d16 : ℝ) * 12)) =
              (((t11 * num * 13 : ℤ) : ℝ) / ((12 * d16 * 12 : ℤ) : ℝ)) / (S18 : ℝ) := by
            push_cast; ring
          exact h3.trans (h4.le.trans (div_le_div_of_nonneg_right h1 hS18.le))
        dsimp only
        rw [zpow_neg, ← div_eq_mul_inv, ← coarse_S18_eq_pow]
        push_cast; rw [add_div]
        have h13_cast : ((Nat.succ 12 : ℕ) : ℝ) = 13 := by norm_num
        rw [h13_cast] at hbd
        linarith [htay.2, hrem_le, hbd]
      · have hnum_neg : num < 0 := by
          have hle : num ≤ 0 := by simpa [bltInt_eq] using hpos
          omega
        set pos : ℤ := -num
        have hpos_pos : 0 < pos := by dsimp [pos]; omega
        set z : ℝ := (pos : ℝ) / (d16 : ℝ)
        have hz0 : 0 ≤ z := div_nonneg (by exact_mod_cast hpos_pos.le) hd16R.le
        have hy_neg : y = -z := by dsimp [y, z, pos]; push_cast; ring
        have hden_le := expNegDenomTaylor18_spec 12 1 pos d16 z hpos_pos.le hd16_pos rfl S18 S18 le_rfl
          (by simp [div_self hS18.ne']) (by simp [div_self hS18.ne'])
        have hden_pos := expNegDenomTaylor18_pos 12 1 pos d16 hpos_pos.le hd16_pos S18 S18 le_rfl coarse_S18_pos.le coarse_S18_pos
        set denSum := expNegDenomTaylor18 12 1 pos d16 S18 S18
        have hexp_ge : (denSum : ℝ) / (S18 : ℝ) ≤ Real.exp z :=
          hden_le.trans (Real.sum_le_exp_of_nonneg hz0 13)
        have hdenSumR : (0 : ℝ) < (denSum : ℝ) := by exact_mod_cast hden_pos
        dsimp only
        rw [zpow_neg, ← div_eq_mul_inv, ← coarse_S18_eq_pow, hy_neg, Real.exp_neg]
        have hinv : (Real.exp z)⁻¹ ≤ (S18 : ℝ) / (denSum : ℝ) := by
          rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos z) hdenSumR, one_mul]
          rw [mul_comm]; exact (div_le_iff₀ hS18).mp hexp_ge
        have hcd := le_ceilDiv_real (S18 * S18) hden_pos
        have h2 : (S18 : ℝ) / (denSum : ℝ) = (((S18 * S18 : ℤ) : ℝ) / (denSum : ℝ)) / (S18 : ℝ) := by
          push_cast; field_simp [hS18.ne', hdenSumR.ne']
        exact hinv.trans (h2.le.trans (div_le_div_of_nonneg_right hcd hS18.le))
    set initPair := if bltInt 0 num = true then
        let p := expPosTaylor18 11 1 num d16 S18 S18
        (p.2 + ceilDiv (p.1 * num * 13) (12 * d16 * 12), (-18 : ℤ))
      else
        (ceilDiv (S18 * S18) (expNegDenomTaylor18 12 1 (-num) d16 S18 S18), (-18 : ℤ))
    have hnorm : Real.exp y ≤ ((normUp18 20 initPair.1 initPair.2).1 : ℝ) *
        (10 : ℝ) ^ (normUp18 20 initPair.1 initPair.2).2 := by
      rw [normUp18_eq]; exact hinit
    have hsq := sqSci18Loop_spec 16 (Real.exp y) (Real.exp_pos y).le _ _ hnorm
    have hexp_eq : (Real.exp y) ^ (2 ^ 16) = Real.exp ((num : ℝ) / (den : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1
      dsimp [y, d16]; push_cast; field_simp [hdenR.ne']
    rw [hexp_eq] at hsq
    set sqPair := sqSci18Loop 16 (normUp18 20 initPair.1 initPair.2).1 (normUp18 20 initPair.1 initPair.2).2
    apply SciHi.normPos_mem (Real.exp_pos _).le
    have hcd := le_ceilDiv_real sqPair.1 (by decide : (0 : ℤ) < 100000000)
    have h10_8 : (10 : ℝ) ^ (sqPair.2 + 8) = (10 : ℝ) ^ sqPair.2 * (100000000 : ℝ) := by
      rw [zpow_add₀ h10.ne']; norm_num
    rw [h10_8]
    have hmul := mul_le_mul_of_nonneg_right hcd (mul_nonneg (zpow_nonneg h10.le sqPair.2) (by norm_num : (0 : ℝ) ≤ 100000000))
    have hcancel : ((sqPair.1 : ℝ) / ((100000000 : ℤ) : ℝ)) * ((10 : ℝ) ^ sqPair.2 * 100000000) =
        (sqPair.1 : ℝ) * (10 : ℝ) ^ sqPair.2 := by push_cast; ring
    exact hsq.trans (hcancel.symm.le.trans hmul)

/-! ## 3. Exact `floorExpLe8` & Odd Primes `≤ 2980` Certification -/

/-- Exact certification of `Nat.floor (Real.exp (k : ℝ)) = floorExpLe8 k` for every `k ≤ 8`. -/
theorem floorExpLe8_eq : ∀ k : ℕ, k ≤ 8 → Nat.floor (Real.exp (k : ℝ)) = floorExpLe8 k := by
  have hcheck : ∀ (k n : ℕ), (n : ℝ) ≤ Real.exp (k : ℝ) → Real.exp (k : ℝ) < ((n + 1 : ℕ) : ℝ) →
      Nat.floor (Real.exp (k : ℝ)) = n := fun k n h1 h2 =>
    (Nat.floor_eq_iff (Real.exp_pos _).le).mpr ⟨h1, by simpa using h2⟩
  have he1_lo : (27182818 / 10000000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he1_hi : Real.exp 1 ≤ (27182819 / 10000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hpow : ∀ k : ℕ, Real.exp (k : ℝ) = (Real.exp 1) ^ k := fun k => by
    rw [← Real.exp_nat_mul]; simp
  intro k hk
  match k, hk with
  | 0, _ => apply hcheck 0 1 <;> simp
  | 1, _ => apply hcheck 1 2 <;> norm_num <;> linarith
  | 2, _ => apply hcheck 2 7 <;> rw [hpow]
            · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1_lo 2)
            · exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le he1_hi 2) (by norm_num)
  | 3, _ => apply hcheck 3 20 <;> rw [hpow]
            · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1_lo 3)
            · exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le he1_hi 3) (by norm_num)
  | 4, _ => apply hcheck 4 54 <;> rw [hpow]
            · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1_lo 4)
            · exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le he1_hi 4) (by norm_num)
  | 5, _ => apply hcheck 5 148 <;> rw [hpow]
            · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1_lo 5)
            · exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le he1_hi 5) (by norm_num)
  | 6, _ => apply hcheck 6 403 <;> rw [hpow]
            · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1_lo 6)
            · exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le he1_hi 6) (by norm_num)
  | 7, _ => apply hcheck 7 1096 <;> rw [hpow]
            · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1_lo 7)
            · exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le he1_hi 7) (by norm_num)
  | 8, _ => apply hcheck 8 2980 <;> rw [hpow]
            · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) he1_lo 8)
            · exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos 1).le he1_hi 8) (by norm_num)
  | _ + 9, hk => omega

private lemma isPrimeTrialLoop_iff (fuel n : ℕ) (hfuel : fuel ≤ 58) (hn : n < 3600) :
    isPrimeTrialLoop fuel n = true ↔ ∀ d : ℕ, 60 - fuel ≤ d → d * d ≤ n → ¬ (d ∣ n) := by
  induction fuel with
  | zero =>
    simp only [isPrimeTrialLoop, Nat.sub_zero, true_iff]
    intro d hd hsq
    nlinarith
  | succ f ih =>
    unfold isPrimeTrialLoop
    have hd_ge2 : 2 ≤ 60 - (f + 1) := by omega
    have hlt2 : ¬ (60 - (f + 1) < 2) := by omega
    simp only [hlt2, ↓reduceIte]
    set d0 := 60 - (f + 1)
    by_cases hgt : d0 * d0 > n
    · simp only [hgt, ↓reduceIte, true_iff]
      intro d hd hsq
      have : d0 * d0 ≤ d * d := Nat.mul_le_mul hd hd
      omega
    · simp only [hgt, ↓reduceIte]
      have hsq0 : d0 * d0 ≤ n := by omega
      by_cases hdvd : n % d0 = 0
      · have hbeq : (n % d0 == 0) = true := beq_iff_eq.mpr hdvd
        simp only [hbeq, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨d0, le_rfl, hsq0, Classical.not_not.mpr (Nat.dvd_of_mod_eq_zero hdvd)⟩
      · have hbeq : (n % d0 == 0) = false := beq_eq_false_iff_ne.mpr hdvd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [ih (by omega)]
        constructor
        · intro hall d hd hsq
          rcases eq_or_lt_of_le hd with rfl | hlt
          · intro hdiv; exact hdvd (Nat.mod_eq_zero_of_dvd hdiv)
          · exact hall d (by omega) hsq
        · intro hall d hd hsq
          exact hall d (by omega) hsq

theorem isPrimeTrial_iff_prime {n : ℕ} (hn : n ≤ 2980) :
    isPrimeTrial n = true ↔ n.Prime := by
  unfold isPrimeTrial
  by_cases hlt2 : n < 2
  · simp only [hlt2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · simp only [hlt2, ↓reduceIte]
    by_cases h23 : n = 2 ∨ n = 3
    · have hb : (n == 2 || n == 3) = true := by rcases h23 with rfl | rfl <;> decide
      simp only [hb, ↓reduceIte, true_iff]
      rcases h23 with rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
    · have hb : (n == 2 || n == 3) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; tauto
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hev : n % 2 = 0
      · have hb2 : (n % 2 == 0) = true := beq_iff_eq.mpr hev
        simp only [hb2, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hp
        have h2d : 2 ∣ n := Nat.dvd_of_mod_eq_zero hev
        rcases hp.eq_one_or_self_of_dvd 2 h2d with h | h <;> omega
      · have hb2 : (n % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
        simp only [hb2, Bool.false_eq_true, ↓reduceIte]
        rw [isPrimeTrialLoop_iff 58 n le_rfl (by omega)]
        simp only [show 60 - 58 = 2 by rfl]
        constructor
        · intro hall
          rw [Nat.prime_def_minFac]
          refine ⟨by omega, ?_⟩
          by_contra hne
          have hmf_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
          have hnp : ¬ n.Prime := by
            rw [Nat.prime_def_minFac]; intro ⟨_, hm⟩; exact hne hm
          have hmf_sq : n.minFac * n.minFac ≤ n := by
            simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
          exact hall n.minFac hmf_ge hmf_sq (Nat.minFac_dvd n)
        · intro hp d hd hsq hdiv
          rcases hp.eq_one_or_self_of_dvd d hdiv with h1 | hself
          · omega
          · subst hself; nlinarith

/-- `checkOddPrimes2980 ps = true` certifies `ps` is the exact duplicate-free list of odd primes `≤ 2980`. -/
theorem checkOddPrimes2980_sound {ps : List ℕ} (h : checkOddPrimes2980 ps = true) :
    ps.Nodup ∧ ∀ p : ℕ, p ∈ ps ↔ p.Prime ∧ 3 ≤ p ∧ p ≤ 2980 := by
  unfold checkOddPrimes2980 at h
  simp only [beq_iff_eq] at h
  have hgen : ∀ (N : ℕ), N = 2978 →
      let l := (List.range N).filterMap fun k => if isPrimeTrial (k + 3) then some (k + 3) else none
      l.Nodup ∧ ∀ p : ℕ, p ∈ l ↔ p.Prime ∧ 3 ≤ p ∧ p ≤ 2980 := by
    intro N hN
    constructor
    · refine List.Nodup.filterMap (f := fun k => if isPrimeTrial (k + 3) then some (k + 3) else none) ?_ List.nodup_range
      intro a b c ha hb
      split_ifs at ha hb <;> simp_all; omega
    · intro p
      simp only [List.mem_filterMap, List.mem_range]
      constructor
      · rintro ⟨k, hk, hsome⟩
        split_ifs at hsome with ht
        simp only [Option.some.injEq] at hsome
        subst hsome
        exact ⟨(isPrimeTrial_iff_prime (by omega)).mp ht, by omega, by omega⟩
      · rintro ⟨hp, hp3, hp2980⟩
        refine ⟨p - 3, by omega, ?_⟩
        have hsub : p - 3 + 3 = p := by omega
        simp [hsub, (isPrimeTrial_iff_prime hp2980).mpr hp]
  rw [h]
  exact hgen 2978 rfl


/-! ## 5. Ergonomic `logRatI` Range Lemma, `sciIterMul_mem`, and `computeCoarseBinWithExp_sound` -/

lemma logReduce2_in_range (fuel num den k2 : ℕ) (hle : den ≤ num) (hlt : num ≤ 2 ^ (fuel + 1) * den) :
    let res := logReduce2 fuel num den k2
    res.1 ≤ num ∧ num ≤ 2 * res.1 := by
  induction fuel generalizing den k2 with
  | zero =>
    simp only [logReduce2] at hlt ⊢
    exact ⟨hle, hlt⟩
  | succ f ih =>
    unfold logReduce2
    split_ifs with h
    · have h2 : 2 * den + 1 ≤ num := Nat.ble_eq.mp h
      refine ih (2 * den) (k2 + 1) (by omega) ?_
      have hpow : 2 ^ (f + 1 + 1) * den = 2 ^ (f + 1) * (2 * den) := by rw [pow_succ]; ring
      omega
    · have hnot : ¬ (2 * den + 1 ≤ num) := fun hh => h (Nat.ble_eq.mpr hh)
      exact ⟨hle, by omega⟩

/-- Convenient wrapper for `logRatI_mem` whenever `0 < den ≤ num ≤ 2^20 * den`. -/
theorem logRatI_mem_of_le {num den : ℕ} (hden : 0 < den) (hle : den ≤ num)
    (hlt : num ≤ 2 ^ 20 * den) :
    GridI.Mem (Real.log ((num : ℝ) / (den : ℝ))) (logRatI num den) :=
  logRatI_mem hden hle (logReduce2_in_range 20 num den 0 hle (by omega))

/-- Outward `SciHi` enclosure of iterated multiplication `x₀ * s^k` by `sciIterMul`. -/
theorem sciIterMul_mem {step : SciHi} {s : ℝ} (hs0 : 0 ≤ s) (hs : SciHi.MemUpper s step) :
    ∀ (k : ℕ) {x0 : ℝ} {e0 : SciHi}, 0 ≤ x0 → SciHi.MemUpper x0 e0 →
      SciHi.MemUpper (x0 * s ^ k) (sciIterMul step k e0)
  | 0, x0, e0, _, hx => by simpa [sciIterMul] using hx
  | k + 1, x0, e0, hx0, hx => by
    unfold sciIterMul
    have hmul : SciHi.MemUpper (x0 * s) (e0.mul step) := SciHi.mul_mem hx0 hs0 hx hs
    have hrec := sciIterMul_mem hs0 hs k (mul_nonneg hx0 hs0) hmul
    simpa [pow_succ', mul_assoc] using hrec

/-- Unpacks any single bin `j ∈ [j0, j0 + rem)` from `checkGridBinsRange = true`. -/
theorem checkGridBinsRange_get {primes : List ℕ} {g : CoarsePrimeGrid}
    {expStep exp34Step : SciHi} :
    ∀ (rem j0 : ℕ) (e1 e2 : SciHi),
      checkGridBinsRange primes g expStep exp34Step rem j0 e1 e2 = true →
      ∀ j : ℕ, j0 ≤ j → j < j0 + rem →
        let expHi := sciIterMul expStep (j - j0) e1
        let exp34 := sciIterMul exp34Step (j - j0) e2
        g.bins.get j = some (
          if j == 0 then computeCoarseBinWithExp primes 0 0 SciHi.zero SciHi.zero
          else if j == 1 then
            if g.step == 2 then computeCoarseBinWithExp primes 1 2 expHi exp34
            else computeCoarseBinWithExp primes ((3 * g.step) / 4) g.step expHi exp34
          else computeCoarseBinWithExp primes ((j - 1) * g.step) (j * g.step) expHi exp34)
  | 0, j0, _, _, _, j, hge, hlt => by omega
  | rem + 1, j0, e1, e2, hchk, j, hge, hlt => by
    simp only [checkGridBinsRange, Bool.and_eq_true, beq_iff_eq] at hchk
    by_cases hj : j = j0
    · subst hj
      simpa [Nat.sub_self, sciIterMul] using hchk.1
    · have hrec := checkGridBinsRange_get rem (j0 + 1) (e1.mul expStep) (e2.mul exp34Step)
        hchk.2 j (by omega) (by omega)
      have hsub : j - j0 = (j - (j0 + 1)) + 1 := by omega
      simpa [hsub, sciIterMul] using hrec

/-- Unpacks any 4-bin super-mass `j4 ∈ [j0, j0 + rem)` from `checkGridMass4Range = true`. -/
theorem checkGridMass4Range_get {g : CoarsePrimeGrid} :
    ∀ (rem j0 : ℕ), checkGridMass4Range g rem j0 = true →
      ∀ j4 : ℕ, j0 ≤ j4 → j4 < j0 + rem →
        ∃ b1 b2 b3 b4 : CoarsePrimeBin,
          g.bins.get (4 * j4 - 3) = some b1 ∧
          g.bins.get (4 * j4 - 2) = some b2 ∧
          g.bins.get (4 * j4 - 1) = some b3 ∧
          g.bins.get (4 * j4) = some b4 ∧
          g.mass4Tab.get j4 = b1.massHi + b2.massHi + b3.massHi + b4.massHi
  | 0, j0, _, j4, hge, hlt => by omega
  | rem + 1, j0, hchk, j4, hge, hlt => by
    unfold checkGridMass4Range at hchk
    cases hb1 : g.bins.get (4 * j0 - 3) with
    | none => simp [hb1] at hchk
    | some b1 =>
      cases hb2 : g.bins.get (4 * j0 - 2) with
      | none => simp [hb1, hb2] at hchk
      | some b2 =>
        cases hb3 : g.bins.get (4 * j0 - 1) with
        | none => simp [hb1, hb2, hb3] at hchk
        | some b3 =>
          cases hb4 : g.bins.get (4 * j0) with
          | none => simp [hb1, hb2, hb3, hb4] at hchk
          | some b4 =>
            simp only [hb1, hb2, hb3, hb4, Bool.and_eq_true, beq_iff_eq] at hchk
            by_cases hj : j4 = j0
            · subst hj; exact ⟨b1, b2, b3, b4, hb1, hb2, hb3, hb4, hchk.1⟩
            · exact checkGridMass4Range_get rem (j0 + 1) hchk.2 j4 (by omega) (by omega)

/-- Exact finite set of odd primes in `(e^{loInt}, e^{hiInt}]`. -/
noncomputable def binPrimes (loInt hiInt : ℕ) : Finset ℕ :=
  (Finset.Ioc (Nat.floor (Real.exp (loInt : ℝ))) (Nat.floor (Real.exp (hiInt : ℝ)))).filter
    (fun p => p.Prime ∧ 3 ≤ p)

theorem smallPrimesInBin_spec {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    (loInt hiInt : ℕ) :
    (smallPrimesInBin primes loInt hiInt).Nodup ∧
    ∀ p : ℕ, p ∈ smallPrimesInBin primes loInt hiInt ↔ p ∈ binPrimes loInt (min hiInt 8) := by
  obtain ⟨hnd, hmem⟩ := checkOddPrimes2980_sound hprimes
  unfold smallPrimesInBin
  by_cases h8 : Nat.ble 8 loInt = true
  · simp only [h8, ↓reduceIte, List.nodup_nil, List.not_mem_nil, false_iff, true_and]
    have hlo8 : 8 ≤ loInt := Nat.ble_eq.mp h8
    intro p hp
    simp only [binPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hle : Real.exp ((min hiInt 8 : ℕ) : ℝ) ≤ Real.exp (loInt : ℝ) :=
      Real.exp_le_exp.mpr (by exact_mod_cast le_trans (min_le_right hiInt 8) hlo8)
    have hfl : Nat.floor (Real.exp ((min hiInt 8 : ℕ) : ℝ)) ≤ Nat.floor (Real.exp (loInt : ℝ)) :=
      Nat.floor_mono hle
    omega
  · simp only [h8, Bool.false_eq_true, ↓reduceIte]
    have hlo_lt8 : loInt < 8 := by
      have : ¬ (8 ≤ loInt) := fun h => h8 (Nat.ble_eq.mpr h); omega
    have hmin_eq : (if Nat.ble hiInt 8 = true then hiInt else 8) = min hiInt 8 := by
      split_ifs with hb
      · exact (Nat.min_eq_left (Nat.ble_eq.mp hb)).symm
      · have : ¬ (hiInt ≤ 8) := fun h => hb (Nat.ble_eq.mpr h)
        exact (Nat.min_eq_right (by omega)).symm
    rw [hmin_eq]
    refine ⟨hnd.filter _, fun p => ?_⟩
    simp only [List.mem_filter, Bool.and_eq_true, Nat.ble_eq, hmem, binPrimes, Finset.mem_filter, Finset.mem_Ioc]
    rw [← floorExpLe8_eq loInt (by omega), ← floorExpLe8_eq (min hiInt 8) (min_le_right _ _)]
    constructor
    · rintro ⟨⟨hp, hp3, _⟩, h1, h2⟩
      exact ⟨⟨by omega, h2⟩, hp, hp3⟩
    · rintro ⟨⟨h1, h2⟩, hp, hp3⟩
      have hp2980 : p ≤ 2980 := by
        have hle8 : Nat.floor (Real.exp ((min hiInt 8 : ℕ) : ℝ)) ≤ Nat.floor (Real.exp ((8 : ℕ) : ℝ)) :=
          Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast min_le_right hiInt 8))
        rw [floorExpLe8_eq 8 le_rfl] at hle8
        exact h2.trans hle8
      exact ⟨⟨hp, hp3, hp2980⟩, by omega, h2⟩

lemma exp_ge_thresholds :
    (151 : ℝ) ≤ Real.exp 8 ∧
    (202500 : ℝ) ≤ Real.exp 13 ∧
    (10 : ℝ) ^ (10 : ℕ) ≤ Real.exp 24 ∧
    (10 : ℝ) ^ (20 : ℕ) ≤ Real.exp 47 ∧
    (451 : ℝ) * (SCALE : ℝ) ≤ 100 * Real.exp 25 := by
  have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : ∀ k : ℕ, (27 / 10 : ℝ) ^ k ≤ Real.exp (k : ℝ) := fun k => by
    have h := pow_le_pow_left₀ (by norm_num) he1 k
    rwa [← Real.exp_nat_mul, mul_one] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by norm_num) (hpow 8)
  · exact le_trans (by norm_num) (hpow 13)
  · exact le_trans (by norm_num) (hpow 24)
  · exact le_trans (by norm_num) (hpow 47)
  · have hS_eq : (SCALE : ℝ) = 10000000000 := by unfold SCALE; norm_num
    rw [hS_eq]
    have h25 : (27 / 10 : ℝ) ^ 25 ≤ Real.exp 25 := by simpa using hpow 25
    have hnum : (451 : ℝ) * 10000000000 ≤ 100 * (27 / 10 : ℝ) ^ 25 := by norm_num
    linarith

lemma expNegI_hi_le_1e8_of_ge_8 : ∀ k : ℕ, 8 ≤ k → (expNegI k 1).hi ≤ 100000000 := by
  have hd : (List.range 17).all (fun i => bleInt (expNegI (i + 8) 1).hi 100000000) = true := by
    decide +kernel
  intro k hk
  by_cases h25 : 25 ≤ k
  · unfold expNegI
    have h1 : (1 == 0) = false := rfl
    have h2 : (k == 0) = false := by simp [show k ≠ 0 by omega]
    have h3 : Nat.ble (25 * 1) k = true := Nat.ble_eq.mpr (by omega)
    simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, h3]; decide
  · have hm := List.all_eq_true.mp hd (k - 8) (List.mem_range.mpr (by omega))
    rw [show k - 8 + 8 = k by omega, bleInt_eq, decide_eq_true_eq] at hm; exact hm

private lemma clamp0_nonneg (x : ℤ) : 0 ≤ (if bltInt x 0 = true then (0 : ℤ) else x) := by
  by_cases h : x < 0
  · simp [bltInt_eq, h]
  · simp only [bltInt_eq, decide_eq_true_eq, h, ↓reduceIte]; omega

private lemma expNegI_lo_nonneg (num den : ℕ) : 0 ≤ (expNegI num den).lo := by
  unfold expNegI
  cases (den == 0 || num == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases Nat.ble (25 * den) num
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.ble (100 * num) den
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep : ∀ (k : ℕ) (iv : GridI), 0 ≤ iv.lo → 0 ≤ (sqGridINonneg k iv).lo := by
          intro k
          induction k with
          | zero => intro iv h; exact h
          | succ m ih =>
            intro iv h
            apply ih
            unfold GridI.mulNonneg; dsimp only
            exact Int.ediv_nonneg (mul_nonneg h h) SCALE_nonneg
        exact hstep 5 _ (clamp0_nonneg _)
      · simp only [↓reduceIte]; exact clamp0_nonneg _
    · simp only [↓reduceIte]; exact le_rfl
  · simp only [↓reduceIte]; exact SCALE_nonneg

private lemma logArtanhLoop_lo_nonneg (rem m : ℕ) (u2Lo u2Hi curLo curHi sumLo sumHi : ℤ)
    (hu2 : 0 ≤ u2Lo) (hcur : 0 ≤ curLo) (hsum : 0 ≤ sumLo) :
    0 ≤ (logArtanhLoop rem m u2Lo u2Hi curLo curHi sumLo sumHi).1 := by
  induction rem generalizing m curLo curHi sumLo sumHi with
  | zero => exact hsum
  | succ r ih =>
    unfold logArtanhLoop; dsimp only
    have hnext : 0 ≤ (curLo * u2Lo) / SCALE := Int.ediv_nonneg (mul_nonneg hcur hu2) SCALE_nonneg
    have hterm : 0 ≤ ((curLo * u2Lo) / SCALE) / ((2 * m + 1 : ℕ) : ℤ) :=
      Int.ediv_nonneg hnext (Int.natCast_nonneg _)
    exact ih (m + 1) _ _ _ _ hnext (add_nonneg hsum hterm)

lemma logRatI_lo_nonneg (num den : ℕ) : 0 ≤ (logRatI num den).lo := by
  unfold logRatI
  cases (den == 0 || !Nat.ble den num)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases (num == den)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.ble (100 * (num - den)) (num + den)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (!Nat.ble (logReduce2 20 num den 0).1 num || !Nat.ble num (2 * (logReduce2 20 num den 0).1))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases (num == (logReduce2 20 num den 0).1)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hk2 : 0 ≤ ((logReduce2 20 num den 0).2 : ℤ) * log2I.lo :=
              mul_nonneg (Int.natCast_nonneg _) (by decide)
            have hcur0 : 0 ≤ (2 * ((num - (logReduce2 20 num den 0).1 : ℕ) : ℤ) * SCALE) /
                ((num + (logReduce2 20 num den 0).1 : ℕ) : ℤ) :=
              Int.ediv_nonneg (mul_nonneg (mul_nonneg (by decide) (Int.natCast_nonneg _)) SCALE_nonneg) (Int.natCast_nonneg _)
            have hu20 : 0 ≤ (((num - (logReduce2 20 num den 0).1 : ℕ) : ℤ) *
                ((num - (logReduce2 20 num den 0).1 : ℕ) : ℤ) * SCALE) /
                (((num + (logReduce2 20 num den 0).1 : ℕ) : ℤ) * ((num + (logReduce2 20 num den 0).1 : ℕ) : ℤ)) :=
              Int.ediv_nonneg (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) SCALE_nonneg)
                (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
            exact add_nonneg hk2 (logArtanhLoop_lo_nonneg 11 1 _ _ _ _ _ _ hu20 hcur0 hcur0)
          · simp only [↓reduceIte]; exact mul_nonneg (Int.natCast_nonneg _) (by decide)
        · simp only [↓reduceIte]; exact le_rfl
      · simp only [↓reduceIte]
        have hcur0 : 0 ≤ (2 * ((num - den : ℕ) : ℤ) * SCALE) / ((num + den : ℕ) : ℤ) :=
          Int.ediv_nonneg (mul_nonneg (mul_nonneg (by decide) (Int.natCast_nonneg _)) SCALE_nonneg) (Int.natCast_nonneg _)
        have hu20 : 0 ≤ (((num - den : ℕ) : ℤ) * ((num - den : ℕ) : ℤ) * SCALE) /
            (((num + den : ℕ) : ℤ) * ((num + den : ℕ) : ℤ)) :=
          Int.ediv_nonneg (mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) SCALE_nonneg)
            (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
        have hc10 : 0 ≤ ((2 * ((num - den : ℕ) : ℤ) * SCALE) / ((num + den : ℕ) : ℤ) *
            ((((num - den : ℕ) : ℤ) * ((num - den : ℕ) : ℤ) * SCALE) /
              (((num + den : ℕ) : ℤ) * ((num + den : ℕ) : ℤ)))) / SCALE :=
          Int.ediv_nonneg (mul_nonneg hcur0 hu20) SCALE_nonneg
        exact add_nonneg hcur0 (Int.ediv_nonneg hc10 (by decide))
    · simp only [↓reduceIte]; exact le_rfl
  · simp only [↓reduceIte]; exact le_rfl

lemma logRatI_lo_nonneg_2_to_64 :
    (List.range 63).all (fun j => bleInt 0 (logRatI (j + 2) 1).lo) = true := by
  rw [List.all_eq_true]
  intro j _
  rw [bleInt_eq, decide_eq_true_eq]
  exact logRatI_lo_nonneg (j + 2) 1

lemma gAlpha1_aux_signs :
    0 ≤ (logRatI 65 1).hi ∧
    0 ≤ (logRatI 64 1).lo ∧
    (0 : ℤ) < ((List.range 63).foldl (fun (acc : ℤ × ℤ) k =>
      let n := k + 2
      let ln := logRatI n 1
      let wLo := (expNegI (3 * ln.hi.toNat) (2 * SCALE.toNat)).lo
      let wHi := (expNegI (3 * ln.lo.toNat) (2 * SCALE.toNat)).hi
      (acc.1 + wLo, acc.2 + ceilDiv (wHi * ln.hi) SCALE)) (SCALE, 0)).1 +
      2 * (expNegI (logRatI 65 1).hi.toNat (2 * SCALE.toNat)).lo := by
  refine ⟨?_, logRatI_lo_nonneg 64 1, ?_⟩
  · have hm := logRatI_mem_of_le (num := 65) (den := 1) (by decide) (by decide) (by decide)
    have hlog0 : (0 : ℝ) ≤ Real.log ((65 : ℕ) / (1 : ℕ)) := Real.log_nonneg (by norm_num)
    have hhi := hlog0.trans hm.2
    have hS := SCALE_real_pos
    have : (0 : ℝ) ≤ ((logRatI 65 1).hi : ℝ) := by
      have := (le_div_iff₀ hS).mp hhi; linarith
    exact_mod_cast this
  · have hfold_pos : ∀ (l : List ℕ) (init : ℤ × ℤ), 0 < init.1 →
        0 < (l.foldl (fun (acc : ℤ × ℤ) k =>
          let n := k + 2
          let ln := logRatI n 1
          let wLo := (expNegI (3 * ln.hi.toNat) (2 * SCALE.toNat)).lo
          let wHi := (expNegI (3 * ln.lo.toNat) (2 * SCALE.toNat)).hi
          (acc.1 + wLo, acc.2 + ceilDiv (wHi * ln.hi) SCALE)) init).1 := by
      intro l
      induction l with
      | nil => intro init h; exact h
      | cons k rest ih =>
        intro init h
        apply ih
        dsimp only
        linarith [expNegI_lo_nonneg (3 * (logRatI (k + 2) 1).hi.toNat) (2 * SCALE.toNat)]
    have h1 := hfold_pos (List.range 63) (SCALE, 0) SCALE_pos
    have h2 := expNegI_lo_nonneg (logRatI 65 1).hi.toNat (2 * SCALE.toNat)
    linarith

lemma expNegI_hi_lt_scale_of_ge_8 : ∀ st : ℕ, 8 ≤ st → (expNegI st 1).hi < SCALE :=
  fun st hst => lt_of_le_of_lt (expNegI_hi_le_1e8_of_ge_8 st hst) (by decide)

lemma sum_Ioc_sub_Ico_bound {w z₁ : ℝ} (hw : 2 ≤ w) (hwz : w ≤ z₁)
    {f : ℕ → ℝ} (hf_nn : ∀ p, 0 ≤ f p) (hf_anti : ∀ p : ℕ, w ≤ (p : ℝ) → f p ≤ 1 / (w - 1)) :
    (∑ p ∈ (Finset.Ioc (Nat.floor w) (Nat.floor z₁)).filter Nat.Prime, f p) ≤
      (∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, f p) + 1 / (w - 1) ∧
    (∑ p ∈ (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime, f p) ≤
      (∑ p ∈ (Finset.Ioc (Nat.floor w) (Nat.floor z₁)).filter Nat.Prime, f p) + 1 / (w - 1) := by
  have hw0 : 0 ≤ w := by linarith
  have hz0 : 0 ≤ z₁ := by linarith
  set A := (Finset.Ioc (Nat.floor w) (Nat.floor z₁)).filter Nat.Prime
  set B := (Finset.Ico (Nat.ceil w) (Nat.ceil z₁)).filter Nat.Prime
  constructor
  · have hsub : A ⊆ insert (Nat.floor z₁) B := by
      intro p hp
      simp only [A, B, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hp ⊢
      by_cases htop : p = Nat.floor z₁
      · exact Or.inl htop
      · right
        have hlt_fl : p < Nat.floor z₁ := lt_of_le_of_ne hp.1.2 htop
        have hlt_cl : p < Nat.ceil z₁ := lt_of_lt_of_le hlt_fl (Nat.floor_le_ceil z₁)
        have hgt_w : w < (p : ℝ) := (Nat.floor_lt hw0).mp hp.1.1
        have hge_cl : Nat.ceil w ≤ p := Nat.ceil_le.mpr hgt_w.le
        exact ⟨⟨hge_cl, hlt_cl⟩, hp.2⟩
    have hsum_le : ∑ p ∈ A, f p ≤ ∑ p ∈ insert (Nat.floor z₁) B, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf_nn p
    by_cases hmem : Nat.floor z₁ ∈ B
    · rw [Finset.insert_eq_of_mem hmem] at hsum_le
      have hpos : 0 ≤ 1 / (w - 1) := div_nonneg zero_le_one (by linarith)
      linarith
    · rw [Finset.sum_insert hmem] at hsum_le
      by_cases hge : w ≤ (Nat.floor z₁ : ℝ)
      · linarith [hf_anti (Nat.floor z₁) hge]
      · -- If `⌊z₁⌋ < w`, then `⌊z₁⌋ ≤ ⌊w⌋`, so `A = ∅`!
        have hAempty : A = ∅ := by
          ext p; simp only [A, Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and]
          intro hI _
          have hfl_le : Nat.floor z₁ ≤ Nat.floor w := by
            have : (Nat.floor z₁ : ℝ) < w := lt_of_not_ge hge
            exact Nat.le_floor (by
              have h1 := Nat.lt_floor_add_one w
              have h2 : Nat.floor z₁ < Nat.floor w + 1 := by exact_mod_cast (lt_trans this h1)
              have : (Nat.floor z₁ : ℝ) ≤ w := this.le
              exact_mod_cast this)
          omega
        rw [hAempty, Finset.sum_empty]
        have hBnn : 0 ≤ ∑ p ∈ B, f p := Finset.sum_nonneg fun p _ => hf_nn p
        have hpos : 0 ≤ 1 / (w - 1) := div_nonneg zero_le_one (by linarith)
        linarith
  · have hsub : B ⊆ insert (Nat.ceil w) A := by
      intro p hp
      simp only [A, B, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico] at hp ⊢
      by_cases hbot : p = Nat.ceil w
      · exact Or.inl hbot
      · right
        have hgt_cl : Nat.ceil w < p := lt_of_le_of_ne hp.1.1 (Ne.symm hbot)
        have hgt_fl : Nat.floor w < p := lt_of_le_of_lt (Nat.floor_le_ceil w) hgt_cl
        have hlt_z : (p : ℝ) < z₁ := by
          by_contra hge
          push Not at hge
          have : Nat.ceil z₁ ≤ p := Nat.ceil_le.mpr hge
          omega
        have hle_fl : p ≤ Nat.floor z₁ := Nat.le_floor hlt_z.le
        exact ⟨⟨hgt_fl, hle_fl⟩, hp.2⟩
    have hsum_le : ∑ p ∈ B, f p ≤ ∑ p ∈ insert (Nat.ceil w) A, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf_nn p
    by_cases hmem : Nat.ceil w ∈ A
    · rw [Finset.insert_eq_of_mem hmem] at hsum_le
      have hpos : 0 ≤ 1 / (w - 1) := div_nonneg zero_le_one (by linarith)
      linarith
    · rw [Finset.sum_insert hmem] at hsum_le
      have hge : w ≤ (Nat.ceil w : ℝ) := Nat.le_ceil w
      linarith [hf_anti (Nat.ceil w) hge]

end BuchstabSwitchingK2.FiniteSlabs
