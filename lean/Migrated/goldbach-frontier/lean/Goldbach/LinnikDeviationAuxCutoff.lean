import Goldbach.LinnikDefs

/-!
# Module B, part 4: the exponent cutoff `ell`

`ell N = ⌊cutArg N⌋₊` with `cutArg N = log (N / (16 log² N)) / log 2`.

* `log_cut`: `log (N/(16 log²N)) = log N - log 16 - 2 log log N` for `N ≥ 2`.
* `log_le_mul_self`, `loglog_eventually_nat`: `log log N ≤ δ log N` eventually, for each `δ > 0`,
  from `log y = 2 log √y ≤ 2 √y`.
* `ratio_tendsto`: `ell N / log N → 1/log 2` by squeezing between `cutArg N - 1` and
  `log N / log 2`.
* `cutoff_certificate : lk_cutoff`.
* `ell_two_mul_lower`: `log X - 4 log 2 - 2 log log (2X) < ell (2X) · log 2`, used for the
  bad-set measure.
-/

namespace Goldbach.Linnik.Deviation

open Filter Topology

noncomputable section

/-- The real number whose floor is `ell N`. -/
def cutArg (N : ℕ) : ℝ := Real.log ((N : ℝ) / (16 * Real.log N ^ 2)) / Real.log 2

lemma ell_eq_floor (N : ℕ) : ell N = ⌊cutArg N⌋₊ := rfl

lemma log2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- `log y ≤ δ y` once `y ≥ 4/δ²`. -/
lemma log_le_mul_self {y δ : ℝ} (hy : 0 < y) (hδ : 0 < δ) (hyδ : 4 / δ ^ 2 ≤ y) :
    Real.log y ≤ δ * y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy.le]
    ring
  have h2 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hs
  have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
  have h4 : (δ * Real.sqrt y) ^ 2 = δ ^ 2 * y := by rw [mul_pow, Real.sq_sqrt hy.le]
  have h5 : 4 ≤ δ ^ 2 * y := by
    rw [div_le_iff₀ (by positivity)] at hyδ
    linarith
  have h3 : 2 ≤ δ * Real.sqrt y := by
    nlinarith [mul_pos hδ hs]
  nlinarith [mul_pos hδ hs]

lemma loglog_eventually {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, Real.log (Real.log x) ≤ δ * Real.log x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max (4 / δ ^ 2) 1)] with x hx
  have h1 : 1 ≤ Real.log x := le_trans (le_max_right _ _) hx
  exact log_le_mul_self (by linarith) hδ (le_trans (le_max_left _ _) hx)

lemma loglog_eventually_nat {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Real.log (Real.log N) ≤ δ * Real.log N :=
  tendsto_natCast_atTop_atTop.eventually (loglog_eventually hδ)

lemma log_cut {N : ℕ} (hN : 2 ≤ N) :
    Real.log ((N : ℝ) / (16 * Real.log N ^ 2)) =
      Real.log N - Real.log 16 - 2 * Real.log (Real.log N) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  push_cast
  ring

lemma ell_gt (N : ℕ) : cutArg N - 1 < (ell N : ℝ) := by
  rw [ell_eq_floor]
  have := Nat.lt_floor_add_one (cutArg N)
  linarith

lemma one_le_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

lemma ell_le (N : ℕ) (hN : 3 ≤ N) : (ell N : ℝ) ≤ Real.log N / Real.log 2 := by
  have hlogN := one_le_log_of_three_le hN
  have hll : 0 ≤ Real.log (Real.log N) := Real.log_nonneg hlogN
  have h16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hcut : cutArg N ≤ Real.log N / Real.log 2 := by
    unfold cutArg
    rw [log_cut (by omega)]
    apply div_le_div_of_nonneg_right _ log2_pos.le
    linarith
  rcases le_or_gt 0 (cutArg N) with h | h
  · rw [ell_eq_floor]
    exact (Nat.floor_le h).trans hcut
  · rw [ell_eq_floor, Nat.floor_eq_zero.mpr (by linarith)]
    simp only [Nat.cast_zero]
    exact div_nonneg (by linarith) log2_pos.le

lemma ratio_tendsto :
    Tendsto (fun N : ℕ => (ell N : ℝ) / Real.log N) atTop (𝓝 (1 / Real.log 2)) := by
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log N) / Real.log N) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h1
    exact h1.comp hlogN
  have h32 : Tendsto (fun N : ℕ => Real.log 32 / Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlogN
  set g : ℕ → ℝ := fun N =>
    (1 - Real.log 32 / Real.log N - 2 * (Real.log (Real.log N) / Real.log N)) / Real.log 2
    with hgdef
  have hg : Tendsto g atTop (𝓝 (1 / Real.log 2)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h32).sub (hll.const_mul 2)
    have := this.div_const (Real.log 2)
    simpa [hgdef] using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hl : 0 < Real.log N := Real.log_pos (by linarith)
    have hlow := ell_gt N
    unfold cutArg at hlow
    rw [log_cut (by omega)] at hlow
    rw [le_div_iff₀ hl]
    have h32' : Real.log 32 = Real.log 16 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have : g N * Real.log N =
        (Real.log N - Real.log 16 - 2 * Real.log (Real.log N)) / Real.log 2 - 1 := by
      simp only [hgdef]
      rw [h32']
      field_simp
      ring
    rw [this]
    linarith
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hl : 0 < Real.log N := Real.log_pos (by linarith)
    rw [div_le_iff₀ hl]
    calc (ell N : ℝ) ≤ Real.log N / Real.log 2 := ell_le N hN
      _ = 1 / Real.log 2 * Real.log N := by ring

lemma log_two_mul_nat {X : ℕ} (hX : 1 ≤ X) :
    Real.log ((2 * X : ℕ) : ℝ) = Real.log 2 + Real.log X := by
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  push_cast
  rw [Real.log_mul (by norm_num) (by linarith)]

lemma loglog_two_mul {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop,
      Real.log (Real.log 2 + Real.log X) ≤ δ * (Real.log 2 + Real.log X) := by
  have hmap : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_mono (fun X : ℕ => (show X ≤ 2 * X by omega)) tendsto_id
  filter_upwards [hmap.eventually (loglog_eventually_nat hδ), eventually_ge_atTop 1] with X hX h1
  rw [log_two_mul_nat h1] at hX
  exact hX

/-- The lower bound for the cutoff at `N = 2X`. -/
lemma ell_two_mul_lower {X : ℕ} (hX : 1 ≤ X) :
    Real.log X - 4 * Real.log 2 - 2 * Real.log (Real.log 2 + Real.log X) <
      (ell (2 * X) : ℝ) * Real.log 2 := by
  have hlow := ell_gt (2 * X)
  unfold cutArg at hlow
  rw [log_cut (by omega), log_two_mul_nat hX] at hlow
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [h16] at hlow
  have := log2_pos
  have key : (Real.log 2 + Real.log X - 4 * Real.log 2 -
      2 * Real.log (Real.log 2 + Real.log X)) / Real.log 2 - 1 < (ell (2 * X) : ℝ) := hlow
  rw [div_sub_one this.ne', div_lt_iff₀ this] at key
  linarith

theorem cutoff_certificate : lk_cutoff := by
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr := ratio_tendsto
  have hpos : (0 : ℝ) < 1 / Real.log 2 := div_pos one_pos log2_pos
  have h1 : Tendsto ell atTop atTop := by
    have hmul := hr.pos_mul_atTop hpos hlogN
    have : Tendsto (fun N : ℕ => (ell N : ℝ)) atTop atTop := by
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hl : 0 < Real.log N := Real.log_pos (by linarith)
      field_simp
    exact tendsto_natCast_atTop_iff.mp this
  refine ⟨h1, ?_, ?_, ?_⟩
  · have := hr.inv₀ hpos.ne'
    rw [one_div, inv_inv] at this
    refine this.congr' ?_
    filter_upwards with N
    simp only [inv_div]
  · filter_upwards [h1.eventually_ge_atTop 1, eventually_ge_atTop 2] with N hN hN2
    have hcut : 1 ≤ cutArg N := by
      have : 0 < ⌊cutArg N⌋₊ := by
        rw [← ell_eq_floor]
        omega
      exact Nat.floor_pos.mp this
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hl : 0 < Real.log N := Real.log_pos (by linarith)
    have hq : 0 < (N : ℝ) / (16 * Real.log N ^ 2) := by positivity
    have h2a : (2 : ℝ) ^ (cutArg N) = (N : ℝ) / (16 * Real.log N ^ 2) := by
      rw [Real.rpow_def_of_pos two_pos]
      unfold cutArg
      have : Real.log 2 * (Real.log ((N : ℝ) / (16 * Real.log N ^ 2)) / Real.log 2) =
          Real.log ((N : ℝ) / (16 * Real.log N ^ 2)) := by
        field_simp
      rw [this, Real.exp_log hq]
    calc (2 : ℝ) ^ (ell N) = (2 : ℝ) ^ ((ell N : ℕ) : ℝ) := (Real.rpow_natCast 2 (ell N)).symm
      _ ≤ (2 : ℝ) ^ (cutArg N) := by
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          rw [ell_eq_floor]
          exact Nat.floor_le (by linarith)
      _ = _ := h2a
  · have hδ : (0 : ℝ) < 1 / 10000 := by norm_num
    have hbig : ∀ᶠ X : ℕ in atTop, 40000 * Real.log 2 ≤ Real.log X :=
      hlogN.eventually_ge_atTop _
    filter_upwards [loglog_two_mul hδ, hbig, eventually_ge_atTop 1] with X hX hXb hX1
    intro Z hZ
    have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hl2 := log2_pos
    unfold blockLength Y
    rcases Nat.eq_zero_or_pos Z with hZ0 | hZ0
    · simp [hZ0]
    · set k := Nat.log 2 (Z ^ 3)
      have hk : 2 ^ k ≤ Z ^ 3 := Nat.pow_log_le_self 2 (pow_ne_zero 3 hZ0.ne')
      have hkR : (2 : ℝ) ^ k ≤ (Z : ℝ) ^ 3 := by exact_mod_cast hk
      have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ0
      have hlogk : (k : ℝ) * Real.log 2 ≤ 3 * Real.log Z := by
        have := Real.log_le_log (by positivity) hkR
        rwa [Real.log_pow, Real.log_pow] at this
      have hside := hZ.2
      unfold x shortMax at hside
      have hXpos : (0 : ℝ) < X := by linarith
      have hlogZ : Real.log Z ≤ 8 * Real.log 2 + 333 / 1000 * Real.log X := by
        have := Real.log_le_log hZR hside
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hXpos] at this
        have h256 : Real.log 256 = 8 * Real.log 2 := by
          rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
          norm_num
        linarith
      have hcutX : (k : ℝ) ≤ cutArg (2 * X) := by
        unfold cutArg
        rw [log_cut (by omega), log_two_mul_nat hX1, le_div_iff₀ hl2]
        have h16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
          norm_num
        rw [h16]
        linarith
      rw [ell_eq_floor]
      exact Nat.le_floor hcutX

end

end Goldbach.Linnik.Deviation
