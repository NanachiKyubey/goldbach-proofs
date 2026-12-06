import Mathlib
import GRHCompact.Statements
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.ExistsBoundRight

/-!
# Double sieve, module T, stage 2: `L'/L` on the new contour

For a primitive character `χ` mod `N`:

* `local_formula'`: `L'/L(s) + [N = 1]/(s - 1) = Σ_{zeros w in the disc} ord(w)/(s - w) + O(log N(|Im s| + 2))`
  for `-1 ≤ Re s ≤ 2`, with no restriction on `Im s` (the vendored `GoodHeight.local_formula` needs
  `2 ≤ |Im s|`); from `LWide.logDeriv_LFunction_strip` and `ZetaWide.main`.
* `logDeriv_quarter` (GRH): `L'/L = O(log N(|Im s| + 2))` on `Re s = 1/4`.
* `good_height`: one height `T' ∈ [u, u + 1]` such that both lines `Im s = τ ± T'` avoid the zeros and
  the pole (`|τ| ≠ T'`), with `L'/L = O(log² (2 N u (|τ| + 2)))` there for `1/4 ≤ Re s ≤ 3`.
-/

open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology

namespace Goldbach.DSTwist

/-- The basic logarithm `log (2 N u (|τ| + 2))` is at least `2`. -/
theorem two_le_bigLog {N : ℕ} [NeZero N] {τ u : ℝ} (hu : 2 ≤ u) :
    2 ≤ Real.log (2 * N * u * (|τ| + 2)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hτ0 := abs_nonneg τ
  have hbig : (8 : ℝ) ≤ 2 * N * u * (|τ| + 2) := by
    have h1 : (2 : ℝ) ≤ N * u := by nlinarith
    nlinarith
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    have : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    push_cast
    ring
  have h2 := Real.log_two_gt_d9
  have := Real.log_le_log (by norm_num : (0 : ℝ) < 8) hbig
  linarith

theorem abs_le_of_abs_sub_le {τ u y : ℝ} (h : |y - τ| ≤ u + 1) : |y| ≤ |τ| + u + 1 := by
  rw [abs_le] at h ⊢
  constructor <;> linarith [neg_abs_le τ, le_abs_self τ]

theorem log_le_bigLog {N : ℕ} [NeZero N] {τ u y : ℝ} (hu : 2 ≤ u) (hy : |y| ≤ |τ| + u + 1) :
    Real.log (N * (|y| + 2)) ≤ Real.log (2 * N * u * (|τ| + 2)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hτ0 := abs_nonneg τ
  have hy0 := abs_nonneg y
  have hpos : (0 : ℝ) < N * (|y| + 2) := mul_pos (by linarith) (by linarith)
  apply Real.log_le_log hpos
  have h1 : |y| + 2 ≤ 2 * u * (|τ| + 2) := by nlinarith
  calc (N : ℝ) * (|y| + 2) ≤ N * (2 * u * (|τ| + 2)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = 2 * N * u * (|τ| + 2) := by ring

theorem norm_sum_div_le (Z : Finset ℂ) (k : ℂ → ℕ) (s : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ w ∈ Z, δ ≤ ‖s - w‖) :
    ‖∑ w ∈ Z, (k w : ℂ) / (s - w)‖ ≤ (∑ w ∈ Z, (k w : ℝ)) / δ := by
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw => ?_)
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ (hd w hw)

theorem disc_iff (w : ℂ) (y : ℝ) :
    ‖w - (2 + (y : ℂ) * I)‖ ≤ 7 / 2 ↔ (w.re - 2) ^ 2 + (w.im - y) ^ 2 ≤ 49 / 4 := by
  have e1 : (w - (2 + (y : ℂ) * I)).re = w.re - 2 := by simp
  have e2 : (w - (2 + (y : ℂ) * I)).im = w.im - y := by simp
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply, e1, e2]
  constructor <;> intro h <;> nlinarith

theorem disc_cover (y₀ y : ℝ) (w : ℂ) (h1 : y₀ ≤ y) (h2 : y ≤ y₀ + 1) (h3 : -1 ≤ w.re)
    (h4 : w.re < 1) (h5 : ‖w - (2 + (y : ℂ) * I)‖ ≤ 7 / 2) :
    ‖w - (2 + (y₀ : ℂ) * I)‖ ≤ 7 / 2 ∨ ‖w - (2 + ((y₀ + 1 : ℝ) : ℂ) * I)‖ ≤ 7 / 2 := by
  rw [disc_iff] at h5
  rw [disc_iff, disc_iff]
  have hx : (w.re - 2) ^ 2 ≤ 9 := by nlinarith
  by_cases hv : w.im ≤ y₀ + 1 / 2
  · left
    by_cases hv' : y₀ ≤ w.im
    · nlinarith [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hv)]
    · push Not at hv'
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ y + y₀ - 2 * w.im)]
  · right
    push Not at hv
    by_cases hv' : w.im ≤ y₀ + 1
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ w.im - y₀ - 1 / 2) (sub_nonneg.mpr hv')]
    · push Not at hv'
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y₀ + 1 - y)
        (by linarith : (0 : ℝ) ≤ 2 * w.im - y - y₀ - 1)]

/-- The local formula for a primitive character, for every height, with the pole term explicit. -/
theorem local_formula' : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → s ≠ 1 → LFunction χ s ≠ 0 →
    ∃ Z : Finset ℂ, (∀ w, w ∈ Z ↔ ‖w - (2 + s.im * I)‖ ≤ 7 / 2 ∧ w ≠ 1 ∧ LFunction χ w = 0) ∧
      ∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℝ) ≤ C * Real.log (N * (|s.im| + 2)) ∧
      ‖deriv (LFunction χ) s / LFunction χ s + (if N = 1 then 1 / (s - 1) else 0)
        - ∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℂ) / (s - w)‖
        ≤ C * Real.log (N * (|s.im| + 2)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := GlobalTheory.LWide.logDeriv_LFunction_strip
  obtain ⟨C₂, hC₂, h₂⟩ := GlobalTheory.ZetaWide.main
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro N _ χ hprim s hs1 hs2 hs hLs
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hlog : 0 ≤ Real.log (N * (|s.im| + 2)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg s.im])
  by_cases hχ : χ = 1
  · have hN : N = 1 := by
      have h := hprim
      rw [DirichletCharacter.IsPrimitive, hχ, DirichletCharacter.conductor_one] at h
      exact h.symm
    subst hN
    simp only [LFunction_modOne_eq] at hLs ⊢
    simp only [Nat.cast_one, one_mul] at hlog ⊢
    obtain ⟨hfin, hcount, hbound⟩ := h₂ s hs1 hs2 hs hLs
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hcount hbound
    refine ⟨hfin.toFinset, fun w => by simp, ?_, ?_⟩
    · exact hcount.trans (mul_le_mul_of_nonneg_right (by linarith) hlog)
    · rw [if_pos trivial]
      exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) hlog)
  · have hN : N ≠ 1 := by
      rintro rfl
      exact hχ (DirichletCharacter.level_one χ)
    obtain ⟨hfin, hcount, hbound⟩ := h₁ N χ hχ s hs1 hs2 hLs
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hcount hbound
    refine ⟨hfin.toFinset, fun w => ?_, ?_, ?_⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h => LFunction_apply_one_ne_zero hχ (h ▸ h2), h2⟩
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
    · exact hcount.trans (mul_le_mul_of_nonneg_right (by linarith) hlog)
    · rw [if_neg hN, add_zero]
      exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) hlog)

/-- Under GRH every zero of `L(·, χ)` other than a pole position is at distance `≥ 1/4` from the
line `Re s = 1/4`. -/
theorem zero_far_quarter (hGRH : DirichletLZerosOnLine) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s w : ℂ} (hs : s.re = 1 / 4) (hw1 : w ≠ 1)
    (hw : LFunction χ w = 0) : 1 / 4 ≤ ‖s - w‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm (s - w))
  rw [Complex.sub_re, hs]
  rcases le_or_gt w.re 0 with h0 | h0
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · rcases lt_or_ge w.re 1 with h1 | h1
    · have h2 : w.re = 1 / 2 := hGRH N χ w h0 h1 hw
      rw [h2, abs_of_neg (by norm_num)]
      norm_num
    · exact absurd hw (LFunction_ne_zero_of_one_le_re χ (.inr hw1) h1)

/-- GRH: `L'/L = O(log N(|t| + 2))` on the line `Re s = 1/4`, for primitive characters. -/
theorem logDeriv_quarter (hGRH : DirichletLZerosOnLine) : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N), χ.IsPrimitive → ∀ s : ℂ, s.re = 1 / 4 →
      LFunction χ s ≠ 0 ∧
      ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ C * Real.log (N * (|s.im| + 2)) := by
  obtain ⟨C, hC, H⟩ := local_formula'
  refine ⟨5 * C + 2, by positivity, fun N _ χ hχ s hs => ?_⟩
  have hLs : LFunction χ s ≠ 0 := by
    intro h
    have h2 := hGRH N χ s (by rw [hs]; norm_num) (by rw [hs]; norm_num) h
    rw [hs] at h2
    norm_num at h2
  refine ⟨hLs, ?_⟩
  have hs1 : s ≠ 1 := by
    intro h
    have h2 := congrArg Complex.re h
    rw [hs] at h2
    norm_num at h2
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL : Real.log 2 ≤ Real.log (N * (|s.im| + 2)) :=
    Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg s.im])
  obtain ⟨Z, hZm, hZc, hZb⟩ := H N χ hχ s (by rw [hs]; norm_num) (by rw [hs]; norm_num) hs1 hLs
  have hsum : ‖∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℂ) / (s - w)‖ ≤
      (∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℝ)) / (1 / 4) :=
    norm_sum_div_le Z (fun w => analyticOrderNatAt (LFunction χ) w) s (by norm_num) (fun w hw =>
      zero_far_quarter hGRH χ hs ((hZm w).1 hw).2.1 ((hZm w).1 hw).2.2)
  have hpole : ‖(if N = 1 then 1 / (s - 1) else 0 : ℂ)‖ ≤ 4 / 3 := by
    split_ifs
    · have h1 : (3 / 4 : ℝ) ≤ ‖s - 1‖ := by
        refine le_trans ?_ (Complex.abs_re_le_norm _)
        rw [Complex.sub_re, hs, Complex.one_re]
        norm_num
      rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
      linarith
    · rw [norm_zero]
      norm_num
  have e : deriv (LFunction χ) s / LFunction χ s =
      (deriv (LFunction χ) s / LFunction χ s + (if N = 1 then 1 / (s - 1) else 0)
        - ∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℂ) / (s - w))
      + ∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℂ) / (s - w)
      - (if N = 1 then 1 / (s - 1) else 0) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  have h4 : (∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℝ)) / (1 / 4) =
      4 * ∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℝ) := by ring
  rw [h4] at hsum
  linarith

theorem height_arith {C L B D a b p : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hL : 1 ≤ L)
    (ha : a ≤ C * L) (hb : b ≤ C * L * D) (hp : p ≤ D)
    (hD : D ≤ 2 * (4 * (C * L) + 3)) :
    a + b + p ≤ (C + 2 * (C + 1) * (4 * C + 3) + B + 1) * L ^ 2 := by
  have hL0 : 0 < L := by linarith
  have hx : 0 ≤ C * L := by positivity
  have h2 : C * L ≤ C * L ^ 2 := by nlinarith
  have h3 : (C * L + 1) * (2 * (4 * (C * L) + 3)) ≤ (C + 1) * L * (2 * ((4 * C + 3) * L)) := by
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · linarith
    · linarith
  have h4 : C * L * D + D ≤ (C * L + 1) * (2 * (4 * (C * L) + 3)) := by
    have h : (C * L + 1) * D ≤ (C * L + 1) * (2 * (4 * (C * L) + 3)) :=
      mul_le_mul_of_nonneg_left hD (by linarith)
    linarith
  have h5 : (C + 1) * L * (2 * ((4 * C + 3) * L)) = 2 * (C + 1) * (4 * C + 3) * L ^ 2 := by ring
  have h6 : 0 ≤ B * L ^ 2 := mul_nonneg hB (sq_nonneg L)
  have h7 : 0 ≤ L ^ 2 := sq_nonneg L
  have h8 : (C + 2 * (C + 1) * (4 * C + 3) + B + 1) * L ^ 2 =
      C * L ^ 2 + 2 * (C + 1) * (4 * C + 3) * L ^ 2 + B * L ^ 2 + L ^ 2 := by ring
  linarith

/-- One height good for both horizontal lines `Im s = τ ± T'`. -/
theorem good_height : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → ∀ τ u : ℝ, 2 ≤ u → ∃ T' : ℝ, u ≤ T' ∧ T' ≤ u + 1 ∧ |τ| ≠ T' ∧
      ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 3 → |s.im - τ| = T' →
        LFunction χ s ≠ 0 ∧ ‖deriv (LFunction χ) s / LFunction χ s‖ ≤
          C * Real.log (2 * N * u * (|τ| + 2)) ^ 2 := by
  obtain ⟨C, hC, hloc⟩ := local_formula'
  obtain ⟨B, hB, hright⟩ := GlobalTheory.GoodHeight.exists_bound_right
  refine ⟨C + 2 * (C + 1) * (4 * C + 3) + B + 1, by positivity, ?_⟩
  intro N _ χ hprim τ u hu
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hL2 : 2 ≤ Real.log (2 * N * u * (|τ| + 2)) := two_le_bigLog hu
  have hlogy : ∀ y : ℝ, |y| ≤ |τ| + u + 1 →
      Real.log (N * (|y| + 2)) ≤ Real.log (2 * N * u * (|τ| + 2)) := fun y hy =>
    log_le_bigLog hu hy
  set L := Real.log (2 * N * u * (|τ| + 2)) with hL
  have hL1 : 1 ≤ L := by linarith
  have hZ : ∀ y : ℝ, ∃ Z : Finset ℂ,
      (∀ w, w ∈ Z ↔ ‖w - (2 + (y : ℂ) * I)‖ ≤ 7 / 2 ∧ w ≠ 1 ∧ LFunction χ w = 0) ∧
      (Z.card : ℝ) ≤ C * Real.log (N * (|y| + 2)) := by
    intro y
    have hne : (2 : ℂ) + (y : ℂ) * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      norm_num at this
    have hL2 : LFunction χ (2 + (y : ℂ) * I) ≠ 0 :=
      LFunction_ne_zero_of_one_le_re χ (.inr hne) (by norm_num)
    have him : (2 + (y : ℂ) * I).im = y := by simp
    obtain ⟨Z, hZm, hZc, -⟩ :=
      hloc N χ hprim (2 + (y : ℂ) * I) (by norm_num) (by norm_num) hne hL2
    rw [him] at hZm hZc
    refine ⟨Z, hZm, le_trans ?_ hZc⟩
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    have := GlobalTheory.GoodHeight.one_le_order χ ((hZm w).1 hw).2.1 ((hZm w).1 hw).2.2
    exact_mod_cast this
  obtain ⟨Z₁, hZ1m, hZ1c⟩ := hZ (τ + u)
  obtain ⟨Z₂, hZ2m, hZ2c⟩ := hZ (τ + u + 1)
  obtain ⟨Z₃, hZ3m, hZ3c⟩ := hZ (τ - u - 1)
  obtain ⟨Z₄, hZ4m, hZ4c⟩ := hZ (τ - u - 1 + 1)
  have hcardle : ∀ (Z : Finset ℂ) (y : ℝ), |y - τ| ≤ u + 1 →
      (Z.card : ℝ) ≤ C * Real.log (N * (|y| + 2)) → (Z.card : ℝ) ≤ C * L := by
    intro Z y hy h
    exact h.trans (mul_le_mul_of_nonneg_left (hlogy y (abs_le_of_abs_sub_le hy)) hC.le)
  have hc1 := hcardle Z₁ (τ + u) (by rw [abs_le]; constructor <;> linarith) hZ1c
  have hc2 := hcardle Z₂ (τ + u + 1) (by rw [abs_le]; constructor <;> linarith) hZ2c
  have hc3 := hcardle Z₃ (τ - u - 1) (by rw [abs_le]; constructor <;> linarith) hZ3c
  have hc4 := hcardle Z₄ (τ - u - 1 + 1) (by rw [abs_le]; constructor <;> linarith) hZ4c
  set S : Finset ℝ := ((Z₁ ∪ Z₂).image (fun w => w.im - τ) ∪
      (Z₃ ∪ Z₄).image (fun w => τ - w.im)) ∪ {τ, -τ} with hS
  have hScard : S.card ≤ Z₁.card + Z₂.card + (Z₃.card + Z₄.card) + 2 := by
    calc S.card ≤ ((Z₁ ∪ Z₂).image (fun w => w.im - τ) ∪
            (Z₃ ∪ Z₄).image (fun w => τ - w.im)).card + ({τ, -τ} : Finset ℝ).card :=
          Finset.card_union_le _ _
      _ ≤ (((Z₁ ∪ Z₂).image (fun w => w.im - τ)).card +
            ((Z₃ ∪ Z₄).image (fun w => τ - w.im)).card) + 2 :=
          add_le_add (Finset.card_union_le _ _) Finset.card_le_two
      _ ≤ ((Z₁ ∪ Z₂).card + (Z₃ ∪ Z₄).card) + 2 :=
          Nat.add_le_add_right (add_le_add Finset.card_image_le Finset.card_image_le) 2
      _ ≤ _ :=
          Nat.add_le_add_right (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)) 2
  have hSb : (S.card : ℝ) ≤ 4 * (C * L) + 2 := by
    have : (S.card : ℝ) ≤ Z₁.card + Z₂.card + (Z₃.card + Z₄.card) + 2 := by
      exact_mod_cast hScard
    linarith
  have hmem1 : ∀ w ∈ Z₁ ∪ Z₂, w.im - τ ∈ S := fun w hw =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩))
  have hmem2 : ∀ w ∈ Z₃ ∪ Z₄, τ - w.im ∈ S := fun w hw =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, hw, rfl⟩))
  have hτS : τ ∈ S := Finset.mem_union_right _ (by simp)
  have hnτS : -τ ∈ S := Finset.mem_union_right _ (by simp)
  obtain ⟨T', hT1, hT2, hfar⟩ := GlobalTheory.GoodHeight.exists_far S u
  set δ : ℝ := 1 / (2 * ((S.card : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 2 := by
    rw [hδ]
    apply one_div_le_one_div_of_le (by norm_num)
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    linarith
  have hinvδ : 1 / δ = 2 * ((S.card : ℝ) + 1) := by
    rw [hδ, one_div_one_div]
  have hτ1 : δ ≤ |τ - T'| := hfar _ hτS
  have hτ2 : δ ≤ |-τ - T'| := hfar _ hnτS
  have hT'0 : (0 : ℝ) ≤ T' := by linarith
  have hne : |τ| ≠ T' := by
    intro h
    rcases abs_cases τ with ⟨h1, _⟩ | ⟨h1, _⟩
    · have h' : τ - T' = 0 := by linarith
      rw [h', abs_zero] at hτ1
      linarith
    · have h' : -τ - T' = 0 := by linarith
      rw [h', abs_zero] at hτ2
      linarith
  have hfar' : ∀ s : ℂ, |s.im - τ| = T' → ∀ w : ℂ, LFunction χ w = 0 → w ≠ 1 → -1 ≤ w.re →
      ‖w - (2 + (s.im : ℂ) * I)‖ ≤ 7 / 2 → δ ≤ |w.im - s.im| := by
    intro s hsim w hw0 hw1 hwre hwd
    have hwre1 : w.re < 1 := by
      by_contra h
      push Not at h
      exact LFunction_ne_zero_of_one_le_re χ (.inr hw1) h hw0
    rcases (abs_eq hT'0).mp hsim with h | h
    · have hs : s.im = τ + T' := by linarith
      rw [hs] at hwd ⊢
      have hm : w.im - τ ∈ S := by
        rcases disc_cover (τ + u) (τ + T') w (by linarith) (by linarith) hwre hwre1 hwd
          with h' | h'
        · exact hmem1 w (Finset.mem_union_left _ ((hZ1m w).2 ⟨h', hw1, hw0⟩))
        · exact hmem1 w (Finset.mem_union_right _ ((hZ2m w).2 ⟨h', hw1, hw0⟩))
      calc δ ≤ |w.im - τ - T'| := hfar _ hm
        _ = |w.im - (τ + T')| := by
          congr 1
          ring
    · have hs : s.im = τ - T' := by linarith
      rw [hs] at hwd ⊢
      have hm : τ - w.im ∈ S := by
        rcases disc_cover (τ - u - 1) (τ - T') w (by linarith) (by linarith) hwre hwre1 hwd
          with h' | h'
        · exact hmem2 w (Finset.mem_union_left _ ((hZ3m w).2 ⟨h', hw1, hw0⟩))
        · exact hmem2 w (Finset.mem_union_right _ ((hZ4m w).2 ⟨h', hw1, hw0⟩))
      calc δ ≤ |τ - w.im - T'| := hfar _ hm
        _ = |w.im - (τ - T')| := by
          rw [← abs_neg]
          congr 1
          ring
  clear_value δ S L
  refine ⟨T', hT1, hT2, hne, ?_⟩
  intro s hs1 hs2 hsim
  have hs_ne1 : s ≠ 1 := by
    rintro rfl
    rw [Complex.one_im, zero_sub, abs_neg] at hsim
    exact hne hsim
  have hLs : LFunction χ s ≠ 0 := by
    intro h0
    have hd : ‖s - (2 + (s.im : ℂ) * I)‖ ≤ 7 / 2 := by
      rw [disc_iff]
      nlinarith
    have h := hfar' s hsim s h0 hs_ne1 (by linarith) hd
    rw [sub_self, abs_zero] at h
    linarith
  refine ⟨hLs, ?_⟩
  have him : |s.im| ≤ |τ| + u + 1 := abs_le_of_abs_sub_le (by rw [hsim]; exact hT2)
  by_cases hre : 2 ≤ s.re
  · have h := hright N χ s hre
    have hsq : 1 ≤ L ^ 2 := by nlinarith
    calc ‖deriv (LFunction χ) s / LFunction χ s‖ ≤ B := h
      _ ≤ B * L ^ 2 := le_mul_of_one_le_right hB hsq
      _ ≤ (C + 2 * (C + 1) * (4 * C + 3) + B + 1) * L ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg L)
        nlinarith [mul_pos hC hC]
  · push Not at hre
    obtain ⟨Z, hZm, hZc, hdiff⟩ := hloc N χ hprim s (by linarith) hre.le hs_ne1 hLs
    have hlogs : Real.log (N * (|s.im| + 2)) ≤ L := hlogy _ him
    have hsep : ∀ w ∈ Z, δ ≤ ‖s - w‖ := by
      intro w hw
      obtain ⟨hwd, hw1, hw0⟩ := (hZm w).1 hw
      by_cases hwre : -1 ≤ w.re
      · calc δ ≤ |w.im - s.im| := hfar' s hsim w hw0 hw1 hwre hwd
          _ = |(s - w).im| := by rw [Complex.sub_im, abs_sub_comm]
          _ ≤ ‖s - w‖ := Complex.abs_im_le_norm _
      · push Not at hwre
        calc δ ≤ 1 / 2 := hδle
          _ ≤ |(s - w).re| := by
            rw [Complex.sub_re, abs_of_pos (by linarith)]
            linarith
          _ ≤ ‖s - w‖ := Complex.abs_re_le_norm _
    have hsum := norm_sum_div_le Z (fun w => analyticOrderNatAt (LFunction χ) w) s hδpos hsep
    have hordsum : (∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℝ)) ≤ C * L :=
      hZc.trans (mul_le_mul_of_nonneg_left hlogs hC.le)
    have hD : ‖deriv (LFunction χ) s / LFunction χ s + (if N = 1 then 1 / (s - 1) else 0)
        - ∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℂ) / (s - w)‖ ≤ C * L :=
      hdiff.trans (mul_le_mul_of_nonneg_left hlogs hC.le)
    have hpole : ‖(if N = 1 then 1 / (s - 1) else 0 : ℂ)‖ ≤ 1 / δ := by
      split_ifs
      · have h2 : δ ≤ |s.im| := by
          rcases (abs_eq hT'0).mp hsim with h | h
          · have h3 : s.im = -(-τ - T') := by linarith
            rw [h3, abs_neg]
            exact hτ2
          · have h3 : s.im = τ - T' := by linarith
            rw [h3]
            exact hτ1
        have h1 : δ ≤ ‖s - 1‖ := by
          calc δ ≤ |s.im| := h2
            _ = |(s - 1).im| := by rw [Complex.sub_im, Complex.one_im, sub_zero]
            _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm _
        rw [norm_div, norm_one]
        exact one_div_le_one_div_of_le hδpos h1
      · rw [norm_zero]
        positivity
    have hsum' : ‖∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℂ) / (s - w)‖ ≤
        C * L * (1 / δ) := by
      refine hsum.trans ?_
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hordsum (by positivity)
    rw [hinvδ] at hsum' hpole
    have e : deriv (LFunction χ) s / LFunction χ s =
        (deriv (LFunction χ) s / LFunction χ s + (if N = 1 then 1 / (s - 1) else 0)
          - ∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℂ) / (s - w))
        + ∑ w ∈ Z, (analyticOrderNatAt (LFunction χ) w : ℂ) / (s - w)
        - (if N = 1 then 1 / (s - 1) else 0) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    exact height_arith hC hB hL1 hD hsum' hpole (by linarith)

end Goldbach.DSTwist
