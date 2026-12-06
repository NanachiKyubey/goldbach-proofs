import Goldbach.ProgressionSqrtAuxFourier
import Goldbach.ProgressionSqrtAuxModel
import Goldbach.ProgressionSqrtAuxReduction

namespace Goldbach.ProgressionSqrt

open Finset Progression
open scoped Classical

private lemma rowSum_reflect (f : ℕ → ℂ) (T : ℕ) (α : ℝ) :
    rowSum (fun t => f (T - 1 - t)) T α =
      e (((T - 1 : ℕ) : ℝ) * α) * rowSum f T (-α) := by
  unfold rowSum
  rw [mul_sum]
  refine (sum_range_reflect (fun t => f (T - 1 - t) * e ((t : ℝ) * α)) T).symm.trans ?_
  refine sum_congr rfl fun t ht => ?_
  have ht' : t ≤ T - 1 := by have := mem_range.mp ht; omega
  have he : T - 1 - (T - 1 - t) = t := by omega
  rw [he, Nat.cast_sub ht', sub_mul, sub_eq_add_neg, e_add, mul_neg]
  ring

private lemma first_row_error (kind : PairKind) (F G : ℕ → ℝ) (d T : ℕ)
    (i : ℕ × ℕ) (α : ℝ) :
    ‖rowSum (firstRow kind F d T i) T α - rowSum (firstRow kind G d T i) T α‖ =
      ‖rowSum (fun t => (F (point i.1 d i.2 t) : ℂ)) T
          (match kind with | .sum => α | .difference => -α) -
        rowSum (fun t => (G (point i.1 d i.2 t) : ℂ)) T
          (match kind with | .sum => α | .difference => -α)‖ := by
  cases kind
  · rfl
  · change ‖rowSum (fun t => (F (point i.1 d i.2 (T - 1 - t)) : ℂ)) T α -
      rowSum (fun t => (G (point i.1 d i.2 (T - 1 - t)) : ℂ)) T α‖ = _
    rw [rowSum_reflect (fun t => (F (point i.1 d i.2 t) : ℂ)),
      rowSum_reflect (fun t => (G (point i.1 d i.2 t) : ℂ)), ← mul_sub, norm_mul, norm_e, one_mul]

private lemma first_row_moment (kind : PairKind) (W : ℕ → ℝ) (d T : ℕ) (i : ℕ × ℕ) :
    ∑ t ∈ range T, ‖firstRow kind W d T i t‖ ^ 2 =
      ∑ t ∈ range T, ‖(W (point i.1 d i.2 t) : ℂ)‖ ^ 2 := by
  cases kind
  · rfl
  · exact sum_range_reflect (fun t => ‖(W (point i.1 d i.2 t) : ℂ)‖ ^ 2) T

private lemma origins_allow_translations {X d H : ℕ} (hshort : 32 * (d * H) ≤ X) :
    origins X ⊆ Icc (X / 8) (3 * X - d * (4 * H)) := by
  intro s hs
  have h := mem_Icc.mp hs
  have ht : d * (4 * H) = 4 * (d * H) := by ring
  exact mem_Icc.mpr ⟨by omega, by rw [ht]; omega⟩

private lemma partners_allow_translations (kind : PairKind) {X n₀ d H : ℕ} (hd : 0 < d)
    (hH : 0 < H) (hshort : 32 * (d * H) ≤ X) (hn : X ≤ n₀) (hn' : n₀ ≤ 2 * X)
    {i : ℕ × ℕ} (hi : i ∈ rows X d) :
    partner kind n₀ d H i ∈ Icc (X / 8) (3 * X - d * (4 * H)) ×ˢ range d := by
  obtain ⟨hs, hb⟩ := mem_product.mp (partner_mem kind hd hH hshort hn hn' hi)
  have h := (mem_Icc.mp (mem_product.mp hi).1).2
  have ht : d * (4 * H) = 4 * (d * H) := by ring
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hs).1, ?_⟩, hb⟩
  rw [ht]
  cases kind <;> simp only [partner] <;> omega

private lemma row_prime_moment {X d H s b : ℕ} (hX : 3 ≤ X) (hphys : d * (4 * H) ≤ X)
    (hs : s ≤ 3 * X) (hb : b < d) :
    ∑ t ∈ range (4 * H), ‖vM (point s d b t)‖ ^ 2 ≤
      16 * (H : ℝ) * Real.log (2 * (X : ℝ)) ^ 2 := by
  let L := Real.log (2 * (X : ℝ))
  calc
    _ ≤ ∑ _t ∈ range (4 * H), 4 * L ^ 2 := by
      refine sum_le_sum fun t ht => ?_
      have hpoint := point_lt_in_window (s := s) hb (mem_range.mp ht)
      have hx : 0 < point s d b t := by omega
      have hx' : point s d b t ≤ 4 * X := by omega
      have hw := (ArithmeticFunction.vonMangoldt_le_log (n := point s d b t)).trans
        ((Real.log_le_log (Nat.cast_pos.mpr hx) (by exact_mod_cast hx')).trans (Energy.log_four_mul_le X hX))
      rw [Exc.norm_vM]
      exact (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hw 2).trans_eq (by dsimp [L]; ring)
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, L]; ring

private lemma row_model_moment {X d H R : ℕ} (i : ℕ × ℕ) (hX : 3 ≤ X) (hd : 0 < d)
    (hH : 0 < H) (hphys : d * (4 * H) ≤ X) (hR : 1 ≤ R) (hR4 : R ^ 4 ≤ H) :
    ∑ t ∈ range (4 * H), ‖(rowModel R d (point i.1 d i.2 t) : ℂ)‖ ^ 2 ≤
      6048 * (H : ℝ) * Real.log (2 * (X : ℝ)) ^ 3 := by
  simpa only [point, ← add_assoc, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    model_row_second_moment (i.1 + 1 + i.2) hX hd hH hphys hR hR4

/-- Pair the rows and apply the finite fourth-moment inequality at the selected degrees. -/
theorem coefficient_fourth_moment (hV : MovingWindowBound) (hModel : ModelRationalBound) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (kind : PairKind) (X n₀ d H : ℕ) (A : Finset ℕ),
      3 ≤ X → 0 < d → 0 < H → 32 * (d * H) ≤ X → X ≤ n₀ → n₀ ≤ 2 * X →
      A ⊆ range (2 * (4 * H)) →
      (∑ n ∈ A, ‖coefficients kind ArithmeticFunction.vonMangoldt X n₀ d H n -
        coefficients kind (rowModel (Nat.nthRoot 4 H) d) X n₀ d H n‖) ^ 4 ≤
        C * ((X : ℝ) * d * H) ^ 4 * (Nat.nthRoot 4 H : ℝ) ^ 2 *
          Real.log (2 * (X : ℝ)) ^ B * (addEnergy A A : ℝ) := by
  obtain ⟨C, B, hC, happrox⟩ := row_approximation hV hModel
  let K : ℝ := 8 * (16 + 6048)
  refine ⟨16 * C * K ^ 3, B + 9, by dsimp [K]; positivity, ?_⟩
  intro kind X n₀ d H A hX hd hH hshort hn hn' hA
  let R := Nat.nthRoot 4 H
  let I := rows X d
  let T := 4 * H
  let L := Real.log (2 * (X : ℝ))
  let D := C * (X : ℝ) * d * H * (R : ℝ) ^ 2 * L ^ B
  let P := K * (X : ℝ) * d * H * L ^ 3
  let F : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  let G : ℕ → ℝ := rowModel R d
  have hL : 1 ≤ L := log_scale_ge_one hX
  have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (by decide)
  have hphys := (short_facts hd hH hshort).2.2
  obtain ⟨hR, hR4, _⟩ := cutoff_facts hH
  have hFirst (α : ℝ) :
      ∑ i ∈ I, ‖rowSum (firstRow kind F d T i) T α - rowSum (firstRow kind G d T i) T α‖ ^ 2 ≤ D := by
    simp_rw [first_row_error]
    exact happrox X d H (origins X) hX hd hH hphys (origins_allow_translations hshort) _
  have hSecond (α : ℝ) :
      ∑ i ∈ I, ‖rowSum (secondRow kind F n₀ d H i) T α - rowSum (secondRow kind G n₀ d H i) T α‖ ^ 2 ≤ D := by
    let p := partner kind n₀ d H
    let w (i : ℕ × ℕ) := ‖rowSum (fun t => vM (point i.1 d i.2 t)) T α -
      rowSum (fun t => (G (point i.1 d i.2 t) : ℂ)) T α‖ ^ 2
    change ∑ i ∈ I, w (p i) ≤ _
    rw [← sum_image (f := w) (partner_injOn kind hd hH hshort hn)]
    let S := Icc (X / 8) (3 * X - d * T)
    have hsub : I.image p ⊆ S ×ˢ range d := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact partners_allow_translations kind hd hH hshort hn hn' hi
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg _)).trans
      (happrox X d H S hX hd hH hphys Subset.rfl α)
  have hcard : I.card ≤ 4 * X * d := by
    dsimp [I, rows]
    rw [card_product, card_range]
    apply Nat.mul_le_mul_right
    rw [origins, Nat.card_Icc]
    omega
  have hMass : ∑ i ∈ I, ∑ t ∈ range T,
      (‖firstRow kind F d T i t‖ ^ 2 + ‖secondRow kind F n₀ d H i t‖ ^ 2 +
        ‖firstRow kind G d T i t‖ ^ 2 + ‖secondRow kind G n₀ d H i t‖ ^ 2) ≤ P := by
    refine (sum_le_sum (g := fun _i => 2 * (16 + 6048) * (H : ℝ) * L ^ 3) (fun i hi => ?_)).trans ?_
    · obtain ⟨hs, hb⟩ := mem_product.mp hi
      obtain ⟨hp, hc⟩ := mem_product.mp (partner_mem kind hd hH hshort hn hn' hi)
      have hsu : i.1 ≤ 3 * X := (mem_Icc.mp (origins_subset X hs)).2
      have ha := row_prime_moment hX hphys hsu (mem_range.mp hb)
      have hb' := row_prime_moment hX hphys (mem_Icc.mp hp).2 (mem_range.mp hc)
      have ha' := ha.trans (mul_le_mul_of_nonneg_left hL23 (show 0 ≤ 16 * (H : ℝ) by positivity))
      have hb'' := hb'.trans (mul_le_mul_of_nonneg_left hL23 (show 0 ≤ 16 * (H : ℝ) by positivity))
      have hg₁ := row_model_moment i hX hd hH hphys hR hR4
      have hg₂ := row_model_moment (partner kind n₀ d H i) hX hd hH hphys hR hR4
      simp only [sum_add_distrib, first_row_moment]
      change ((∑ t ∈ range T, ‖vM (point i.1 d i.2 t)‖ ^ 2) +
        (∑ t ∈ range T, ‖vM (point (partner kind n₀ d H i).1 d (partner kind n₀ d H i).2 t)‖ ^ 2) +
        (∑ t ∈ range T, ‖(rowModel R d (point i.1 d i.2 t) : ℂ)‖ ^ 2) +
        (∑ t ∈ range T, ‖(rowModel R d (point (partner kind n₀ d H i).1 d (partner kind n₀ d H i).2 t) : ℂ)‖ ^ 2)) ≤ _
      change _ ≤ 6048 * (H : ℝ) * L ^ 3 at hg₁ hg₂
      linarith only [ha', hb'', hg₁, hg₂]
    · rw [sum_const, nsmul_eq_mul]
      have hcard' : (I.card : ℝ) ≤ 4 * (X : ℝ) * d := by exact_mod_cast hcard
      refine (mul_le_mul_of_nonneg_right hcard' (by positivity)).trans_eq ?_
      dsimp [P, K]
      ring
  have hSup (α : ℝ) : ∑ i ∈ I,
      (‖rowSum (firstRow kind F d T i) T α - rowSum (firstRow kind G d T i) T α‖ ^ 2 +
        ‖rowSum (secondRow kind F n₀ d H i) T α - rowSum (secondRow kind G n₀ d H i) T α‖ ^ 2) ≤ 2 * D := by
    rw [sum_add_distrib, two_mul]
    exact add_le_add (hFirst α) (hSecond α)
  have h := folded_fourth_moment I (firstRow kind F d T) (secondRow kind F n₀ d H)
    (firstRow kind G d T) (secondRow kind G n₀ d H) T A hA (W := 2 * D) (P := P)
    (by dsimp [D]; positivity) hSup hMass
  refine h.trans_eq ?_
  change 8 * (2 * D) * P ^ 3 * (addEnergy A A : ℝ) =
    (16 * C * K ^ 3) * ((X : ℝ) * d * H) ^ 4 * (R : ℝ) ^ 2 * L ^ (B + 9) * (addEnergy A A : ℝ)
  rw [pow_add]
  dsimp [D, P]
  ring

private lemma proper_powers_small :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      16 * Real.sqrt (4 * (X : ℝ)) * (Real.log (4 * (X : ℝ))) ^ 2 ≤ (X : ℝ) / 64 := by
  have he := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))).def
    (show 0 < (1 / 4096 : ℝ) by norm_num)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp he
  refine ⟨⌈x₀⌉₊, fun X hX => ?_⟩
  have hXr : x₀ ≤ 4 * (X : ℝ) :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr hX).trans (by linarith [Nat.cast_nonneg (α := ℝ) X]))
  specialize hx₀ (4 * (X : ℝ)) hXr
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hx₀
  calc
    _ ≤ 16 * Real.sqrt (4 * (X : ℝ)) * ((1 / 4096) * Real.sqrt (4 * (X : ℝ))) :=
      mul_le_mul_of_nonneg_left hx₀ (by positivity)
    _ = _ := by
      rw [show 16 * Real.sqrt (4 * (X : ℝ)) * ((1 / 4096) * Real.sqrt (4 * (X : ℝ))) =
        (1 / 256) * (Real.sqrt (4 * (X : ℝ))) ^ 2 by ring, Real.sq_sqrt (by positivity)]
      ring

/-- The energy inequality for arbitrary progressions, with either choice of prime pair. -/
theorem row_energy (kind : PairKind) (hV : MovingWindowBound) (hModel : ModelRationalBound) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d →
      A ⊆ hits (failures kind X) n₀ d H →
      (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * Real.log (2 * (X : ℝ)) ^ B * (addEnergy A A : ℝ) := by
  obtain ⟨C, B, hC, hFourier⟩ := coefficient_fourth_moment hV hModel
  obtain ⟨X₀, hX₀⟩ := proper_powers_small
  let N : ℕ := 22500 ^ 4
  let K := 1 + (X₀ : ℝ) ^ 2 + (N : ℝ) ^ 2 + (64 : ℝ) ^ 4 * C
  have hK : 1 ≤ K := by dsimp [K]; nlinarith only [sq_nonneg (X₀ : ℝ), sq_nonneg (N : ℝ), hC]
  refine ⟨(64 : ℝ) ^ 4 * K, B, by positivity, reduce_energy_to_short (failures_subset kind) hK ?_⟩
  intro X n₀ d H A hX hd hH hshort hn hn' hsub
  let L := Real.log (2 * (X : ℝ))
  let R := Nat.nthRoot 4 H
  let S := (X : ℝ) * d * H
  have hL : 1 ≤ L := log_scale_ge_one hX
  have hHX : H ≤ X := (show H ≤ 4 * H by omega).trans
    ((Nat.le_mul_of_pos_left _ hd).trans (short_facts hd hH hshort).2.2)
  have hAR : A ⊆ range H := hsub.trans (filter_subset _ _)
  have hcard : A.card ≤ H := (card_le_card hAR).trans_eq (card_range H)
  have hsmall (M : ℕ) (hM : H ≤ M) (hKM : (M : ℝ) ^ 2 ≤ K) :
      (A.card : ℝ) ^ 4 ≤ K * Real.sqrt H * L ^ B * (addEnergy A A : ℝ) :=
    (card_pow_four_of_card_le hX hH A (hcard.trans hM) B).trans (by gcongr)
  by_cases hlargeX : X₀ ≤ X
  · by_cases hlargeR : 22500 ≤ R
    · have hR4 := (cutoff_facts hH).2.1
      let a (k : ℕ) := coefficients kind ArithmeticFunction.vonMangoldt X n₀ d H k
      let b (k : ℕ) := coefficients kind (rowModel R d) X n₀ d H k
      let deg := degree kind H
      let A' := A.image deg
      have hgap (j : ℕ) (hj : j ∈ A) : S / 64 ≤ ‖a (deg j) - b (deg j)‖ := by
        have hjH := mem_range.mp (hAR hj)
        have hjf := (mem_filter.mp (hsub hj)).2
        have hprime := genuine_failure_coefficient kind hd hshort hn hn' hjH hjf
        have hmodel := model_coefficient_lower kind hX hd hshort hn hjH hlargeR hR4 (even_of_failure hjf)
        have hm := mul_le_mul_of_nonneg_left (hX₀ X hlargeX) (show 0 ≤ (d : ℝ) * H by positivity)
        have hre : S / 64 ≤ (b (deg j) - a (deg j)).re := by
          rw [Complex.sub_re]
          change _ ≤ (b (deg j)).re at hmodel
          change (a (deg j)).re ≤ _ at hprime
          dsimp [S]
          linarith only [hprime, hmodel, hm]
        exact (hre.trans (Complex.re_le_norm _)).trans_eq (norm_sub_rev _ _)
      have hA' : A' ⊆ range (2 * (4 * H)) := by
        intro n hnA
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hnA
        exact degree_lt kind (mem_range.mp (hAR hj))
      have hE : addEnergy A' A' = addEnergy A A := by
        apply addEnergy_image_eq A deg (degree_injective kind H).injOn
        intro w x y z _ _ _ _
        cases kind <;> simp only [deg, degree] <;> omega
      have hsum : (A.card : ℝ) * (S / 64) ≤ ∑ n ∈ A', ‖a n - b n‖ := calc
        _ = ∑ _j ∈ A, S / 64 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ A, ‖a (deg j) - b (deg j)‖ := sum_le_sum hgap
        _ = _ := by
          unfold A'
          rw [sum_image (f := fun n => ‖a n - b n‖) (degree_injective kind H).injOn]
      have h := hFourier kind X n₀ d H A' hX hd hH hshort hn hn' hA'
      rw [hE] at h
      have hpow := (pow_le_pow_left₀ (show 0 ≤ (A.card : ℝ) * (S / 64) by dsimp [S]; positivity) hsum 4).trans h
      have hdivide : (A.card : ℝ) ^ 4 ≤
          ((64 : ℝ) ^ 4 * C) * (R : ℝ) ^ 2 * L ^ B * (addEnergy A A : ℝ) := by
        apply le_of_mul_le_mul_right _ (show 0 < (S / 64) ^ 4 by dsimp [S]; positivity)
        convert hpow using 1 <;> dsimp [S, L, R] <;> ring
      have hRP : (R : ℝ) ^ 2 ≤ Real.sqrt H := by
        apply Real.le_sqrt_of_sq_le
        rw [← pow_mul]
        exact_mod_cast hR4
      have hK' : (64 : ℝ) ^ 4 * C ≤ K := by dsimp [K]; linarith only [sq_nonneg (X₀ : ℝ), sq_nonneg (N : ℝ)]
      exact hdivide.trans (by gcongr)
    · have hN : H ≤ N := ((Nat.nthRoot_lt_iff (by decide : 4 ≠ 0)).mp (lt_of_not_ge hlargeR)).le
      exact hsmall N hN (by dsimp [K]; nlinarith only [sq_nonneg (X₀ : ℝ), hC])
  · exact hsmall X₀ (hHX.trans (lt_of_not_ge hlargeX).le)
      (by dsimp [K]; nlinarith only [sq_nonneg (N : ℝ), hC])

end Goldbach.ProgressionSqrt
