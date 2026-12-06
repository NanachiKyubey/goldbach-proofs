import Goldbach.ProgressionAuxApprox
import Goldbach.ProgressionAuxFold

namespace Goldbach.Progression

open Finset
open scoped Classical

/-- The second moment of the model weights in one row. -/
def ModelEnergyBound : Prop :=
  ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X d H c : ℕ),
    3 ≤ X → 0 < d → 0 < H → d * (4 * H) ≤ X →
    ∑ t ∈ range (4 * H), (rowModel (Nat.nthRoot 6 H) d (c + d * t)) ^ 2 ≤
      C * (H : ℝ) * Real.log (2 * (X : ℝ)) ^ B

/-- Positivity of the folded model coefficient at the selected even targets. -/
def ModelPairLowerBound (kind : PairKind) : Prop :=
  ∃ (c : ℝ) (R₀ : ℕ), 0 < c ∧ ∀ (X n₀ d H j : ℕ),
      3 ≤ X → 0 < d → 32 * (d * H) ≤ X → X ≤ n₀ → n₀ ≤ 2 * X → j < H →
      R₀ ≤ Nat.nthRoot 6 H → Even (n₀ + d * j) →
      c * (X : ℝ) * d * H ≤
        (coefficients kind (rowModel (Nat.nthRoot 6 H) d) X n₀ d H (degree kind H j)).re

private lemma rowSum_reflect (f : ℕ → ℂ) (T : ℕ) (α : ℝ) :
    rowSum (fun t => f (T - 1 - t)) T α =
      e (((T - 1 : ℕ) : ℝ) * α) * rowSum f T (-α) := by
  unfold rowSum
  rw [mul_sum]
  refine (sum_range_reflect
    (fun t => f (T - 1 - t) * e ((t : ℝ) * α)) T).symm.trans ?_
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

private lemma origin_card_upper (X : ℕ) (hX : 1 ≤ X) : (origins X).card ≤ 4 * X := by
  have hs := card_le_card (origins_subset X)
  rw [Nat.card_Icc] at hs
  omega

private lemma log_four_le {X : ℕ} (hX : 3 ≤ X) :
    Real.log (4 * (X : ℝ)) ≤ 2 * Real.log (2 * (X : ℝ)) := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast (show 2 ≤ 2 * X by omega))
  rw [show 4 * (X : ℝ) = 2 * (2 * (X : ℝ)) by ring, Real.log_mul (by norm_num) (by positivity)]
  linarith

/-- Bound the total squared coefficient discrepancy on one short progression. -/
theorem coefficient_energy_of (hV : MovingWindowBound) (hR : ModelRationalBound)
    (hE : ModelEnergyBound) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (kind : PairKind) (X n₀ d H : ℕ),
      3 ≤ X → 0 < d → 0 < H → 32 * (d * H) ≤ X → X ≤ n₀ → n₀ ≤ 2 * X →
      ∑ n ∈ range (2 * (4 * H)),
        ‖coefficients kind ArithmeticFunction.vonMangoldt X n₀ d H n -
          coefficients kind (rowModel (Nat.nthRoot 6 H) d) X n₀ d H n‖ ^ 2 ≤
        C * ((X : ℝ) * d * H) ^ 2 * (Nat.nthRoot 6 H : ℝ) ^ 4 *
          Real.log (2 * (X : ℝ)) ^ B := by
  obtain ⟨C₁, B₁, hC₁, h₁⟩ := row_approximation_of hV hR
  obtain ⟨C₂, B₂, hC₂, h₂⟩ := hE
  refine ⟨8 * C₁ * (16 + C₂), B₁ + (B₂ + 2), by positivity, ?_⟩
  intro kind X n₀ d H hX hd hH hshort hn hn'
  let R := Nat.nthRoot 6 H
  let I := rows X d
  let T := 4 * H
  let L := Real.log (2 * (X : ℝ))
  let A := C₁ * (X : ℝ) * d * H * (R : ℝ) ^ 4 * L ^ B₁
  let F : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  let G : ℕ → ℝ := rowModel R d
  have hL : 1 ≤ L := log_scale_ge_one hX
  have hphys := (short_facts hd hH hshort).2.2
  have hFirst (α : ℝ) :
      ∑ i ∈ I, ‖rowSum (firstRow kind F d T i) T α - rowSum (firstRow kind G d T i) T α‖ ^ 2 ≤ A := by
    simp_rw [first_row_error]
    exact h₁ X d H (origins X) hX hd hH hphys (origins_subset X) _
  have hSecond (α : ℝ) :
      ∑ i ∈ I, ‖rowSum (secondRow kind F n₀ d H i) T α -
        rowSum (secondRow kind G n₀ d H i) T α‖ ^ 2 ≤ A := by
    let p := partner kind n₀ d H
    let W := fun (i : ℕ × ℕ) => ‖rowSum (fun t => vM (point i.1 d i.2 t)) T α -
      rowSum (fun t => (G (point i.1 d i.2 t) : ℂ)) T α‖ ^ 2
    change ∑ i ∈ I, W (p i) ≤ _
    rw [← sum_image (f := W) (partner_injOn kind hd hH hshort hn)]
    have hsub : I.image p ⊆ Icc (X / 8) (3 * X) ×ˢ range d := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      exact partner_mem kind hd hH hshort hn hn' hi
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg _)).trans
      (h₁ X d H _ hX hd hH hphys (fun _ h => h) α)
  have hrowPrime (i : ℕ × ℕ) (hi : i ∈ I) :
      ∑ t ∈ range T, ‖secondRow kind F n₀ d H i t‖ ^ 2 ≤ 16 * (H : ℝ) * L ^ 2 := by
    let p := partner kind n₀ d H i
    have ⟨hs,hb⟩ := mem_product.mp (partner_mem kind hd hH hshort hn hn' hi)
    change p.1 ∈ Icc (X / 8) (3 * X) at hs
    change p.2 ∈ range d at hb
    have hterm (t : ℕ) (ht : t ∈ range T) : ‖secondRow kind F n₀ d H i t‖ ^ 2 ≤ 4 * L ^ 2 := by
      have hpoint := point_lt_in_window (s := p.1) (mem_range.mp hb) (mem_range.mp ht)
      have hx : 0 < point p.1 d p.2 t := by omega
      have hx' : point p.1 d p.2 t ≤ 4 * X := by
        have hsu := (mem_Icc.mp hs).2
        dsimp [T] at hpoint
        omega
      have hweight := (ArithmeticFunction.vonMangoldt_le_log (n := point p.1 d p.2 t)).trans
        ((Real.log_le_log (Nat.cast_pos.mpr hx)
          (by exact_mod_cast hx')).trans (log_four_le hX))
      change ‖vM (point p.1 d p.2 t)‖ ^ 2 ≤ _
      rw [Exc.norm_vM]
      exact (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hweight 2).trans_eq (by ring)
    calc
      _ ≤ ∑ _t ∈ range T, 4 * L ^ 2 := sum_le_sum hterm
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, T, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hrowModel (i : ℕ × ℕ) :
      ∑ t ∈ range T, ‖firstRow kind G d T i t‖ ^ 2 ≤ C₂ * (H : ℝ) * L ^ B₂ := by
    have hp := h₂ X d H (i.1 + 1 + i.2) hX hd hH hphys
    have hcast (t : ℕ) : ‖(G (point i.1 d i.2 t) : ℂ)‖ ^ 2 =
          (G (i.1 + 1 + i.2 + d * t)) ^ 2 := by
      have he : point i.1 d i.2 t = i.1 + 1 + i.2 + d * t := by unfold point; omega
      rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    change ∑ t ∈ range T, ‖(G (point i.1 d i.2 (rowIndex kind T t)) : ℂ)‖ ^ 2 ≤ _
    simp_rw [hcast]
    cases kind
    · exact hp
    · rw [show (∑ t ∈ range T, G (i.1 + 1 + i.2 + d * rowIndex .difference T t) ^ 2) =
            ∑ t ∈ range T, G (i.1 + 1 + i.2 + d * t) ^ 2 from
          sum_range_reflect (fun t => G (i.1 + 1 + i.2 + d * t) ^ 2) T]
      exact hp
  have hB₁ : L ^ 2 ≤ L ^ (B₂ + 2) := pow_le_pow_right₀ hL (by omega)
  have hB₂ : L ^ B₂ ≤ L ^ (B₂ + 2) := pow_le_pow_right₀ hL (by omega)
  have hcard : I.card ≤ 4 * X * d := by
    dsimp [I, rows]
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ (origin_card_upper X (by omega))
  have hmoment :
      ∑ i ∈ I, ∑ t ∈ range T,
        (‖secondRow kind F n₀ d H i t‖ ^ 2 + ‖firstRow kind G d T i t‖ ^ 2) ≤
        4 * (16 + C₂) * (X : ℝ) * d * H * L ^ (B₂ + 2) := by
    refine (sum_le_sum (g := fun _i => (16 + C₂) * (H : ℝ) * L ^ (B₂ + 2))
      (fun i hi => ?_)).trans ?_
    · rw [sum_add_distrib]
      have h₁' := (hrowPrime i hi).trans
        (mul_le_mul_of_nonneg_left hB₁ (show 0 ≤ 16 * (H : ℝ) by positivity))
      have h₂' := (hrowModel i).trans
        (mul_le_mul_of_nonneg_left hB₂ (show 0 ≤ C₂ * (H : ℝ) by positivity))
      refine (add_le_add h₁' h₂').trans_eq ?_
      show _ = (16 + C₂) * (H : ℝ) * L ^ (B₂ + 2)
      ring
    calc
      _ ≤ ((4 * X * d : ℕ) : ℝ) * ((16 + C₂) * (H : ℝ) * L ^ (B₂ + 2)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ = _ := by push_cast; ring
  have h := folded_energy I (firstRow kind F d T) (secondRow kind F n₀ d H)
    (firstRow kind G d T) (secondRow kind G n₀ d H) T A hFirst hSecond
  refine h.trans ((mul_le_mul_of_nonneg_left hmoment (show 0 ≤ 2 * A by dsimp [A]; positivity)).trans_eq ?_)
  change 2 * A * (4 * (16 + C₂) * (X : ℝ) * d * H * L ^ (B₂ + 2)) =
    8 * C₁ * (16 + C₂) * ((X : ℝ) * d * H) ^ 2 * (R : ℝ) ^ 4 * L ^ (B₁ + (B₂ + 2))
  rw [pow_add]
  dsimp [A]
  ring

private lemma proper_power_threshold {c : ℝ} (hc : 0 < c) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      16 * Real.sqrt (4 * (X : ℝ)) * (Real.log (4 * (X : ℝ))) ^ 2 ≤ (c / 2) * (X : ℝ) := by
  have he := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : 0 < (1 / 2 : ℝ))).def
    (show 0 < c / 128 by positivity)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp he
  refine ⟨⌈x₀⌉₊, fun X hX => ?_⟩
  have hXr : x₀ ≤ 4 * (X : ℝ) :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr hX).trans (by linarith [Nat.cast_nonneg (α := ℝ) X]))
  specialize hx₀ (4 * (X : ℝ)) hXr
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hx₀
  have hm := mul_le_mul_of_nonneg_left hx₀ (show 0 ≤ 16 * Real.sqrt (4 * (X : ℝ)) by positivity)
  calc
    _ ≤ 16 * Real.sqrt (4 * (X : ℝ)) * (c / 128 * Real.sqrt (4 * (X : ℝ))) := hm
    _ = _ := by
      rw [show 16 * Real.sqrt (4 * (X : ℝ)) * (c / 128 * Real.sqrt (4 * (X : ℝ))) =
        (c / 8) * (Real.sqrt (4 * (X : ℝ))) ^ 2 by ring, Real.sq_sqrt (by positivity)]
      ring

/-- Assemble the progression estimate from the moving-window and finite-model estimates. -/
theorem count_of (kind : PairKind) (hV : MovingWindowBound) (hR : ModelRationalBound)
    (hE : ModelEnergyBound) (hP : ModelPairLowerBound kind) :
    ∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X n₀ d H : ℕ, 3 ≤ X → 0 < d →
      ((hits (failures kind X) n₀ d H).card : ℝ) ≤
        C * (H : ℝ) ^ (2 / 3 : ℝ) * Real.log (2 * (X : ℝ)) ^ B := by
  obtain ⟨C, B, hC, hEnergy⟩ := coefficient_energy_of hV hR hE
  obtain ⟨c, R₀, hc, hPair⟩ := hP
  obtain ⟨X₀, hX₀⟩ := proper_power_threshold hc
  let K := 1 + (X₀ : ℝ) + ((R₀ ^ 6 : ℕ) : ℝ) + 4 * C / c ^ 2
  have hK1 : 0 ≤ 4 * C / c ^ 2 := by positivity
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [Nat.cast_nonneg (α := ℝ) X₀, Nat.cast_nonneg (α := ℝ) (R₀ ^ 6)]
  refine ⟨64 * K, B, by positivity, reduce_to_short (failures_subset kind) hK ?_⟩
  intro X n₀ d H hX hd hH hshort hn hn'
  let L := Real.log (2 * (X : ℝ))
  let R := Nat.nthRoot 6 H
  let P := (H : ℝ) ^ (2 / 3 : ℝ)
  let A := hits (failures kind X) n₀ d H
  have hL : 1 ≤ L := log_scale_ge_one hX
  have hP₁ : 1 ≤ P := one_le_length_power hH
  have hL₁ : 1 ≤ L ^ B := one_le_pow₀ hL
  have hT : d * (4 * H) ≤ X := (short_facts hd hH hshort).2.2
  have hHX : H ≤ X := (show H ≤ 4 * H by omega).trans
    ((Nat.le_mul_of_pos_left _ hd).trans hT)
  have hcard : A.card ≤ H := (card_le_card (filter_subset _ _)).trans_eq (card_range H)
  have hsmall (h : H ≤ X₀ ∨ H ≤ R₀ ^ 6) : (A.card : ℝ) ≤ K * P * L ^ B := by
    have hHK : (H : ℝ) ≤ K := by
      rcases h with h | h
      · have h' : (H : ℝ) ≤ X₀ := Nat.cast_le.mpr h
        have h'' : (X₀ : ℝ) ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) (R₀ ^ 6)]
        exact h'.trans h''
      · have h' : (H : ℝ) ≤ ((R₀ ^ 6 : ℕ) : ℝ) := Nat.cast_le.mpr h
        have h'' : ((R₀ ^ 6 : ℕ) : ℝ) ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) X₀]
        exact h'.trans h''
    exact (Nat.cast_le.mpr hcard).trans (hHK.trans
      ((le_mul_of_one_le_right (by positivity) hP₁).trans
        (le_mul_of_one_le_right (by positivity) hL₁)))
  by_cases hlargeX : X₀ ≤ X
  · by_cases hlargeR : R₀ ≤ R
    · have hgap (j : ℕ) (hj : j ∈ A) :
          c / 2 * ((X : ℝ) * d * H) ≤
            ‖coefficients kind ArithmeticFunction.vonMangoldt X n₀ d H (degree kind H j) -
              coefficients kind (rowModel R d) X n₀ d H (degree kind H j)‖ := by
        obtain ⟨hjt, hjf⟩ := mem_filter.mp hj
        have hjH := mem_range.mp hjt
        have hprime := genuine_failure_coefficient kind hd hshort hn hn' hjH hjf
        have hmodel := hPair X n₀ d H j hX hd hshort hn hn' hjH hlargeR (even_of_failure hjf)
        have hsmall := mul_le_mul_of_nonneg_left (hX₀ X hlargeX)
          (show 0 ≤ (d : ℝ) * H by positivity)
        let u := coefficients kind ArithmeticFunction.vonMangoldt X n₀ d H (degree kind H j)
        let v := coefficients kind (rowModel R d) X n₀ d H (degree kind H j)
        have hre : c / 2 * ((X : ℝ) * d * H) ≤ (v - u).re := by
          rw [Complex.sub_re]
          change c * (X : ℝ) * d * H ≤ v.re at hmodel
          change u.re ≤ _ at hprime
          linarith only [hprime, hmodel, hsmall]
        exact (hre.trans (Complex.re_le_norm _)).trans_eq (norm_sub_rev v u)
      let w := fun n => ‖coefficients kind ArithmeticFunction.vonMangoldt X n₀ d H n -
        coefficients kind (rowModel R d) X n₀ d H n‖ ^ 2
      have hsum : (A.card : ℝ) * (c / 2 * ((X : ℝ) * d * H)) ^ 2 ≤
          C * ((X : ℝ) * d * H) ^ 2 * (R : ℝ) ^ 4 * L ^ B := by
        calc
          _ = ∑ _j ∈ A, (c / 2 * ((X : ℝ) * d * H)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ A, w (degree kind H j) := sum_le_sum fun j hj =>
            pow_le_pow_left₀ (by positivity) (hgap j hj) _
          _ = ∑ n ∈ A.image (degree kind H), w n :=
            (sum_image (degree_injective kind H).injOn).symm
          _ ≤ ∑ n ∈ range (2 * (4 * H)), w n := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => sq_nonneg _)
            rintro n hn
            obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
            exact degree_lt kind (mem_range.mp (mem_filter.mp hj).1)
          _ ≤ _ := hEnergy kind X n₀ d H hX hd hH hshort hn hn'
      have hD : 0 < (c / 2 * ((X : ℝ) * d * H)) ^ 2 := by positivity
      have hdivide : (A.card : ℝ) ≤ (4 * C / c ^ 2) * (R : ℝ) ^ 4 * L ^ B := by
        apply le_of_mul_le_mul_right _ hD
        convert hsum using 1 <;> first | rfl | (field_simp; ring)
      have hRP : (R : ℝ) ^ 4 ≤ P :=
        cutoff_fourth_le_length (floor_cutoff_facts hH).2.1
      have hK' : 4 * C / c ^ 2 ≤ K := by
        dsimp [K]
        linarith [Nat.cast_nonneg (α := ℝ) X₀, Nat.cast_nonneg (α := ℝ) (R₀ ^ 6)]
      exact hdivide.trans (mul_le_mul_of_nonneg_right (mul_le_mul hK' hRP
        (by positivity) (by positivity)) (by positivity))
    · exact hsmall (Or.inr ((Nat.nthRoot_lt_iff (by decide : 6 ≠ 0)).mp
        (lt_of_not_ge hlargeR)).le)
  · exact hsmall (Or.inl (hHX.trans (lt_of_not_ge hlargeX).le))

end Goldbach.Progression
