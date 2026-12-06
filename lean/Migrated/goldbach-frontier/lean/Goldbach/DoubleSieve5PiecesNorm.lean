import Goldbach.DoubleSieve5PiecesFreezing
import Goldbach.DoubleSieve3SignsCells

/-! Pointwise and full-grid norms for the three frozen physical weights. -/

namespace Goldbach.DS5Pieces
open Finset DS5Plan
open scoped Classical
noncomputable section

/-- The physical cutoff is at the top of the support. Eight rough primes would
have product strictly above it, even if some primes were repeated. -/
theorem rough_length_le_seven {X n : ℕ} (hX : 3 ≤ X) (hn : 0 < n) (hnY : n ≤ Y X)
    {t : ℝ} (ht : 1 / 8 < t) (hrough : srPhi (sr2Z (Y X) t) n = 1) :
    n.primeFactorsList.length ≤ 7 := by
  have hY : 3 ≤ Y X := by unfold Y; omega
  have hx := SieveRangePieces.one_lt_x hY
  have hx0 := zero_lt_one.trans hx
  have hr : ∀ q ∈ n.primeFactors, sr2Z (Y X) t ≤ q := by
    rw [srPhi] at hrough
    split_ifs at hrough with h
    · exact h.2
    · norm_num at hrough
  have hprod := List.prod_map_le_prod_map₀ (s := n.primeFactorsList)
    (Function.const ℕ (x (Y X) ^ t)) (fun q => (q : ℝ))
    (fun _ _ => Real.rpow_nonneg hx0.le _) (fun q hq =>
      (Nat.le_ceil (x (Y X) ^ t)).trans
        (Nat.cast_le.mpr (hr q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq))))
  rw [List.map_const, List.prod_replicate, ← Nat.cast_list_prod, Nat.prod_primeFactorsList hn.ne',
    ← Real.rpow_mul_natCast hx0.le] at hprod
  have htdeg : t * n.primeFactorsList.length ≤ 1 := by
    apply (Real.rpow_le_rpow_left_iff hx).mp
    rw [Real.rpow_one]
    exact hprod.trans (Nat.cast_le.mpr hnY)
  by_contra! h
  have h8 : (8 : ℝ) ≤ n.primeFactorsList.length := by exact_mod_cast (show 8 ≤ _ by omega)
  have hprod8 := mul_le_mul_of_nonneg_left h8 (by linarith : 0 ≤ t)
  linarith only [hprod8, htdeg, ht]

private theorem sum_cast_abs_le {ι : Type*} (S : Finset ι) (f : ι → ℤ) {B : ℝ}
    (h : ∀ i ∈ S, |(f i : ℝ)| ≤ B) :
    |((∑ i ∈ S, f i : ℤ) : ℝ)| ≤ (S.card : ℝ) * B := by
  rw [Int.cast_sum]
  calc
    _ ≤ ∑ i ∈ S, |(f i : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, B := sum_le_sum h
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem coeff_abs_bound (τ : Table) (hτ : TableOK τ) (key : Key) :
    |(τ.coeff key : ℝ)| ≤ 800000000 := by
  rw [← Int.cast_abs]
  exact_mod_cast (show |τ.coeff key| ≤ 800000000 by simpa using hτ.2 key)

/-- A uniform score bound through degree seven. The sum for J can overcount both
orientations here because the coefficient bound is absolute. -/
theorem score_abs_le {k : ℕ} (hk : k ≤ 7) (g : Layout) (τ : Table) (hτ : TableOK τ)
    (y : Fin k → ℝ) : |score g τ y| ≤ 30000 := by
  let b := fun i => g.floor (y i)
  let f := groupFloor g y
  let groups : Finset (Finset (Fin k)) := properGroups
  let marked : Finset (Fin k) := univ.filter fun i => g.admit (b i)
  let I := fun s : Finset (Fin k) =>
    if 2 * f s < g.H + g.L₀ then
      let d := if s.card = 1 then 1 else if s.card = 2 then g.pairStep else g.oldStep
      τ.coeff (.I ((s.toList.map fun i => g.L₀ + (b i - g.L₀) / d * d).insertionSort (· ≤ ·)))
    else 0
  let D := fun i => (2 : ℤ) ^ (k - 1) * τ.coeff (.D (b i))
  let B := fun i s =>
    if i ∉ s ∧ g.H / 4 ≤ f s ∧ f s < g.H / 2 then
      τ.coeff (.B (g.primeBucket (b i)) (g.groupBucket (f s))) else 0
  let J := fun i s =>
    let z := (univ : Finset (Fin k)) \ (insert i s)
    let u := g.groupBucket (f s)
    let v := g.groupBucket (f z)
    if i ∉ s ∧ z.Nonempty ∧ g.H / 4 ≤ min (f s) (f z) ∧ max (f s) (f z) < 3 * g.H / 5 then
      τ.coeff (.J (g.primeBucket (b i)) (min u v) (max u v)) else 0
  have hG : (groups.card : ℝ) ≤ 128 := by
    have hc : groups.card ≤ 2 ^ k := by
      unfold groups properGroups
      refine (card_filter_le _ _).trans_eq ?_
      rw [card_powerset, card_univ, Fintype.card_fin]
    exact_mod_cast hc.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans_eq (by decide))
  have hM : (marked.card : ℝ) ≤ 7 := by
    have hc : marked.card ≤ k := by
      exact (card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin])
    exact_mod_cast hc.trans hk
  have hI : |((∑ s ∈ groups, I s : ℤ) : ℝ)| ≤ 128 * 800000000 := by
    refine (sum_cast_abs_le groups I (B := 800000000) ?_).trans
      (mul_le_mul_of_nonneg_right hG (by norm_num))
    intro s _
    by_cases h : 2 * f s < g.H + g.L₀
    · simp only [I, if_pos h]
      exact coeff_abs_bound τ hτ _
    · simp [I, h]
  have hD : |((∑ i ∈ marked, D i : ℤ) : ℝ)| ≤ 7 * (128 * 800000000) := by
    refine (sum_cast_abs_le marked D (B := 128 * 800000000) ?_).trans
      (mul_le_mul_of_nonneg_right hM (by norm_num))
    intro i _
    dsimp [D]
    rw [Int.cast_mul, abs_mul, Int.cast_pow, Int.cast_ofNat, abs_pow, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    have hpow : (2 : ℝ) ^ (k - 1) ≤ 128 :=
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) (show k - 1 ≤ 7 by omega)).trans_eq (by norm_num)
    exact mul_le_mul hpow (coeff_abs_bound τ hτ _) (abs_nonneg _) (by norm_num)
  have htwo (F : Fin k → Finset (Fin k) → ℤ)
      (hF : ∀ i s, |(F i s : ℝ)| ≤ 800000000) :
      |((∑ i ∈ marked, ∑ s ∈ groups, F i s : ℤ) : ℝ)| ≤ 7 * (128 * 800000000) := by
    refine (sum_cast_abs_le marked _ (B := 128 * 800000000) (fun i _ => ?_)).trans
      (mul_le_mul_of_nonneg_right hM (by norm_num))
    exact (sum_cast_abs_le groups (F i) (fun s _ => hF i s)).trans
      (mul_le_mul_of_nonneg_right hG (by norm_num))
  have hB := htwo B (by
    intro i s
    dsimp [B]
    split_ifs
    · exact coeff_abs_bound τ hτ _
    · norm_num)
  have hJ := htwo J (by
    intro i s
    dsimp [J]
    split_ifs
    · exact coeff_abs_bound τ hτ _
    · norm_num)
  have hC : |(τ.constant : ℝ)| ≤ 800000000 := by
    rw [← Int.cast_abs]
    exact_mod_cast (show |τ.constant| ≤ 800000000 by simpa using hτ.1)
  change |(((τ.constant + (∑ s ∈ groups, I s) + (∑ i ∈ marked, D i) +
      (∑ i ∈ marked, ∑ s ∈ groups, B i s) : ℤ) : ℝ) +
    ((∑ i ∈ marked, ∑ s ∈ groups, J i s : ℤ) : ℝ) / 2) / (10 : ℝ) ^ 8| ≤ 30000
  rw [abs_div, abs_of_nonneg (show 0 ≤ (10 : ℝ) ^ 8 by positivity)]
  apply (div_le_iff₀ (show 0 < (10 : ℝ) ^ 8 by positivity)).2
  simp only [Int.cast_add]
  have htriangle (a b c d e : ℝ) :
      |a + b + c + d + e / 2| ≤ |a| + |b| + |c| + |d| + |e| / 2 := by
    have he : |e / 2| = |e| / 2 := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← he]
    apply (abs_add_le _ _).trans
    gcongr
    apply (abs_add_le _ _).trans
    gcongr
    apply (abs_add_le _ _).trans
    gcongr
    exact abs_add_le _ _
  refine (htriangle _ _ _ _ _).trans ?_
  linarith only [hC, hI, hD, hB, hJ]

theorem supportedScore_abs_le {g : Layout} (hg : 1 / 8 < g.cutoff)
    {τ : Table} (hτ : TableOK τ) {X n : ℕ} (hX : 3 ≤ X) (hn : n ≤ Y X) :
    |supportedScore g τ X n| ≤ 30000 * Real.log (x X) := by
  have hl : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg _
  unfold supportedScore
  split_ifs with h
  · have hdeg := rough_length_le_seven hX (Nat.zero_lt_one.trans h.1) hn hg h.2.2
    rw [abs_mul, abs_of_nonneg hl, mul_comm (30000 : ℝ)]
    exact mul_le_mul_of_nonneg_left (score_abs_le hdeg g τ hτ _) hl
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) hl

theorem weight_abs_le {g : Layout} (hg : 1 / 8 < g.cutoff)
    {τ : Table} (hτ : TableOK τ) (I : ℕ → Finset ℕ) {X n : ℕ} (hX : 3 ≤ X) (hn : n ≤ Y X) :
    |weight g τ I X n| ≤ 30000 * Real.log (x X) := by
  unfold weight
  split_ifs
  · exact supportedScore_abs_le hg hτ hX hn
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)

theorem cover_abs_le {X n : ℕ} (hX : 3 ≤ X) (hn : n ≤ Y X) :
    |properCover X n| ≤ 12800000 * Real.log (x X) := by
  have hl : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg _
  unfold properCover
  split_ifs with h
  · obtain ⟨_, hn1, hsq, hrough⟩ := h
    have hn0 : n ≠ 0 := by omega
    have ht : 1 / 8 < leftLayout.cutoff := by norm_num [Layout.cutoff, leftLayout]
    have hdeg := rough_length_le_seven hX (by omega) hn ht hrough
    have hpf : n.primeFactors.card ≤ 7 := by
      rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup hsq.nodup_primeFactorsList]
      exact hdeg
    have hc := Ds3Signs.card_squarefree_divisors_le hn0 hpf
    have he : n.divisors.filter Squarefree = n.divisors := by
      refine filter_true_of_mem ?_
      exact fun d hd => hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    rw [he] at hc
    rw [abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (le_trans (Nat.cast_le.mpr (card_filter_le _ _)) hc)
      (show 0 ≤ (10 : ℝ) ^ 5 * Real.log (x X) by positivity)).trans_eq ?_
    ring
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) hl

private theorem norm_of_log_bound (W : DSWeight) {B : ℝ} (hB : 0 < B)
    (hW : ∀ X n, 3 ≤ X → n ≤ Y X → |W X n| ≤ B * Real.log (x X)) : dsNorm W := by
  refine ⟨2 * B ^ 2, by positivity, 3, le_rfl, ?_⟩
  intro X hX
  let S := Icc 1 (Y X)
  have hcount : (S.card : ℝ) = 2 * x X := by
    simp [S, Nat.card_Icc, Y, x]
  calc
    _ ≤ (S.card : ℝ) * (B * L X) ^ 2 :=
      gridMean_of_coefficient_support X W S Subset.rfl (fun n hn ho => (ho hn).elim)
        (fun n hn => (hW X n hX (mem_Icc.mp hn).2).trans
          (mul_le_mul_of_nonneg_left (SieveRangePieces.log_x_le_L hX) hB.le))
    _ = _ := by rw [hcount]; ring

/-- The first field of admissibility for each frozen weight. -/
theorem physical_weight_norms (M Wp Qp : Table) (hM : TableOK M) (hWp : TableOK Wp) (hQp : TableOK Qp) :
    dsNorm (weight leftLayout M (dsIv false)) ∧
    dsNorm (weight rightLayout Wp rightExtended) ∧ dsNorm (augmented Qp) := by
  have hl : 1 / 8 < leftLayout.cutoff := by norm_num [Layout.cutoff, leftLayout]
  have hr : 1 / 8 < rightLayout.cutoff := by norm_num [Layout.cutoff, rightLayout]
  refine ⟨norm_of_log_bound _ (by norm_num) (fun _ _ => weight_abs_le hl hM _),
    norm_of_log_bound _ (by norm_num) (fun _ _ => weight_abs_le hr hWp _), ?_⟩
  apply norm_of_log_bound _ (show (0 : ℝ) < 12830000 by norm_num)
  intro X n hX hn
  exact (abs_add_le _ _).trans ((add_le_add (weight_abs_le hl hQp leftExtended hX hn)
    (cover_abs_le hX hn)).trans_eq (by ring))

end
end Goldbach.DS5Pieces
