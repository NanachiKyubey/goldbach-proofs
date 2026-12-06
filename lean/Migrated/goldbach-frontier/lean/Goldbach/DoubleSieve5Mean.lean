import Goldbach.DoubleSieve5MeanAuxComposite

/-! Signed Abel summation on subintervals of either extended support. -/

namespace Goldbach.DS5Plan

open Finset

noncomputable section

/-- The reflected profile in a convolution, with its value at index zero set to zero. -/
def reflectedProfile (ρ : DSWeight) (X N k : ℕ) : ℝ :=
  if k < N then ρ X (N - k) else 0

private theorem reflectedProfile_abs_le {ρ : DSWeight} {X N : ℕ} {C : ℝ}
    (hN : N ≤ Y X) (hC : 0 ≤ C) (hρ : ∀ j ∈ Icc 1 (Y X), 0 ≤ ρ X j ∧ ρ X j ≤ C)
    (k : ℕ) : |reflectedProfile ρ X N k| ≤ C := by
  unfold reflectedProfile
  split_ifs with hk
  · have hj := hρ (N - k) (mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [abs_of_nonneg hj.1]
    exact hj.2
  · simpa using hC

private theorem reflectedProfile_variation {ρ : DSWeight} {X N lo hi : ℕ} {C : ℝ}
    (hN : N ≤ Y X) (hY : 1 ≤ Y X) (hρ : ∀ j ∈ Icc 1 (Y X), 0 ≤ ρ X j ∧ ρ X j ≤ C)
    (hvar : ∑ j ∈ Icc 1 (Y X), |ρ X (j + 1) - ρ X j| ≤ C) :
    (∑ k ∈ Ico lo hi, |reflectedProfile ρ X N (k + 1) - reflectedProfile ρ X N k|) ≤ 2 * C := by
  let T := (Ico lo hi).filter fun k => k < N
  let f : ℕ → ℝ := fun j => if j = 0 then 0 else ρ X j
  have hf (k : ℕ) : reflectedProfile ρ X N k = f (N - k) := by
    by_cases hk : k < N
    · simp [reflectedProfile, f, hk, show N - k ≠ 0 by omega]
    · simp [reflectedProfile, f, hk, show N - k = 0 by omega]
  have hcut : (∑ k ∈ Ico lo hi, |reflectedProfile ρ X N (k + 1) - reflectedProfile ρ X N k|) =
      ∑ k ∈ T, |f (N - (k + 1)) - f (N - k)| := by
    simp only [hf, T, sum_filter]
    apply sum_congr rfl
    intro k _
    split_ifs with hk
    · rfl
    · rw [show N - k = 0 by omega, show N - (k + 1) = 0 by omega, sub_self, abs_zero]
  let j (k : ℕ) := N - (k + 1)
  have hinj : Set.InjOn j (T : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp (show a ∈ T from ha)).2
    have hb' := (mem_filter.mp (show b ∈ T from hb)).2
    dsimp [j] at hab
    omega
  have hre : (∑ k ∈ T, |f (N - (k + 1)) - f (N - k)|) =
      ∑ i ∈ T.image j, |f (i + 1) - f i| := by
    rw [sum_image hinj]
    refine sum_congr rfl fun k hk => ?_
    have hk' := (mem_filter.mp hk).2
    rw [show j k = N - (k + 1) from rfl, show N - (k + 1) + 1 = N - k by omega, abs_sub_comm]
  have hsub : T.image j ⊆ Icc 0 (Y X) := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨Nat.zero_le _, (Nat.sub_le ..).trans hN⟩
  have hs : Icc 0 (Y X) = insert 0 (Icc 1 (Y X)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  have h0 : 0 ∉ Icc 1 (Y X) := by simp
  have hsum : (∑ i ∈ Icc 1 (Y X), |f (i + 1) - f i|) =
      ∑ i ∈ Icc 1 (Y X), |ρ X (i + 1) - ρ X i| := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_Icc.mp hi).1
    simp [f, show i ≠ 0 by omega]
  have h1 := hρ 1 (mem_Icc.mpr ⟨le_rfl, hY⟩)
  calc
    _ = ∑ i ∈ T.image j, |f (i + 1) - f i| := hcut.trans hre
    _ ≤ ∑ i ∈ Icc 0 (Y X), |f (i + 1) - f i| :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ ≤ 2 * C := by
      rw [hs, sum_insert h0, hsum]
      simp only [f, Nat.zero_add, one_ne_zero, if_false, if_true, sub_zero, abs_of_nonneg h1.1]
      linarith [h1.2]

private theorem subinterval_mean_error (W : DSWeight) (I : ℕ → Finset ℕ) (d : ℝ) (X lo hi : ℕ) :
    (∑ k ∈ Ioc lo hi, (W X k - if k ∈ I X then d else 0)) =
      dsMassIv W X lo hi - d * (((Ioc lo hi ∩ I X).card : ℝ)) := by
  unfold dsMassIv
  rw [sum_sub_distrib, ← sum_filter, ← filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_comm]

/-- The `o(X)` error of a signed table survives reflection and multiplication by a regular
profile. The estimate is uniform in the convolution index and the clipped subinterval. -/
theorem signed_mean_abel {W ρ : DSWeight} {I : ℕ → Finset ℕ} {d : ℝ}
    (hW : SubintervalMean W I d) (hρ : ProfileRegular ρ) :
    ∀ η : ℝ, 0 < η → sr2Eventually fun X =>
      ∀ N lo hi : ℕ, N ≤ Y X → lo ≤ hi → hi ≤ Y X →
        |(∑ k ∈ Ioc lo hi, W X k * reflectedProfile ρ X N k) -
          d * (∑ k ∈ Ioc lo hi ∩ I X, reflectedProfile ρ X N k)| ≤ η * x X := by
  intro η hη
  obtain ⟨C, hC, X₀, hX₀, hreg⟩ := hρ
  let ε := η / (3 * C)
  have hε : 0 < ε := by positivity
  obtain ⟨X₁, hX₁, hmean⟩ := hW ε hε
  refine ⟨max X₀ X₁, hX₀.trans (le_max_left ..), ?_⟩
  intro X hX N lo hi hN hlo hhi
  obtain ⟨hpt, hvar⟩ := hreg X ((le_max_left ..).trans hX)
  have hY : 1 ≤ Y X := by unfold Y; omega
  let a (k : ℕ) := W X k - if k ∈ I X then d else 0
  let f := reflectedProfile ρ X N
  have hprefix (y : ℕ) (hly : lo ≤ y) (hyh : y ≤ hi) :
      |∑ k ∈ Ioc lo y, a k| ≤ ε * x X := by
    change |∑ k ∈ Ioc lo y, (W X k - if k ∈ I X then d else 0)| ≤ ε * x X
    rw [subinterval_mean_error]
    exact hmean X ((le_max_right ..).trans hX) lo y hly (hyh.trans hhi)
  have habel := DoubleSieve3Gap.abel_bound_real a f hlo hprefix
  have hsum : (∑ k ∈ Ioc lo hi, a k * f k) =
      (∑ k ∈ Ioc lo hi, W X k * f k) - d * (∑ k ∈ Ioc lo hi ∩ I X, f k) := by
    simp only [a, sub_mul, sum_sub_distrib, mul_sum]
    congr 1
    rw [← filter_mem_eq_inter, sum_filter]
    exact sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [hsum] at habel
  refine habel.trans ?_
  calc
    _ ≤ (ε * x X) * (3 * C) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hε.le (Nat.cast_nonneg X))
      have hh := reflectedProfile_abs_le hN hC.le hpt hi
      have hv := reflectedProfile_variation (lo := lo) (hi := hi) hN hY hpt hvar
      change |f hi| ≤ C at hh
      change (∑ k ∈ Ico lo hi, |f (k + 1) - f k|) ≤ 2 * C at hv
      linarith
    _ = η * x X := by dsimp [ε]; field_simp

/-- A class discrepancy of order `X^(1-t/2+ε)` survives the same signed Abel transfer,
uniformly over the model moduli. -/
theorem signed_class_abel {W ρ : DSWeight} {t : ℝ} (hW : classEstimate W t)
    (hρ : ProfileRegular ρ) (H : DirichletLZerosOnLine) (p : Params) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
      ∀ N d b lo hi : ℕ, N ≤ Y X → 1 ≤ d → d ≤ srR₀ X p.primeSide → lo ≤ hi → hi ≤ Y X →
        ‖(∑ k ∈ (Ioc lo hi).filter (fun k => k ≡ b [MOD d]),
            dsWC W X k * (reflectedProfile ρ X N k : ℂ)) -
          dens d b * (∑ k ∈ Ioc lo hi, dsWC W X k * (reflectedProfile ρ X N k : ℂ))‖ ≤
          C * x X ^ (1 - t / 2 + ε) := by
  obtain ⟨C, hC, X₀, hX₀, hreg⟩ := hρ
  obtain ⟨X₁, hX₁, hclass⟩ := hW H p ε hε
  refine ⟨3 * C, by positivity, max X₀ X₁, hX₀.trans (le_max_left ..), ?_⟩
  intro X hX N d b lo hi hN hd hd' hlo hhi
  obtain ⟨hpt, hvar⟩ := hreg X ((le_max_left ..).trans hX)
  have hY : 1 ≤ Y X := by unfold Y; omega
  let a (k : ℕ) := (if k ≡ b [MOD d] then dsWC W X k else 0) - dsWC W X k * dens d b
  let f := reflectedProfile ρ X N
  let E := x X ^ (1 - t / 2 + ε)
  have hprefix (y : ℕ) (hly : lo ≤ y) (hyh : y ≤ hi) : ‖∑ k ∈ Ioc lo y, a k‖ ≤ E := by
    have heq : (∑ k ∈ Ioc lo y, a k) = classSum (dsWC W X) lo y d b - (dsMassIv W X lo y : ℂ) * dens d b := by
      simp only [a, classSum, dsMassIv, Complex.ofReal_sum, sum_sub_distrib, sum_filter, sum_mul, dsWC]
    rw [heq]
    exact hclass X ((le_max_right ..).trans hX) d b lo y hd hd' hly (hyh.trans hhi)
  have habel := DoubleSieve3Gap.abel_bound a f hlo hprefix
  have hsum : (∑ k ∈ Ioc lo hi, a k * (f k : ℂ)) =
      (∑ k ∈ (Ioc lo hi).filter (fun k => k ≡ b [MOD d]), dsWC W X k * (f k : ℂ)) -
        dens d b * (∑ k ∈ Ioc lo hi, dsWC W X k * (f k : ℂ)) := by
    simp only [a, sub_mul, sum_sub_distrib, mul_sum, sum_filter]
    congr 1
    · exact sum_congr rfl fun k _ => by split_ifs <;> simp
    · exact sum_congr rfl fun _ _ => by ring
  rw [hsum] at habel
  refine habel.trans ?_
  rw [mul_comm (3 * C) E]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg X) _)
  have hh := reflectedProfile_abs_le hN hC.le hpt hi
  have hv := reflectedProfile_variation (lo := lo) (hi := hi) hN hY hpt hvar
  change |f hi| ≤ C at hh
  change (∑ k ∈ Ico lo hi, |f (k + 1) - f k|) ≤ 2 * C at hv
  linarith

end

end Goldbach.DS5Plan

namespace Goldbach.DS5Mean

open Finset DS5Plan
open scoped Classical

noncomputable section

/-- The portion of a frozen table weight carried by composite outputs. -/
def compositePart (W : DSWeight) : DSWeight := fun X n => W X n - primePart W X n

/-- The composite simplex charge in the frozen augmented mean. -/
def coverMean : ℝ := compositeIntegral leftLayout (fun _ y => 10 ^ 5 *
  ((properGroups.filter fun s =>
    (∑ i ∈ s, y i) ≤ 1 / 2 ∧ ∃ b ∈ Icc 0 leftLayout.H,
      |(∑ i ∈ s, y i) - (b : ℝ) / leftLayout.H| ≤ 256 / (10 : ℝ) ^ 36).card : ℝ))

def compositeTableMeans : Prop :=
  DirichletLZerosOnLine → ∀ M Wp Qp : Table, TableOK M → TableOK Wp → TableOK Qp →
    SubintervalMean (compositePart (weight leftLayout M (dsIv false))) (dsIv false)
      (compositeIntegral leftLayout (fun _ y => score leftLayout M y)) ∧
    SubintervalMean (compositePart (weight rightLayout Wp rightExtended)) rightExtended
      (compositeIntegral rightLayout (fun _ y => score rightLayout Wp y)) ∧
    SubintervalMean (compositePart (augmented Qp)) leftExtended
      (compositeIntegral leftLayout (fun _ y => score leftLayout Qp y) + coverMean)

private theorem subintervalMean_add {U V : DSWeight} {I : ℕ → Finset ℕ} {a b : ℝ}
    (hU : SubintervalMean U I a) (hV : SubintervalMean V I b) :
    SubintervalMean (fun X n => U X n + V X n) I (a + b) := by
  intro ε hε
  obtain ⟨Xu, hXu, hu⟩ := hU (ε / 2) (by positivity)
  obtain ⟨Xv, _, hv⟩ := hV (ε / 2) (by positivity)
  refine ⟨max Xu Xv, hXu.trans (le_max_left ..), ?_⟩
  intro X hX lo hi hlo hhi
  have hu' := hu X ((le_max_left ..).trans hX) lo hi hlo hhi
  have hv' := hv X ((le_max_right ..).trans hX) lo hi hlo hhi
  let n := ((Ioc lo hi ∩ I X).card : ℝ)
  have he : dsMassIv (fun X n => U X n + V X n) X lo hi - (a + b) * n =
      (dsMassIv U X lo hi - a * n) + (dsMassIv V X lo hi - b * n) := by
    unfold dsMassIv
    rw [sum_add_distrib]
    ring
  change |dsMassIv (fun X n => U X n + V X n) X lo hi - (a + b) * n| ≤ _
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hu' hv').trans_eq (by ring))

private theorem subintervalMean_neg {U : DSWeight} {I : ℕ → Finset ℕ} {a : ℝ}
    (hU : SubintervalMean U I a) : SubintervalMean (fun X n => -U X n) I (-a) := by
  intro ε hε
  obtain ⟨X₀, hX₀, hu⟩ := hU ε hε
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX lo hi hlo hhi
  have he : dsMassIv (fun X n => -U X n) X lo hi = -dsMassIv U X lo hi := sum_neg_distrib _
  rw [he, show -dsMassIv U X lo hi - -a * ((Ioc lo hi ∩ I X).card : ℝ) =
    -(dsMassIv U X lo hi - a * ((Ioc lo hi ∩ I X).card : ℝ)) by ring, abs_neg]
  exact hu X hX lo hi hlo hhi

private theorem subintervalMean_iff_composite {W : DSWeight} {I : ℕ → Finset ℕ} {a b : ℝ}
    (hp : SubintervalMean (primePart W) I a) :
    SubintervalMean W I (a + b) ↔ SubintervalMean (compositePart W) I b := by
  constructor
  · intro h
    have h' := subintervalMean_add h (subintervalMean_neg hp)
    change SubintervalMean (fun X n => W X n - primePart W X n) I b
    simpa only [← sub_eq_add_neg, add_sub_cancel_left] using h'
  · intro h
    have h' := subintervalMean_add hp h
    have he : (fun X n => primePart W X n + compositePart W X n) = W := by
      funext X n
      unfold compositePart
      ring
    rwa [he] at h'

/-- The three verified prime means isolate the exact remaining composite means. -/
theorem tableMeans_iff_compositeTableMeans : DS5Plan.tableMeans ↔ compositeTableMeans := by
  constructor <;> intro hm H M Wp Qp hM hWp hQp
  all_goals
    have h := hm H M Wp Qp hM hWp hQp
    obtain ⟨hp₁, hp₂, hp₃⟩ := table_prime_parts_mean H M Wp Qp
    have he₁ := subintervalMean_iff_composite (b := compositeIntegral leftLayout (fun _ y => score leftLayout M y)) hp₁
    have he₂ := subintervalMean_iff_composite (b := compositeIntegral rightLayout (fun _ y => score rightLayout Wp y)) hp₂
    have he₃ := subintervalMean_iff_composite
      (b := compositeIntegral leftLayout (fun _ y => score leftLayout Qp y) + coverMean) hp₃
  · exact ⟨he₁.mp h.1, he₂.mp h.2.1, he₃.mp (by simpa [tableMean, coverMean, add_assoc] using h.2.2)⟩
  · exact ⟨he₁.mpr h.1, he₂.mpr h.2.1, by simpa [tableMean, coverMean, add_assoc] using he₃.mpr h.2.2⟩

open MeasureTheory DS5Profile

private theorem compositePart_weight_eq (g : Layout) (τ : Table) (I : ℕ → Finset ℕ) :
    compositePart (weight g τ I) =
      fun X n => if n ∈ I X then compositeCore g τ false X n else 0 := by
  funext X n
  by_cases hi : n ∈ I X
  · by_cases hp : n.Prime
    · simp [compositePart, primePart, compositeCore, hi, hp]
    · simp [compositePart, primePart, weight, supportedScore, compositeCore, hi, hp, markedScore]
      rfl
  · simp [compositePart, primePart, weight, hi]

private theorem compositePart_augmented_eq (τ : Table) :
    compositePart (augmented τ) =
      fun X n => if n ∈ leftExtended X then compositeCore leftLayout τ true X n else 0 := by
  funext X n
  by_cases hi : n ∈ leftExtended X
  · by_cases hp : n.Prime
    · simp [compositePart, primePart, compositeCore, hi, hp]
    · by_cases hr : 1 < n ∧ Squarefree n ∧ srPhi (sr2Z (Y X) leftLayout.cutoff) n = 1
      · have hc : 1 < n ∧ ¬ n.Prime ∧ Squarefree n ∧ srPhi (sr2Z (Y X) leftLayout.cutoff) n = 1 :=
          ⟨hr.1, hp, hr.2.1, hr.2.2⟩
        rw [compositePart, primePart, if_neg hp, sub_zero, augmented, weight, if_pos hi,
          supportedScore, if_pos hr, properCover_eq_coverScore hi hr.1 hr.2.1 hr.2.2]
        simp only [if_pos hi, compositeCore, if_pos hc, markedScore, if_true, mul_add]
        rfl
      · simp [compositePart, primePart, augmented, weight, supportedScore, properCover, compositeCore,
          hi, hp, hr]
  · simp [compositePart, primePart, augmented, weight, properCover, hi]

private theorem core_lower_support {X n : ℕ} (hn : n ∈ dsIv false X) :
    x X / 8 ≤ (n : ℝ) := by
  simp only [dsIv, dsLo, dsHi, Bool.false_eq_true, if_false, mem_Ioc] at hn
  have h : X ≤ n * 8 := by omega
  apply (div_le_iff₀ (by norm_num)).mpr
  unfold x
  exact_mod_cast h

private theorem extended_lower_support (right : Bool) {X n : ℕ}
    (hn : n ∈ (if right then rightExtended else leftExtended) X) : x X / 8 ≤ (n : ℝ) := by
  have hx : 0 ≤ x X := Nat.cast_nonneg _
  cases right <;> obtain ⟨_, hl, _⟩ := mem_filter.mp hn <;> dsimp [epsShoulder] at hl <;> linarith

private theorem clipped_composite_mean (H : DirichletLZerosOnLine) {g : Layout} (hH : 0 < g.H)
    (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff ≤ 1 / 7) {τ : Table} (hτ : TableOK τ) (cover : Bool)
    {I : ℕ → Finset ℕ} (hI : IntervalSupport I) (hscale : ∀ X n, n ∈ I X → x X / 8 ≤ (n : ℝ)) :
    SubintervalMean (fun X n => if n ∈ I X then compositeCore g τ cover X n else 0) I
      (compositeIntegral g (fun _ => markedScore g τ cover)) := by
  intro ε hε
  obtain ⟨X₀, _, h⟩ := composite_core_subinterval H hH ht ht' hτ cover ε hε
  refine ⟨max 16 X₀, by omega, ?_⟩
  intro X hX lo hi _ hhi
  let S := Ioc lo hi ∩ I X
  let d := compositeIntegral g (fun _ => markedScore g τ cover)
  have hsum : dsMassIv (fun X n => if n ∈ I X then compositeCore g τ cover X n else 0) X lo hi =
      ∑ n ∈ S, compositeCore g τ cover X n := by
    unfold dsMassIv
    rw [← sum_filter, filter_mem_eq_inter]
  change |dsMassIv _ X lo hi - d * (S.card : ℝ)| ≤ _
  rw [hsum]
  by_cases hS : S.Nonempty
  · obtain ⟨a, b, hab, hb, he⟩ := clipped_interval hI X lo hi hS
    change S = Ioc a b at he
    have hab' : a < b := by
      obtain ⟨n, hn⟩ := hS
      rw [he] at hn
      exact (mem_Ioc.mp hn).1.trans_le (mem_Ioc.mp hn).2
    have h₁ : a + 1 ∈ I X := (mem_inter.mp (show a + 1 ∈ S from he.symm ▸ mem_Ioc.mpr
      ⟨by omega, by omega⟩)).2
    have hs := hscale X (a + 1) h₁
    have hX₁ : (16 : ℝ) ≤ x X := by
      have h16 : 16 ≤ X := (le_max_left ..).trans hX
      unfold x
      exact_mod_cast h16
    have ha : x X / 16 ≤ (a : ℝ) := by rw [Nat.cast_add, Nat.cast_one] at hs; linarith
    rw [he, Nat.card_Ioc, Nat.cast_sub hab, mul_comm d]
    exact h X ((le_max_right ..).trans hX) a b ha hab (hb.trans hhi)
  · have he := not_nonempty_iff_eq_empty.mp hS
    rw [he, sum_empty, card_empty, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg hε.le (Nat.cast_nonneg X)

private theorem signedSlice_integrable {k : ℕ} {g : Layout} (ht : 0 < g.cutoff) {B : ℝ} (hB : 0 ≤ B)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF : Measurable F) (hf : ∀ y, |F y| ≤ B) :
    IntegrableOn (fun y : Fin k → ℝ => F (closeAt 1 y) / ∏ i, closeAt 1 y i)
      (cutSlice 1 g.cutoff) := by
  have hK : Measurable (fun y : Fin k → ℝ => F (closeAt 1 y) / ∏ i, closeAt 1 y i) :=
    (hF.comp (measurable_pi_iff.mpr (closeAt_measurable 1))).div
      (Finset.measurable_prod univ fun i _ => closeAt_measurable 1 i)
  have hfin : volume (cutSlice (k := k) 1 g.cutoff) < ⊤ :=
    (measure_mono (simplexDomain_subset_cube ht.le k)).trans_lt (by
      rw [volume_unitCube]; exact ENNReal.one_lt_top)
  refine Measure.integrableOn_of_bounded (M := B / g.cutoff ^ (k + 1)) hfin.ne hK.aestronglyMeasurable ?_
  refine (ae_restrict_iff' (measurableSet_cutSlice 1 _)).mpr (.of_forall fun y hy => ?_)
  have hp : 0 < ∏ i, closeAt 1 y i := prod_pos (fun i _ => ht.trans_le (hy i))
  have hc : g.cutoff ^ (k + 1) ≤ ∏ i, closeAt 1 y i := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      (prod_le_prod (s := (univ : Finset (Fin (k + 1)))) (fun _ _ => ht.le) (fun i _ => hy i))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hp]
  exact div_le_div₀ hB (hf _) (pow_pos ht _) hc

private theorem covered_integral_eq (τ : Table) (hτ : TableOK τ) :
    compositeIntegral leftLayout (fun _ => markedScore leftLayout τ true) =
      compositeIntegral leftLayout (fun _ => score leftLayout τ) + coverMean := by
  unfold coverMean
  unfold compositeIntegral
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  let g := leftLayout
  let S := cutSlice (k := j) 1 g.cutoff
  let f (y : Fin j → ℝ) := score g τ (closeAt 1 y) / ∏ i, closeAt 1 y i
  let c (y : Fin j → ℝ) := coverScore g (closeAt 1 y) / ∏ i, closeAt 1 y i
  let w : ℝ := 1 / ((j + 1).factorial : ℝ)
  change w * (∫ y in S, markedScore g τ true (closeAt 1 y) / ∏ i, closeAt 1 y i) =
    w * (∫ y in S, f y) + w * (∫ y in S, c y)
  have hk : j + 1 ≤ 7 := by have := (mem_Icc.mp hj).2; omega
  have ht : 0 < g.cutoff := by norm_num [g, leftLayout, Layout.cutoff]
  have hf : IntegrableOn f S :=
    signedSlice_integrable ht (by positivity) (score_measurable g τ) (score_abs_le_surcharge hk g hτ)
  have hc : IntegrableOn c S := signedSlice_integrable ht (B := 10 ^ 5 * 2 ^ (j + 1)) (by positivity)
    (coverScore_measurable g) (fun y => by
      rw [abs_of_nonneg (coverScore_bounds g y).1]
      exact (coverScore_bounds g y).2)
  rw [← mul_add, ← integral_add hf hc]
  apply congrArg (fun t : ℝ => w * t)
  apply setIntegral_congr_fun (measurableSet_cutSlice 1 _)
  intro y _
  change (score g τ (closeAt 1 y) + coverScore g (closeAt 1 y)) / (∏ i, closeAt 1 y i) = _
  exact add_div ..

theorem composite_table_means : compositeTableMeans := by
  intro H M Wp Qp hM hWp hQp
  have hlH : 0 < leftLayout.H := by norm_num [leftLayout]
  have hrH : 0 < rightLayout.H := by norm_num [rightLayout]
  have hlt : 1 / 8 < leftLayout.cutoff := by norm_num [leftLayout, Layout.cutoff]
  have hrt : 1 / 8 < rightLayout.cutoff := by norm_num [rightLayout, Layout.cutoff]
  have hlt' : leftLayout.cutoff ≤ 1 / 7 := by norm_num [leftLayout, Layout.cutoff]
  have hrt' : rightLayout.cutoff ≤ 1 / 7 := by norm_num [rightLayout, Layout.cutoff]
  rw [compositePart_weight_eq leftLayout M (dsIv false), compositePart_weight_eq rightLayout Wp rightExtended,
    compositePart_augmented_eq]
  have he (g : Layout) (τ : Table) (k : ℕ) (y : Fin k → ℝ) : markedScore g τ false y = score g τ y := by
    simp [markedScore]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [compositeIntegral, he] using clipped_composite_mean H hlH hlt hlt' hM false
      core_interval_support (fun _ _ hn => core_lower_support hn)
  · simpa only [compositeIntegral, he, if_true] using clipped_composite_mean H hrH hrt hrt' hWp false
      (extended_interval_support true) (fun _ _ hn => extended_lower_support true hn)
  · rw [← covered_integral_eq Qp hQp]
    exact clipped_composite_mean H hlH hlt hlt' hQp true (extended_interval_support false)
      (fun _ _ hn => extended_lower_support false hn)

end

end Goldbach.DS5Mean

namespace Goldbach

/-- The three frozen signed means on the core, the right partner support and the augmented left support. -/
theorem ds5_table_means : DS5Plan.tableMeans :=
  DS5Mean.tableMeans_iff_compositeTableMeans.mpr DS5Mean.composite_table_means

end Goldbach
