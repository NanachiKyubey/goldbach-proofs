import Goldbach.DoubleSieve5VarianceAuxAtomic
import Goldbach.DoubleSieve5VarianceAuxRamp

/-! Character windows of the actual ordered prime-box combination and its continuous model. -/

namespace Goldbach.DS5Variance

open Finset DS5Plan DS5Profile DSBox DsV
open scoped Classical

set_option maxRecDepth 2000
attribute [local irreducible] DS5Profile.mesh

noncomputable section

private theorem continuousBox_range {g : Layout} (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7)
    {X k : ℕ} (hX : 256 ≤ X) (hlog : 1 ≤ Real.log (x X)) (j : FineBox k) :
    ∀ e ∈ continuousBox g X j, max 2 (x X ^ g.cutoff) < e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ x X ^ 2 := by
  have hX' : 1 < X := by omega
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX'
  have hx₀ := zero_lt_one.trans hx
  have hc := movingCutoff_close hX' (by linarith : 0 < g.cutoff)
  have hcut : movingCutoff g X ≤ 2 := by
    have he : (g.cutoff + 1) / Real.log (x X) ≤ g.cutoff + 1 :=
      (div_le_iff₀ (Real.log_pos hx)).mpr (le_mul_of_one_le_right (by linarith) hlog)
    linarith [hc.2]
  have hY : x (Y X) = 2 * x X := by simp [Y, x]
  have hz : x X ^ g.cutoff < (sr2Z (Y X) g.cutoff : ℝ) :=
    (Real.rpow_lt_rpow hx₀.le (by linarith [hY]) (by linarith)).trans_le (Nat.le_ceil _)
  have hz₂ : (2 : ℝ) ≤ x X ^ g.cutoff := by
    have h : (256 : ℝ) ^ (1 / 8 : ℝ) = 2 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num [Real.rpow_natCast],
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← h]
    exact (Real.rpow_le_rpow (by norm_num) (Nat.cast_le.mpr hX) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hx.le ht.le)
  have hcval : x X ^ movingCutoff g X = (sr2Z (Y X) g.cutoff : ℝ) := by
    rw [Real.rpow_def_of_pos hx₀, movingCutoff, mul_comm (Real.log (x X)), div_mul_cancel₀ _ (Real.log_pos hx).ne',
      Real.exp_log ((by norm_num : (0 : ℝ) < 2).trans_le (hz₂.trans hz.le))]
  intro e he
  obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hab
  dsimp only
  have hhi : cellHi (j i).val ≤ 2 := by
    unfold cellHi
    have h := Nat.succ_le_of_lt (j i).isLt
    apply (div_le_iff₀ (by norm_num [mesh] : (0 : ℝ) < mesh)).mpr
    exact_mod_cast h
  have hlohi : cellLo (j i).val ≤ cellHi (j i).val := by
    unfold cellLo cellHi
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (Nat.cast_nonneg _)
  refine ⟨?_, Real.rpow_le_rpow_of_exponent_le hx.le (max_le_max_right _ hlohi), ?_⟩
  · rw [max_eq_right hz₂]
    exact hz.trans_le (hcval ▸ Real.rpow_le_rpow_of_exponent_le hx.le (le_max_right ..))
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (max_le hhi hcut)

private abbrev Label := Σ k : ℕ, FineBox (k + 1)

private def labelSet : Finset Label := (Icc 1 6).sigma fun _ => univ

private theorem mem_labelSet (j : Label) : j ∈ labelSet ↔ j.1 ∈ Icc 1 6 := by
  unfold labelSet
  rw [mem_sigma]
  exact and_iff_left (mem_univ _)

private def labelShare (neg : Bool) (g : Layout) (τ : Table) (j : Label) : ℝ :=
  (1 / ((j.1 + 1).factorial : ℝ)) * boxShare neg g τ j.2

private theorem labelShare_abs_le {g : Layout} {τ : Table} (hτ : TableOK τ) (neg : Bool)
    {j : Label} (hj : j ∈ labelSet) : |labelShare neg g τ j| ≤ 10 ^ 5 := by
  have hk : j.1 + 1 ≤ 7 := Nat.succ_le_succ (mem_Icc.mp ((mem_labelSet j).mp hj)).2
  obtain ⟨h₀, h₁⟩ := boxShare_bounds hk neg g hτ j.2
  unfold labelShare
  rw [abs_of_nonneg (mul_nonneg (by positivity) h₀)]
  have hF : (1 : ℝ) ≤ (j.1 + 1).factorial := by exact_mod_cast Nat.factorial_pos (j.1 + 1)
  exact (mul_le_of_le_one_left h₀ ((div_le_one (by positivity)).mpr hF)).trans h₁

private def localDiscrepancy {d : ℕ} (χ : DirichletCharacter ℂ d) (g : Layout) (X : ℕ)
    (j : Label) (n : ℕ) : ℂ :=
  (primeBoxAtom g X n j.2 : ℂ) * χ (n : ZMod d) -
    if χ = 1 then ((cont (continuousBox g X j.2) n - cont (continuousBox g X j.2) (↑(n - 1 : ℕ)) : ℝ) : ℂ)
    else 0

private theorem sum_cont_differences (f : ℕ → ℝ) {u v : ℕ} (h : u ≤ v) :
    (∑ n ∈ Ioc u v, (f n - f (n - 1))) = f v - f u := by
  induction v, h using Nat.le_induction with
  | base => simp
  | succ v hv ih =>
    rw [show Ioc u (v + 1) = insert (v + 1) (Ioc u v) by
      ext n; simp only [mem_Ioc, mem_insert]; omega, sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring

private theorem localDiscrepancy_window {d X u v : ℕ} {g : Layout} (hX : 1 < X)
    (χ : DirichletCharacter ℂ d) (j : Label) (hj : j ∈ labelSet)
    (huv : u ≤ v) (hv : v ≤ 4 * X) :
    (∑ n ∈ Ioc u v, localDiscrepancy χ g X j n) =
      (atomHalf χ (continuousBox g X j.2) v - atomHalf χ (continuousBox g X j.2) u) -
        (if χ = 1 then ((cont (continuousBox g X j.2) v - cont (continuousBox g X j.2) u : ℝ) : ℂ) else 0) := by
  have hk : 2 ≤ j.1 + 1 := Nat.succ_le_succ (mem_Icc.mp ((mem_labelSet j).mp hj)).1
  simp only [localDiscrepancy, sum_sub_distrib, ← atomHalf_interval χ hX hk huv hv]
  by_cases hχ : χ = 1
  · simp only [hχ, if_true, ← Complex.ofReal_sum, sum_cont_differences _ huv]
  · simp [hχ]

private def totalDiscrepancy {d : ℕ} (χ : DirichletCharacter ℂ d) (neg : Bool) (g : Layout) (τ : Table)
    (X n : ℕ) : ℂ := ∑ j ∈ labelSet, (labelShare neg g τ j : ℂ) * localDiscrepancy χ g X j n

private theorem totalDiscrepancy_scaled {d X n : ℕ} (χ : DirichletCharacter ℂ d) (neg : Bool)
    (g : Layout) (τ : Table) (w : DSWeight) :
    ((positiveUndeleted neg g τ w X n : ℝ) : ℂ) * χ (n : ZMod d) -
        (if χ = 1 then ((positiveProfile neg g τ w X n : ℝ) : ℂ) else 0) =
      ((Real.log (x X) * w X n : ℝ) : ℂ) * totalDiscrepancy χ neg g τ X n := by
  unfold totalDiscrepancy labelSet labelShare
  simp only [sum_sigma, localDiscrepancy, positiveUndeleted, positiveProfile, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_one]
  by_cases hχ : χ = 1
  · simp only [if_pos hχ]
    simp_rw [mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    refine sum_congr rfl fun j _ => ?_
    simp only [Complex.ofReal_natCast]
    ring
  · simp only [if_neg hχ, sub_zero]
    simp_rw [mul_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    refine sum_congr rfl fun j _ => ?_
    simp only [Complex.ofReal_natCast]
    ac_rfl

/-- The actual two-ramp profiles center the corresponding undeleted prime counts in the
ordinary additive character estimate. The additional term is principal-only. -/
theorem positiveUndeleted_character_windows (H : DirichletLZerosOnLine) {g : Layout} {τ : Table}
    (hτ : TableOK τ) (ht : 1 / 8 < g.cutoff) (ht' : g.cutoff < 1 / 7) (neg : Bool)
    {w : DSWeight} (hw : ∀ X n, |w X n| ≤ 1)
    (hlip : ∀ X, 16 ≤ X → ∀ n, |w X (n + 1) - w X n| ≤ 524288 / x X)
    (hs : ∀ X, 16 ≤ X → ∀ n, w X n ≠ 0 → X / 8 < n ∧ n ≤ Y X) :
    ∃ (C : ℝ) (K : ℕ), 0 < C ∧ sr2Eventually fun X => ∀ d h : ℕ, ∀ [NeZero d],
      d ≤ X → 1 ≤ h → h ≤ X → ∀ χ : DirichletCharacter ℂ d,
      ∑ s ∈ range (h + Y X), ‖∑ n ∈ cWin (Y X) h s,
        (((positiveUndeleted neg g τ w X n : ℝ) : ℂ) * χ (n : ZMod d) -
          (if χ = 1 then ((positiveProfile neg g τ w X n : ℝ) : ℂ) else 0))‖ ^ 2 ≤
        C * L X ^ (K + 2) * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (x X ^ g.cutoff) else 0)) := by
  obtain ⟨C, K, hC, hB⟩ := prime_box_window_halfOpen H ht ht'
  let B : ℝ := ((labelSet.card : ℝ) ^ 2 * (10 ^ 5 : ℝ) ^ 2) * C
  have hBpos : 0 < B := by
    let j : FineBox (1 + 1) := fun _ => ⟨0, by norm_num [mesh]⟩
    have hcard : 0 < labelSet.card := card_pos.mpr
      ⟨⟨1, j⟩, (mem_labelSet ⟨1, j⟩).mpr (mem_Icc.mpr ⟨le_rfl, by decide⟩)⟩
    dsimp [B]
    positivity
  refine ⟨(2 + 2 * 524288 ^ 2) * B, K, by positivity, max 256 ⌈Real.exp 1⌉₊, by omega, ?_⟩
  intro X hX d h _ hd hh₁ hh₂ χ
  have hX₂ : 256 ≤ X := (le_max_left ..).trans hX
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hlog : 1 ≤ Real.log (x X) := (Real.le_log_iff_exp_le hx).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans hX)))
  let ν := if χ = 1 then x X / (x X ^ g.cutoff) else 0
  have hν₀ : 0 ≤ ν := by dsimp [ν]; split_ifs <;> positivity
  have hν (m : ℕ) : ν * (m : ℝ) ^ 2 =
      if χ = 1 then x X * (m : ℝ) ^ 2 / (x X ^ g.cutoff) else 0 := by
    dsimp [ν]
    split_ifs <;> ring
  have hwin (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ h) :
      ∑ u ∈ Icc (X / 8) (3 * X), ‖∑ n ∈ Ioc u (u + m), totalDiscrepancy χ neg g τ X n‖ ^ 2 ≤
        B * L X ^ K * (x X * m + ν * (m : ℝ) ^ 2) := by
    rw [hν]
    let G (j : Label) (u : ℕ) := ∑ n ∈ Ioc u (u + m), localDiscrepancy χ g X j n
    have hsum (u : ℕ) (_ : u ∈ Icc (X / 8) (3 * X)) :
        (∑ n ∈ Ioc u (u + m), totalDiscrepancy χ neg g τ X n) =
          ∑ j ∈ labelSet, (labelShare neg g τ j : ℂ) * G j u := by
      unfold totalDiscrepancy
      rw [sum_comm]
      simp only [G, mul_sum]
    have hloc (j : Label) (hj : j ∈ labelSet) :
        ∑ u ∈ Icc (X / 8) (3 * X), ‖G j u‖ ^ 2 ≤
          C * L X ^ K * (x X * m + (if χ = 1 then x X * (m : ℝ) ^ 2 / (x X ^ g.cutoff) else 0)) := by
      obtain ⟨hk, hk'⟩ := mem_Icc.mp ((mem_labelSet j).mp hj)
      have hlist : (continuousBox g X j.2).length = j.1 + 1 := by simp [continuousBox, physicalBox, clippedBox]
      refine le_trans (le_of_eq (sum_congr rfl fun u hu => ?_))
        (hB X d m χ _ (by omega) hd hm (hm'.trans hh₂) (by rw [hlist]; omega)
          (by rw [hlist]; omega) (continuousBox_range ht ht' hX₂ hlog j.2))
      dsimp only [G]
      rw [localDiscrepancy_window (by omega) χ _ hj (Nat.le_add_right _ _)
        (by have := (mem_Icc.mp hu).2; omega : u + m ≤ 4 * X)]
      push_cast
      rfl
    refine (Ds3V.window_labels labelSet (labelShare neg g τ) (fun _ hj => labelShare_abs_le hτ neg hj)
      G _ _ hsum hloc).trans_eq ?_
    dsimp only [B]
    ring
  have he : (∑ s ∈ range (h + Y X), ‖∑ n ∈ cWin (Y X) h s,
      (((positiveUndeleted neg g τ w X n : ℝ) : ℂ) * χ (n : ZMod d) -
        (if χ = 1 then ((positiveProfile neg g τ w X n : ℝ) : ℂ) else 0))‖ ^ 2) =
        ∑ s ∈ range (h + Y X), ‖∑ n ∈ cWin (Y X) h s,
          ((Real.log (x X) * w X n : ℝ) : ℂ) * totalDiscrepancy χ neg g τ X n‖ ^ 2 := by
    refine sum_congr rfl fun s _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
    refine sum_congr rfl fun n _ => ?_
    have h := totalDiscrepancy_scaled χ neg g τ w (X := X) (n := n)
    by_cases hχ : χ = 1
    · simpa only [if_pos hχ] using h
    · simpa only [if_neg hχ] using h
  refine he.trans_le ?_
  have hr := ramp_character_window (by omega) hh₁ hh₂ (w X) (totalDiscrepancy χ neg g τ X)
    (hw X) (hlip X (by omega)) (hs X (by omega)) hBpos.le hν₀ hwin
  rwa [hν] at hr

end

end Goldbach.DS5Variance
