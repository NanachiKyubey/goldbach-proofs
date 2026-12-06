import Goldbach.DoubleSieve5Defs
import Goldbach.PowerSavingTypeI
import Goldbach.SieveRangePiecesAuxBasic
import Batteries.Tactic.OpenPrivate

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical

noncomputable section

open SieveRangePieces (one_lt_x)
open private phase_range_norm_le log_phase_range_norm_le from Goldbach.PowerSavingTypeIAuxEstimate

private def longInterval (X : ℕ) (b : TwoSmoothBox) (k : ℕ) : Finset ℕ :=
  (dyad X b.left).filter fun v =>
    (v : ℝ) ∈ b.vCut ∧ ((k * v : ℕ) : ℝ) ∈ b.productCut ∧ k * v ≤ Y X

private def multiplierPairs (X : ℕ) (b : TwoSmoothBox) (k : ℕ) : Finset (ℕ × ℕ) :=
  ((dyad X b.short) ×ˢ (dyad X b.right)).filter fun p =>
    (p.1 : ℝ) ∈ b.nCut ∧ (p.2 : ℝ) ∈ b.wCut ∧ p.1 * p.2 = k

def longMultiplier (X : ℕ) (b : TwoSmoothBox) (k : ℕ) (α : ℝ) : ℂ :=
  if k ∈ Icc 1 (Y X) then
    ∑ p ∈ multiplierPairs X b k, (b.c p.1 * smooth b.rightLog p.2) *
      ∑ v ∈ longInterval X b k, smooth b.leftLog v * e ((v : ℝ) * ((k : ℝ) * α))
  else 0

theorem longMultiplier_outside {X k : ℕ} {b : TwoSmoothBox} {α : ℝ}
    (hk : k ∉ Icc 1 (Y X)) : longMultiplier X b k α = 0 :=
  if_neg hk

private theorem longInterval_empty {X k : ℕ} {b : TwoSmoothBox} (hk : Y X < k) :
    longInterval X b k = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hdy, _, _, hprod⟩ := Finset.mem_filter.mp hv
  have hv0 : 0 < v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdy).1).1
  exact (hk.not_ge ((Nat.le_mul_of_pos_right k hv0).trans hprod))

/-- Keeping each factorization gives the exact multiplier expansion of the box. -/
theorem boxSum_eq_sum_longMultiplier (X : ℕ) (b : TwoSmoothBox) (α : ℝ) :
    boxSum X b α = ∑ k ∈ Icc 1 (Y X), longMultiplier X b k α := by
  let s := ((dyad X b.short) ×ˢ (dyad X b.right)).filter fun p =>
    (p.1 : ℝ) ∈ b.nCut ∧ (p.2 : ℝ) ∈ b.wCut
  let k (p : ℕ × ℕ) := p.1 * p.2
  let G (p : ℕ × ℕ) :=
    (b.c p.1 * smooth b.rightLog p.2) *
      ∑ v ∈ longInterval X b (k p), smooth b.leftLog v * e ((v : ℝ) * ((k p : ℝ) * α))
  have hk₁ {p : ℕ × ℕ} (hp : p ∈ s) : 1 ≤ k p := by
    obtain ⟨hn, hw⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact Nat.mul_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).1
  have heq : boxSum X b α = ∑ p ∈ s, G p := by
    unfold boxSum boxSumWith s
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [G, k, longInterval, Finset.sum_filter, Finset.mul_sum]
    by_cases h : (n : ℝ) ∈ b.nCut ∧ (w : ℝ) ∈ b.wCut
    · simp only [h, if_true, true_and, and_true]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hp : n * v * w = n * w * v := by ac_rfl
      rw [hp]
      split_ifs
      · push_cast
        ring_nf
      · simp
    · have hs (v : ℕ) :
          ¬ ((n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
            ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X ∧ True) :=
        fun h' => h ⟨h'.1, h'.2.2.1⟩
      rw [if_neg h]
      exact Finset.sum_eq_zero fun v _ => if_neg (hs v)
  let s' := s.filter fun p => k p ≤ Y X
  have hmaps : ∀ p ∈ s', k p ∈ Icc 1 (Y X) := fun p hp =>
    Finset.mem_Icc.mpr ⟨hk₁ (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hfilter (j : ℕ) (hj : j ∈ Icc 1 (Y X)) :
      s'.filter (fun p => k p = j) = multiplierPairs X b j := by
    ext p
    simp only [s', s, multiplierPairs, Finset.mem_filter, k]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, _⟩, h₃⟩
      exact ⟨h₁, h₂.1, h₂.2, h₃⟩
    · rintro ⟨h₁, hn, hw, h₃⟩
      exact ⟨⟨⟨h₁, hn, hw⟩, h₃ ▸ (Finset.mem_Icc.mp hj).2⟩, h₃⟩
  rw [heq]
  calc
    _ = ∑ p ∈ s', G p := by
      symm
      apply Finset.sum_subset (filter_subset _ _)
      intro p hp hnot
      have hk : Y X < k p := lt_of_not_ge fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
      simp [G, longInterval_empty (b := b) hk]
    _ = ∑ j ∈ Icc 1 (Y X), ∑ p ∈ s'.filter (fun p => k p = j), G p :=
      (Finset.sum_fiberwise_of_maps_to hmaps G).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hfilter j hj, longMultiplier, if_pos hj]
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp only [G, k]
      rw [(Finset.mem_filter.mp hp).2.2.2]

private theorem multiplierPairs_card {X k : ℕ} {b : TwoSmoothBox} (hk : 1 ≤ k) :
    (multiplierPairs X b k).card ≤ k.divisors.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact Nat.mem_divisors.mpr
      ⟨⟨p.2, (Finset.mem_filter.mp hp).2.2.2.symm⟩, by omega⟩
  · intro p hp z hz he
    have hn : 0 < p.1 :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1).1
    apply Prod.ext he
    apply Nat.eq_of_mul_eq_mul_left hn
    rw [(Finset.mem_filter.mp hp).2.2.2, he, (Finset.mem_filter.mp hz).2.2.2]

private theorem longInterval_Ico {X k : ℕ} {b : TwoSmoothBox} {K : ℝ}
    (hb : FixedBox X b K) (hk : 1 ≤ k) (hne : (longInterval X b k).Nonempty) :
    ∃ lo hi : ℕ, longInterval X b k = Ico lo hi ∧ 1 ≤ lo ∧ lo < hi ∧ hi ≤ Y X / k + 1 := by
  let s := longInterval X b k
  let lo := s.min' hne
  let hi := s.max' hne
  have hmem (v : ℕ) :
      v ∈ s ↔
        (1 ≤ v ∧ v ≤ Y X) ∧ (b.left ≤ (v : ℝ) ∧ (v : ℝ) < 2 * b.left) ∧
        (v : ℝ) ∈ b.vCut ∧ ((k * v : ℕ) : ℝ) ∈ b.productCut ∧ k * v ≤ Y X := by
    simp only [s, longInterval, dyad, Finset.mem_filter, Finset.mem_Icc]
    tauto
  have hlo := (hmem lo).mp (Finset.min'_mem s hne)
  have hhi := (hmem hi).mp (Finset.max'_mem s hne)
  refine ⟨lo, hi + 1, ?_, hlo.1.1, by
    have h := Finset.min'_le s hi (Finset.max'_mem s hne)
    change lo ≤ hi at h
    omega, Nat.succ_le_succ
      ((Nat.le_div_iff_mul_le hk).mpr (by simpa only [Nat.mul_comm] using hhi.2.2.2.2))⟩
  ext j
  rw [Finset.mem_Ico]
  constructor
  · intro hj
    have h := Finset.le_max' s j hj
    change j ≤ hi at h
    exact ⟨Finset.min'_le s j hj, by omega⟩
  · rintro ⟨h₁, h₂⟩
    have h₂' : j ≤ hi := by omega
    have ha : (lo : ℝ) ≤ j := Nat.cast_le.mpr h₁
    have hz : (j : ℝ) ≤ hi := Nat.cast_le.mpr h₂'
    obtain ⟨lv, hv, he⟩ := hb.2.2.2.2.2.2.1
    obtain ⟨lp, hp, _, _, hep⟩ := hb.2.2.2.2.2.2.2.2
    rw [he, hep] at hlo hhi
    rw [hmem, he, hep]
    have hmul₁ : ((k * lo : ℕ) : ℝ) ≤ (k * j : ℕ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_left _ h₁)
    have hmul₂ : ((k * j : ℕ) : ℝ) ≤ (k * hi : ℕ) :=
      Nat.cast_le.mpr (Nat.mul_le_mul_left _ h₂')
    exact ⟨⟨hlo.1.1.trans h₁, h₂'.trans hhi.1.2⟩,
      ⟨hlo.2.1.1.trans ha, hz.trans_lt hhi.2.1.2⟩,
      ⟨hlo.2.2.1.1.trans_le ha, hz.trans hhi.2.2.1.2⟩,
      ⟨hlo.2.2.2.1.1.trans_le hmul₁, hmul₂.trans hhi.2.2.2.1.2⟩,
      (Nat.mul_le_mul_left _ h₂').trans hhi.2.2.2.2⟩

private theorem smooth_norm_dyad {X n : ℕ} {D : ℝ} (hX : 3 ≤ X) (hn : n ∈ dyad X D)
    (w : Bool) : ‖smooth w n‖ ≤ L X := by
  have ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn₁
  have hle : (n : ℝ) ≤ 2 * x X := by unfold x; exact_mod_cast hn₂
  cases w
  · simpa [smooth] using SieveRangePieces.one_le_L hX
  · simp only [smooth, if_true, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (Real.log_natCast_nonneg _)]
    exact (Real.log_le_log hp hle).trans (by unfold L; linarith)

private theorem longInterval_bound {X k D : ℕ} {b : TwoSmoothBox} {K : ℝ}
    (hX : 3 ≤ X) (hb : FixedBox X b K) (hD : 1 ≤ D) (hk : D ≤ k) (y : ℝ) :
    ‖∑ v ∈ longInterval X b k, smooth b.leftLog v * e ((v : ℝ) * y)‖ ≤
      2 * L X * geomMajorant (Y X / D) y := by
  by_cases hn : (longInterval X b k).Nonempty
  · obtain ⟨lo, hi, he, hlo, hlh, hhi⟩ := longInterval_Ico hb (hD.trans hk) hn
    let len := hi - lo
    have hlen : len ≤ Y X / D := by
      have h : Y X / k ≤ Y X / D := Nat.div_le_div_left hk hD
      dsimp [len]
      omega
    have hsum : (∑ v ∈ Ico lo hi, smooth b.leftLog v * e ((v : ℝ) * y)) =
        ∑ j ∈ range len, smooth b.leftLog (lo + j : ℕ) * e (((lo + j : ℕ) : ℝ) * y) := by
      have h := sum_Ico_add (fun n : ℕ => smooth b.leftLog n * e ((n : ℝ) * y)) 0 len lo
      simpa [Nat.add_comm, len, Nat.sub_add_cancel hlh.le] using h.symm
    rw [he, hsum]
    cases b.leftLog
    · simp only [smooth, Bool.false_eq_true, if_false, one_mul]
      exact (phase_range_norm_le ps_interval_geom_of lo len (Y X / D) y hlen).trans
        (le_mul_of_one_le_left (TypeI.geomMajorant_nonneg _ _)
          (by linarith only [SieveRangePieces.one_le_L hX]))
    · simp only [smooth, if_true]
      exact log_phase_range_norm_le ps_interval_geom_of y hlo hlen
        (by dsimp [len]; have := Nat.div_le_self (Y X) k; omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty, norm_zero]
    exact mul_nonneg (by linarith only [SieveRangePieces.one_le_L hX])
      (TypeI.geomMajorant_nonneg _ _)

theorem longMultiplier_bound {X k D : ℕ} {b : TwoSmoothBox} {K U T : ℝ}
    (hX : 3 ≤ X) (hb : FixedBox X b K) (hD : 1 ≤ D) (hDk : D ≤ k)
    (hU : 0 ≤ U) (hT : 0 ≤ T) (hcoeff : ∀ n ∈ dyad X b.short, ‖b.c n‖ ≤ U)
    (hdiv : ∀ j ∈ Icc 1 (Y X), (j.divisors.card : ℝ) ≤ T) (α : ℝ) :
    ‖longMultiplier X b k α‖ ≤ 2 * U * T * L X ^ 2 * geomMajorant (Y X / D) ((k : ℝ) * α) := by
  have hL : 0 ≤ L X := zero_le_one.trans (SieveRangePieces.one_le_L hX)
  have hG := TypeI.geomMajorant_nonneg (Y X / D) ((k : ℝ) * α)
  unfold longMultiplier
  split_ifs with hk
  · let M := U * L X * (2 * L X * geomMajorant (Y X / D) ((k : ℝ) * α))
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hcard : ((multiplierPairs X b k).card : ℝ) ≤ T :=
      (Nat.cast_le.mpr (multiplierPairs_card (Finset.mem_Icc.mp hk).1)).trans (hdiv k hk)
    calc
      _ ≤ ∑ _p ∈ multiplierPairs X b k, M := by
        refine norm_sum_le_of_le _ fun p hp => ?_
        have ⟨hn, hw⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        rw [norm_mul, norm_mul]
        exact mul_le_mul
          (mul_le_mul (hcoeff p.1 hn) (smooth_norm_dyad hX hw _) (norm_nonneg _) hU)
          (longInterval_bound hX hb hD hDk _) (norm_nonneg _) (mul_nonneg hU hL)
      _ = ((multiplierPairs X b k).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T * M := mul_le_mul_of_nonneg_right hcard hM
      _ = _ := by unfold M; ring
  · rw [norm_zero]
    positivity

theorem longMultiplier_large_cutoff {X k : ℕ} {b : TwoSmoothBox} {K a r : ℝ}
    (hX : 3 ≤ X) (hb : FixedBox X b K) (hleft : x X ^ ((1 - a) / 2 + r) < b.left)
    (hk : 4 * K * x X ^ ((1 + a) / 2 - r) < (k : ℝ)) (α : ℝ) :
    longMultiplier X b k α = 0 := by
  unfold longMultiplier
  split_ifs
  · apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hn, hw⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    obtain ⟨_, hn'⟩ := (Finset.mem_filter.mp hn).2
    obtain ⟨_, hw'⟩ := (Finset.mem_filter.mp hw).2
    have hp' := (Finset.mem_filter.mp hp).2.2.2
    have hbr : 0 < b.left := zero_lt_one.trans_le hb.2.1
    have hx := zero_lt_one.trans (one_lt_x hX)
    have hside : b.short * b.right * x X ^ ((1 - a) / 2 + r) ≤ K * x X := by
      refine (mul_le_mul_of_nonneg_left hleft.le (by
        have := hb.1
        have := hb.2.2.1
        positivity)).trans ?_
      rw [show b.short * b.right * b.left = b.short * b.left * b.right by ring]
      exact hb.2.2.2.2.1
    have hpow : x X ^ ((1 + a) / 2 - r) * x X ^ ((1 - a) / 2 + r) = x X := by
      rw [← Real.rpow_add hx, show (1 + a) / 2 - r + ((1 - a) / 2 + r) = (1 : ℝ) by ring,
        Real.rpow_one]
    have hreal : (k : ℝ) ≤ 4 * (b.short * b.right) := calc
      _ = (p.1 : ℝ) * (p.2 : ℝ) := by rw [← hp', Nat.cast_mul]
      _ ≤ (2 * b.short) * (2 * b.right) :=
        mul_le_mul hn'.le hw'.le (Nat.cast_nonneg _) (by linarith only [hb.1])
      _ = _ := by ring
    have hbound : b.short * b.right ≤ K * x X ^ ((1 + a) / 2 - r) := by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hx ((1 - a) / 2 + r))
      rw [mul_assoc K, hpow]
      exact hside
    exact False.elim (hk.not_ge (hreal.trans (by nlinarith only [hbound])))
  · rfl

def swapSmoothSides (b : TwoSmoothBox) : TwoSmoothBox :=
  { b with
    left := b.right
    right := b.left
    vCut := b.wCut
    wCut := b.vCut
    leftLog := b.rightLog
    rightLog := b.leftLog }

theorem fixedBox_swapSmoothSides {X : ℕ} {b : TwoSmoothBox} {K : ℝ} (h : FixedBox X b K) :
    FixedBox X (swapSmoothSides b) K := by
  obtain ⟨hn, hv, hw, hl, hu, hnCut, hvCut, hwCut, hpCut⟩ := h
  unfold FixedBox swapSmoothSides
  rw [show b.short * b.right * b.left = b.short * b.left * b.right by ring]
  exact ⟨hn, hw, hv, hl, hu, hnCut, hwCut, hvCut, hpCut⟩

theorem boxSum_swapSmoothSides (X : ℕ) (b : TwoSmoothBox) (α : ℝ) :
    boxSum X (swapSmoothSides b) α = boxSum X b α := by
  simp only [boxSum, boxSumWith, swapSmoothSides]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [show n * w * v = n * v * w by ac_rfl]
  simp only [and_true]
  by_cases h : (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
      ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X
  · rw [if_pos h, if_pos ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩]
    ring
  · rw [if_neg h, if_neg (fun hn => h ⟨hn.1, hn.2.2.1, hn.2.1, hn.2.2.2⟩)]

end

end Goldbach.DoubleSieve5TypeI2Shell
