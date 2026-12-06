import Goldbach.DoubleSieve5TypeI2ShellSmoothingBoxes
import Goldbach.DoubleSieve5TypeI2ShellMobius
import Goldbach.DoubleSieve5Poisson

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical

noncomputable section

private theorem sum_divided_dyad {X d : ℕ} {D : ℝ} (hd : 0 < d) (_hD : 0 < D) (f : ℕ → ℂ) :
    let A := D / (d : ℝ)
    (∑ v ∈ (dyad X D).filter (fun v => d ∣ v), f v) =
      ∑ u ∈ (Icc 1 ⌊3 * A⌋₊).filter (fun u => d * u ∈ dyad X D), f (d * u) := by
  dsimp only
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine Finset.sum_nbij' (fun n => n / d) (d * ·) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hdy, hdiv⟩ := Finset.mem_filter.mp hv
    have hpos : 0 < v := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdy).1).1
    have hEq : d * (v / d) = v := Nat.mul_div_cancel' hdiv
    have hu : (v / d : ℕ) ≤ ⌊3 * (D / (d : ℝ))⌋₊ := by
      apply Nat.le_floor
      rw [← mul_div_assoc, le_div_iff₀ hdR, mul_comm, ← Nat.cast_mul, hEq]
      linarith only [(Finset.mem_filter.mp hdy).2.2, _hD]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hpos hdiv) hd, hu⟩,
      by rwa [hEq]⟩
  · intro u hu
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, dvd_mul_right _ _⟩
  · intro v hv
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hv).2
  · intro u _
    exact Nat.mul_div_cancel_left u hd
  · intro v hv
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hv).2]

private theorem taper_zero_unless {X : ℕ} {b : TwoSmoothBox} {E : BoxEndpoints} {δ v w p : ℝ}
    (hx : 0 < x X) (hδ : 0 < δ) (hleft : 0 < b.left) (hright : 0 < b.right)
    (he : E.Matches b) (hhi : E.productHi ≤ 2 * x X)
    (hbad : ¬ (v ∈ b.vCut ∧ w ∈ b.wCut ∧ p ∈ b.productCut ∧ p ≤ 2 * x X)) :
    boxTaper X b E δ v w p = 0 := by
  rw [he.1, he.2.1, he.2.2] at hbad
  by_cases hv : v ∈ Set.Ioc E.leftLo E.leftHi
  · by_cases hw : w ∈ Set.Ioc E.rightLo E.rightHi
    · have hp : p ∉ Set.Ioc E.productLo E.productHi := fun hp => hbad ⟨hv, hw, hp, hp.2.trans hhi⟩
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hp
      have hz := inwardCut_eq_zero (mul_pos hδ hx) (hp.imp id le_of_lt)
      simp [boxTaper, hz]
    · rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hw
      have hz : inwardCut (δ * b.right) (max b.right E.rightLo) (min (2 * b.right) E.rightHi) w = 0 :=
        inwardCut_eq_zero (mul_pos hδ hright)
        (hw.imp (fun h => h.trans (le_max_right _ _)) (fun h => (min_le_right _ _).trans h.le))
      simp [boxTaper, hz]
  · rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
    have hz : inwardCut (δ * b.left) (max b.left E.leftLo) (min (2 * b.left) E.leftHi) v = 0 :=
      inwardCut_eq_zero (mul_pos hδ hleft)
      (hv.imp (fun h => h.trans (le_max_right _ _)) (fun h => (min_le_right _ _).trans h.le))
    simp [boxTaper, hz]

private theorem taper_zero_off_dyad {X n v w : ℕ} {b : TwoSmoothBox} {E : BoxEndpoints} {δ : ℝ}
    (hx : 0 < x X) (hδ : 0 < δ) (hleft : 0 < b.left) (hright : 0 < b.right)
    (hhi : E.productHi ≤ 2 * x X) (hn : 0 < n) (hv : 0 < v) (hw : 0 < w)
    (hd : v ∉ dyad X b.left ∨ w ∉ dyad X b.right) :
    boxTaper X b E δ v w (n * v * w : ℕ) = 0 := by
  have hc : (Y X : ℝ) = 2 * x X := by simp [x, Y]
  have hpV : v ≤ n * v * w := by
    exact (Nat.le_mul_of_pos_left _ hn).trans (Nat.le_mul_of_pos_right _ hw)
  have hpW : w ≤ n * v * w := Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hv)
  have hp (j : ℕ) (hj : j ≤ n * v * w) (h : Y X < j) :
      inwardCut (δ * x X) E.productLo E.productHi ((n * v * w : ℕ) : ℝ) = 0 := by
    apply inwardCut_eq_zero (mul_pos hδ hx)
    right
    rw [← hc] at hhi
    exact hhi.trans (Nat.cast_le.mpr (h.le.trans hj))
  rcases hd with hv' | hw'
  · by_cases hvY : v ≤ Y X
    · have hh : ¬ (b.left ≤ (v : ℝ) ∧ (v : ℝ) < 2 * b.left) :=
        fun h => hv' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv, hvY⟩, h⟩)
      rw [not_and_or, not_le, not_lt] at hh
      have hz : inwardCut (δ * b.left) (max b.left E.leftLo) (min (2 * b.left) E.leftHi) v = 0 :=
        inwardCut_eq_zero (mul_pos hδ hleft)
        (hh.imp (fun h => h.le.trans (le_max_left _ _)) (fun h => (min_le_left _ _).trans h))
      simp [boxTaper, hz]
    · simp only [boxTaper, hp v hpV (lt_of_not_ge hvY), mul_zero]
  · by_cases hwY : w ≤ Y X
    · have hh : ¬ (b.right ≤ (w : ℝ) ∧ (w : ℝ) < 2 * b.right) :=
        fun h => hw' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw, hwY⟩, h⟩)
      rw [not_and_or, not_le, not_lt] at hh
      have hz : inwardCut (δ * b.right) (max b.right E.rightLo) (min (2 * b.right) E.rightHi) w = 0 :=
        inwardCut_eq_zero (mul_pos hδ hright)
        (hh.imp (fun h => h.le.trans (le_max_left _ _)) (fun h => (min_le_left _ _).trans h))
      simp [boxTaper, hz]
    · simp only [boxTaper, hp w hpW (lt_of_not_ge hwY), mul_zero]

set_option maxHeartbeats 650000 in
/-- On each tuple the normalized amplitude gives the same weighted polynomial
as the two divided integer lattices. -/
theorem weighted_shell_chart_eq {X q : ℕ} [NeZero q] {b : TwoSmoothBox} {E : BoxEndpoints}
    {δ β : ℝ} (hx : 0 < x X) (hδ : 0 < δ) (hleft : 0 < b.left) (hright : 0 < b.right)
    (he : E.Matches b) (hhi : E.productHi ≤ 2 * x X)
    (i : ShellDivisorTuple) (hi : i ∈ shellDivisorTuples q) (a : (ZMod q)ˣ) :
    chart (cutWeightedBox X b (boxTaperFactors X b E δ) (shellMask q i)) β a =
      smoothChart X b i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2 (smoothedAmplitude X b E δ β) a := by
  let d := i.1.1
  let e₁ := i.1.2.1 * i.2.1
  let e₂ := i.1.2.2 * i.2.2
  let A := b.left / (e₁ : ℝ)
  let B := b.right / (e₂ : ℝ)
  let α := (((a : ZMod q).val : ℝ) / q + β)
  have hdv := mem_divisorTriples.mp (shell_masks_dvd hi).1
  have h₁ : 0 < e₁ := Nat.pos_of_dvd_of_pos hdv.2.1 (NeZero.pos q)
  have h₂ : 0 < e₂ := Nat.pos_of_dvd_of_pos hdv.2.2 (NeZero.pos q)
  let I := (dyad X b.short).filter (fun n => d ∣ n ∧ (n / d).Coprime (q / d))
  let V := (Icc 1 ⌊3 * A⌋₊)
  let W := (Icc 1 ⌊3 * B⌋₊)
  let F (n u v : ℕ) :=
    b.c n * smoothedAmplitude X b E δ β n ((u : ℝ) / A) ((v : ℝ) / B) *
      ZMod.stdAddChar ((a : ZMod q) * ((n * i.1.2.1 * i.1.2.2 * i.2.1 * i.2.2 * u * v : ℕ) : ZMod q))
  let G (n v w : ℕ) :=
    if (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
      ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X then
      (boxTaper X b E δ v w (n * v * w : ℕ) : ℂ) *
        (b.c n * smooth b.leftLog v * smooth b.rightLog w * e ((n * v * w : ℕ) * α))
    else 0
  have hsum :
      chart (cutWeightedBox X b (boxTaperFactors X b E δ) (shellMask q i)) β a =
        ∑ n ∈ I, ∑ v ∈ (dyad X b.left).filter (fun v => e₁ ∣ v),
          ∑ w ∈ (dyad X b.right).filter (fun w => e₂ ∣ w), G n v w := by
    unfold chart cutWeightedBox I
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    by_cases hn' : d ∣ n ∧ (n / d).Coprime (q / d)
    · rw [if_pos hn']
      refine Finset.sum_congr rfl fun v hv => ?_
      by_cases hv' : e₁ ∣ v
      · rw [if_pos hv']
        refine Finset.sum_congr rfl fun w hw => ?_
        by_cases hw' : e₂ ∣ w
        · rw [if_pos hw']
          have hm : shellMask q i n v w := ⟨hn'.1, hn'.2, hv', hw'⟩
          simp only [hm, and_true, G, α]
          split_ifs with h
          · rw [boxTaper_eq_product b E δ (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hw).1).2 h.2.2.2.2]
          · rfl
        · have hm : ¬ shellMask q i n v w := fun h => hw' h.2.2.2
          simp [hm, hw']
      · have hm (w : ℕ) : ¬ shellMask q i n v w := fun h => hv' h.2.2.1
        simp [hm, hv']
    · have hm (v w : ℕ) : ¬ shellMask q i n v w := fun h => hn' ⟨h.1, h.2.1⟩
      simp [hm, hn']
  rw [hsum]
  change _ = ∑ n ∈ I, ∑ u ∈ V, ∑ v ∈ W, F n u v
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := Finset.mem_filter.mp hn
  have hn₀ : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn'.1).1).1
  rw [sum_divided_dyad h₁ hleft]
  simp_rw [sum_divided_dyad h₂ hright]
  have h₁R : (0 : ℝ) < e₁ := Nat.cast_pos.mpr h₁
  have h₂R : (0 : ℝ) < e₂ := Nat.cast_pos.mpr h₂
  have ea (u : ℕ) : b.left * ((u : ℝ) / A) = (e₁ * u : ℕ) := by
    unfold A
    push_cast
    field_simp
  have eb (v : ℕ) : b.right * ((v : ℝ) / B) = (e₂ * v : ℕ) := by
    unfold B
    push_cast
    field_simp
  have hscaled {u v : ℕ} (hu : e₁ * u ∈ dyad X b.left) (hv : e₂ * v ∈ dyad X b.right) :
      ((u : ℝ) / A) ∈ Set.Icc (1 / 2 : ℝ) 3 ∧ ((v : ℝ) / B) ∈ Set.Icc (1 / 2 : ℝ) 3 := by
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    rw [← ea] at hu'
    rw [← eb] at hv'
    exact ⟨⟨by nlinarith only [hu'.1, hleft], by nlinarith only [hu'.2, hleft]⟩,
      ⟨by nlinarith only [hv'.1, hright], by nlinarith only [hv'.2, hright]⟩⟩
  have hEq (u v : ℕ) (hu : e₁ * u ∈ dyad X b.left) (hv : e₂ * v ∈ dyad X b.right) :
      G n (e₁ * u) (e₂ * v) = F n u v := by
    let p := n * (e₁ * u) * (e₂ * v)
    have hpn : n * i.1.2.1 * i.1.2.2 * i.2.1 * i.2.2 * u * v = p := by unfold p e₁ e₂; ac_rfl
    have hp : (n : ℝ) * ((e₁ * u : ℕ) : ℝ) * ((e₂ * v : ℕ) : ℝ) = (p : ℝ) := by simp [p]
    have hphase : e ((p : ℝ) * α) = e (β * p) *
        ZMod.stdAddChar ((a : ZMod q) * (p : ZMod q)) := by
      have ha :
          ZMod.stdAddChar ((a : ZMod q) * (p : ZMod q)) = e ((p : ℝ) * ((a : ZMod q).val : ℝ) / q) := by
        rw [← show (((((a : ZMod q).val * p : ℕ) : ℤ) : ZMod q)) = (a : ZMod q) * (p : ZMod q) by
          rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val], DoubleSieve5Poisson.stdAddChar_int]
        push_cast
        congr 1
        ring
      rw [ha, ← Fourier.e_add]
      unfold α
      congr 1
      ring
    by_cases hnC : (n : ℝ) ∈ b.nCut
    · have hnu := hscaled hu hv
      simp only [F, G, smoothedAmplitude, hnC, hn'.1, and_self, if_true, ea, eb, hp, hpn,
        scaledLog_eq hleft hnu.1, scaledLog_eq hright hnu.2]
      split_ifs with hcut
      · have hphase' : e (((n * (e₁ * u) * (e₂ * v) : ℕ) : ℝ) * α) =
            e (β * p) * ZMod.stdAddChar ((a : ZMod q) * (p : ZMod q)) := hphase
        rw [hphase']
        ring
      · have hc : (Y X : ℝ) = 2 * x X := by simp [Y, x]
        have ht := taper_zero_unless hx hδ hleft hright he hhi
          (v := ((e₁ * u : ℕ) : ℝ)) (w := ((e₂ * v : ℕ) : ℝ)) (p := (p : ℝ))
          (fun h => hcut ⟨True.intro, h.1, h.2.1, h.2.2.1, Nat.cast_le.mp (h.2.2.2.trans_eq hc.symm)⟩)
        simp only [ht, Complex.ofReal_zero, zero_mul, mul_zero]
    · simp [F, G, smoothedAmplitude, hnC]
  have hZero (u v : ℕ) (hu : u ∈ V) (hv : v ∈ W)
      (h : e₁ * u ∉ dyad X b.left ∨ e₂ * v ∉ dyad X b.right) : F n u v = 0 := by
    have h₃ : 0 < e₁ * u := Nat.mul_pos h₁ (Finset.mem_Icc.mp hu).1
    have h₄ : 0 < e₂ * v := Nat.mul_pos h₂ (Finset.mem_Icc.mp hv).1
    have hzero := taper_zero_off_dyad hx hδ hleft hright hhi hn₀ h₃ h₄ h
    unfold F smoothedAmplitude
    rw [ea, eb]
    push_cast at hzero
    simp [hzero]
  calc
    _ = ∑ u ∈ V.filter (fun u => e₁ * u ∈ dyad X b.left),
          ∑ v ∈ W.filter (fun v => e₂ * v ∈ dyad X b.right), F n u v := by
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
      exact hEq u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    _ = _ := by
      trans ∑ u ∈ V.filter (fun u => e₁ * u ∈ dyad X b.left), ∑ v ∈ W, F n u v
      · refine Finset.sum_congr rfl fun u hu => Finset.sum_subset (Finset.filter_subset _ _) fun v hv hv' => ?_
        exact hZero u v (Finset.mem_filter.mp hu).1 hv (Or.inr (fun h => hv' (Finset.mem_filter.mpr ⟨hv, h⟩)))
      · refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hu' => Finset.sum_eq_zero fun v hv => ?_
        exact hZero u v hu hv (Or.inl (fun h => hu' (Finset.mem_filter.mpr ⟨hu, h⟩)))

end

end Goldbach.DoubleSieve5TypeI2Shell
