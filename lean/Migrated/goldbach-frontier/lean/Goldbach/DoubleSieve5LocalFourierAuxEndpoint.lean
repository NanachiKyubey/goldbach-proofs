import Goldbach.DoubleSieve5LocalFourierAuxCutoff

/-! Integer-exact interpolation of the product interval in logarithmic coordinates. -/

namespace Goldbach.DoubleSieve5LocalFourier

open Set
open scoped Classical SchwartzMap

noncomputable section

/-- Center the logarithmic transition between the two consecutive integers at an endpoint. -/
def halfInteger (u : ℝ) : ℝ := ((⌊u⌋ : ℤ) : ℝ) + 1 / 2

/-- The smoothing radius is smaller than the logarithmic width of half an integer. -/
def productLogRadius (X : ℝ) : ℝ := 1 / (100 * X)

theorem productLogRadius_pos {X : ℝ} (hX : 0 < X) : 0 < productLogRadius X := by
  unfold productLogRadius
  positivity

def productLogCutoff (X l r : ℝ) (hX : 0 < X) : 𝓢(ℝ, ℂ) :=
  logIntervalCutoff (productLogRadius X) (Real.log (halfInteger l / X)) (Real.log (halfInteger r / X))
    (productLogRadius_pos hX)

private theorem floor_endpoint {X u : ℝ} (hX : 32 ≤ X) (hu₁ : X / 8 ≤ u) (hu₂ : u ≤ 2 * X) :
    X / 16 ≤ (⌊u⌋ : ℤ) ∧ ((⌊u⌋ : ℤ) : ℝ) + 1 ≤ 3 * X := by
  have hlo := Int.lt_floor_add_one u
  have hhi := Int.floor_le u
  constructor <;> linarith

private theorem log_gap {X a b : ℝ} (hX : 0 < X) (ha : 0 < a) (hab : 1 / 2 ≤ b - a)
    (hb : b ≤ 3 * X) :
    productLogRadius X ≤ Real.log (b / X) - Real.log (a / X) := by
  have hb' : 0 < b := by linarith
  calc
    _ ≤ (1 / 2) / b := by
      unfold productLogRadius
      exact (div_le_div_iff₀ (by positivity) hb').mpr (by linarith)
    _ ≤ (b - a) / b := div_le_div_of_nonneg_right hab hb'.le
    _ = 1 - a / b := by field_simp
    _ ≤ -Real.log (a / b) := by linarith [Real.log_le_sub_one_of_pos (div_pos ha hb')]
    _ = _ := by rw [Real.log_div ha.ne' hb'.ne', Real.log_div hb'.ne' hX.ne', Real.log_div ha.ne' hX.ne']; ring

private theorem log_threshold {X u y : ℝ} (hX : 32 ≤ X) (hu₁ : X / 8 ≤ u) (hu₂ : u ≤ 2 * X)
    (hy : 0 < y) :
    (y ≤ (⌊u⌋ : ℤ) → Real.log (y / X) ≤ Real.log (halfInteger u / X) - productLogRadius X) ∧
    (((⌊u⌋ : ℤ) : ℝ) + 1 ≤ y → Real.log (halfInteger u / X) + productLogRadius X ≤ Real.log (y / X)) := by
  have hX' : 0 < X := by linarith
  obtain ⟨hlo, hhi⟩ := floor_endpoint hX hu₁ hu₂
  have hfloor : 0 < ((⌊u⌋ : ℤ) : ℝ) := by linarith
  have hhalf : 0 < halfInteger u := by unfold halfInteger; linarith
  constructor
  · intro hyu
    have hg := log_gap hX' hfloor (b := halfInteger u)
      (by unfold halfInteger; linarith) (by unfold halfInteger; linarith)
    have hlog := Real.log_le_log (div_pos hy hX') (div_le_div_of_nonneg_right hyu hX'.le)
    linarith
  · intro huy
    have hg := log_gap hX' hhalf (b := ((⌊u⌋ : ℤ) : ℝ) + 1)
      (by unfold halfInteger; linarith) hhi
    have hlog := Real.log_le_log (div_pos (by linarith : 0 < ((⌊u⌋ : ℤ) : ℝ) + 1) hX')
      (div_le_div_of_nonneg_right huy hX'.le)
    linarith

theorem productLogCutoff_length {X l r : ℝ} (hX : 32 ≤ X) (hl : X / 8 ≤ l) (hr : r ≤ 2 * X)
    (hlr : l ≤ r) :
    Real.log (halfInteger l / X) ≤ Real.log (halfInteger r / X) ∧
      Real.log (halfInteger r / X) - Real.log (halfInteger l / X) ≤ 48 := by
  have hXp : 0 < X := by linarith
  obtain ⟨hlo, _⟩ := floor_endpoint hX hl (hlr.trans hr)
  obtain ⟨_, hhi⟩ := floor_endpoint hX (hl.trans hlr) hr
  have hlp : 0 < halfInteger l := by unfold halfInteger; linarith
  have hhalf : halfInteger l ≤ halfInteger r := by
    unfold halfInteger
    have h : (⌊l⌋ : ℤ) ≤ ⌊r⌋ := Int.floor_mono hlr
    exact add_le_add (by exact_mod_cast h) le_rfl
  have hrp : 0 < halfInteger r := hlp.trans_le hhalf
  refine ⟨Real.log_le_log (div_pos hlp hXp) (div_le_div_of_nonneg_right hhalf hXp.le), ?_⟩
  have hRatio : halfInteger r / halfInteger l ≤ 48 := (div_le_iff₀ hlp).mpr (by
    unfold halfInteger
    linarith)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hrp hlp)
  rw [Real.log_div hrp.ne' hlp.ne'] at hlog
  rw [Real.log_div hrp.ne' hXp.ne', Real.log_div hlp.ne' hXp.ne']
  linarith

private theorem productLogCutoff_eq_indicator {X l r y : ℝ} (hX : 32 ≤ X) (hXp : 0 < X)
    (hl : X / 8 ≤ l) (hr : r ≤ 2 * X) (hlr : l ≤ r) (hy : 0 < y)
    (hyl : y ≤ (⌊l⌋ : ℤ) ∨ ((⌊l⌋ : ℤ) : ℝ) + 1 ≤ y)
    (hyr : y ≤ (⌊r⌋ : ℤ) ∨ ((⌊r⌋ : ℤ) : ℝ) + 1 ≤ y) :
    productLogCutoff X l r hXp (Real.log (y / X)) = if y ∈ Ioc l r then 1 else 0 := by
  have hl' := log_threshold hX hl (hlr.trans hr) hy
  have hr' := log_threshold hX (hl.trans hlr) hr hy
  have hσ := productLogRadius_pos hXp
  rcases hyl with hyl | hyl
  · rw [if_neg (fun h => (not_lt_of_ge (hyl.trans (Int.floor_le l))) (mem_Ioc.mp h).1)]
    exact logIntervalCutoff_eq_zero hσ (Or.inl (hl'.1 hyl))
  · rcases hyr with hyr | hyr
    · rw [if_pos (show y ∈ Ioc l r from
          ⟨(Int.lt_floor_add_one l).trans_le hyl, hyr.trans (Int.floor_le r)⟩)]
      exact logIntervalCutoff_eq_one hσ (hl'.2 hyl) (hr'.1 hyr)
    · rw [if_neg (fun h => (not_le_of_gt ((Int.lt_floor_add_one r).trans_le hyr)) (mem_Ioc.mp h).2)]
      exact logIntervalCutoff_eq_zero hσ (Or.inr (hr'.2 hyr))

/-- The interpolation agrees exactly with the physical product cutoff at every positive integer. -/
theorem productLogCutoff_at_nat {X l r : ℝ} (hX : 32 ≤ X) (hXp : 0 < X)
    (hl : X / 8 ≤ l) (hr : r ≤ 2 * X) (hlr : l ≤ r) {n : ℕ} (hn : 0 < n) :
    productLogCutoff X l r hXp (Real.log ((n : ℝ) / X)) =
      if (n : ℝ) ∈ Ioc l r then 1 else 0 := by
  have h (u : ℝ) : (n : ℝ) ≤ (⌊u⌋ : ℤ) ∨ ((⌊u⌋ : ℤ) : ℝ) + 1 ≤ (n : ℝ) := by
    rcases le_or_gt (n : ℤ) ⌊u⌋ with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast (Int.add_one_le_iff.mpr h))
  exact productLogCutoff_eq_indicator hX hXp hl hr hlr (by exact_mod_cast hn) (h l) (h r)

/-- Every difference between the two cutoff conventions is on a unit-width strip at an endpoint. -/
theorem productLogCutoff_off_strips {X l r y : ℝ} (hX : 32 ≤ X) (hXp : 0 < X)
    (hl : X / 8 ≤ l) (hr : r ≤ 2 * X) (hlr : l ≤ r) (hy : 0 < y)
    (hyl : y ∉ Icc (l - 1) (l + 1)) (hyr : y ∉ Icc (r - 1) (r + 1)) :
    productLogCutoff X l r hXp (Real.log (y / X)) = if y ∈ Ioc l r then 1 else 0 := by
  have aux {u : ℝ} (h : y ∉ Icc (u - 1) (u + 1)) :
      y ≤ (⌊u⌋ : ℤ) ∨ ((⌊u⌋ : ℤ) : ℝ) + 1 ≤ y := by
    by_cases h' : y < u - 1
    · exact Or.inl (by linarith [Int.lt_floor_add_one u])
    · have h'' : u + 1 < y := lt_of_not_ge (fun hy' => h ⟨le_of_not_gt h', hy'⟩)
      exact Or.inr (by linarith [Int.floor_le u])
  exact productLogCutoff_eq_indicator hX hXp hl hr hlr hy (aux hyl) (aux hyr)

end

end Goldbach.DoubleSieve5LocalFourier
