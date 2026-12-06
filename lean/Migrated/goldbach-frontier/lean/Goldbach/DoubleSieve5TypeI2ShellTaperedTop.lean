import Goldbach.DoubleSieve5TypeI2ShellTapered
import Goldbach.DoubleSieve5TypeI2ShellSmoothingDerivative
import Goldbach.DoubleSieve5TypeI2ShellChartFunctions

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset Set MeasureTheory Function DS5Plan
open scoped Classical ContDiff

noncomputable section

def taperedTopUnit (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ)
    (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (β : ℝ) : ℂ :=
  if x X ^ (1 / 2 - r) < (q : ℝ) then
    retainedPoissonChart X b r (fun _ => smoothedAmplitude X b E δ β) a
  else 0

def taperedTop (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ) :
    ℕ → ℕ → ℝ → ℂ :=
  onNumerator (taperedTopUnit X b E δ r)

private theorem continuous_smoothedAmplitude_beta (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ : ℝ)
    (n : ℕ) (u v : ℝ) : Continuous (fun β => smoothedAmplitude X b E δ β n u v) := by
  unfold smoothedAmplitude
  split_ifs
  · unfold e
    fun_prop
  · exact continuous_const

theorem continuous_taperedTopUnit (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ)
    (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) : Continuous (taperedTopUnit X b E δ r q a) := by
  have hf (i : ShellDivisorTuple) (v : (ZMod q)ˣ) :
      Continuous (fun β => smoothChart X b i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2 (smoothedAmplitude X b E δ β) v) := by
    unfold smoothChart
    exact continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun w _ =>
      (continuous_const.mul (continuous_smoothedAmplitude_beta X b E δ n _ _)).mul continuous_const
  have hg (i : ShellDivisorTuple) :
      Continuous (fun β => project
        (smoothChart X b i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2 (smoothedAmplitude X b E δ β)) a) := by
    unfold project
    exact (hf i a).sub ((continuous_finsetSum _ fun v _ => hf i v).div_const _)
  by_cases hq : x X ^ (1 / 2 - r) < (q : ℝ)
  · unfold taperedTopUnit
    simp only [if_pos hq, retainedPoissonChart]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hg i)
  · unfold taperedTopUnit
    simp only [if_neg hq]
    exact continuous_const

theorem continuous_taperedTop (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ r : ℝ)
    (q a : ℕ) : Continuous (taperedTop X b E δ r q a) :=
  continuous_onNumerator _ (continuous_taperedTopUnit X b E δ r) q a

private theorem retained_offset_scale {X q : ℕ} {β r : ℝ} (hx : 0 < x X)
    (hq : x X ^ (1 / 2 - r) < (q : ℝ)) (hβ : β ∈ wideOffset X q) :
    x X * |β| ≤ 2 * x X ^ r := by
  have hq₀ := (Real.rpow_pos_of_pos hx (1 / 2 - r)).trans hq
  have hb := abs_le.mpr hβ
  calc
    _ ≤ x X * deltaQ X q := mul_le_mul_of_nonneg_left hb hx.le
    _ = 2 * Real.sqrt (x X) / (q : ℝ) := by
      have hS := Real.sqrt_pos.mpr hx
      unfold deltaQ
      field_simp
      nlinarith only [Real.sq_sqrt hx.le]
    _ ≤ 2 * Real.sqrt (x X) / x X ^ (1 / 2 - r) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _) hq.le
    _ = _ := by
      rw [Real.sqrt_eq_rpow, mul_div_assoc, ← Real.rpow_sub hx]
      congr 2
      ring

/-- The actual tapered Poisson terms have the retained spectrum energy
bound after applying Cauchy–Schwarz to the disjoint chart restrictions. -/
theorem tapered_top_energy {r K ε level : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hr : 0 < r) (hr' : r < 1 / 400) (hK : 1 ≤ K) (hε : 0 < ε) (hl : 0 < level)
    (hf : HasMaskedTwists family) :
    sr2Eventually fun X =>
      ∀ (A : Finset ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (ρ : ℝ)
        (arc : ℝ → ArcData) (U : wideCentres X → Set ℝ),
        0 < m A → b ∈ family X → FixedBox X b K → RetainedSides X b r →
        (∀ i, MeasurableSet (U i)) → Pairwise (Disjoint on U) →
        (⋃ i, U i) = DS5Plan.spectrum X A level (x X ^ ρ) arc →
        (∀ i, U i ⊆ wideCell X (x X ^ ρ) i.val) →
        (∑ i : wideCentres X, ∫ α in U i,
          ‖taperedTop X b E (x X ^ (-10 * r)) r i.val.1 i.val.2.1 (α - centre i.val)‖ ^ 2) ≤
        x X ^ ε * (x X ^ (1 + 90 * r) / Real.sqrt (m A) *
          (1 + b.short ^ 2 / x X ^ (1 / 4 : ℝ))) := by
  obtain ⟨Derv, hDerv⟩ := smoothedAmplitude_derivatives K r hK hr
  obtain ⟨C, hC, X₁, _, h₁⟩ := retained_poisson_fourth Derv hr hr' hK hε hf
  obtain ⟨X₂, _, hlog⟩ := ps_log_budget_of (Real.sqrt (12 * C) / level) (ε / 2) 5 (by positivity)
  refine ⟨max 3 (max X₁ X₂), by omega, ?_⟩
  intro X hX A b E ρ arc U hm hb hf' hs hU hdis hUnion hc
  have hX₃ : 3 ≤ X := by omega
  have hx := zero_lt_one.trans (SieveRangePieces.one_lt_x hX₃)
  let δ := x X ^ (-10 * r)
  let T := taperedTop X b E δ r
  let L₀ := C * x X ^ (2 + 180 * r + ε) * (1 + b.short ^ 4 / Real.sqrt (x X))
  have hδ : 0 < δ := Real.rpow_pos_of_pos hx _
  have hl₀ := zero_lt_one.trans_le hf'.2.1
  have hr₀ := zero_lt_one.trans_le hf'.2.2.1
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  have hT : ∀ q a, Continuous (T q a) := continuous_taperedTop X b E δ r
  have hFourth (q : ℕ) (hq : q ∈ Finset.Icc 1 (Q X)) (β : ℝ) (hβ : β ∈ wideOffset X q) :
      (∑ a ∈ reducedNumerators q, ‖T q a β‖ ^ 4) ≤ q * L₀ := by
    let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
    unfold T taperedTop
    rw [sum_onNumerator (taperedTopUnit X b E δ r) q β (fun z => ‖z‖ ^ (4 : ℕ))]
    by_cases hh : x X ^ (1 / 2 - r) < (q : ℝ)
    · simp only [taperedTopUnit, if_pos hh]
      have ht := h₁ X (by omega) b q (fun _ => smoothedAmplitude X b E δ β) hb hf' hs hh
        (Finset.mem_Icc.mp hq).2
        (fun i _ n => smoothedAmplitude_contDiff X b E δ β n)
        (fun i _ n u v huv => smoothedAmplitude_support hδ hl₀ hr₀ n u v huv)
        (fun i _ n j z => hDerv X b E β hX₃ hf' hs (retained_offset_scale hx hh hβ) n j z)
      exact ht.trans_eq (by unfold L₀; ring)
    · simp only [taperedTopUnit, if_neg hh, norm_zero, zero_pow (by decide : (4 : ℕ) ≠ 0), Finset.sum_const_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hL₀
  have ht := assigned_full_unit_fourth_le (M := L₀) (show 1 ≤ X by omega) hL₀ hc hT hFourth
  have hSq := assigned_retained_cauchy (r := r) (ε := ε) (C := 12 * C) (Y₀ := b.short)
    (T := fun i α => T i.val.1 i.val.2.1 (α - centre i.val))
    hX₃ hm hl (show 0 ≤ 12 * C by positivity) hU hdis hUnion
    (fun i => (hT _ _).comp (continuous_id.sub continuous_const))
    (ht.trans_eq (by unfold L₀; ring))
  have hh : Real.sqrt (12 * C) / (level * srEta X) ≤ x X ^ (ε / 2) := calc
    _ = (Real.sqrt (12 * C) / level) * L X ^ 5 := by
      have hL := SieveRangePieces.one_le_L hX₃
      unfold srEta
      field_simp
    _ ≤ _ := by
      simpa only [abs_of_nonneg (show 0 ≤ Real.sqrt (12 * C) / level by positivity)] using hlog X (by omega)
  refine hSq.trans ?_
  calc
    _ ≤ x X ^ (ε / 2) * x X ^ (1 + 90 * r + ε / 2) /
        Real.sqrt (m A) * (1 + b.short ^ 2 / x X ^ (1 / 4 : ℝ)) := by
      gcongr
    _ = _ := by
      have hp : x X ^ (ε / 2) * x X ^ (1 + 90 * r + ε / 2) =
          x X ^ ε * x X ^ (1 + 90 * r) := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]
        congr 1
        ring
      rw [hp]
      ring

end

end Goldbach.DoubleSieve5TypeI2Shell
