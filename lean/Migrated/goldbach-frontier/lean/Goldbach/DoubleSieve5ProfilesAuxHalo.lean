import Goldbach.DoubleSieve5ProfilesAuxStrips
import Goldbach.DoubleSieve5ProfilesAuxRegular

/-! Comparing the limiting masses of the actual positive box weights with the certificate. -/

namespace Goldbach.DS5Profile

open Finset MeasureTheory DS5Plan
open scoped Classical

attribute [local irreducible] mesh

noncomputable section

private theorem integrable_on_cube {k : ℕ} {f : (Fin k → ℝ) → ℝ} {C : ℝ}
    (hm : Measurable f) (hs : ∀ y ∉ unitCube k, f y = 0) (hb : ∀ y, |f y| ≤ C) : Integrable f := by
  have he : f = (unitCube k).indicator f := by
    funext y
    by_cases hy : y ∈ unitCube k
    · simp [hy]
    · simp [hy, hs y hy]
  rw [he, integrable_indicator_iff (unitCube_measurable k)]
  exact Measure.integrableOn_of_bounded (by rw [volume_unitCube]; simp) hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using hb y))

private def reciprocal {k : ℕ} (y : Fin k → ℝ) : ℝ := 1 / ∏ i, closeAt 1 y i

private theorem reciprocal_measurable (k : ℕ) : Measurable (reciprocal (k := k)) :=
  measurable_const.div (Finset.measurable_prod univ fun i _ => closeAt_measurable 1 i)

private theorem reciprocal_bounds {k : ℕ} {g : Layout} (ht : 1 / 9 ≤ g.cutoff)
    {y : Fin k → ℝ} (hy : y ∈ simplexDomain g k) : 0 ≤ reciprocal y ∧ reciprocal y ≤ 9 ^ (k + 1) := by
  have hpoint (i : Fin (k + 1)) : (1 / 9 : ℝ) ≤ closeAt 1 y i := ht.trans (hy i)
  unfold reciprocal
  rw [one_div, ← prod_inv_distrib]
  refine ⟨prod_nonneg (fun i _ => inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1 / 9).trans (hpoint i))), ?_⟩
  calc _ ≤ ∏ _i : Fin (k + 1), (9 : ℝ) := prod_le_prod
        (fun i _ => inv_nonneg.mpr ((by norm_num : (0 : ℝ) ≤ 1 / 9).trans (hpoint i)))
        (fun i _ => by simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 9) (hpoint i))
    _ = _ := by simp

private def scoreDensity {k : ℕ} (neg : Bool) (g : Layout) (τ : Table) : (Fin k → ℝ) → ℝ :=
  (simplexDomain g k).indicator fun y => positiveScore neg g τ (closeAt 1 y) * reciprocal y

private theorem scoreDensity_nonneg {k : ℕ} {neg : Bool} {g : Layout} {τ : Table}
    (ht : 1 / 9 ≤ g.cutoff) (y : Fin k → ℝ) : 0 ≤ scoreDensity neg g τ y := by
  unfold scoreDensity
  by_cases hy : y ∈ simplexDomain g k
  · rw [Set.indicator_of_mem hy]
    exact mul_nonneg (le_max_left ..) (reciprocal_bounds ht hy).1
  · rw [Set.indicator_of_notMem hy]

private theorem scoreDensity_integrable {k : ℕ} {g : Layout} {τ : Table} (hτ : TableOK τ) (hk : k + 1 ≤ 7)
    (ht : 1 / 9 ≤ g.cutoff) (neg : Bool) : Integrable (scoreDensity (k := k) neg g τ) := by
  refine integrable_on_cube (C := 10 ^ 5 * 9 ^ (k + 1)) ?_ ?_ ?_
  · unfold scoreDensity
    apply Measurable.indicator _ (simplexDomain_measurable ..)
    have h : Measurable (fun y : Fin k → ℝ => score g τ (closeAt 1 y)) :=
      (score_measurable g τ).comp (measurable_pi_iff.mpr (closeAt_measurable 1))
    apply Measurable.mul _ (reciprocal_measurable k)
    cases neg
    · exact measurable_const.max h
    · exact measurable_const.max h.neg
  · intro y hy
    rw [scoreDensity, Set.indicator_of_notMem (fun h => hy (simplexDomain_subset_cube (by linarith) k h))]
  · intro y
    rw [abs_of_nonneg (scoreDensity_nonneg ht y)]
    unfold scoreDensity
    by_cases hy : y ∈ simplexDomain g k
    · rw [Set.indicator_of_mem hy]
      have h := score_abs_le_surcharge hk g hτ (closeAt 1 y)
      have h' : positiveScore neg g τ (closeAt 1 y) ≤ 10 ^ 5 := by
        unfold positiveScore
        refine max_le (by norm_num) ?_
        split_ifs <;> exact (by first | exact (neg_le_abs _).trans h | exact (le_abs_self _).trans h)
      exact mul_le_mul h' (reciprocal_bounds ht hy).2 (reciprocal_bounds ht hy).1 (by positivity)
    · rw [Set.indicator_of_notMem hy]
      positivity

private def stripDensity {k : ℕ} (g : Layout) (S : Finset (Fin (k + 1))) (b w : ℝ) : (Fin k → ℝ) → ℝ :=
  (simplexStrip g S b w).indicator reciprocal

private theorem stripDensity_nonneg {k : ℕ} {g : Layout} (ht : 1 / 9 ≤ g.cutoff)
    (S : Finset (Fin (k + 1))) (b w : ℝ) (y : Fin k → ℝ) : 0 ≤ stripDensity g S b w y := by
  unfold stripDensity
  by_cases hy : y ∈ simplexStrip g S b w
  · rw [Set.indicator_of_mem hy]
    exact (reciprocal_bounds ht hy.1).1
  · rw [Set.indicator_of_notMem hy]

private theorem stripDensity_integrable {k : ℕ} {g : Layout} (ht : 1 / 9 ≤ g.cutoff)
    (S : Finset (Fin (k + 1))) (b w : ℝ) : Integrable (stripDensity g S b w) := by
  refine integrable_on_cube (C := 9 ^ (k + 1))
    ((reciprocal_measurable k).indicator (simplexStrip_measurable g S b w)) ?_ ?_
  · intro y hy
    exact Set.indicator_of_notMem (fun h : y ∈ simplexStrip g S b w =>
      hy (simplexDomain_subset_cube (by linarith) k h.1)) _
  · intro y
    rw [abs_of_nonneg (stripDensity_nonneg ht S b w y)]
    unfold stripDensity
    by_cases hy : y ∈ simplexStrip g S b w
    · rw [Set.indicator_of_mem hy]
      exact (reciprocal_bounds ht hy.1).2
    · rw [Set.indicator_of_notMem hy]
      positivity

private theorem stripDensity_integral_le {k : ℕ} {g : Layout} (ht : 1 / 9 ≤ g.cutoff)
    {S : Finset (Fin (k + 1))} (hS : S ∈ properGroups) (b w : ℝ) (hw : 0 ≤ w) :
    (∫ y : Fin k → ℝ, stripDensity g S b w y) ≤ 9 ^ (k + 1) * (2 * w) := by
  let A := simplexStrip g S b w
  have hm := simplexStrip_measurable g S b w
  have hvol := volume_simplexStrip_le (g := g) (by linarith) hS b w
  have hfinite : volume A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hb : ∀ y, stripDensity g S b w y ≤ A.indicator (fun _ => (9 : ℝ) ^ (k + 1)) y := by
    intro y
    unfold stripDensity
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      exact (reciprocal_bounds ht hy.1).2
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  have hh := integral_mono (stripDensity_integrable ht S b w)
    ((integrable_indicator_iff hm).mpr (integrableOn_const hfinite)) hb
  refine hh.trans ?_
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (volume A).toReal ≤ _
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq (ENNReal.toReal_ofReal (by positivity))

private def boxAt {k : ℕ} (t : ℝ) (j : FineBox (k + 1)) (i : Fin (k + 1)) : ℝ × ℝ :=
  (max (cellLo (j i).val) t, max (cellHi (j i).val) t)

private theorem boxAt_range {k : ℕ} (t : ℝ) (j : FineBox (k + 1)) (i : Fin (k + 1)) :
    t ≤ (boxAt t j i).1 ∧ (boxAt t j i).1 ≤ (boxAt t j i).2 ∧ (boxAt t j i).2 ≤ max 2 t := by
  have hmesh : (0 : ℝ) < mesh := Nat.cast_pos.mpr (by norm_num [mesh])
  have hlo : cellLo (j i).val ≤ cellHi (j i).val := by
    unfold cellLo cellHi
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hmesh.le
  have hhi : cellHi (j i).val ≤ 2 := by
    unfold cellHi
    exact (div_le_iff₀ hmesh).mpr (by exact_mod_cast Nat.succ_le_of_lt (j i).isLt)
  exact ⟨le_max_right .., max_le_max_right _ hlo, max_le_max_right _ hhi⟩

private def inCell {k : ℕ} (g : Layout) (y : Fin k → ℝ) (j : FineBox (k + 1)) : Prop :=
  ∀ i, closeAt 1 y i ∈ Set.Ioc (boxAt g.cutoff j i).1 (boxAt g.cutoff j i).2

private theorem inCell_bounds {k : ℕ} {g : Layout} {y : Fin k → ℝ} {j : FineBox (k + 1)}
    (hj : inCell g y j) (i : Fin (k + 1)) :
    g.cutoff ≤ closeAt 1 y i ∧ closeAt 1 y i ∈ Set.Ioc (cellLo (j i).val) (cellHi (j i).val) := by
  obtain ⟨hlo, hhi⟩ := hj i
  change max _ _ < _ at hlo
  change _ ≤ max _ _ at hhi
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hlo
  exact ⟨h₂.le, ⟨h₁, (le_max_iff.mp hhi).resolve_right h₂.not_ge⟩⟩

private theorem inCell_unique {k : ℕ} {g : Layout} {y : Fin k → ℝ} {j j' : FineBox (k + 1)}
    (hj : inCell g y j) (hj' : inCell g y j') : j = j' := by
  funext i
  apply Fin.ext
  have hlo (a b : ℕ) (h : a < b) : cellHi a ≤ cellLo b := by
    unfold cellHi cellLo
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt h)) (Nat.cast_nonneg _)
  obtain ⟨_, ha₁, ha₂⟩ := inCell_bounds hj i
  obtain ⟨_, hb₁, hb₂⟩ := inCell_bounds hj' i
  rcases lt_trichotomy (j i).val (j' i).val with h | h | h
  · exact (not_lt_of_ge (ha₂.trans (hlo _ _ h)) hb₁).elim
  · exact h
  · exact (not_lt_of_ge (hb₂.trans (hlo _ _ h)) ha₁).elim

private theorem boxKernel_eq_of_cell {k : ℕ} (g : Layout) (y : Fin k → ℝ) (j : FineBox (k + 1)) :
    boxKernel (boxAt g.cutoff j) 1 y = if inCell g y j then reciprocal y else 0 := by
  by_cases h : inCell g y j
  · rw [if_pos h, reciprocal, boxKernel, one_div, ← prod_inv_distrib]
    exact prod_congr rfl fun i _ => by rw [exponentKernel, Set.indicator_of_mem (h i), one_div]
  · rw [if_neg h, boxKernel]
    unfold inCell at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)

private def haloWidth (k : ℕ) : ℝ := 8 * ((k + 1 : ℕ) : ℝ) / mesh

private def wallDensity {k : ℕ} (g : Layout) (y : Fin k → ℝ) : ℝ :=
  ∑ S ∈ (properGroups : Finset (Finset (Fin (k + 1)))), ∑ b ∈ Icc 0 g.H,
    stripDensity g S ((b : ℝ) / g.H) (haloWidth k) y

private theorem wallDensity_nonneg {k : ℕ} {g : Layout} (ht : 1 / 9 ≤ g.cutoff) (y : Fin k → ℝ) :
    0 ≤ wallDensity g y := sum_nonneg (fun S _ => sum_nonneg fun _b _ => stripDensity_nonneg ht S _ _ y)

private theorem wallDensity_integrable {k : ℕ} {g : Layout} (ht : 1 / 9 ≤ g.cutoff) :
    Integrable (wallDensity (k := k) g) := by
  unfold wallDensity
  exact integrable_finsetSum _ fun S _ => integrable_finsetSum _ fun b _ => stripDensity_integrable ht S _ _

private theorem wallDensity_integral_le {k : ℕ} {g : Layout} (ht : 1 / 9 ≤ g.cutoff) :
    (∫ y : Fin k → ℝ, wallDensity g y) ≤
      (2 : ℝ) ^ (k + 1) * (g.H + 1) * (16 * ((k + 1 : ℕ) : ℝ)) * (9 : ℝ) ^ (k + 1) / mesh := by
  unfold wallDensity
  rw [integral_finsetSum _ (fun S _ => integrable_finsetSum _ fun b _ => stripDensity_integrable ht S _ _)]
  let B := (9 : ℝ) ^ (k + 1) * (2 * haloWidth k)
  have hB : 0 ≤ B := by dsimp [B, haloWidth]; positivity
  calc _ ≤ ∑ _S ∈ (properGroups : Finset (Finset (Fin (k + 1)))), ∑ _b ∈ Icc 0 g.H, B := by
        refine sum_le_sum fun S hS => ?_
        rw [integral_finsetSum _ (fun b _ => stripDensity_integrable ht S _ _)]
        exact sum_le_sum fun b _ => stripDensity_integral_le ht hS _ _ (by unfold haloWidth; positivity)
    _ ≤ (2 : ℝ) ^ (k + 1) * (g.H + 1) * B := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.sub_zero, Nat.cast_add, Nat.cast_one, ← mul_assoc]
      have hcard : ((properGroups : Finset (Finset (Fin (k + 1)))).card : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast ((card_filter_le _ _).trans_eq (by rw [card_powerset, card_univ, Fintype.card_fin]))
      gcongr
    _ = _ := by dsimp [B, haloWidth]; ring

private theorem cellDensity_le {k : ℕ} {g : Layout} {τ : Table} (hτ : TableOK τ)
    (hH : 0 < g.H) (ht : 1 / 9 ≤ g.cutoff) (hk : 2 ≤ k + 1) (hk' : k + 1 ≤ 7)
    (neg : Bool) (y : Fin k → ℝ) :
    (∑ j : FineBox (k + 1), boxShare neg g τ j * boxKernel (boxAt g.cutoff j) 1 y) ≤
      scoreDensity neg g τ y + 10 ^ 5 * wallDensity g y := by
  have hn := add_nonneg (scoreDensity_nonneg (neg := neg) (τ := τ) ht y)
    (mul_nonneg (by norm_num : 0 ≤ (10 : ℝ) ^ 5) (wallDensity_nonneg ht y))
  by_cases h : ∃ j, inCell g y j
  · obtain ⟨j, hj⟩ := h
    rw [sum_eq_single j]
    · rw [boxKernel_eq_of_cell, if_pos hj]
      have hy : y ∈ simplexDomain g k := fun i => (inCell_bounds hj i).1
      have he : closeAt 1 y ∈ enlargedSlice g (fun i => (j i).val) := by
        refine ⟨closeAt_sum .., hy, fun i => ?_⟩
        obtain ⟨_, hi, hi'⟩ := inCell_bounds hj i
        exact ⟨(sub_le_self _ (by positivity)).trans hi.le,
          hi'.trans (le_add_of_nonneg_right (by positivity))⟩
      by_cases hw : meetsWall g (fun i => (j i).val)
      · obtain ⟨S, hS, b, hb, hstrip⟩ := enlarged_wall_strip he hw
        have hstrip' : y ∈ simplexStrip g S ((b : ℝ) / g.H) (haloWidth k) := ⟨hy,
          hstrip.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num : (5 : ℝ) ≤ 8) (Nat.cast_nonneg (k + 1))) (Nat.cast_nonneg _))⟩
        have hwall : reciprocal y ≤ wallDensity g y := by
          unfold wallDensity
          have h₁ := single_le_sum (f := fun b : ℕ => stripDensity g S ((b : ℝ) / g.H) (haloWidth k) y)
            (fun z _ => stripDensity_nonneg ht S _ _ y) hb
          have h₂ := single_le_sum (f := fun T : Finset (Fin (k + 1)) => ∑ a ∈ Icc 0 g.H,
              stripDensity g T ((a : ℝ) / g.H) (haloWidth k) y)
            (fun T _ => sum_nonneg fun a _ => stripDensity_nonneg ht T _ _ y) hS
          simpa only [stripDensity, Set.indicator_of_mem hstrip'] using h₁.trans h₂
        calc _ ≤ (10 : ℝ) ^ 5 * reciprocal y :=
              mul_le_mul_of_nonneg_right (boxShare_bounds hk' neg g hτ j).2 (reciprocal_bounds ht hy).1
          _ ≤ 10 ^ 5 * wallDensity g y := mul_le_mul_of_nonneg_left hwall (by positivity)
          _ ≤ _ := le_add_of_nonneg_left (scoreDensity_nonneg ht y)
      · have hEq : boxShare neg g τ j = positiveScore neg g τ (closeAt 1 y) := by
          apply fineCoefficient_of_constant he hw
          intro z hz
          unfold positiveScore
          rw [score_constant_enlargedSlice hk hH (by linarith) τ hz he hw]
        rw [hEq, scoreDensity, Set.indicator_of_mem hy]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (wallDensity_nonneg ht y))
    · intro i _ hij
      have hn' : ¬ inCell g y i := fun hi => hij (inCell_unique hi hj)
      simp [boxKernel_eq_of_cell, hn']
    · simp
  · have he : (∑ j : FineBox (k + 1), boxShare neg g τ j * boxKernel (boxAt g.cutoff j) 1 y) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      rw [boxKernel_eq_of_cell, if_neg (fun hj => h ⟨j, hj⟩), mul_zero]
    exact he ▸ hn

/-- Exact certificate price of the enlarged-cell rule. Zero limiting cells are covered by
the pointwise kernel inequality without a lower bound on any cell's density. -/
theorem limitingBoxMass_le {g : Layout} {τ : Table} (hτ : TableOK τ) (hH : 0 < g.H)
    (ht : 1 / 9 ≤ g.cutoff) (neg : Bool) :
    limitingBoxMass neg g τ ≤ compositeIntegral g (fun _ y => positiveScore neg g τ y) + halo g false := by
  let V (k : ℕ) := (2 : ℝ) ^ k * (g.H + 1) * (16 * (k : ℝ)) * (9 : ℝ) ^ k
  have hcell (k : ℕ) (hk : k ∈ Icc 1 6) :
      (1 / ((k + 1).factorial : ℝ)) *
          (∑ j : FineBox (k + 1), boxShare neg g τ j * sliceDensity (clippedBox g.cutoff j) 1) ≤
        (1 / ((k + 1).factorial : ℝ)) * (∫ y : Fin k → ℝ, scoreDensity neg g τ y) + (10 : ℝ) ^ 5 * V (k + 1) / mesh := by
    have hk₁ : 2 ≤ k + 1 := by have := (mem_Icc.mp hk).1; omega
    have hk₂ : k + 1 ≤ 7 := by have := (mem_Icc.mp hk).2; omega
    have ht₀ : 0 < g.cutoff := by linarith
    have hb (j : FineBox (k + 1)) : Integrable (boxKernel (boxAt g.cutoff j) 1) :=
      boxKernel_integrable ht₀ (boxAt_range _ j) 1
    have he (j : FineBox (k + 1)) : sliceDensity (clippedBox g.cutoff j) 1 =
        ∫ y : Fin k → ℝ, boxKernel (boxAt g.cutoff j) 1 y :=
      sliceDensity_integral_fin ht₀ _ (boxAt_range _ j) 1
    have hrew : (∑ j : FineBox (k + 1), boxShare neg g τ j * sliceDensity (clippedBox g.cutoff j) 1) =
        ∫ y : Fin k → ℝ, ∑ j : FineBox (k + 1), boxShare neg g τ j * boxKernel (boxAt g.cutoff j) 1 y := by
      simp_rw [he, ← integral_const_mul]
      exact (integral_finsetSum _ (fun j _ => (hb j).const_mul _)).symm
    rw [hrew]
    have hs := scoreDensity_integrable hτ hk₂ ht neg
    have hw := (wallDensity_integrable (k := k) ht).const_mul (10 ^ 5)
    have hi := integral_mono (integrable_finsetSum _ (fun j _ => (hb j).const_mul _)) (hs.add hw)
      (cellDensity_le hτ hH ht hk₁ hk₂ neg)
    change _ ≤ ∫ y : Fin k → ℝ, scoreDensity neg g τ y + (10 : ℝ) ^ 5 * wallDensity g y at hi
    rw [integral_add hs hw, integral_const_mul] at hi
    have hF : (1 / ((k + 1).factorial : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by
      exact_mod_cast Nat.factorial_pos (k + 1))
    calc _ ≤ (1 / ((k + 1).factorial : ℝ)) * ((∫ y : Fin k → ℝ, scoreDensity neg g τ y) +
                10 ^ 5 * ∫ y : Fin k → ℝ, wallDensity g y) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ ≤ (1 / ((k + 1).factorial : ℝ)) * (∫ y : Fin k → ℝ, scoreDensity neg g τ y) +
            10 ^ 5 * (∫ y : Fin k → ℝ, wallDensity g y) := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_of_le_one_left (mul_nonneg (by positivity : (0 : ℝ) ≤ 10 ^ 5)
          (integral_nonneg (wallDensity_nonneg (k := k) ht))) hF)
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (wallDensity_integral_le (k := k) ht) (show (0 : ℝ) ≤ 10 ^ 5 by positivity)
        exact add_le_add le_rfl (hh.trans_eq (by dsimp [V]; rw [← mul_div_assoc]))
  have he (k : ℕ) : (∫ y : Fin k → ℝ, scoreDensity neg g τ y) =
      ∫ y : Fin k → ℝ in {y | ∀ i, g.cutoff ≤ closeSlice y i},
        positiveScore neg g τ (closeSlice y) / ∏ i, closeSlice y i := by
    rw [scoreDensity, integral_indicator (simplexDomain_measurable g k)]
    simp only [reciprocal, div_eq_mul_inv, one_mul]
    rfl
  have hle : (∑ k ∈ Icc 1 6, (10 : ℝ) ^ 5 * V (k + 1) / mesh) ≤ halo g false := by
    have hsum : (∑ k ∈ Icc 1 6, V (k + 1)) = ∑ k ∈ Icc 2 7, V k := by
      apply sum_bij (fun k _ => k + 1)
      · intro k hk; obtain ⟨_, _⟩ := mem_Icc.mp hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ h; omega
      · intro k hk
        obtain ⟨_, _⟩ := mem_Icc.mp hk
        exact ⟨k - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intros; rfl
    have hmesh : (mesh : ℝ) = 10 ^ 36 := by norm_num [mesh]
    simp only [halo, Bool.false_eq_true, if_false, Nat.cast_mul, Nat.cast_ofNat]
    rw [← sum_div, ← mul_sum, hsum, hmesh]
    have hh : (∑ k ∈ Icc 2 7, V k) ≤ ∑ k ∈ Icc 2 8, V k :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (by decide)) (fun k _ _ => by dsimp [V]; positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 10 ^ 5 by positivity))
      (show (0 : ℝ) ≤ 10 ^ 36 by positivity)
  unfold limitingBoxMass compositeIntegral
  refine (sum_le_sum hcell).trans ?_
  rw [sum_add_distrib]
  simp only [he]
  exact add_le_add le_rfl hle

theorem positiveProfile_bounds {M Wp : Table} (hM : TableOK M) (hWp : TableOK Wp) :
    ProfileBounds M Wp (leftPositiveProfile M) (rightPositiveProfile Wp) := by
  have h₁ : (1 / 9 : ℝ) ≤ leftLayout.cutoff := by norm_num [leftLayout, Layout.cutoff]
  have h₂ : (1 / 9 : ℝ) ≤ rightLayout.cutoff := by norm_num [rightLayout, Layout.cutoff]
  exact ⟨limitingBoxMass false leftLayout M, limitingBoxMass true rightLayout Wp,
    limitingBoxMass_nonneg (by linarith) hM false,
    limitingBoxMass_le hM (by norm_num [leftLayout]) h₁ false,
    limitingBoxMass_nonneg (by linarith) hWp true,
    limitingBoxMass_le hWp (by norm_num [rightLayout]) h₂ true,
    leftPositiveProfile_uniform hM, rightPositiveProfile_uniform hWp,
    leftPositiveProfile_regular hM, rightPositiveProfile_regular hWp⟩

end

end Goldbach.DS5Profile
