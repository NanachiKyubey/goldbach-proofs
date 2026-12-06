import Goldbach.DoubleSieve5ProfilesAuxSimplex
import Goldbach.DoubleSieve5ProfilesAuxWeights
import Mathlib.MeasureTheory.Function.Floor

/-! Proper-wall strip volumes on the certificate simplex. -/

namespace Goldbach.DS5Profile

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

def unitCube (k : ℕ) : Set (Fin k → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 1

theorem unitCube_measurable (k : ℕ) : MeasurableSet (unitCube k) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet

theorem volume_unitCube (k : ℕ) : volume (unitCube k) = 1 := by
  simp only [unitCube, volume_pi_pi, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, prod_const_one]

private theorem volume_cube_strip {k : ℕ} (S : Finset (Fin k)) (hS : S.Nonempty)
    (b w : ℝ) : volume {y ∈ unitCube k | |(∑ i ∈ S, y i) - b| ≤ w} ≤ ENNReal.ofReal (2 * w) := by
  cases k with
  | zero => exact Fin.elim0 hS.choose
  | succ k =>
    obtain ⟨i, hi⟩ := hS
    let B := {y ∈ unitCube (k + 1) | |(∑ j ∈ S, y j) - b| ≤ w}
    have hB : MeasurableSet B := (unitCube_measurable _).inter
      (measurableSet_le ((Finset.measurable_sum _ fun j _ => measurable_pi_apply j).sub_const b).abs measurable_const)
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i).symm
    have hE : MeasurePreserving E (volume.prod volume) volume := (volume_preserving_piFinSuccAbove _ i).symm
    have hE₀ (u : ℝ) (y : Fin k → ℝ) : E (u, y) i = u := by
      simp [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hE₁ (u : ℝ) (y : Fin k → ℝ) (j : Fin k) : E (u, y) (i.succAbove j) = y j := by
      simp [E, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    change volume B ≤ _
    rw [← hE.map_eq, Measure.map_apply hE.measurable hB,
      Measure.prod_apply_symm (hB.preimage hE.measurable)]
    calc
      _ ≤ (∫⁻ y, (unitCube k).indicator (fun _ => ENNReal.ofReal (2 * w)) y) := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ unitCube k
        · rw [Set.indicator_of_mem hy]
          let C := ∑ j ∈ S.erase i, E (0, y) j
          have hs (u : ℝ) : (∑ j ∈ S, E (u, y) j) = C + u := by
            rw [← sum_erase_add _ _ hi, hE₀]
            congr 1
            refine sum_congr rfl fun j hj => ?_
            obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq (mem_erase.mp hj).1
            rw [hE₁, hE₁]
          have hsub : (fun u : ℝ => (u, y)) ⁻¹' (E ⁻¹' B) ⊆ Set.Icc (b - C - w) (b - C + w) := by
            intro u hu
            have h : |(∑ j ∈ S, E (u, y) j) - b| ≤ w := hu.2
            rw [hs] at h
            obtain ⟨h₁, h₂⟩ := abs_le.mp h
            exact ⟨by linarith, by linarith⟩
          exact (measure_mono hsub).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
        · rw [Set.indicator_of_notMem hy]
          have he : (fun u : ℝ => (u, y)) ⁻¹' (E ⁻¹' B) = ∅ := by
            refine Set.eq_empty_iff_forall_notMem.mpr fun u hu => hy ?_
            apply Set.mem_pi.mpr
            intro j _
            have hb : E (u, y) ∈ unitCube (k + 1) := hu.1
            simpa only [hE₁] using Set.mem_pi.mp hb (i.succAbove j) (Set.mem_univ _)
          change volume ((fun u : ℝ => (u, y)) ⁻¹' (E ⁻¹' B)) ≤ 0
          rw [he, measure_empty]
      _ = _ := by simp [lintegral_indicator, unitCube_measurable, volume_unitCube]

def simplexDomain (g : Layout) (k : ℕ) : Set (Fin k → ℝ) :=
  {y | ∀ i, g.cutoff ≤ closeAt 1 y i}

theorem simplexDomain_measurable (g : Layout) (k : ℕ) : MeasurableSet (simplexDomain g k) := by
  rw [show simplexDomain g k = ⋂ i : Fin (k + 1), {y | g.cutoff ≤ closeAt 1 y i} by ext y; simp [simplexDomain]]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (closeAt_measurable 1 i)

theorem simplexDomain_subset_cube {g : Layout} (ht : 0 ≤ g.cutoff) (k : ℕ) :
    simplexDomain g k ⊆ unitCube k := by
  intro y hy
  have hlo (i : Fin (k + 1)) : 0 ≤ closeAt 1 y i := ht.trans (hy i)
  apply Set.mem_pi.mpr
  intro i _
  have hle : closeAt 1 y i.castSucc ≤ 1 := calc
    _ ≤ ∑ j, closeAt 1 y j := single_le_sum (fun j _ => hlo j) (mem_univ _)
    _ = _ := closeAt_sum 1 y
  simpa only [closeAt, Fin.lastCases_castSucc] using (show closeAt 1 y i.castSucc ∈ Set.Icc 0 1 from
    ⟨hlo _, hle⟩)

def simplexStrip {k : ℕ} (g : Layout) (S : Finset (Fin (k + 1))) (b w : ℝ) : Set (Fin k → ℝ) :=
  {y ∈ simplexDomain g k | |(∑ i ∈ S, closeAt 1 y i) - b| ≤ w}

theorem simplexStrip_measurable {k : ℕ} (g : Layout) (S : Finset (Fin (k + 1))) (b w : ℝ) :
    MeasurableSet (simplexStrip g S b w) :=
  (simplexDomain_measurable _ _).inter
    (measurableSet_le ((Finset.measurable_sum _ fun i _ => closeAt_measurable 1 i).sub_const b).abs measurable_const)

private theorem simplexStrip_of_last_notMem {k : ℕ} {g : Layout} (ht : 0 ≤ g.cutoff)
    {S : Finset (Fin (k + 1))} (hS : S.Nonempty) (hs : Fin.last k ∉ S) (b w : ℝ) :
    volume (simplexStrip g S b w) ≤ ENNReal.ofReal (2 * w) := by
  let T := (univ : Finset (Fin k)).filter fun i => i.castSucc ∈ S
  have hT : T.Nonempty := by
    obtain ⟨i, hi⟩ := hS
    have hin : i ≠ Fin.last k := fun he => hs (he ▸ hi)
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hin
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hsum (y : Fin k → ℝ) : (∑ i ∈ S, closeAt 1 y i) = ∑ j ∈ T, y j := by
    have hSf : (univ : Finset (Fin (k + 1))).filter (· ∈ S) = S := by ext i; simp
    rw [← hSf, sum_filter, Fin.sum_univ_castSucc, if_neg hs, add_zero]
    simp only [T, sum_filter, closeAt, Fin.lastCases_castSucc]
  refine (measure_mono (show simplexStrip g S b w ⊆ {y ∈ unitCube k | |(∑ i ∈ T, y i) - b| ≤ w} from ?_)).trans
    (volume_cube_strip T hT b w)
  intro y hy
  exact ⟨simplexDomain_subset_cube ht k hy.1, hsum y ▸ hy.2⟩

/-- Every proper subset, including a subset containing the eliminated coordinate,
has strip volume at most `2w`. -/
theorem volume_simplexStrip_le {k : ℕ} {g : Layout} (ht : 0 ≤ g.cutoff)
    {S : Finset (Fin (k + 1))} (hS : S ∈ properGroups) (b w : ℝ) :
    volume (simplexStrip g S b w) ≤ ENNReal.ofReal (2 * w) := by
  obtain ⟨hS, hproper⟩ := (mem_filter.mp hS).2
  by_cases hs : Fin.last k ∈ S
  · let T := (univ : Finset (Fin (k + 1))) \ S
    have hT : T.Nonempty := by
      by_contra h
      have he : univ \ S = ∅ := not_nonempty_iff_eq_empty.mp h
      exact hproper (le_antisymm (subset_univ _) (sdiff_eq_empty_iff_subset.mp he))
    have htlast : Fin.last k ∉ T := by simp [T, hs]
    refine (measure_mono (s := simplexStrip g S b w) (t := simplexStrip g T (1 - b) w) ?_).trans
      (simplexStrip_of_last_notMem ht hT htlast (1 - b) w)
    intro y hy
    refine ⟨hy.1, ?_⟩
    have he : (∑ i ∈ T, closeAt 1 y i) + (∑ i ∈ S, closeAt 1 y i) = 1 := by
      rw [sum_sdiff (subset_univ _), closeAt_sum]
    calc |(∑ i ∈ T, closeAt 1 y i) - (1 - b)| = |(∑ i ∈ S, closeAt 1 y i) - b| := by
          rw [show (∑ i ∈ T, closeAt 1 y i) - (1 - b) = -((∑ i ∈ S, closeAt 1 y i) - b) by linarith, abs_neg]
      _ ≤ w := hy.2
  · exact simplexStrip_of_last_notMem ht hS hs b w

theorem score_measurable {k : ℕ} (g : Layout) (τ : Table) : Measurable (score (k := k) g τ) := by
  let Tag := (Fin k → ℕ) × (Finset (Fin k) → ℕ)
  let F (y : Fin k → ℝ) : Tag := (fun i => g.floor (y i), groupFloor g y)
  let G (a : Tag) : ℝ := if h : ∃ y, F y = a then score g τ h.choose else 0
  have hF : Measurable F := by
    apply Measurable.prodMk
    · exact measurable_pi_iff.mpr fun i => Nat.measurable_floor.comp
        (measurable_const.mul (measurable_pi_apply i))
    · exact measurable_pi_iff.mpr fun S => Nat.measurable_floor.comp
        (measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))
  have hEq : score g τ = G ∘ F := by
    funext y
    have hy : ∃ y', F y' = F y := ⟨y, rfl⟩
    simp only [Function.comp_apply, G, dif_pos hy]
    symm
    exact score_congr_floors g τ
      (congrFun (congrArg Prod.fst hy.choose_spec)) (congrFun (congrArg Prod.snd hy.choose_spec))
  rw [hEq]
  exact (measurable_of_countable G).comp hF

end

end Goldbach.DS5Profile
