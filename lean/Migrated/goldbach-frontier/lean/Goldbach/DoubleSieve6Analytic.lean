import Goldbach.DoubleSieve6Closing
import Goldbach.DoubleSieve6AnalyticEnergyJoin
import Goldbach.DoubleSieve6GapAssembly
import Goldbach.DoubleSieve6Pieces

/-! Join the common column estimates and guarded models at the certified cutoff. -/

namespace Goldbach

open DS6
open scoped BigOperators

/-- The grid form of Theorem 1B supplies the remaining analytic input for
every certified DS6 witness. -/
theorem ds6_analyticInputs_of_grid (hgrid : DS5Plan.typeI2Grid) (w : Witness) :
    analyticInputs w := by
  intro H hc a ha haSixth
  have htCast : ((1 / 8 : ℚ) : ℝ) < (w.exponent : ℝ) := by exact_mod_cast hc.range.1
  have ht : (1 / 8 : ℝ) < (w.exponent : ℝ) := by simpa using htCast
  obtain ⟨p, hpt, _, hBranch⟩ := Pieces.choose_ramp_branches hgrid H ht ha haSixth
  obtain ⟨B, hPhysical, hTables, hModels⟩ := witness_stage2B H w hc
  obtain ⟨hModel, _, hWhole⟩ := hModels p
  have hGrid (s : Slot) : (w.gridIn s).Valid w.exponent := by
    cases s
    · exact hc.leftGrid
    · exact hc.rightGrid
  have hBranches (i : w.GuardedIndex) : branchBound (B i) p.primeSide a := by
    obtain ⟨D, hD, hWeight⟩ := hTables i
    exact hBranch (B i) _ D (hGrid (B i).slot) hD (by simpa only [hpt] using hWeight) (hWhole i)
  let e := (Fintype.equivFin w.GuardedIndex).symm
  have hMargin : (0 : ℝ) < (w.margin : ℝ) := by exact_mod_cast hc.margin.1
  refine ⟨Fintype.card w.GuardedIndex, B ∘ e, p.primeSide, (w.margin : ℝ) / 8,
    div_pos hMargin (by norm_num), ?_, ?_, fun i => hBranches (e i)⟩
  · obtain ⟨X₀, hX₀, hAt⟩ := hPhysical
    refine ⟨X₀, hX₀, fun X hX n hn => ?_⟩
    let summand (i : w.GuardedIndex) :=
      (B i).coefficient * (B i).correlation (dsWC (B i).whole X) X n
    change (∑ i, summand (e i)) ≤ 0
    rw [e.sum_comp summand]
    exact hAt X hX n hn
  · obtain ⟨X₀, hX₀, hAt⟩ := hModel
    refine ⟨X₀, hX₀, fun X hX n hn => ?_⟩
    let summand (i : w.GuardedIndex) := (B i).coefficient *
      ((B i).correlation (dsWC (B i).whole X) X n -
        (B i).correlation ((B i).center p.primeSide X) X n)
    change (w.margin : ℝ) / 8 * x X ≤ ∑ i, summand (e i)
    rw [e.sum_comp summand]
    exact hAt X hX n hn

/-- Under Dirichlet GRH and the grid form of Theorem 1B, a certified DS6
witness gives the exceptional-set bound at every exponent above its cutoff. -/
theorem ds6_target_of_certificate (hgrid : DS5Plan.typeI2Grid) {w : Witness}
    (hc : Certificate w) (H : DirichletLZerosOnLine) (θ : ℝ) (hθ : (w.exponent : ℝ) < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ :=
  ds6_target_of_certificate_of hc (ds6_analyticInputs_of_grid hgrid w) H θ hθ

end Goldbach
