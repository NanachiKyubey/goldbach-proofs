import BuchstabSwitchingK2.Main
import BuchstabSwitchingK2.TailPureGRH.EastTrackClosure
import BuchstabSwitchingK2.FiniteSlabs.CoarseLinearBridge
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdinaryAllChunks
import BuchstabSwitchingK2.FiniteSlabs.OrdBinsAndHeadsSound

/-!
# Step-5 Assembly Harness (`BuchstabSwitchingK2.AllEvenAssembly`)

Pre-assembles the entire pure-GRH `1 + 2` theorem stack across `[4, ∞)` parameterized solely by
the 18-chunk switched-sum analytic bound `SwitchedAll18BoundHyp`:

- `[4, 4 * 10^18)`: `External.SmallEvenPremise` (`4 ≤ N < 4 * 10^18`, with `N < 200` kernel-proved
  in `CitedPremises.smallEven_below_200`);
- `[4 * 10^18, 10^1600]`: `FiniteSlabs.finite_slab_4e18_to_1e1600_of_switched` with all three
  ordinary/metadata hypotheses (`bins18Valid_of_grh`, `foldedHeadProf18_valid`,
  `sharedTreeMetaTab_valid`) already discharged;
- `[10^1600, 10^25000]`: `FiniteSlabs.coarse_1e1600_to_1e25000_pure_grh`;
- `[10^25000, ∞)`: `TailPureGRH.chen_above_1e25000_pure_grh`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open scoped ArithmeticFunction.Omega

namespace BuchstabSwitchingK2

/-- Exact switched-sum upper-bound hypothesis across all `18` chunks covering
`[4 * 10^18, 10^1600]`, matching `FiniteSlabs.finite_slab_4e18_to_1e1600_of_switched`. -/
abbrev SwitchedAll18BoundHyp : Prop :=
  ∀ ch ∈ FiniteSlabs.allChunksTo3685, ∀ c ∈ ch.certs,
    FiniteSlabs.checkCellCert FiniteSlabs.sharedGridsExt FiniteSlabs.sharedHeads
      ch.dpTab ch.envTab ch.qrTab c = true →
    ∀ totMainHi totRemHi totEndHi : ℤ,
      FiniteSlabs.foldSwitchGroups FiniteSlabs.sharedGridsExt ch.envTab ch.qrTab
        c c.switchGroups 0 0 0 = some (totMainHi, totRemHi, totEndHi) →
      ∀ N : ℕ, Even N →
        (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
        Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
        let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
        let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
        FiniteSlabs.switchedTripleSum c.mode N Z Y ≤
          (((totMainHi + totRemHi + totEndHi : ℤ) : ℝ) / (FiniteSlabs.SCALE : ℝ)) *
            (FiniteSlabs.modeVolumeX c.mode (N : ℝ) * FiniteSlabs.sieveVolume N Z)

/-- Finite-slab closure on `[4 * 10^18, 10^25000]` parameterized solely by `SwitchedAll18BoundHyp`,
gluing the fine `[4 * 10^18, 10^1600]` cover with `CoarseLinearBridge` on `[10^1600, 10^25000]`. -/
theorem chen_4e18_to_1e25000_of_switched
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hSw : SwitchedAll18BoundHyp) :
    ∀ N : ℕ, 4 * 10 ^ 18 ≤ N → N ≤ 10 ^ 25000 → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  intro N hlo hhi hEven
  by_cases h1600 : N ≤ 10 ^ 1600
  · exact FiniteSlabs.finite_slab_4e18_to_1e1600_of_switched hGRH
      (FiniteSlabs.bins18Valid_of_grh hGRH)
      FiniteSlabs.foldedHeadProf18_valid
      FiniteSlabs.sharedTreeMetaTab_valid
      hSw N hlo h1600 hEven
  · exact FiniteSlabs.coarse_1e1600_to_1e25000_pure_grh hGRH N (Nat.le_of_not_ge h1600) hhi hEven

/-- All-even `1 + 2` for `N ≥ 4 * 10^18` parameterized solely by `SwitchedAll18BoundHyp`,
gluing `chen_4e18_to_1e25000_of_switched` with `TailPureGRH.chen_above_1e25000_pure_grh`. -/
theorem chen_above_4e18_of_switched
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hSw : SwitchedAll18BoundHyp) :
    ∀ N : ℕ, 4 * 10 ^ 18 ≤ N → Even N →
      ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ Ω m ≤ 2 := by
  intro N h4e18 hEven
  by_cases h25000 : N ≤ 10 ^ 25000
  · exact chen_4e18_to_1e25000_of_switched hGRH hSw N h4e18 h25000 hEven
  · exact TailPureGRH.chen_above_1e25000_pure_grh hGRH N (Nat.le_of_not_ge h25000) hEven

/-- Full all-even `1 + 2` theorem (`AllEvenPrimePlusAlmostPrime 2`, all even `N ≥ 4`)
parameterized solely by `External.DirichletLNonvanishingRightOfHalf`,
`External.SmallEvenPremise`, and `SwitchedAll18BoundHyp`. -/
theorem all_even_one_plus_two_of_switched
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hSmall : External.SmallEvenPremise)
    (hSw : SwitchedAll18BoundHyp) :
    AllEvenPrimePlusAlmostPrime 2 := by
  intro N h4 hEven
  by_cases hlt : N < External.finiteCutoff
  · rcases hSmall N hEven h4 hlt with ⟨p, q, hp, hq, hpq⟩
    refine ⟨p, q, hp, hq.pos, hpq.symm, ?_⟩
    rw [ArithmeticFunction.cardFactors_apply_prime hq]
    decide
  · exact chen_above_4e18_of_switched hGRH hSw N (Nat.le_of_not_lt hlt) hEven

end BuchstabSwitchingK2
