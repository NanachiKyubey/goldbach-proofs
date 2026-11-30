import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwAllChunksOfTripleMass
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwTripleMassSound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Master 18-Chunk Pure-GRH Switched Bound (`SwitchedAllChunks`)

Snaps `SwTripleMassSound.checkCellFull_smoothed_sound` into
`SwAllChunksOfTripleMass.switched_all18_bound_of_tripleMass` to export
`switched_all18_bound_of_grh`, matching `BuchstabSwitchingK2.SwitchedAll18BoundHyp` verbatim.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs

/-- Pure-GRH switched triple-sum bound across all `18` chunks (`1,885` cells) covering
`[4 * 10^18, 10^1600]`, matching `AllEvenAssembly.SwitchedAll18BoundHyp` verbatim. -/
theorem switched_all18_bound_of_grh
    (hGRH : CitedPremises.UpstreamGRHPremise) :
    ∀ ch ∈ allChunksTo3685, ∀ c ∈ ch.certs,
      checkCellCert sharedGridsExt sharedHeads ch.dpTab ch.envTab ch.qrTab c = true →
      ∀ totMainHi totRemHi totEndHi : ℤ,
        foldSwitchGroups sharedGridsExt ch.envTab ch.qrTab c c.switchGroups 0 0 0 =
          some (totMainHi, totRemHi, totEndHi) →
        ∀ N : ℕ, Even N →
          (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ) →
          Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ) →
          let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
          let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
          switchedTripleSum c.mode N Z Y ≤
            (((totMainHi + totRemHi + totEndHi : ℤ) : ℝ) / (SCALE : ℝ)) *
              (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) :=
  switched_all18_bound_of_tripleMass hGRH
    (fun k c N hk1 hk18 hCell hF1 hExtra hDisj heven hlo hhi g hg =>
      checkCellFull_smoothed_sound hGRH k c N hk1 hk18 hCell hF1 hDisj hExtra heven hlo hhi g hg)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
