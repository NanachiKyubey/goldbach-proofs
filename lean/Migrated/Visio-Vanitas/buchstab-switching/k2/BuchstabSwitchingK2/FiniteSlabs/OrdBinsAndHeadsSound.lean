import BuchstabSwitchingK2.FiniteSlabs.TreeMetaTabCheck
import BuchstabSwitchingK2.FiniteSlabs.Bins18Sound
import BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarSound
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertAudit
import BuchstabSwitchingK2.FiniteSlabs.PrimeBitmaskSieve
import BuchstabSwitchingK2.FiniteSlabs.PrimeGridMidSound
import BuchstabSwitchingK2.FiniteSlabs.PureGRHSchoenfeld

/-!
# Ordinary Slab Metadata, Prime-Bin18, and Folded-Head-Profile Soundness

Umbrella module re-exporting the three remaining hypotheses of
`OrdinaryAllChunks.finite_slab_4e18_to_1e1600_of_switched`:

1. `sharedTreeMetaTab_valid` (from `TreeMetaTabCheck`)
2. `bins18Valid_of_grh` (from `Bins18Sound`)
3. `foldedHeadProf18_valid` (from `HeadProfSwarSound`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs

/-- Type-level check that all three exported theorems match the exact target signatures. -/
private theorem ordMetaExports_typecheck (hGRH : CitedPremises.UpstreamGRHPremise) :
    (checkTreeMetaTab sharedTreeEntries sharedGridsExt.treeMetaTab = true) ∧
    ((∀ j, 1 ≤ j → j ≤ 76 → PrimeBin18Valid 16 j (bins18For 16 j)) ∧
     (∀ j, 1 ≤ j → j ≤ 174 → PrimeBin18Valid 8 j (bins18For 8 j)) ∧
     (∀ j, 1 ≤ j → j ≤ 132 → PrimeBin18Valid 4 j (bins18For 4 j)) ∧
     (∀ j, 1 ≤ j → j ≤ 170 → PrimeBin18Valid 2 j (bins18For 2 j)) ∧
     (∀ j, 1 ≤ j → j ≤ 348 → PrimeBin18Valid 1 j (bins18For 1 j))) ∧
    ((∀ cap, HeadProfValid 16 47 false cap (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2) ∧
     (∀ cap, HeadProfValid 16 47 true cap (headProf18 16 47 true).2.1 (headProf18 16 47 true).2.2) ∧
     (∀ cap, HeadProfValid 8 47 false cap (headProf18 8 47 false).2.1 (headProf18 8 47 false).2.2) ∧
     (∀ cap, HeadProfValid 8 47 true cap (headProf18 8 47 true).2.1 (headProf18 8 47 true).2.2) ∧
     (∀ cap, HeadProfValid 8 19 false cap (headProf18 8 19 false).2.1 (headProf18 8 19 false).2.2) ∧
     (∀ cap, HeadProfValid 8 19 true cap (headProf18 8 19 true).2.1 (headProf18 8 19 true).2.2)) :=
  ⟨sharedTreeMetaTab_valid, bins18Valid_of_grh hGRH, foldedHeadProf18_valid⟩

end BuchstabSwitchingK2.FiniteSlabs
