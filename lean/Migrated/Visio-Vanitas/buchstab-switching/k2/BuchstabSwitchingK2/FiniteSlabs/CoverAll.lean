import BuchstabSwitchingK2.FiniteSlabs.TreeCerts
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk04
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk05
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk06
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk07
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk08
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk09
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk12
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk13
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk14
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Complete Verified Finite Slab Cover on `[4283 / 100, 922]` (`CoverAll.lean`)

Glues all 16 compact `FiniteChunk` modules (`1814` contiguous zero-gap cells)
via `checkChunkCover_cons` without `native_decide`, `sorry`, or custom axioms.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

def chunksFrom16 : List FiniteChunk := [chunk16]
def chunksFrom15 : List FiniteChunk := chunk15 :: chunksFrom16
def chunksFrom14 : List FiniteChunk := chunk14 :: chunksFrom15
def chunksFrom13 : List FiniteChunk := chunk13 :: chunksFrom14
def chunksFrom12 : List FiniteChunk := chunk12 :: chunksFrom13
def chunksFrom11 : List FiniteChunk := chunk11 :: chunksFrom12
def chunksFrom10 : List FiniteChunk := chunk10 :: chunksFrom11
def chunksFrom09 : List FiniteChunk := chunk09 :: chunksFrom10
def chunksFrom08 : List FiniteChunk := chunk08 :: chunksFrom09
def chunksFrom07 : List FiniteChunk := chunk07 :: chunksFrom08
def chunksFrom06 : List FiniteChunk := chunk06 :: chunksFrom07
def chunksFrom05 : List FiniteChunk := chunk05 :: chunksFrom06
def chunksFrom04 : List FiniteChunk := chunk04 :: chunksFrom05
def chunksFrom03 : List FiniteChunk := chunk03 :: chunksFrom04
def chunksFrom02 : List FiniteChunk := chunk02 :: chunksFrom03
def chunksFrom01 : List FiniteChunk := chunk01 :: chunksFrom02

theorem coverFrom16 : checkChunkCover sharedGrids sharedHeads 285 1 922 1 chunksFrom16 = true :=
  checkChunkCover_singleton (by decide) chunk16_valid (by decide)
theorem coverFrom15 : checkChunkCover sharedGrids sharedHeads 204 1 922 1 chunksFrom15 = true :=
  checkChunkCover_cons chunk15_valid coverFrom16
theorem coverFrom14 : checkChunkCover sharedGrids sharedHeads 337 2 922 1 chunksFrom14 = true :=
  checkChunkCover_cons chunk14_valid coverFrom15
theorem coverFrom13 : checkChunkCover sharedGrids sharedHeads 557 4 922 1 chunksFrom13 = true :=
  checkChunkCover_cons chunk13_valid coverFrom14
theorem coverFrom12 : checkChunkCover sharedGrids sharedHeads 122 1 922 1 chunksFrom12 = true :=
  checkChunkCover_cons chunk12_valid coverFrom13
theorem coverFrom11 : checkChunkCover sharedGrids sharedHeads 419 4 922 1 chunksFrom11 = true :=
  checkChunkCover_cons chunk11_valid coverFrom12
theorem coverFrom10 : checkChunkCover sharedGrids sharedHeads 763 8 922 1 chunksFrom10 = true :=
  checkChunkCover_cons chunk10_valid coverFrom11
theorem coverFrom09 : checkChunkCover sharedGrids sharedHeads 1439 16 922 1 chunksFrom09 = true :=
  checkChunkCover_cons chunk09_valid coverFrom10
theorem coverFrom08 : checkChunkCover sharedGrids sharedHeads 2753 32 922 1 chunksFrom08 = true :=
  checkChunkCover_cons chunk08_valid coverFrom09
theorem coverFrom07 : checkChunkCover sharedGrids sharedHeads 2595 32 922 1 chunksFrom07 = true :=
  checkChunkCover_cons chunk07_valid coverFrom08
theorem coverFrom06 : checkChunkCover sharedGrids sharedHeads 2493 32 922 1 chunksFrom06 = true :=
  checkChunkCover_cons chunk06_valid coverFrom07
theorem coverFrom05 : checkChunkCover sharedGrids sharedHeads 1073 16 922 1 chunksFrom05 = true :=
  checkChunkCover_cons chunk05_valid coverFrom06
theorem coverFrom04 : checkChunkCover sharedGrids sharedHeads 2001 32 922 1 chunksFrom04 = true :=
  checkChunkCover_cons chunk04_valid coverFrom05
theorem coverFrom03 : checkChunkCover sharedGrids sharedHeads 3837 64 922 1 chunksFrom03 = true :=
  checkChunkCover_cons chunk03_valid coverFrom04
theorem coverFrom02 : checkChunkCover sharedGrids sharedHeads 1895 32 922 1 chunksFrom02 = true :=
  checkChunkCover_cons chunk02_valid coverFrom03
theorem coverFrom01 : checkChunkCover sharedGrids sharedHeads 4283 100 922 1 chunksFrom01 = true :=
  checkChunkCover_cons chunk01_valid coverFrom02

abbrev allChunks : List FiniteChunk := chunksFrom01

theorem cover_42p83_to_922_valid :
    checkTreeTable sharedTreeEntries sharedGrids.treeMetaTab = true ∧
    checkChunkCover sharedGrids sharedHeads 4283 100 922 1 allChunks = true :=
  ⟨sharedTrees_valid, coverFrom01⟩

end BuchstabSwitchingK2.FiniteSlabs
