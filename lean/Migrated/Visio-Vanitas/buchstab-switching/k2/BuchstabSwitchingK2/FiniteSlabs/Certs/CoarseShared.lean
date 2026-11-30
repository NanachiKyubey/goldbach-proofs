import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseBase
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid2
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid4
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid8
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid16
import BuchstabSwitchingK2.FiniteSlabs.Certs.CoarseGrid32

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs

def coarseSharedGrids : CoarseSharedGrids := ⟨cPrimes2980, [coarseGrid_2, coarseGrid_4, coarseGrid_8, coarseGrid_16, coarseGrid_32], (⟨92675691276,(-10)⟩, ⟨42559720181,(-9)⟩), ⟨10015011256,(-10)⟩, 10020020014, 13254533612, cFixedBins64, cExpNegEven13⟩

theorem coarse_shared_grids_valid : checkCoarseSharedGrids coarseSharedGrids = true := by
  unfold checkCoarseSharedGrids coarseSharedGrids
  have hc := cConst_valid
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hc ⊢
  rcases hc with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨cPrimes2980_valid, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, ⟨coarseGrid_2_valid, ⟨coarseGrid_4_valid, ⟨coarseGrid_8_valid, ⟨coarseGrid_16_valid, coarseGrid_32_valid⟩⟩⟩⟩⟩

end BuchstabSwitchingK2.FiniteSlabs
