import BuchstabSwitchingK2.FiniteSlabs.OrdDpFast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16384
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs
namespace TrajT8L

private abbrev s (m e : Int) : SciHi18 := ⟨m, e⟩

def cseg_52_0 : List SciHi18 := [s 1500000000000000000 (-17),s 1050000000000000000 (-16),s 4550000000000000000 (-16),s 1365000000000000000 (-15),s 3003000000000000000 (-15),s 5005000000000000000 (-15),s 6435000000000000000 (-15),s 6435000000000000000 (-15),s 5005000000000000000 (-15),s 3003000000000000000 (-15),s 1365000000000000000 (-15),s 4550000000000000000 (-16)]
abbrev cpref_52_0 : List SciHi18 := cseg_52_0
def cseg_52_1 : List SciHi18 := [s 1050000000000000000 (-16),s 1500000000000000000 (-17),s 1000000000000000000 (-18)]
abbrev cpref_52_1 : List SciHi18 := cpref_52_0 ++ cseg_52_1

end TrajT8L
end BuchstabSwitchingK2.FiniteSlabs
