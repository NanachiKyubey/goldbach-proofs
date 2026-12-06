import Goldbach.DoubleSieve7FiniteCharges

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D2Charge : Component → Lanes × Lanes
  | .rough => (⟨386151539558664629139700000000, 0⟩, ⟨386151797641613028356640000000, 0⟩)
  | .score .first => (⟨150271430311322929369945254342, 0⟩, ⟨150271458360087863672603240148, 0⟩)
  | .residual .first => (⟨150271430311322929369945254342, 0⟩, ⟨150271458360087863672603240148, 0⟩)
  | .score .second => (⟨154230664767979243624344000000, 0⟩, ⟨154230688225477934694392000000, 0⟩)
  | .residual .second => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .third => (⟨150271411207137163703792705486, 0⟩, ⟨150271439255896972911695096634, 0⟩)
  | .residual .third => (⟨19104185765666152548856, 0⟩, ⟨19104190890760908143514, 0⟩)
  | .score .fourth => (⟨29976124461598325170680000000, 0⟩, ⟨29976137314980861543880000000, 0⟩)
  | .residual .fourth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .fifth => (⟨0, 0⟩, ⟨0, 0⟩)
  | .residual .fifth => (⟨19104185765666152548856, 0⟩, ⟨19104190890760908143514, 0⟩)


end Goldbach.DS7.Finite
