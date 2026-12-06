import Goldbach.DoubleSieve7FiniteCharges

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open DS5Score (Lanes)

def w150D7Charge : Component → Lanes × Lanes
  | .rough => (⟨99276252164146280000000, 0⟩, ⟨99276307737453400000000, 0⟩)
  | .score .first => (⟨0, 1553220192454910672860150⟩, ⟨0, 1553219339798657157424080⟩)
  | .residual .first => (⟨0, 0⟩, ⟨0, 0⟩)
  | .score .second => (⟨0, 1892052876522716496000000⟩, ⟨0, 1892051864213632128000000⟩)
  | .residual .second => (⟨1892051864213632128000000, 0⟩, ⟨1892052876522716496000000, 0⟩)
  | .score .third => (⟨0, 711541911389093683844012⟩, ⟨0, 711541533023123446083128⟩)
  | .residual .third => (⟨711541533023123446083128, 0⟩, ⟨711541911389093683844012, 0⟩)
  | .score .fourth => (⟨3454293249938952755699946, 0⟩, ⟨3454295156454938657258440, 0⟩)
  | .residual .fourth => (⟨62251612645308838604, 0⟩, ⟨62251635229803611804, 0⟩)
  | .score .fifth => (⟨1109636087134239032747412, 0⟩, ⟨1109636690620328693402194, 0⟩)
  | .residual .fifth => (⟨0, 0⟩, ⟨0, 0⟩)


end Goldbach.DS7.Finite
