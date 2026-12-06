import Goldbach.DoubleSieve6Data225GeometryD6Part03BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part03BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk015 : List (ChamberPacket 5) := [geometryD6Chunk015Packet]

theorem geometryD6Chunk015_checked : geometryD6Chunk015.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk015_misc
    geometryD6Chunk015_vertices_all geometryD6Chunk015_planes_all geometryD6Chunk015_pairs_all geometryD6Chunk015_rows_all, rfl⟩

end Goldbach.DS6.Finite
