import Goldbach.DoubleSieve6Data225GeometryD6Part50BCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part50BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk249 : List (ChamberPacket 5) := [geometryD6Chunk249Packet]

theorem geometryD6Chunk249_checked : geometryD6Chunk249.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk249_misc
    geometryD6Chunk249_vertices_all geometryD6Chunk249_planes_all geometryD6Chunk249_pairs_all geometryD6Chunk249_rows_all, rfl⟩

end Goldbach.DS6.Finite
