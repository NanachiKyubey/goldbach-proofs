import Goldbach.DoubleSieve6Data225GeometryD6Part15DCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part15DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk075 : List (ChamberPacket 5) := [geometryD6Chunk075Packet]

theorem geometryD6Chunk075_checked : geometryD6Chunk075.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk075_misc
    geometryD6Chunk075_vertices_all geometryD6Chunk075_planes_all geometryD6Chunk075_pairs_all geometryD6Chunk075_rows_all, rfl⟩

end Goldbach.DS6.Finite
