import Goldbach.DoubleSieve6Data225GeometryD6Part41DCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part41DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk204 : List (ChamberPacket 5) := [geometryD6Chunk204Packet]

theorem geometryD6Chunk204_checked : geometryD6Chunk204.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk204_misc
    geometryD6Chunk204_vertices_all geometryD6Chunk204_planes_all geometryD6Chunk204_pairs_all geometryD6Chunk204_rows_all, rfl⟩

end Goldbach.DS6.Finite
