import Goldbach.DoubleSieve6Data225GeometryD6Part24DCuts
import Goldbach.DoubleSieve6Data225GeometryD6Part24DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk120 : List (ChamberPacket 5) := [geometryD6Chunk120Packet]

theorem geometryD6Chunk120_checked : geometryD6Chunk120.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD6Chunk120_misc
    geometryD6Chunk120_vertices_all geometryD6Chunk120_planes_all geometryD6Chunk120_pairs_all geometryD6Chunk120_rows_all, rfl⟩

end Goldbach.DS6.Finite
