import Goldbach.DoubleSieve6Data225GeometryD7Part35BCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part35BVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk172 : List (ChamberPacket 6) := [geometryD7Chunk172Packet]

theorem geometryD7Chunk172_checked : geometryD7Chunk172.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk172_misc
    geometryD7Chunk172_vertices_all geometryD7Chunk172_planes_all geometryD7Chunk172_pairs_all geometryD7Chunk172_rows_all, rfl⟩

end Goldbach.DS6.Finite
