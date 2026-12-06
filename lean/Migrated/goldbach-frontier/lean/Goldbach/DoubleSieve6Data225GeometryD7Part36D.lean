import Goldbach.DoubleSieve6Data225GeometryD7Part36DCuts
import Goldbach.DoubleSieve6Data225GeometryD7Part36DVolumes

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD7Chunk180 : List (ChamberPacket 6) := [geometryD7Chunk180Packet]

theorem geometryD7Chunk180_checked : geometryD7Chunk180.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices geometryD7Chunk180_misc
    geometryD7Chunk180_vertices_all geometryD7Chunk180_planes_all geometryD7Chunk180_pairs_all geometryD7Chunk180_rows_all, rfl⟩

end Goldbach.DS6.Finite
